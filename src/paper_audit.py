#!/usr/bin/env python3
"""Paper-grade census, missing-pair graph invariants audit, and LaTeX/JSON artifact generator."""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import pathlib
import re
import sys
import time
from collections import Counter, deque
from typing import Any

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical195

ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from src.run_suite import _run_parallel_tasks, _worker_solve_prefix  # noqa: E402
from src.sgp_algebra import analyze_group_action, expand_base_round, generate_rtd  # noqa: E402
from src.sgp_sat_finisher import solve_prefix_sat_status, verify_schedule_subprocess  # noqa: E402


ARTIFACTS_DIR = ROOT_DIR / "paper_artifacts"
RECORDS_DIR = ROOT_DIR / "records"
RESULTS_DIR = ROOT_DIR / "results"
CATALOG_PATH = ROOT_DIR / "catalog" / "sgp_targets.json"
UNSAT_AUDIT_PATH = ARTIFACTS_DIR / "unsat_certificates" / "unsat_audit.json"
Z7_QUOTIENT_PATH = ARTIFACTS_DIR / "z7_census_quotient.json"

MVA_BASELINES: dict[str, dict[str, Any]] = {
    "social-golfer-33-7-1": {"mva_label": "RTD(5,8) - 7", "mva_rounds": 8},
    "social-golfer-34-6-2": {"mva_label": "RTD(5,8) - 6", "mva_rounds": 8},
    "social-golfer-35-5-3": {"mva_label": "RTD(5,8) - 5", "mva_rounds": 8},
    "social-golfer-36-4-4": {"mva_label": "RTD(5,8) - 4", "mva_rounds": 8},
}


def verify_mva_rtd58_baselines() -> dict[str, dict[str, Any]]:
    """Explicitly construct and verify RTD(5,8) - d baselines via verify_sgp.py."""
    rtd58 = generate_rtd(8, 5)
    out: dict[str, dict[str, Any]] = {}
    for slug, d, sizes in (
        ("social-golfer-33-7-1", 7, [4] * 7 + [5] * 1),
        ("social-golfer-34-6-2", 6, [4] * 6 + [5] * 2),
        ("social-golfer-35-5-3", 5, [4] * 5 + [5] * 3),
        ("social-golfer-36-4-4", 4, [4] * 4 + [5] * 4),
    ):
        # Remove d points from the first transversal class {0..7}
        del_set = set(range(d))
        kept = [u for u in range(40) if u not in del_set]
        remap = {u: i for i, u in enumerate(kept)}
        punct = [
            sorted(
                (sorted(remap[u] for u in grp if u not in del_set) for grp in rnd),
                key=lambda g: (len(g), g[0]),
            )
            for rnd in rtd58
        ]
        ok, vmsg, _ = verify_schedule_subprocess(punct, 40 - d, sizes, expected_rounds=8)
        assert ok, f"Baseline RTD(5,8) - {d} failed verify_sgp.py: {vmsg}"
        out[slug] = {
            "mva_label": f"RTD(5,8) - {d}",
            "deleted_points": sorted(del_set),
            "baseline_rounds": 8,
            "verified": True,
            "verify_msg": vmsg,
        }
    return out


def _census_worker(
    args: tuple[int, list[int], list[list[list[int]]], int, float]
) -> str:
    n, sizes, prefix, target_r, timeout_s = args
    status, _ = solve_prefix_sat_status(
        participants=n,
        group_sizes=sizes,
        prefix_rounds=prefix,
        target_rounds=target_r,
        time_limit_sec=timeout_s,
    )
    return status


def run_z7_census_35_5_3(
    enum_cap_sec: float = 180.0,
    sat_timeout_sec: float = 15.0,
    workers: int = 8,
) -> dict[str, Any]:
    """Enumerate all non-isomorphic transversal 5xZ_7 bases (b_g=3) and test 2-round SAT."""
    import concurrent.futures

    n = 35
    sizes = [4] * 5 + [5] * 3
    info = analyze_group_action(n, sizes, "Z_7")
    p, m = info["order"], info["m"]  # p=7, m=5

    vpool = IDPool(start_from=1)
    x = [[vpool.id(f"x_{u}_{g}") for g in range(8)] for u in range(n)]
    clauses: list[list[int]] = []

    # Partition constraints
    for u in range(n):
        clauses.append(x[u][:])
        for g1 in range(8):
            for g2 in range(g1 + 1, 8):
                clauses.append([-x[u][g1], -x[u][g2]])
    for g, k in enumerate(sizes):
        clauses.extend(CardEnc.equals([x[u][g] for u in range(n)], bound=k, vpool=vpool).clauses)

    # Transversal: forbid ALL intra-orbit pairs -> automatically b_g = 3 on all 5 orbits
    for orb in info["orbits"]:
        for i in range(len(orb)):
            for j in range(i + 1, len(orb)):
                for g in range(8):
                    clauses.append([-x[orb[i]][g], -x[orb[j]][g]])

    # Cross-orbit pair-orbit capacity <= 1
    for orb_pairs in info["valid_pair_orbits"]:
        u0, v0 = orb_pairs[0]
        if u0 // p == v0 // p:
            continue
        yv_lits: list[int] = []
        for u, v in orb_pairs:
            yv = vpool.id(f"y_{u}_{v}")
            yv_lits.append(yv)
            for g in range(8):
                clauses.append([-x[u][g], -x[v][g], yv])
        clauses.extend(CardEnc.atmost(lits=yv_lits, bound=1, vpool=vpool).clauses)

    # Exact symmetry breaking under Aut(5 x Z_7):
    # 1. Independent Z_7 shift on each orbit normalizes first size-5 group g=5 to [0, 7, 14, 21, 28].
    for o in range(5):
        clauses.append([x[o * 7][5]])
    # 2. Uniform Z_7* scaling (x -> c*x mod 7 across all 5 orbits) fixes [0,7,14,21,28] and maps
    #    orbit-0's element in g=6 to 1 (and g=6,7 order forces 1 in g=6, or 1..6 in g6/g7).
    #    More safely, enforce min(g6) < min(g7) among orbit 0, and g0..g4 min ordering:
    for gs in ([0, 1, 2, 3, 4], [5, 6, 7]):
        for idx in range(len(gs) - 1):
            g1, g2 = gs[idx], gs[idx + 1]
            for u in range(n):
                clauses.append([-x[u][g2]] + [x[v][g1] for v in range(u)])
    # Also orbit-0 element in g=6 can be scaled by Z_7* to 1 (preserving g=5=[0,7,14,21,28])
    # ONLY if we drop g6<g7? Wait: 1 in g6 could be > min(g7) if min(g7) is not in orbit 0? No, every
    # size-5 group has 1 element from orbit 0, so min(g6) and min(g7) ARE ALWAYS in orbit 0 ({1..6})!
    # Therefore scaling the smaller of {a6, a7} to 1 ALWAYS keeps min(g6)=1 < min(g7)!
    clauses.append([x[1][6]])

    t0 = time.monotonic()
    enum_dl = t0 + enum_cap_sec
    bases: list[list[list[list[int]]]] = []
    seen_sigs: set[frozenset[tuple[int, int]]] = set()
    enum_complete = False

    with Cadical195(bootstrap_with=clauses) as solver:
        while time.monotonic() < enum_dl:
            solver.conf_budget(20000)
            sat = solver.solve_limited()
            if sat is None:
                continue
            if sat is False:
                enum_complete = True
                break
            pos = {lit for lit in solver.get_model() if lit > 0}
            br = [[u for u in range(n) if x[u][g] in pos] for g in range(8)]
            solver.add_clause([-x[u][g] for g, grp in enumerate(br) for u in grp])
            sched = expand_base_round(br, info["table"], m)
            covered = frozenset(
                (u, v) if u < v else (v, u)
                for rnd in sched
                for grp in rnd
                for u, v in itertools.combinations(grp, 2)
            )
            if covered not in seen_sigs:
                seen_sigs.add(covered)
                bases.append(sched)

    enum_elapsed = time.monotonic() - t0
    print(
        f"[Census] Enumerated {len(bases)} transversal 5xZ_7 bases "
        f"(complete={enum_complete}, {enum_elapsed:.2f}s). Running 2-round SAT across {workers} workers...",
        flush=True,
    )

    sat_count = 0
    unsat_count = 0
    timeout_count = 0
    sample_witness_base_idx: int | None = None

    t_sat0 = time.monotonic()
    tasks = [(n, sizes, b, 9, sat_timeout_sec) for b in bases]
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for idx, status in enumerate(ex.map(_census_worker, tasks)):
            if status == "SAT":
                sat_count += 1
                if sample_witness_base_idx is None:
                    sample_witness_base_idx = idx
            elif status == "UNSAT":
                unsat_count += 1
            else:
                timeout_count += 1
            if (idx + 1) % 200 == 0 or (idx + 1) == len(tasks):
                print(
                    f"  [Census] {idx + 1}/{len(tasks)}: SAT={sat_count} UNSAT={unsat_count} TIMEOUT={timeout_count}",
                    flush=True,
                )

    result = {
        "problem": "social-golfer-35-5-3",
        "group": "5 x Z_7",
        "transversal": True,
        "uniform_b_g": 3,
        "symmetry_fixed": "group_5=[0,7,14,21,28], x[1][6]=True, canonical group min-ordering",
        "enumeration_complete": enum_complete,
        "enumeration_sec": round(enum_elapsed, 2),
        "sat_eval_sec": round(time.monotonic() - t_sat0, 2),
        "sat_timeout_per_base_sec": sat_timeout_sec,
        "total_bases": len(bases),
        "sat_count": sat_count,
        "unsat_count": unsat_count,
        "timeout_count": timeout_count,
        "sat_rate": round(sat_count / len(bases), 6) if bases else 0.0,
        "sample_witness_base_idx": sample_witness_base_idx,
    }
    ARTIFACTS_DIR.mkdir(parents=True, exist_ok=True)
    (ARTIFACTS_DIR / "z7_census_35_5_3.json").write_text(
        json.dumps(result, indent=2) + "\n", encoding="utf-8"
    )
    return result


def compute_missing_pair_invariants(
    participants: int,
    schedule: list[list[list[int]]],
) -> dict[str, Any]:
    """Compute exact graph invariants of the missing-pair graph G_bar."""
    used_pairs: set[tuple[int, int]] = set()
    for rnd in schedule:
        for grp in rnd:
            for u, v in itertools.combinations(sorted(grp), 2):
                used_pairs.add((u, v))

    adj: list[list[int]] = [[] for _ in range(participants)]
    adj_set: list[set[int]] = [set() for _ in range(participants)]
    edges_miss: list[tuple[int, int]] = []
    for u in range(participants):
        for v in range(u + 1, participants):
            if (u, v) not in used_pairs:
                edges_miss.append((u, v))
                adj[u].append(v)
                adj[v].append(u)
                adj_set[u].add(v)
                adj_set[v].add(u)

    deg_seq = sorted((len(adj[u]) for u in range(participants)), reverse=True)
    deg_counts = dict(sorted(Counter(deg_seq).items()))

    # Connected components and bipartiteness via BFS
    visited = [False] * participants
    color = [-1] * participants
    comp_sizes: list[int] = []
    bipartite = True

    for start in range(participants):
        if visited[start]:
            continue
        q = deque([start])
        visited[start] = True
        color[start] = 0
        c_size = 0
        while q:
            u = q.popleft()
            c_size += 1
            for w in adj[u]:
                if not visited[w]:
                    visited[w] = True
                    color[w] = 1 - color[u]
                    q.append(w)
                elif color[w] == color[u]:
                    bipartite = False
        comp_sizes.append(c_size)
    comp_sizes.sort(reverse=True)

    # Exact triangle count
    tri_count = 0
    for u, v in edges_miss:
        # count common neighbors w > v
        common = adj_set[u] & adj_set[v]
        tri_count += sum(1 for w in common if w > v)

    # Exact girth via BFS from each vertex
    best_girth: int | None = None
    for s in range(participants):
        dist = [-1] * participants
        parent = [-1] * participants
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if best_girth is not None and 2 * dist[u] + 1 >= best_girth:
                break
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    parent[w] = u
                    q.append(w)
                elif parent[u] != w:
                    cyc_len = dist[u] + dist[w] + 1
                    if best_girth is None or cyc_len < best_girth:
                        best_girth = cyc_len

    return {
        "total_pairs": math.comb(participants, 2),
        "used_pairs": len(used_pairs),
        "missing_edges": len(edges_miss),
        "degree_min": min(deg_seq),
        "degree_max": max(deg_seq),
        "degree_counts": deg_counts,
        "degree_sequence": deg_seq,
        "component_sizes": comp_sizes,
        "num_components": len(comp_sizes),
        "triangle_count": tri_count,
        "girth": best_girth,
        "bipartite": bipartite,
    }


def audit_all_records() -> dict[str, Any]:
    """Re-verify every record in records/ and results/BEST_*.json and compute G_bar invariants."""
    catalog = json.loads(CATALOG_PATH.read_text(encoding="utf-8"))
    cat_map = {t["slug"]: t for t in catalog["targets"]}

    # Collect highest-round file per slug (plus keep track of both records/ and results/)
    entries_by_slug: dict[str, dict[str, Any]] = {}

    all_files: list[pathlib.Path] = []
    if RECORDS_DIR.exists():
        all_files.extend(sorted(RECORDS_DIR.glob("*.txt")))
    if RESULTS_DIR.exists():
        all_files.extend(sorted(RESULTS_DIR.glob("BEST_*.json")))

    for path in all_files:
        raw_bytes = path.read_bytes()
        sched = json.loads(raw_bytes.decode("ascii"))
        rounds = len(sched)
        n = sum(len(g) for g in sched[0])
        group_sizes = sorted(len(g) for g in sched[0])

        if path.parent == RECORDS_DIR:
            slug = path.stem
        else:
            m = re.fullmatch(r"BEST_(.+)_R\d+", path.stem)
            slug = m.group(1) if m else path.stem

        ok, vmsg, _ = verify_schedule_subprocess(sched, n, group_sizes, expected_rounds=rounds)
        assert ok, f"Verification failed on {path}: {vmsg}"

        sha256 = hashlib.sha256(raw_bytes).hexdigest()
        rec = entries_by_slug.get(slug)
        if rec is None or rounds > rec["rounds"]:
            inv = compute_missing_pair_invariants(n, sched)
            cat_t = cat_map.get(slug, {})
            entries_by_slug[slug] = {
                "slug": slug,
                "participants": n,
                "group_sizes": group_sizes,
                "rounds": rounds,
                "paper_best": cat_t.get("paper_best"),
                "site_best": cat_t.get("site_best"),
                "bound": cat_t.get("bound"),
                "on_site": bool(cat_t.get("on_site", False)),
                "verify_msg": vmsg,
                "files": [str(path.relative_to(ROOT_DIR))],
                "bytes": len(raw_bytes),
                "sha256": sha256,
                "missing_pair_graph": inv,
            }
        elif rounds == rec["rounds"]:
            rel = str(path.relative_to(ROOT_DIR))
            if rel not in rec["files"]:
                rec["files"].append(rel)

    # Collect UNSAT maximality proofs from summaries
    unsat_proofs: list[dict[str, Any]] = []
    for sum_name in ("small_gaps_summary.json", "table_s3_frontier_summary.json"):
        sp = RESULTS_DIR / sum_name
        if sp.exists():
            for row in json.loads(sp.read_text(encoding="utf-8")):
                if "EXACT_UNSAT_PROOF" in str(row.get("winning_stage", "")):
                    unsat_proofs.append(
                        {
                            "slug": row["slug"],
                            "participants": row["participants"],
                            "group_sizes": row["group_sizes"],
                            "proved_max_rounds": row["achieved_rounds"],
                            "infeasible_rounds": row["achieved_rounds"] + 1,
                            "elapsed_sec": row["elapsed_sec"],
                        }
                    )

    records_list = sorted(
        entries_by_slug.values(),
        key=lambda r: (r["participants"], len(r["group_sizes"]), r["slug"]),
    )
    # Attach MVA baseline metadata to verified records
    mva_verified = verify_mva_rtd58_baselines()
    for rec in records_list:
        slug = rec["slug"]
        if slug in mva_verified:
            rec["mva_baseline"] = mva_verified[slug]
        elif rec.get("paper_best") is not None:
            cat_t = cat_map.get(slug, {})
            rec["mva_baseline"] = {
                "mva_label": cat_t.get("paper_construction"),
                "baseline_rounds": rec["paper_best"],
            }

    # Attach Track 1 DRAT proof metadata to UNSAT proofs
    if UNSAT_AUDIT_PATH.exists():
        unsat_audit = json.loads(UNSAT_AUDIT_PATH.read_text(encoding="utf-8"))
        cert_by_slug = {c["slug"]: c for c in unsat_audit.get("certificates", [])}
        for p in unsat_proofs:
            cert = cert_by_slug.get(p["slug"])
            if cert is not None:
                p["drat_certificate"] = {
                    "cnf_path": cert["primary_cnf"]["path"],
                    "cnf_vars": cert["primary_cnf"]["vars"],
                    "cnf_clauses": cert["primary_cnf"]["clauses"],
                    "cnf_sha256": cert["primary_cnf"]["sha256"],
                    "drat_path": cert["drat_proof"]["path"],
                    "drat_lines": cert["drat_proof"]["lines"],
                    "drat_sha256": cert["drat_proof"]["sha256"],
                    "verify_drat_py": cert["drat_proof"].get("verify_drat_py"),
                    "drat_trim": cert["drat_proof"].get("drat_trim"),
                    "cross_solver_primary_cnf": cert["cross_solver_primary_cnf"],
                }

    return {
        "verified_records": records_list,
        "exact_unsat_proofs": unsat_proofs,
        "mva_rtd58_baselines": mva_verified,
    }


def write_latex_table(master: dict[str, Any]) -> pathlib.Path:
    """Write paper_artifacts/results_table.tex."""
    lines = [
        r"\begin{table}[htbp]",
        r"\centering",
        r"\caption{Verified Improvements and Exact Maximality Proofs for Open SGP/SGA Variants}",
        r"\label{tab:sgp_sga_results}",
        r"\begin{tabular}{lccccccl}",
        r"\hline",
        r"Target & $v$ & Group Sizes & Prev Best & New / Max $R$ & Upper Bound & $|E_{\text{miss}}|$ & Notes \\",
        r"\hline",
    ]
    for r in master["verified_records"]:
        mva = r.get("mva_baseline") or {}
        if mva.get("mva_label") and mva.get("baseline_rounds") is not None:
            prev = f"{mva['baseline_rounds']} ({mva['mva_label']})"
        elif r["paper_best"] is not None:
            prev = str(r["paper_best"])
        else:
            prev = "--"
        bnd = r["bound"] if r["bound"] is not None else "--"
        sizes_cnt = Counter(r["group_sizes"])
        sizes_tex = ", ".join(f"{k}^{{{cnt}}}" for k, cnt in sorted(sizes_cnt.items()))
        emiss = r["missing_pair_graph"]["missing_edges"]
        status_note = "Closed" if (r["bound"] is not None and r["rounds"] >= r["bound"]) else "New Record"
        if r.get("on_site"):
            status_note += " (On-Site)"
        lines.append(
            f"\\texttt{{{r['slug']}}} & {r['participants']} & ${sizes_tex}$ & "
            f"{prev} & \\textbf{{{r['rounds']}}} & {bnd} & {emiss} & {status_note} \\\\"
        )

    for p in master["exact_unsat_proofs"]:
        sizes_cnt = Counter(p["group_sizes"])
        sizes_tex = ", ".join(f"{k}^{{{cnt}}}" for k, cnt in sorted(sizes_cnt.items()))
        drat_note = "DRAT-certified" if p.get("drat_certificate") else "Exact UNSAT"
        lines.append(
            f"\\texttt{{{p['slug']}}} & {p['participants']} & ${sizes_tex}$ & "
            f"{p['proved_max_rounds']} & {p['proved_max_rounds']} & "
            f"{p['infeasible_rounds']} & -- & {drat_note} ($R={p['infeasible_rounds']}$ impossible) \\\\"
        )

    lines.extend([r"\hline", r"\end{tabular}", r"\end{table}"])
    out_tex = ARTIFACTS_DIR / "results_table.tex"
    out_tex.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return out_tex


def main() -> int:
    ARTIFACTS_DIR.mkdir(parents=True, exist_ok=True)
    # Reuse existing census + quotient JSON if already computed (saves redundant re-run)
    census_path = ARTIFACTS_DIR / "z7_census_35_5_3.json"
    if census_path.exists() and Z7_QUOTIENT_PATH.exists():
        census = json.loads(census_path.read_text(encoding="utf-8"))
        quotient = json.loads(Z7_QUOTIENT_PATH.read_text(encoding="utf-8"))
    else:
        census = run_z7_census_35_5_3(enum_cap_sec=180.0, sat_timeout_sec=15.0, workers=8)
        quotient = json.loads(Z7_QUOTIENT_PATH.read_text(encoding="utf-8")) if Z7_QUOTIENT_PATH.exists() else None
    audit = audit_all_records()
    master = {
        "z7_census_35_5_3": census,
        "z7_census_quotient": quotient,
        **audit,
    }
    master_path = ARTIFACTS_DIR / "master_results.json"
    master_path.write_text(json.dumps(master, indent=2) + "\n", encoding="utf-8")
    tex_path = write_latex_table(master)
    print(f"Wrote {master_path} and {tex_path} ({len(audit['verified_records'])} verified records).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
