#!/usr/bin/env python3
"""Track 3 focused sweep: 8 untested uniform SGP targets + Table S3 (v=17..19)."""

from __future__ import annotations

import itertools
import json
import pathlib
import random
import sys
import time
from typing import Any

ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from src.run_suite import _run_parallel_tasks, _worker_lns_repair, _worker_solve_prefix  # noqa: E402
from src.sgp_algebra import (  # noqa: E402
    enumerate_group_bases,
    generate_punctured_rtd,
    groups_of_order,
)
from src.sgp_sat_finisher import (  # noqa: E402
    solve_prefix_sat,
    solve_prefix_sat_status,
    verify_and_save_solution,
)


CATALOG_PATH = ROOT_DIR / "catalog" / "sgp_targets.json"
RESULTS_DIR = ROOT_DIR / "results"

UNIFORM_SLUGS: list[str] = [
    "sgp-45-5",
    "sgp-55-5",
    "sgp-60-5",
    "sgp-42-6",
    "sgp-48-6",
    "sgp-54-6",
    "sgp-66-6",
    "sgp-72-6",
]

TABLE_S3_SLUGS: list[str] = [
    "sga-17-3-2-k34",
    "sga-18-2-3-k34",
    "sga-19-1-4-k34",
]


def _sweep_uniform_target(
    target: dict[str, Any],
    budget_sec: float = 120.0,
    workers: int = 8,
) -> dict[str, Any]:
    slug = target["slug"]
    n = target["participants"]
    sizes = list(target["group_sizes"])
    best = int(target["current_best"])
    bound = int(target["bound"])
    k = sizes[0]
    q = len(sizes)
    r_target = best + 1

    t0 = time.monotonic()
    deadline = t0 + budget_sec
    stage_notes: list[str] = []

    def finish_hit(sol: list[list[list[int]]], stage: str) -> dict[str, Any]:
        ok, vmsg, paths = verify_and_save_solution(
            schedule=sol,
            slug=slug,
            participants=n,
            group_sizes=sizes,
            on_site=False,
        )
        return {
            "slug": slug,
            "participants": n,
            "group_sizes": sizes,
            "initial_best": best,
            "bound": bound,
            "r_target": r_target,
            "achieved_rounds": len(sol) if ok else best,
            "improved": ok and len(sol) > best,
            "winning_stage": stage if ok else f"VERIFY_FAIL({stage}:{vmsg})",
            "verify_msg": vmsg,
            "saved_paths": [str(p.relative_to(ROOT_DIR)) for p in paths],
            "stage_notes": stage_notes,
            "elapsed_sec": round(time.monotonic() - t0, 2),
        }

    # 1. Direct 1-shot cyclic (p = r_target), all valid groups of order r_target
    g_1shot = groups_of_order(r_target)
    s1_dl = min(deadline, t0 + budget_sec * 0.30)
    for idx, gname in enumerate(g_1shot):
        rem = s1_dl - time.monotonic()
        if rem <= 0.4:
            break
        per_t = min(15.0, rem / max(1, len(g_1shot) - idx))
        bases = enumerate_group_bases(n, sizes, gname, r_target, max_bases=1, time_limit_sec=per_t)
        stage_notes.append(f"1shot:{gname}={'HIT' if bases else 'none'}")
        if bases:
            return finish_hit(bases[0], f"1Shot-Orbit({gname}@R={r_target})")

    # 2. Unpunctured RTD(k, q) + drop_k in {1, 2} SAT-LNS where q is a prime power in {7, 8, 9, 11}
    if q in (7, 8, 9, 11) and time.monotonic() < deadline:
        s2_dl = min(deadline, t0 + budget_sec * 0.62)
        variants = generate_punctured_rtd(q, k, n, sizes, max_variants=1)
        if variants:
            rtd = variants[0]
            if len(rtd) == r_target - 1:
                # Try direct 1-round SAT extension first
                sol = solve_prefix_sat(n, sizes, rtd, r_target, time_limit_sec=min(8.0, s2_dl - time.monotonic()))
                stage_notes.append(f"RTD({k},{q})+1rSAT={'HIT' if sol else 'none'}")
                if sol is not None:
                    return finish_hit(sol, f"RTD({k},{q})+SAT(1r)")
                # drop_k = 1 across all rounds
                if time.monotonic() < s2_dl:
                    d1_dl = min(s2_dl, time.monotonic() + (s2_dl - time.monotonic()) * 0.5)
                    d1_tasks = [
                        (
                            n, sizes,
                            [rnd for i, rnd in enumerate(rtd) if i != drop_i],
                            r_target,
                            min(10.0, max(2.0, d1_dl - time.monotonic())),
                        )
                        for drop_i in range(len(rtd))
                    ]
                    sol = _run_parallel_tasks(_worker_solve_prefix, d1_tasks, workers, d1_dl)
                    stage_notes.append(f"RTD({k},{q})+LNS(d1)={'HIT' if sol else 'none'}")
                    if sol is not None:
                        return finish_hit(sol, f"RTD({k},{q})+LNS(drop=1)")
                # drop_k = 2 across shuffled round pairs
                if time.monotonic() < s2_dl:
                    pairs = list(itertools.combinations(range(len(rtd)), 2))
                    random.Random(42 + n).shuffle(pairs)
                    d2_tasks = [
                        (
                            n, sizes,
                            [rnd for i, rnd in enumerate(rtd) if i not in (a, b)],
                            r_target,
                            8.0,
                        )
                        for (a, b) in pairs[:24]
                    ]
                    sol = _run_parallel_tasks(_worker_solve_prefix, d2_tasks, workers, s2_dl)
                    stage_notes.append(f"RTD({k},{q})+LNS(d2)={'HIT' if sol else 'none'}")
                    if sol is not None:
                        return finish_hit(sol, f"RTD({k},{q})+LNS(drop=2)")
            else:
                stage_notes.append(f"RTD({k},{q})_rounds={len(rtd)}_vs_target={r_target}")
                # Still try direct completion when r_target - len(rtd) == 2 (e.g. sgp-55-5: 11->12)
                if len(rtd) == r_target - 2:
                    sol = solve_prefix_sat(n, sizes, rtd, r_target, time_limit_sec=min(10.0, s2_dl - time.monotonic()))
                    stage_notes.append(f"RTD({k},{q})+2rSAT={'HIT' if sol else 'none'}")
                    if sol is not None:
                        return finish_hit(sol, f"RTD({k},{q})+SAT(2r)")

    # 3. (R_target - 1)-cyclic + 1-round SAT & drop_k=1 LNS
    p1 = r_target - 1
    if 2 <= p1 <= 16 and time.monotonic() < deadline:
        g_p1 = groups_of_order(p1)
        for idx, gname in enumerate(g_p1):
            rem = deadline - time.monotonic()
            if rem <= 0.6:
                break
            g_dl = min(deadline, time.monotonic() + rem / max(1, len(g_p1) - idx))
            enum_t = min(10.0, (g_dl - time.monotonic()) * 0.35)
            bases = enumerate_group_bases(n, sizes, gname, r_target, max_bases=16, time_limit_sec=enum_t)
            if not bases:
                stage_notes.append(f"p-1:{gname}=0_bases")
                continue
            sat_dl = min(g_dl, time.monotonic() + (g_dl - time.monotonic()) * 0.45)
            tasks = [(n, sizes, b, r_target, min(10.0, max(2.0, sat_dl - time.monotonic()))) for b in bases]
            sol = _run_parallel_tasks(_worker_solve_prefix, tasks, workers, sat_dl)
            if sol is not None:
                stage_notes.append(f"p-1:{gname}={len(bases)}b->SAT_HIT")
                return finish_hit(sol, f"Orbit({gname})+SAT(1r@R={r_target})")
            if time.monotonic() < g_dl:
                lns_tasks = [
                    (n, sizes, b, r_target, 1, min(p1, 4), 6.0, 500 + i)
                    for i, b in enumerate(bases[:16])
                ]
                sol = _run_parallel_tasks(_worker_lns_repair, lns_tasks, workers, g_dl)
                if sol is not None:
                    stage_notes.append(f"p-1:{gname}={len(bases)}b->LNS1_HIT")
                    return finish_hit(sol, f"Orbit({gname})+LNS(drop=1@R={r_target})")
            stage_notes.append(f"p-1:{gname}={len(bases)}b->none")

    return {
        "slug": slug,
        "participants": n,
        "group_sizes": sizes,
        "initial_best": best,
        "bound": bound,
        "r_target": r_target,
        "achieved_rounds": best,
        "improved": False,
        "winning_stage": "NO_IMPROVEMENT",
        "verify_msg": "",
        "saved_paths": [],
        "stage_notes": stage_notes,
        "elapsed_sec": round(time.monotonic() - t0, 2),
    }


def _sweep_table_s3_target(
    target: dict[str, Any],
    budget_sec: float = 90.0,
    workers: int = 8,
) -> dict[str, Any]:
    slug = target["slug"]
    n = target["participants"]
    sizes = list(target["group_sizes"])
    best = int(target["current_best"])
    bound = int(target["bound"])
    r_target = 6
    t0 = time.monotonic()
    deadline = t0 + budget_sec
    notes: list[str] = []

    def finish(sol: list[list[list[int]]], stage: str) -> dict[str, Any]:
        ok, vmsg, paths = verify_and_save_solution(sol, slug, n, sizes, on_site=False)
        return {
            "slug": slug,
            "on_site": False,
            "participants": n,
            "group_sizes": sizes,
            "initial_best": best,
            "bound": bound,
            "achieved_rounds": len(sol) if ok else best,
            "improved": ok and len(sol) > best,
            "winning_stage": stage if ok else f"VERIFY_FAIL({stage}:{vmsg})",
            "verify_msg": vmsg,
            "saved_paths": [str(p.relative_to(ROOT_DIR)) for p in paths],
            "cascaded": [],
            "group_reports": notes,
            "elapsed_sec": round(time.monotonic() - t0, 2),
        }

    # 1. 1-shot Z_6 / Z2xZ3
    for gname in ("Z_6", "Z2xZ3"):
        rem = min(6.0, deadline - time.monotonic())
        if rem <= 0.3:
            break
        bases = enumerate_group_bases(n, sizes, gname, r_target, max_bases=1, time_limit_sec=rem)
        notes.append(f"1shot:{gname}={'HIT' if bases else 'none'}")
        if bases:
            return finish(bases[0], f"1Shot-Orbit({gname}@R={r_target})")

    # 2. Z_5 + 1-round SAT
    rem = min(20.0, deadline - time.monotonic())
    if rem > 0.5:
        bases = enumerate_group_bases(n, sizes, "Z_5", r_target, max_bases=32, time_limit_sec=min(8.0, rem * 0.45))
        notes.append(f"Z_5_bases={len(bases)}")
        if bases:
            sat_dl = min(deadline, time.monotonic() + rem * 0.55)
            tasks = [(n, sizes, b, r_target, 6.0) for b in bases]
            sol = _run_parallel_tasks(_worker_solve_prefix, tasks, workers, sat_dl)
            if sol is not None:
                return finish(sol, f"Orbit(Z_5)+SAT(1r@R={r_target})")
            # drop_k=1 LNS
            lns_dl = min(deadline, time.monotonic() + 8.0)
            lns_tasks = [(n, sizes, b, r_target, 1, 5, 4.0, 300 + i) for i, b in enumerate(bases[:16])]
            sol = _run_parallel_tasks(_worker_lns_repair, lns_tasks, workers, lns_dl)
            if sol is not None:
                return finish(sol, f"Orbit(Z_5)+LNS(drop=1@R={r_target})")

    # 3. Direct canonical SAT at R=6
    canon_r0: list[list[int]] = []
    pos = 0
    for sz in sorted(sizes):
        canon_r0.append(list(range(pos, pos + sz)))
        pos += sz
    rem_sat = max(1.0, deadline - time.monotonic())
    status, sol = solve_prefix_sat_status(
        participants=n,
        group_sizes=sizes,
        prefix_rounds=[canon_r0],
        target_rounds=r_target,
        time_limit_sec=rem_sat,
    )
    notes.append(f"DirectSAT(R=6)={status}")
    if status == "SAT" and sol is not None:
        return finish(sol, "DirectSAT(R=6)")
    if status == "UNSAT":
        return {
            "slug": slug,
            "on_site": False,
            "participants": n,
            "group_sizes": sizes,
            "initial_best": best,
            "bound": bound,
            "achieved_rounds": best,
            "improved": False,
            "winning_stage": "EXACT_UNSAT_PROOF",
            "verify_msg": "UNSAT at R=6",
            "saved_paths": [],
            "cascaded": [],
            "group_reports": notes,
            "elapsed_sec": round(time.monotonic() - t0, 2),
        }

    return {
        "slug": slug,
        "on_site": False,
        "participants": n,
        "group_sizes": sizes,
        "initial_best": best,
        "bound": bound,
        "achieved_rounds": best,
        "improved": False,
        "winning_stage": "NO_IMPROVEMENT",
        "verify_msg": "",
        "saved_paths": [],
        "cascaded": [],
        "group_reports": notes,
        "elapsed_sec": round(time.monotonic() - t0, 2),
    }


def main() -> int:
    catalog = json.loads(CATALOG_PATH.read_text(encoding="utf-8"))
    by_slug = {t["slug"]: t for t in catalog["targets"]}

    print("=== Track 3a: 8 Untested Uniform SGP Targets (120s each, 8 workers) ===", flush=True)
    uniform_results: list[dict[str, Any]] = []
    for idx, slug in enumerate(UNIFORM_SLUGS, 1):
        tgt = by_slug[slug]
        print(
            f"[{idx}/8] {slug} (N={tgt['participants']}, k={tgt['group_sizes'][0]}, "
            f"best={tgt['current_best']}->{tgt['bound']})",
            flush=True,
        )
        res = _sweep_uniform_target(tgt, budget_sec=120.0, workers=8)
        uniform_results.append(res)
        print(
            f"  -> {'HIT!' if res['improved'] else 'no-gain'} R={res['achieved_rounds']} "
            f"stage={res['winning_stage']} ({res['elapsed_sec']}s) notes={res['stage_notes']}",
            flush=True,
        )

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    u_path = RESULTS_DIR / "uniform_sgp_sweep_summary.json"
    u_path.write_text(json.dumps(uniform_results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {u_path}", flush=True)

    print("\n=== Track 3b: Table S3 Finish Pass (v=17..19, 90s each, 8 workers) ===", flush=True)
    s3_existing_path = RESULTS_DIR / "table_s3_frontier_summary.json"
    s3_rows: list[dict[str, Any]] = []
    if s3_existing_path.exists():
        old = json.loads(s3_existing_path.read_text(encoding="utf-8"))
        for row in old:
            if row["slug"] not in TABLE_S3_SLUGS:
                # Fix stale directory prefix if present
                row["saved_paths"] = [
                    p.replace("/social-golfer-universal/", "/social-golfer/")
                    for p in row.get("saved_paths", [])
                ]
                s3_rows.append(row)

    for idx, slug in enumerate(TABLE_S3_SLUGS, 1):
        tgt = by_slug[slug]
        print(
            f"[{idx}/3] {slug} (N={tgt['participants']}, sizes={tgt['group_sizes']}, "
            f"best={tgt['current_best']}->{tgt['bound']})",
            flush=True,
        )
        res = _sweep_table_s3_target(tgt, budget_sec=90.0, workers=8)
        s3_rows.append(res)
        print(
            f"  -> {'HIT!' if res['improved'] else res['winning_stage']} R={res['achieved_rounds']} "
            f"({res['elapsed_sec']}s) notes={res['group_reports']}",
            flush=True,
        )

    s3_existing_path.write_text(json.dumps(s3_rows, indent=2) + "\n", encoding="utf-8")
    print(f"Updated {s3_existing_path}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
