#!/usr/bin/env python3
"""Universal multi-target orchestrator for open SGP & SGA variants."""

from __future__ import annotations

import argparse
import concurrent.futures
import itertools
import json
import math
import pathlib
import subprocess
import sys
import tempfile
import time
from typing import Any

ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from src.fetch_catalog import compute_bounds  # noqa: E402
from src.sgp_algebra import (  # noqa: E402
    enumerate_group_bases,
    generate_augmented_rtd4_8,
    generate_augmented_rtd4_9,
    generate_punctured_rtd,
    generate_rbibd37_4_seeds,
    groups_of_order,
)
from src.sgp_sat_finisher import (  # noqa: E402
    repair_with_lns,
    solve_prefix_sat,
    solve_prefix_sat_status,
    verify_and_save_solution,
)


CATALOG_PATH = ROOT_DIR / "catalog" / "sgp_targets.json"
CPP_BIN_PATH = ROOT_DIR / "build" / "sgp_bitmask_search"
RECORDS_DIR = ROOT_DIR / "records"

UNIFORM_CASCADE_CHILDREN: dict[str, list[tuple[str, int, list[int], bool]]] = {
    "sgp-40-5": [
        ("social-golfer-39-1-7", 39, [4] * 1 + [5] * 7, False),
        ("social-golfer-38-2-6", 38, [4] * 2 + [5] * 6, True),
        ("social-golfer-37-3-5", 37, [4] * 3 + [5] * 5, True),
        ("social-golfer-36-4-4", 36, [4] * 4 + [5] * 4, True),
    ],
    "sgp-35-5": [
        ("social-golfer-34-1-6", 34, [4] * 1 + [5] * 6, True),
        ("social-golfer-33-2-5", 33, [4] * 2 + [5] * 5, True),
        ("social-golfer-32-3-4", 32, [4] * 3 + [5] * 4, True),
        ("social-golfer-31-4-3", 31, [4] * 4 + [5] * 3, True),
    ],
    "sgp-30-5": [
        ("social-golfer-29-1-5", 29, [4] * 1 + [5] * 5, False),
        ("social-golfer-28-2-4", 28, [4] * 2 + [5] * 4, False),
        ("social-golfer-27-3-3", 27, [4] * 3 + [5] * 3, False),
        ("social-golfer-26-4-2", 26, [4] * 4 + [5] * 2, False),
        ("social-golfer-25-5-1", 25, [4] * 5 + [5] * 1, False),
    ],
}


def _worker_solve_prefix(
    args: tuple[int, list[int], list[list[list[int]]], int, float]
) -> list[list[list[int]]] | None:
    participants, group_sizes, prefix, r_target, time_lim = args
    return solve_prefix_sat(
        participants=participants,
        group_sizes=group_sizes,
        prefix_rounds=prefix,
        target_rounds=r_target,
        time_limit_sec=time_lim,
    )


def _worker_lns_repair(
    args: tuple[int, list[int], list[list[list[int]]], int, int, int, float, int]
) -> list[list[list[int]]] | None:
    participants, group_sizes, base_rounds, r_target, drop_k, max_att, t_att, seed = args
    return repair_with_lns(
        participants=participants,
        group_sizes=group_sizes,
        base_rounds=base_rounds,
        target_rounds=r_target,
        drop_k=drop_k,
        max_attempts=max_att,
        time_per_attempt=t_att,
        seed=seed,
    )


def _run_parallel_tasks(
    fn: Any,
    tasks: list[Any],
    workers: int,
    deadline: float,
) -> list[list[list[int]]] | None:
    """Run tasks in ProcessPoolExecutor and return the first non-None solution."""
    if not tasks or time.monotonic() >= deadline:
        return None
    n_workers = min(max(1, workers), len(tasks))
    if n_workers == 1:
        for t in tasks:
            if time.monotonic() >= deadline:
                break
            res = fn(t)
            if res is not None:
                return res
        return None

    ex = concurrent.futures.ProcessPoolExecutor(max_workers=n_workers)
    futures = [ex.submit(fn, t) for t in tasks]
    pending = set(futures)
    found_sol: list[list[list[int]]] | None = None
    try:
        while pending:
            rem = deadline - time.monotonic()
            if rem <= 0:
                break
            done, pending = concurrent.futures.wait(
                pending,
                timeout=min(1.0, rem),
                return_when=concurrent.futures.FIRST_COMPLETED,
            )
            for fut in done:
                res = fut.result()
                if res is not None:
                    found_sol = res
                    break
            if found_sol is not None:
                break
    finally:
        for fut in pending:
            fut.cancel()
        if pending and hasattr(ex, "_processes") and ex._processes:
            for proc in list(ex._processes.values()):
                if proc.is_alive():
                    proc.terminate()
        ex.shutdown(wait=False, cancel_futures=True)
    return found_sol


def _compatible_rtd_params(participants: int, group_sizes: list[int]) -> list[tuple[int, int]]:
    """Return compatible (q, k) pairs for RTD(k, q) puncturing."""
    q = len(group_sizes)
    if q not in (5, 7, 8, 9, 11):
        return []
    sorted_sizes = sorted(group_sizes)
    compat: list[tuple[int, int]] = []
    for k in range(2, q + 1):
        del_count = k * q - participants
        if 0 <= del_count <= q:
            expected = sorted([k - 1] * del_count + [k] * (q - del_count))
            if expected == sorted_sizes:
                compat.append((q, k))
    return compat


def _find_unused_cliques(
    participants: int,
    schedule: list[list[list[int]]],
    size_needed: int,
    max_cliques: int = 16,
) -> list[tuple[int, ...]]:
    """Find independent sets of size size_needed in the co-occurrence graph."""
    if size_needed <= 0:
        return [()]
    adj = [0] * participants
    for rnd in schedule:
        for grp in rnd:
            mask = 0
            for u in grp:
                mask |= 1 << u
            for u in grp:
                adj[u] |= mask ^ (1 << u)

    non_adj = [((1 << participants) - 1) ^ (adj[u] | (1 << u)) for u in range(participants)]
    results: list[tuple[int, ...]] = []

    def backtrack(curr: list[int], cand_mask: int) -> None:
        if len(results) >= max_cliques:
            return
        if len(curr) == size_needed:
            results.append(tuple(curr))
            return
        need = size_needed - len(curr)
        if cand_mask.bit_count() < need:
            return
        m = cand_mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            # Only consider vertices > curr[-1] (handled by clearing lower bits)
            next_cand = cand_mask & non_adj[u] & ~((1 << (u + 1)) - 1)
            backtrack(curr + [u], next_cand)
            if len(results) >= max_cliques:
                return

    backtrack([], (1 << participants) - 1)
    return results


def _cascade_from_uniform(
    parent_slug: str,
    parent_sched: list[list[list[int]]],
    catalog_by_slug: dict[str, dict[str, Any]],
    workers: int,
) -> list[dict[str, Any]]:
    """Derive child SGA solutions from a solved uniform parent schedule."""
    children = UNIFORM_CASCADE_CHILDREN.get(parent_slug, [])
    if not children:
        return []
    r_parent = len(parent_sched)
    parent_n = sum(len(g) for g in parent_sched[0])
    cascaded: list[dict[str, Any]] = []

    for child_slug, child_n, child_sizes, default_on_site in children:
        del_count = parent_n - child_n
        entry = catalog_by_slug.get(child_slug)
        cur_best = entry["current_best"] if entry else 0
        on_site = entry["on_site"] if entry else default_on_site
        if r_parent <= cur_best:
            continue

        derived: list[list[list[int]]] | None = None
        cliques = _find_unused_cliques(parent_n, parent_sched, del_count, max_cliques=8)
        if cliques:
            del_set = set(cliques[0])
            kept = [u for u in range(parent_n) if u not in del_set]
            remap = {u: idx for idx, u in enumerate(kept)}
            derived = [
                sorted(
                    (sorted(remap[u] for u in grp if u not in del_set) for grp in rnd),
                    key=lambda g: (len(g), g[0]),
                )
                for rnd in parent_sched
            ]
        else:
            # Fallback: delete del_count points minimizing colliding rounds, drop colliding rounds,
            # and repair via SAT-LNS
            best_keep: list[list[list[int]]] | None = None
            # Try deleting del_count points greedily with fewest shared rounds
            for seed_u in range(min(parent_n, 16)):
                chosen = [seed_u]
                while len(chosen) < del_count:
                    best_v = -1
                    best_hits = 10**9
                    for v in range(parent_n):
                        if v in chosen:
                            continue
                        hits = sum(
                            1
                            for rnd in parent_sched
                            for grp in rnd
                            if v in grp and any(c in grp for c in chosen)
                        )
                        if hits < best_hits:
                            best_hits = hits
                            best_v = v
                    chosen.append(best_v)
                del_cand = set(chosen)
                kept_pts = [u for u in range(parent_n) if u not in del_cand]
                remap = {u: idx for idx, u in enumerate(kept_pts)}
                clean_rnds: list[list[list[int]]] = []
                for rnd in parent_sched:
                    if all(sum(1 for u in grp if u in del_cand) <= 1 for grp in rnd):
                        clean_rnds.append(
                            sorted(
                                (sorted(remap[u] for u in grp if u not in del_cand) for grp in rnd),
                                key=lambda g: (len(g), g[0]),
                            )
                        )
                if best_keep is None or len(clean_rnds) > len(best_keep):
                    best_keep = clean_rnds
            if best_keep is not None and len(best_keep) >= r_parent - 2:
                derived = solve_prefix_sat(
                    participants=child_n,
                    group_sizes=child_sizes,
                    prefix_rounds=best_keep,
                    target_rounds=r_parent,
                    time_limit_sec=10.0,
                )

        if derived is not None:
            ok, msg, paths = verify_and_save_solution(
                schedule=derived,
                slug=child_slug,
                participants=child_n,
                group_sizes=child_sizes,
                on_site=on_site,
            )
            if ok:
                if entry is not None:
                    entry["current_best"] = r_parent
                cascaded.append(
                    {
                        "slug": child_slug,
                        "rounds": r_parent,
                        "stage": f"Cascade({parent_slug})",
                        "msg": msg,
                        "paths": [str(p) for p in paths],
                    }
                )
    return cascaded


def _gather_stage2_seed_batches(
    n: int,
    group_sizes: list[int],
    max_variants: int = 128,
) -> list[tuple[str, list[list[list[list[int]]]]]]:
    """Collect RTD, Augmented RTD(4,q), and RBIBD(37,4) seed batches for Stage 2."""
    batches: list[tuple[str, list[list[list[list[int]]]]]] = []
    for q, k in _compatible_rtd_params(n, group_sizes):
        variants = generate_punctured_rtd(q, k, n, group_sizes, max_variants=max_variants)
        if variants:
            batches.append((f"RTD({k},{q})", variants))

    if len(group_sizes) == 8 and n in (33, 34):
        aug8 = generate_augmented_rtd4_8(n, group_sizes, max_variants=max_variants)
        if aug8:
            batches.append(("AugRTD(4,8)", aug8))

    if n == 37 and sorted(group_sizes) == [4] * 8 + [5]:
        rb37 = generate_rbibd37_4_seeds(max_variants=max(32, max_variants // 2))
        if rb37:
            batches.append(("RBIBD37+RTD(4,9)", rb37))
        else:
            aug9 = generate_augmented_rtd4_9(n, group_sizes, max_variants=max_variants)
            if aug9:
                batches.append(("AugRTD(4,9)", aug9))

    return batches


def solve_target_one_round(
    target: dict[str, Any],
    r_target: int,
    budget_sec: float,
    workers: int,
    stage2_share: float = 0.35,
    stage4_share: float = 0.35,
) -> tuple[list[list[list[int]]] | None, str]:
    """Run Stages 1.5-5 for target at exact round count r_target."""
    n = target["participants"]
    group_sizes = list(target["group_sizes"])
    t_start = time.monotonic()
    hard_deadline = t_start + budget_sec

    # Stage 1.5: Direct exact SAT witness / UNSAT proof on small instances (N <= 24)
    # Fix Round 0 canonically (100% lossless w.l.o.g. by player relabeling symmetry)
    if n <= 24 and r_target <= 6:
        canon_r0: list[list[int]] = []
        pos = 0
        for sz in sorted(group_sizes):
            canon_r0.append(list(range(pos, pos + sz)))
            pos += sz
        s15_t = min(40.0, budget_sec * 0.68)
        status, sol = solve_prefix_sat_status(
            participants=n,
            group_sizes=group_sizes,
            prefix_rounds=[canon_r0],
            target_rounds=r_target,
            time_limit_sec=s15_t,
        )
        if status == "SAT" and sol is not None:
            return sol, "Stage1.5-DirectSAT"
        if status == "UNSAT":
            return None, "EXACT_UNSAT_PROOF"

    # Stage 2: Punctured RTD(k, q) / Augmented RTD(4,q) / RBIBD37 + SAT & SAT-LNS
    seed_batches = _gather_stage2_seed_batches(n, group_sizes, max_variants=128)
    if seed_batches:
        s2_deadline = min(hard_deadline, t_start + budget_sec * stage2_share)
        for b_idx, (seed_label, variants) in enumerate(seed_batches):
            rem_s2 = s2_deadline - time.monotonic()
            if rem_s2 <= 0.5:
                break
            rem_batches = len(seed_batches) - b_idx
            batch_deadline = min(s2_deadline, time.monotonic() + rem_s2 / rem_batches)
            q_seed = len(variants[0])
            if q_seed >= r_target:
                return variants[0][:r_target], f"Stage2-{seed_label}"

            rem = r_target - q_seed
            if rem <= 3:
                tasks = [
                    (n, group_sizes, v, r_target, min(6.0, max(1.5, (batch_deadline - time.monotonic()) / 2.0)))
                    for v in variants[:64]
                ]
                sol = _run_parallel_tasks(_worker_solve_prefix, tasks, workers, batch_deadline)
                if sol is not None:
                    return sol, f"Stage2-{seed_label}+SAT({rem}r)"

            if q_seed == r_target - 1 and time.monotonic() < batch_deadline:
                # Split remaining batch time across drop_k = 1, 2, 3 (infeasible drop_k exits in <1ms)
                for drop_k, max_v, max_att, t_att in (
                    (1, 64, min(q_seed, 4), 4.0),
                    (2, 64, 4, 5.0),
                    (3, 48, 4, 5.5),
                ):
                    if time.monotonic() >= batch_deadline:
                        break
                    lns_tasks = [
                        (n, group_sizes, v, r_target, drop_k, max_att, t_att, 100 * drop_k + idx)
                        for idx, v in enumerate(variants[:max_v])
                    ]
                    sol = _run_parallel_tasks(_worker_lns_repair, lns_tasks, workers, batch_deadline)
                    if sol is not None:
                        return sol, f"Stage2-{seed_label}+LNS(drop={drop_k})"

    # Stage 3: Shortcut A1 — 1-shot p == r_target group orbits
    if time.monotonic() < hard_deadline:
        for gname in groups_of_order(r_target):
            rem_s3 = hard_deadline - time.monotonic()
            if rem_s3 <= 0.2:
                break
            bases = enumerate_group_bases(
                n, group_sizes, gname, r_target, max_bases=1, time_limit_sec=min(3.0, rem_s3)
            )
            if bases:
                return bases[0], f"Stage3-1Shot({gname})"

    # Stage 4: Shortcut A2 — p in {r_target - 2, r_target - 1} group orbits + parallel CaDiCaL
    s4_deadline = min(hard_deadline, time.monotonic() + max(10.0, budget_sec * stage4_share))
    candidate_orders = [p for p in (r_target - 2, r_target - 1) if 2 <= p <= 16]
    group_candidates = [
        (p, gname)
        for p in candidate_orders
        for gname in groups_of_order(p)
    ]
    for idx_gc, (p, gname) in enumerate(group_candidates):
        rem_s4 = s4_deadline - time.monotonic()
        if rem_s4 <= 0.3:
            break
        rem_groups = len(group_candidates) - idx_gc
        group_deadline = min(s4_deadline, time.monotonic() + max(2.0, rem_s4 / rem_groups))
        enum_t = min(4.0, max(0.5, (group_deadline - time.monotonic()) * 0.35))
        bases = enumerate_group_bases(
            n, group_sizes, gname, r_target, max_bases=32, time_limit_sec=enum_t
        )
        if not bases:
            continue
        rem_time = max(0.8, group_deadline - time.monotonic())
        per_task = min(10.0, max(1.5, rem_time * workers / max(1, len(bases))))
        tasks = [(n, group_sizes, b, r_target, per_task) for b in bases]
        sol = _run_parallel_tasks(_worker_solve_prefix, tasks, workers, group_deadline)
        if sol is not None:
            return sol, f"Stage4-Orbit({gname})+SAT({r_target - p}r)"
        if p == r_target - 1 and time.monotonic() < group_deadline:
            lns_tasks = [
                (n, group_sizes, b, r_target, 1, p, min(6.0, max(1.5, (group_deadline - time.monotonic()) / 2.0)), 300 + idx)
                for idx, b in enumerate(bases[:16])
            ]
            sol = _run_parallel_tasks(_worker_lns_repair, lns_tasks, workers, group_deadline)
            if sol is not None:
                return sol, f"Stage4-Orbit({gname})+LNS(drop=1)"

    # Stage 5: C++23 bitmask search (uint64_t: N <= 64 only) + prefix SAT / SAT-LNS fallback
    if n <= 64 and CPP_BIN_PATH.exists() and time.monotonic() < hard_deadline:
        rem_budget = max(2.0, hard_deadline - time.monotonic())
        cpp_time = max(1.5, rem_budget * 0.55)
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_dir = pathlib.Path(tmpdir)
            jsonl_path = tmp_dir / "prefixes.jsonl"
            best_path = tmp_dir / "best.json"
            cmd = [
                str(CPP_BIN_PATH),
                "--participants",
                str(n),
                "--group-sizes",
                ",".join(str(k) for k in group_sizes),
                "--rounds",
                str(r_target),
                "--threads",
                str(workers),
                "--time",
                f"{cpp_time:.2f}",
                "--export-jsonl",
                str(jsonl_path),
                "--export-best",
                str(best_path),
                "--max-prefixes",
                "64",
            ]
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            if proc.returncode == 0 and best_path.exists():
                sched = json.loads(best_path.read_text(encoding="utf-8"))
                return sched, "Stage5-CppBitmask"

            if jsonl_path.exists() and time.monotonic() < hard_deadline:
                prefixes: list[list[list[list[int]]]] = []
                for line in jsonl_path.read_text(encoding="utf-8").splitlines():
                    line = line.strip()
                    if not line:
                        continue
                    try:
                        obj = json.loads(line)
                        rnds = obj.get("rounds")
                        if isinstance(rnds, list) and len(rnds) >= max(1, r_target - 2):
                            prefixes.append(rnds)
                    except json.JSONDecodeError:
                        continue

                if prefixes:
                    # Prefer longest prefixes first
                    prefixes.sort(key=lambda r: -len(r))
                    rem_sat = max(2.0, hard_deadline - time.monotonic())
                    per_task = min(10.0, max(2.0, rem_sat * workers / max(1, len(prefixes[:32]))))
                    tasks = [(n, group_sizes, p, r_target, per_task) for p in prefixes[:32]]
                    sol = _run_parallel_tasks(_worker_solve_prefix, tasks, workers, hard_deadline)
                    if sol is not None:
                        return sol, "Stage5-CppPrefix+SAT"

                    # LNS on longest prefixes if time remains
                    long_p = [p for p in prefixes if len(p) >= 3][:8]
                    if long_p and time.monotonic() < hard_deadline:
                        lns_tasks = [
                            (n, group_sizes, p, r_target, 1, 3, 5.0, 900 + idx)
                            for idx, p in enumerate(long_p)
                        ]
                        sol = _run_parallel_tasks(_worker_lns_repair, lns_tasks, workers, hard_deadline)
                        if sol is not None:
                            return sol, "Stage5-CppPrefix+LNS"

    return None, "NO_IMPROVEMENT"


def _extract_clean_subschedule(sched: list[list[list[int]]]) -> list[list[list[int]]]:
    """Greedily remove the most-colliding rounds until 0 pair collisions remain."""
    alive = list(range(len(sched)))
    while alive:
        pair_counts: dict[tuple[int, int], int] = {}
        for r_idx in alive:
            for grp in sched[r_idx]:
                for u, v in itertools.combinations(sorted(grp), 2):
                    pair_counts[(u, v)] = pair_counts.get((u, v), 0) + 1
        worst_r = -1
        worst_c = 0
        for r_idx in alive:
            rc = 0
            for grp in sched[r_idx]:
                for u, v in itertools.combinations(sorted(grp), 2):
                    if pair_counts[(u, v)] >= 2:
                        rc += pair_counts[(u, v)] - 1
            if rc > worst_c:
                worst_c = rc
                worst_r = r_idx
        if worst_r == -1:
            break
        alive.remove(worst_r)
    return [sched[r_idx] for r_idx in alive]


def solve_low_density_phase_a_b(
    target: dict[str, Any],
    r_target: int,
    budget_sec: float,
    workers: int,
    phase_a_only: bool = False,
    max_bases_per_group: int = 32,
) -> tuple[list[list[list[int]]] | None, str]:
    """Dedicated Phase A (cyclic+SAT/LNS) + optional Phase B (C++23 + SAT/LNS) hunt."""
    import re as _re

    slug = target["slug"]
    n = target["participants"]
    group_sizes = list(target["group_sizes"])
    t0 = time.monotonic()
    hard_deadline = t0 + budget_sec
    phase_a_deadline = hard_deadline if phase_a_only else min(hard_deadline, t0 + budget_sec * 0.50)

    # Phase A: (R_target - 1) cyclic bases (rem=1 AND drop_k=1 LNS) + (R_target - 2) cyclic bases (rem=2)
    p_minus_1 = r_target - 1
    p_minus_2 = r_target - 2
    explicit_groups: dict[tuple[str, int], list[tuple[int, str]]] = {
        ("social-golfer-34-6-2", 9): [
            (8, "Z_8"), (8, "Z2xZ4"), (8, "D4"), (8, "Z2xZ2xZ2"), (7, "Z_7"),
        ],
        ("social-golfer-37-8-1", 10): [
            (9, "Z_9"), (9, "Z3xZ3"), (8, "Z_8"), (8, "Z2xZ4"),
        ],
        ("social-golfer-33-7-1", 10): [
            (9, "Z_9"), (9, "Z3xZ3"), (8, "Z_8"), (8, "Z2xZ4"),
        ],
    }
    if (slug, r_target) in explicit_groups:
        pa_groups = explicit_groups[(slug, r_target)]
    else:
        pa_groups = []
        if 2 <= p_minus_1 <= 16:
            for gname in groups_of_order(p_minus_1):
                pa_groups.append((p_minus_1, gname))
        if 2 <= p_minus_2 <= 16:
            for gname in groups_of_order(p_minus_2):
                pa_groups.append((p_minus_2, gname))

    group_reports: list[dict[str, Any]] = []
    for idx_g, (p, gname) in enumerate(pa_groups):
        rem_pa = phase_a_deadline - time.monotonic()
        if rem_pa <= 0.5:
            break
        g_start = time.monotonic()
        g_deadline = min(phase_a_deadline, g_start + rem_pa / (len(pa_groups) - idx_g))
        enum_t = min(18.0 if phase_a_only else 4.0, max(0.8, (g_deadline - time.monotonic()) * 0.35))
        bases = enumerate_group_bases(
            n, group_sizes, gname, r_target, max_bases=max_bases_per_group, time_limit_sec=enum_t
        )
        g_rec: dict[str, Any] = {
            "group": gname,
            "p": p,
            "bases_tested": len(bases),
            "outcome": "0_bases",
        }
        if not bases:
            g_rec["elapsed_sec"] = round(time.monotonic() - g_start, 2)
            group_reports.append(g_rec)
            continue

        # 1. Direct SAT completion (rem=1 for p=R-1, rem=2 for p=R-2)
        sat_dl = min(
            g_deadline,
            time.monotonic() + (g_deadline - time.monotonic()) * (0.35 if p == p_minus_1 else 1.0),
        )
        per_sat = min(8.0, max(1.0, (sat_dl - time.monotonic()) * workers / max(1, len(bases))))
        tasks = [(n, group_sizes, b, r_target, per_sat) for b in bases]
        sol = _run_parallel_tasks(_worker_solve_prefix, tasks, workers, sat_dl)
        if sol is not None:
            g_rec["outcome"] = f"SOLVED_SAT({r_target - p}r)"
            g_rec["elapsed_sec"] = round(time.monotonic() - g_start, 2)
            group_reports.append(g_rec)
            target["_group_reports"] = group_reports
            return sol, f"PhaseA-Orbit({gname})+SAT({r_target - p}r)"

        # 2. For EVERY p = R_target - 1 cyclic base, also test drop_k=1 SAT-LNS (re-solving 2 rounds jointly)
        if p == p_minus_1 and time.monotonic() < g_deadline:
            rem_lns = g_deadline - time.monotonic()
            max_att = min(p, max(2, int(rem_lns * workers / max(1, len(bases) * 1.5))))
            t_att = min(4.0, max(1.0, rem_lns * workers / max(1, len(bases) * max_att)))
            lns_tasks = [
                (n, group_sizes, b, r_target, 1, max_att, t_att, 700 + idx)
                for idx, b in enumerate(bases)
            ]
            sol = _run_parallel_tasks(_worker_lns_repair, lns_tasks, workers, g_deadline)
            if sol is not None:
                g_rec["outcome"] = "SOLVED_LNS(drop=1)"
                g_rec["elapsed_sec"] = round(time.monotonic() - g_start, 2)
                group_reports.append(g_rec)
                target["_group_reports"] = group_reports
                return sol, f"PhaseA-Orbit({gname})+LNS(drop=1)"
            g_rec["outcome"] = f"UNSAT_OR_TIMEOUT(SAT+{max_att}xLNS)"
        else:
            g_rec["outcome"] = f"UNSAT_OR_TIMEOUT(SAT_{r_target - p}r)"

        g_rec["elapsed_sec"] = round(time.monotonic() - g_start, 2)
        group_reports.append(g_rec)

    target["_group_reports"] = group_reports
    if phase_a_only:
        summary_bits = ", ".join(
            f"{r['group']}:{r['bases_tested']}({r['outcome']})" for r in group_reports
        )
        return None, f"PhaseA-Only({summary_bits})" if phase_a_only else "NO_IMPROVEMENT"


def solve_direct_cyclic_sweep(
    target: dict[str, Any],
    budget_sec: float,
    workers: int,
) -> tuple[list[list[list[int]]] | None, str]:
    """Test descending candidate round counts R in [R_max .. best + 1] via 1-shot cyclic & p=R-1+SAT."""
    slug = target["slug"]
    n = target["participants"]
    group_sizes = list(target["group_sizes"])
    bounds = compute_bounds(n, group_sizes)
    r_max = min(bounds["r_max"], target["bound"])
    r_best = target["current_best"]

    t0 = time.monotonic()
    hard_deadline = t0 + budget_sec

    r_cands = list(range(r_max, r_best, -1))
    for idx_r, r_cand in enumerate(r_cands):
        rem_total = hard_deadline - time.monotonic()
        if rem_total <= 0.5:
            break
        r_deadline = min(hard_deadline, time.monotonic() + rem_total / (len(r_cands) - idx_r))
        # 1. Direct 1-shot m * G + f with p == r_cand (up to 20s per group)
        g_1shot = groups_of_order(r_cand)
        for idx_g, gname in enumerate(g_1shot):
            rem_t = r_deadline - time.monotonic()
            if rem_t <= 0.3:
                break
            per_g_t = min(20.0, rem_t / max(1, len(g_1shot) - idx_g))
            bases = enumerate_group_bases(
                n, group_sizes, gname, r_cand, max_bases=1, time_limit_sec=per_g_t
            )
            if bases:
                return bases[0], f"DirectCyclic-1Shot({gname}@R={r_cand})"

        # 2. p = r_cand - 1 cyclic bases + 1-round SAT completion
        if time.monotonic() < r_deadline and 2 <= r_cand - 1 <= 16:
            g_p1 = groups_of_order(r_cand - 1)
            for idx_g, gname in enumerate(g_p1):
                rem_t = r_deadline - time.monotonic()
                if rem_t <= 0.5:
                    break
                slice_t = rem_t / max(1, len(g_p1) - idx_g)
                enum_t = min(10.0, slice_t * 0.45)
                bases = enumerate_group_bases(
                    n, group_sizes, gname, r_cand, max_bases=16, time_limit_sec=enum_t
                )
                if not bases:
                    continue
                sat_dl = min(r_deadline, time.monotonic() + min(12.0, slice_t * 0.55))
                tasks = [(n, group_sizes, b, r_cand, 10.0) for b in bases]
                sol = _run_parallel_tasks(_worker_solve_prefix, tasks, workers, sat_dl)
                if sol is not None:
                    return sol, f"DirectCyclic-Orbit({gname})+SAT(1r@R={r_cand})"

        # 3. Special C++ + SAT fallback for sgp-36-6 at R=4
        if slug == "sgp-36-6" and r_cand == 4 and CPP_BIN_PATH.exists() and time.monotonic() < hard_deadline:
            rem_t = min(15.0, hard_deadline - time.monotonic())
            with tempfile.TemporaryDirectory() as tmpdir:
                tmp_dir = pathlib.Path(tmpdir)
                jsonl_p = tmp_dir / "pref.jsonl"
                best_p = tmp_dir / "best.json"
                cmd = [
                    str(CPP_BIN_PATH),
                    "--participants", str(n),
                    "--group-sizes", ",".join(str(k) for k in group_sizes),
                    "--rounds", str(r_cand),
                    "--threads", str(workers),
                    "--time", f"{max(2.0, rem_t * 0.6):.2f}",
                    "--export-jsonl", str(jsonl_p),
                    "--export-best", str(best_p),
                    "--max-prefixes", "64",
                ]
                proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
                if proc.returncode == 0 and best_p.exists():
                    return json.loads(best_p.read_text(encoding="utf-8")), "DirectCyclic-Cpp(R=4)"
                if jsonl_p.exists():
                    prefs = []
                    for line in jsonl_p.read_text(encoding="utf-8").splitlines():
                        if line.strip():
                            try:
                                rlist = json.loads(line).get("rounds")
                                if isinstance(rlist, list) and len(rlist) >= 2:
                                    prefs.append(rlist)
                            except json.JSONDecodeError:
                                pass
                    if prefs:
                        prefs.sort(key=lambda r: -len(r))
                        tasks = [(n, group_sizes, p, r_cand, 5.0) for p in prefs[:32]]
                        sol = _run_parallel_tasks(_worker_solve_prefix, tasks, workers, hard_deadline)
                        if sol is not None:
                            return sol, "DirectCyclic-CppPrefix+SAT(R=4)"

    return None, "NO_IMPROVEMENT"


def solve_deep_best_lns(
    target: dict[str, Any],
    r_target: int,
    budget_sec: float,
    workers: int,
) -> tuple[list[list[list[int]]] | None, str]:
    """Deep non-redundant SAT-LNS (drop_k=1 then drop_k=2 @ 30s/attempt) on cached best/record."""
    slug = target["slug"]
    n = target["participants"]
    group_sizes = list(target["group_sizes"])
    t0 = time.monotonic()
    hard_deadline = t0 + budget_sec

    base_sched: list[list[list[int]]] | None = None
    best_cache = ROOT_DIR / ".cache" / "bests" / f"{slug}.json"
    rec_path = RECORDS_DIR / f"{slug}.txt"
    if rec_path.exists():
        try:
            cand = json.loads(rec_path.read_text(encoding="utf-8"))
            if isinstance(cand, list) and len(cand) == r_target - 1:
                base_sched = cand
        except (OSError, json.JSONDecodeError):
            pass
    if base_sched is None and best_cache.exists():
        try:
            cand = json.loads(best_cache.read_text(encoding="utf-8"))
            if isinstance(cand, list) and len(cand) == r_target - 1:
                base_sched = cand
        except (OSError, json.JSONDecodeError):
            pass

    if base_sched is not None:
        r_base = len(base_sched)
        # 1. Direct 1-round extension check first (fast)
        sol = solve_prefix_sat(n, group_sizes, base_sched, r_target, time_limit_sec=5.0)
        if sol is not None:
            return sol, f"DeepBest-DirectSAT(1r)"

        # 2. drop_k = 1 across all r_base singleton drops (30s SAT budget per attempt)
        if time.monotonic() < hard_deadline:
            d1_dl = min(hard_deadline, time.monotonic() + 35.0)
            d1_tasks = [
                (
                    n,
                    group_sizes,
                    [rnd for i, rnd in enumerate(base_sched) if i != drop_i],
                    r_target,
                    min(30.0, max(2.0, d1_dl - time.monotonic())),
                )
                for drop_i in range(r_base)
            ]
            sol = _run_parallel_tasks(_worker_solve_prefix, d1_tasks, workers, d1_dl)
            if sol is not None:
                return sol, "DeepBest-LNS(drop=1)"

        # 3. drop_k = 2 across up to 16 distinct round pairs at 30s SAT budget per attempt
        if time.monotonic() < hard_deadline:
            import random as _rnd
            pairs = list(itertools.combinations(range(r_base), 2))
            _rnd.Random(42 + n).shuffle(pairs)
            d2_pairs = pairs[:16]
            d2_dl = min(hard_deadline, time.monotonic() + 70.0)
            d2_tasks = [
                (
                    n,
                    group_sizes,
                    [rnd for i, rnd in enumerate(base_sched) if i not in (a, b)],
                    r_target,
                    30.0,
                )
                for (a, b) in d2_pairs
            ]
            sol = _run_parallel_tasks(_worker_solve_prefix, d2_tasks, workers, d2_dl)
            if sol is not None:
                return sol, "DeepBest-LNS(drop=2)"

    # Special multi-round cyclic jump for social-golfer-37-8-1 @ R=10: p=6 (6xZ_6+1) & p=7 (5xZ_7+2)
    if slug == "social-golfer-37-8-1" and r_target == 10 and time.monotonic() < hard_deadline:
        for p_ord in (7, 6):
            for gname in groups_of_order(p_ord):
                rem_t = hard_deadline - time.monotonic()
                if rem_t <= 1.0:
                    break
                bases = enumerate_group_bases(
                    n, group_sizes, gname, r_target, max_bases=16, time_limit_sec=min(5.0, rem_t * 0.25)
                )
                if not bases:
                    continue
                sat_dl = min(hard_deadline, time.monotonic() + min(20.0, rem_t * 0.75))
                tasks = [(n, group_sizes, b, r_target, 15.0) for b in bases]
                sol = _run_parallel_tasks(_worker_solve_prefix, tasks, workers, sat_dl)
                if sol is not None:
                    return sol, f"DeepBest-Orbit({gname})+SAT({r_target - p_ord}r)"

    return None, "NO_IMPROVEMENT"

    # Phase B: 90s C++23 bitmask search (N <= 64 only) + 30s batch prefix SAT & LNS polish
    min_coll_str = "NA"
    if n <= 64 and CPP_BIN_PATH.exists() and time.monotonic() < hard_deadline:
        rem_b = max(4.0, hard_deadline - time.monotonic())
        cpp_time = min(90.0, rem_b * 0.75)
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_dir = pathlib.Path(tmpdir)
            jsonl_path = tmp_dir / "prefixes.jsonl"
            best_path = tmp_dir / "best.json"
            cmd = [
                str(CPP_BIN_PATH),
                "--participants",
                str(n),
                "--group-sizes",
                ",".join(str(k) for k in group_sizes),
                "--rounds",
                str(r_target),
                "--threads",
                str(workers),
                "--time",
                f"{cpp_time:.2f}",
                "--export-jsonl",
                str(jsonl_path),
                "--export-best",
                str(best_path),
                "--max-prefixes",
                "256",
            ]
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            m_coll = _re.search(r"best_collisions=(\d+)\s+best_deg_excess=(\d+)", proc.stdout or "")
            if m_coll:
                min_coll_str = f"coll={m_coll.group(1)},degEx={m_coll.group(2)}"
            if proc.returncode == 0 and best_path.exists():
                sched = json.loads(best_path.read_text(encoding="utf-8"))
                return sched, f"PhaseB-CppBitmask({min_coll_str})"

            prefixes: list[list[list[list[int]]]] = []
            if jsonl_path.exists():
                for line in jsonl_path.read_text(encoding="utf-8").splitlines():
                    line = line.strip()
                    if not line:
                        continue
                    try:
                        obj = json.loads(line)
                        rnds = obj.get("rounds")
                        if isinstance(rnds, list) and len(rnds) >= max(1, r_target - 2):
                            prefixes.append(rnds)
                    except json.JSONDecodeError:
                        continue
            prefixes.sort(key=lambda r: -len(r))

            # Batch SAT completion on exported prefixes
            if prefixes and time.monotonic() < hard_deadline:
                sat_b_dl = min(hard_deadline, time.monotonic() + (hard_deadline - time.monotonic()) * 0.55)
                tasks = [
                    (n, group_sizes, p, r_target, min(6.0, max(1.5, (sat_b_dl - time.monotonic()) / 2.0)))
                    for p in prefixes[:64]
                ]
                sol = _run_parallel_tasks(_worker_solve_prefix, tasks, workers, sat_b_dl)
                if sol is not None:
                    return sol, f"PhaseB-CppPrefix+SAT({min_coll_str})"

            # 30s SAT-LNS polish on lowest-collision C++ schedule (cleaned) + longest prefixes
            lns_pool: list[list[list[list[int]]]] = []
            if best_path.exists():
                try:
                    best_sched = json.loads(best_path.read_text(encoding="utf-8"))
                    clean_best = _extract_clean_subschedule(best_sched)
                    if len(clean_best) >= max(1, r_target - 2):
                        lns_pool.append(clean_best)
                except (OSError, json.JSONDecodeError):
                    pass
            lns_pool.extend(prefixes[:16])

            if lns_pool and time.monotonic() < hard_deadline:
                lns_tasks = [
                    (n, group_sizes, p, r_target, 1, 4, 5.0, 1200 + idx)
                    for idx, p in enumerate(lns_pool[:24])
                    if len(p) >= 2
                ]
                sol = _run_parallel_tasks(_worker_lns_repair, lns_tasks, workers, hard_deadline)
                if sol is not None:
                    return sol, f"PhaseB-CppBest+LNS({min_coll_str})"

    return None, f"NO_IMPROVEMENT({min_coll_str})"


def solve_target(
    target: dict[str, Any],
    budget_sec: float,
    workers: int,
    catalog_by_slug: dict[str, dict[str, Any]],
    stage2_share: float = 0.35,
    stage4_share: float = 0.35,
    low_density_mode: bool = False,
    phase_a_only: bool = False,
    direct_cyclic_sweep: bool = False,
    deep_best_lns: bool = False,
    max_bases_per_group: int = 32,
) -> dict[str, Any]:
    """Run Stage 1..5 + Cascade for a single target, climbing R_best+1..R_bound."""
    slug = target["slug"]
    n = target["participants"]
    group_sizes = list(target["group_sizes"])
    bounds = compute_bounds(n, group_sizes)
    r_max = min(bounds["r_max"], target["bound"])
    r_best = target["current_best"]

    t0 = time.monotonic()
    deadline = t0 + budget_sec
    achieved_rounds = r_best
    winning_stage = "UNCHANGED"
    verify_msg = ""
    saved_paths: list[str] = []
    cascaded_results: list[dict[str, Any]] = []

    if direct_cyclic_sweep:
        sol, stage = solve_direct_cyclic_sweep(target, budget_sec, workers)
        if sol is not None:
            ok, msg, paths = verify_and_save_solution(
                schedule=sol,
                slug=slug,
                participants=n,
                group_sizes=group_sizes,
                on_site=bool(target.get("on_site", False)),
            )
            if ok:
                achieved_rounds = len(sol)
                target["current_best"] = achieved_rounds
                winning_stage = stage
                verify_msg = msg
                saved_paths = [str(p) for p in paths]
            else:
                winning_stage = f"VERIFY_FAIL({stage}:{msg})"
        else:
            winning_stage = stage
        elapsed = time.monotonic() - t0
        return {
            "slug": slug,
            "on_site": bool(target.get("on_site", False)),
            "participants": n,
            "group_sizes": group_sizes,
            "initial_best": r_best,
            "bound": r_max,
            "achieved_rounds": achieved_rounds,
            "improved": achieved_rounds > r_best,
            "winning_stage": winning_stage,
            "verify_msg": verify_msg,
            "saved_paths": saved_paths,
            "cascaded": cascaded_results,
            "group_reports": target.get("_group_reports", []),
            "elapsed_sec": round(elapsed, 2),
        }

    r_cur = r_best + 1
    while r_cur <= r_max and time.monotonic() < deadline:
        rem_budget = max(1.0, deadline - time.monotonic())
        if deep_best_lns:
            sol, stage = solve_deep_best_lns(target, r_cur, rem_budget, workers)
        elif low_density_mode or phase_a_only:
            sol, stage = solve_low_density_phase_a_b(
                target,
                r_cur,
                rem_budget,
                workers,
                phase_a_only=phase_a_only,
                max_bases_per_group=max_bases_per_group,
            )
        else:
            sol, stage = solve_target_one_round(
                target,
                r_cur,
                rem_budget,
                workers,
                stage2_share=stage2_share,
                stage4_share=stage4_share,
            )
        if sol is None:
            if achieved_rounds == r_best:
                winning_stage = stage
            break

        ok, msg, paths = verify_and_save_solution(
            schedule=sol,
            slug=slug,
            participants=n,
            group_sizes=group_sizes,
            on_site=bool(target.get("on_site", False)),
        )
        if not ok:
            winning_stage = f"VERIFY_FAIL({stage}:{msg})"
            break

        achieved_rounds = r_cur
        target["current_best"] = r_cur
        winning_stage = stage
        verify_msg = msg
        saved_paths = [str(p) for p in paths]

        if target.get("uniform_parent"):
            cascaded_results.extend(
                _cascade_from_uniform(slug, sol, catalog_by_slug, workers)
            )

        r_cur += 1

    elapsed = time.monotonic() - t0
    return {
        "slug": slug,
        "on_site": bool(target.get("on_site", False)),
        "participants": n,
        "group_sizes": group_sizes,
        "initial_best": r_best,
        "bound": r_max,
        "achieved_rounds": achieved_rounds,
        "improved": achieved_rounds > r_best,
        "winning_stage": winning_stage,
        "verify_msg": verify_msg,
        "saved_paths": saved_paths,
        "cascaded": cascaded_results,
        "group_reports": target.get("_group_reports", []),
        "elapsed_sec": round(elapsed, 2),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Universal SGP & SGA multi-target solver suite")
    parser.add_argument("--all-open", action="store_true", help="Sweep all OPEN targets")
    parser.add_argument("--only-on-site", action="store_true", help="Sweep OPEN targets on solveopenproblems.com")
    parser.add_argument("--cluster", type=str, default=None, help="Cluster 1, 2, 3, or 4")
    parser.add_argument("--problem", type=str, default=None, help="Specific target slug")
    parser.add_argument("--problems", type=str, default=None, help="Comma-separated target slugs")
    parser.add_argument("--budget-per-target", type=float, default=180.0, help="Seconds per target")
    parser.add_argument("--workers", type=int, default=8, help="Parallel worker count")
    parser.add_argument("--stage2-share", type=float, default=None, help="Fraction of budget for Stage 2")
    parser.add_argument("--stage4-share", type=float, default=None, help="Fraction of budget for Stage 4")
    parser.add_argument("--low-density-hunt", action="store_true", help="Run dedicated Phase A + Phase B hunt")
    parser.add_argument("--phase-a-only", action="store_true", help="Skip Phase B and run deep Phase A cyclic hunt")
    parser.add_argument("--direct-cyclic-sweep", action="store_true", help="Test descending R via 1-shot cyclic + 1r SAT")
    parser.add_argument("--deep-best-lns", action="store_true", help="Run deep drop_k=1,2 LNS on cached best/record")
    parser.add_argument("--max-bases", type=int, default=32, help="Max non-isomorphic bases per group in Phase A")
    parser.add_argument("--catalog", type=str, default=str(CATALOG_PATH), help="Catalog JSON path")
    parser.add_argument("--summary-out", type=str, default=str(ROOT_DIR / "results" / "sweep_summary.json"))

    args = parser.parse_args(argv)
    cat_path = pathlib.Path(args.catalog)
    if not cat_path.exists():
        print(f"Catalog not found at {cat_path}; run src/fetch_catalog.py first.", file=sys.stderr)
        return 1

    catalog = json.loads(cat_path.read_text(encoding="utf-8"))
    all_targets: list[dict[str, Any]] = catalog["targets"]
    catalog_by_slug = {t["slug"]: t for t in all_targets}

    selected: list[dict[str, Any]] = []
    if args.problem:
        if args.problem not in catalog_by_slug:
            print(f"Unknown problem slug: {args.problem}", file=sys.stderr)
            return 1
        selected = [catalog_by_slug[args.problem]]
    elif args.problems:
        for slug_item in [s.strip() for s in args.problems.split(",") if s.strip()]:
            if slug_item not in catalog_by_slug:
                print(f"Unknown problem slug: {slug_item}", file=sys.stderr)
                return 1
            selected.append(catalog_by_slug[slug_item])
    elif args.only_on_site:
        selected = [
            t for t in all_targets
            if t.get("status") == "OPEN" and t.get("on_site") is True
        ]
    elif args.cluster:
        cname = f"cluster-{args.cluster}" if args.cluster in ("1", "2", "3", "4") else args.cluster
        selected = [t for t in all_targets if t.get("cluster") == cname and t.get("status") == "OPEN"]
    elif args.all_open:
        selected = [t for t in all_targets if t.get("status") == "OPEN"]
    else:
        parser.error("Specify --all-open, --only-on-site, --cluster, --problem, or --problems")

    s2_share = args.stage2_share if args.stage2_share is not None else (0.60 if args.only_on_site else 0.35)
    s4_share = args.stage4_share if args.stage4_share is not None else (0.40 if args.only_on_site else 0.35)

    selected.sort(key=lambda t: (t["participants"], len(t["group_sizes"]), t["slug"]))
    print(
        f"Running suite on {len(selected)} targets (budget={args.budget_per_target}s/target, "
        f"workers={args.workers}, stage2={s2_share:.0%}, stage4={s4_share:.0%})"
    )

    summaries: list[dict[str, Any]] = []
    for idx, tgt in enumerate(selected, 1):
        print(
            f"[{idx}/{len(selected)}] {tgt['slug']} (N={tgt['participants']}, "
            f"sizes={tgt['group_sizes']}, best={tgt['current_best']}->{tgt['bound']})",
            flush=True,
        )
        res = solve_target(
            target=tgt,
            budget_sec=args.budget_per_target,
            workers=args.workers,
            catalog_by_slug=catalog_by_slug,
            stage2_share=s2_share,
            stage4_share=s4_share,
            low_density_mode=args.low_density_hunt,
            phase_a_only=args.phase_a_only,
            direct_cyclic_sweep=args.direct_cyclic_sweep,
            deep_best_lns=args.deep_best_lns,
            max_bases_per_group=args.max_bases,
        )
        summaries.append(res)
        tag = "IMPROVED!" if res["improved"] else "no-gain"
        print(
            f"    -> {tag} R={res['achieved_rounds']} stage={res['winning_stage']} "
            f"({res['elapsed_sec']}s) {res['verify_msg']}",
            flush=True,
        )
        for c in res["cascaded"]:
            print(
                f"    -> CASCADE {c['slug']} R={c['rounds']} via {c['stage']} {c['msg']}",
                flush=True,
            )

    summary_path = pathlib.Path(args.summary_out)
    summary_path.parent.mkdir(parents=True, exist_ok=True)
    summary_path.write_text(json.dumps(summaries, indent=2) + "\n", encoding="utf-8")
    print(f"\nSweep summary written to {summary_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
