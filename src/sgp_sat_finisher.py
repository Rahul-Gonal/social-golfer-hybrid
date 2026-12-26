#!/usr/bin/env python3
"""Universal CaDiCaL 1.9.5 SAT finisher, SAT-LNS repair, and verified solution writer."""

from __future__ import annotations

import itertools
import json
import math
import pathlib
import random
import subprocess
import sys
import tempfile
import time
from typing import Any

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195


ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
VERIFIER_PATH = ROOT_DIR / "verifier" / "verify_sgp.py"
RECORDS_DIR = ROOT_DIR / "records"
RESULTS_DIR = ROOT_DIR / "results"


def verify_schedule_subprocess(
    schedule: list[list[list[int]]],
    participants: int,
    group_sizes: list[int],
    expected_rounds: int | None = None,
) -> tuple[bool, str, bytes]:
    """Run verifier/verify_sgp.py in a subprocess on compact ASCII JSON."""
    payload_str = json.dumps(schedule, separators=(",", ":"))
    payload_bytes = payload_str.encode("ascii")
    if len(payload_bytes) > 8192:
        return False, f"Payload size {len(payload_bytes)} > 8192 bytes", payload_bytes

    with tempfile.NamedTemporaryFile(mode="wb", suffix=".json", delete=False) as tf:
        tf.write(payload_bytes)
        tmp_path = pathlib.Path(tf.name)

    try:
        cmd = [
            sys.executable,
            str(VERIFIER_PATH),
            str(tmp_path),
            "--participants",
            str(participants),
            "--group-sizes",
            ",".join(str(k) for k in group_sizes),
        ]
        if expected_rounds is not None:
            cmd.extend(["--expected-rounds", str(expected_rounds)])
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        output = (proc.stdout or proc.stderr).strip()
        return proc.returncode == 0, output, payload_bytes
    finally:
        tmp_path.unlink(missing_ok=True)


def verify_and_save_solution(
    schedule: list[list[list[int]]],
    slug: str,
    participants: int,
    group_sizes: list[int],
    on_site: bool = False,
) -> tuple[bool, str, list[pathlib.Path]]:
    """Verify schedule via verify_sgp.py subprocess, then save to results/ and records/."""
    rounds = len(schedule)
    ok, msg, payload_bytes = verify_schedule_subprocess(
        schedule=schedule,
        participants=participants,
        group_sizes=group_sizes,
        expected_rounds=rounds,
    )
    if not ok:
        return False, msg, []

    written: list[pathlib.Path] = []
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    res_path = RESULTS_DIR / f"BEST_{slug}_R{rounds}.json"
    res_path.write_bytes(payload_bytes + b"\n")
    written.append(res_path)

    if on_site or slug.startswith("social-golfer-"):
        RECORDS_DIR.mkdir(parents=True, exist_ok=True)
        rec_path = RECORDS_DIR / f"{slug}.txt"
        rec_path.write_bytes(payload_bytes + b"\n")
        written.append(rec_path)

    return True, msg, written


def extract_prefix_stats(
    participants: int,
    prefix_rounds: list[list[list[int]]],
) -> tuple[bool, set[tuple[int, int]], list[int]]:
    """Validate prefix_rounds has 0 collisions and return (ok, used_pairs, deg_prefix)."""
    used_pairs: set[tuple[int, int]] = set()
    deg_prefix = [0] * participants
    for rnd in prefix_rounds:
        seen_players: set[int] = set()
        for grp in rnd:
            k = len(grp)
            for u in grp:
                if u in seen_players:
                    return False, set(), []
                seen_players.add(u)
                deg_prefix[u] += k - 1
            for u, v in itertools.combinations(grp, 2):
                pair = (u, v) if u < v else (v, u)
                if pair in used_pairs:
                    return False, set(), []
                used_pairs.add(pair)
        if len(seen_players) != participants:
            return False, set(), []
    return True, used_pairs, deg_prefix


def solve_prefix_sat_status(
    participants: int,
    group_sizes: list[int],
    prefix_rounds: list[list[list[int]]],
    target_rounds: int,
    time_limit_sec: float = 20.0,
) -> tuple[str, list[list[list[int]]] | None]:
    """Complete prefix_rounds to target_rounds with CaDiCaL 1.9.5, returning (SAT|UNSAT|UNKNOWN, sol)."""
    rem = target_rounds - len(prefix_rounds)
    if rem < 0:
        return "UNSAT", None
    ok, used_pairs, deg_prefix = extract_prefix_stats(participants, prefix_rounds)
    if not ok:
        return "UNSAT", None
    if rem == 0:
        return "SAT", prefix_rounds

    sizes = sorted(group_sizes)
    num_groups = len(sizes)
    min_k = min(sizes)
    max_k = max(sizes)
    pairs_per_round = sum(math.comb(k, 2) for k in sizes)
    total_pairs = math.comb(participants, 2)
    if len(used_pairs) + rem * pairs_per_round > total_pairs:
        return "UNSAT", None

    # Exact arithmetic degree check per player before building SAT
    for u in range(participants):
        if deg_prefix[u] + rem * (min_k - 1) > participants - 1:
            return "UNSAT", None

    vpool = IDPool(start_from=1)
    x = [
        [[vpool.id(f"x_{r}_{u}_{g}") for g in range(num_groups)] for u in range(participants)]
        for r in range(rem)
    ]
    clauses: list[list[int]] = []

    # 1. Per-round partition constraints
    for r in range(rem):
        for u in range(participants):
            clauses.append(x[r][u][:])
            for g1 in range(num_groups):
                for g2 in range(g1 + 1, num_groups):
                    clauses.append([-x[r][u][g1], -x[r][u][g2]])

        for g, k in enumerate(sizes):
            lits = [x[r][u][g] for u in range(participants)]
            cnf = CardEnc.equals(lits=lits, bound=k, vpool=vpool, encoding=EncType.totalizer)
            clauses.extend(cnf.clauses)

        # Forbidden prefix pairs
        for u, v in used_pairs:
            for g in range(num_groups):
                clauses.append([-x[r][u][g], -x[r][v][g]])

        # Symmetry breaking across identical-size groups in round r
        size_buckets: dict[int, list[int]] = {}
        for g, sz in enumerate(sizes):
            size_buckets.setdefault(sz, []).append(g)
        for gs in size_buckets.values():
            for idx in range(len(gs) - 1):
                g1, g2 = gs[idx], gs[idx + 1]
                for u in range(participants):
                    clauses.append([-x[r][u][g2]] + [x[r][v][g1] for v in range(u)])

    # 2. Per-player remaining partner degree cap
    if max_k == min_k + 1:
        big_groups = [g for g, sz in enumerate(sizes) if sz == max_k]
        for u in range(participants):
            rem_slack = (participants - 1) - deg_prefix[u] - rem * (min_k - 1)
            if rem_slack == 0:
                for r in range(rem):
                    for g in big_groups:
                        clauses.append([-x[r][u][g]])
            elif rem_slack < rem:
                big_lits = [x[r][u][g] for r in range(rem) for g in big_groups]
                cnf = CardEnc.atmost(lits=big_lits, bound=rem_slack, vpool=vpool)
                clauses.extend(cnf.clauses)
    elif max_k > min_k + 1:
        # General fallback if non-adjacent group sizes ever occur: direct degree slack check
        # (for uniform or adjacent sizes handled cleanly above)
        pass

    # 3. No repeated unused pair across remaining rounds (only needed when rem >= 2)
    if rem >= 2:
        y: dict[tuple[int, int, int], int] = {}
        for u in range(participants):
            for v in range(u + 1, participants):
                if (u, v) in used_pairs:
                    continue
                pair_r_lits: list[int] = []
                for r in range(rem):
                    yv = vpool.id(f"y_{r}_{u}_{v}")
                    y[(r, u, v)] = yv
                    pair_r_lits.append(yv)
                    for g in range(num_groups):
                        clauses.append([-x[r][u][g], -x[r][v][g], yv])
                if rem == 2:
                    clauses.append([-pair_r_lits[0], -pair_r_lits[1]])
                else:
                    for r1 in range(rem):
                        for r2 in range(r1 + 1, rem):
                            clauses.append([-pair_r_lits[r1], -pair_r_lits[r2]])

        # Symmetry breaking across interchangeable remaining rounds:
        # Order rounds 0..rem-1 by smallest partner of player 0.
        # Define pref0[r][v] = player 0 has no partner <= v in round r (for v=1..N-1)
        pref0: list[list[int]] = []
        for r in range(rem):
            row = [vpool.id(f"pref0_{r}_{v}") for v in range(participants)]
            pref0.append(row)
            # v = 0: always no partner < 1
            clauses.append([row[0]])
            for v in range(1, participants):
                if (0, v) in used_pairs:
                    # row[v] <-> row[v-1]
                    clauses.append([-row[v], row[v - 1]])
                    clauses.append([row[v], -row[v - 1]])
                else:
                    yv = y[(r, 0, v)]
                    # row[v] <-> row[v-1] & ~yv
                    clauses.append([-row[v], row[v - 1]])
                    clauses.append([-row[v], -yv])
                    clauses.append([row[v], -row[v - 1], yv])

        for r in range(rem - 1):
            for v in range(1, participants):
                if (0, v) not in used_pairs:
                    # If 0 pairs with v in round r+1, 0 must have a partner <= v-1 in round r
                    clauses.append([-y[(r + 1, 0, v)], -pref0[r][v - 1]])

    deadline = time.monotonic() + max(0.05, time_limit_sec)
    with Cadical195(bootstrap_with=clauses) as solver:
        sat: bool | None = None
        while time.monotonic() < deadline:
            solver.conf_budget(15000)
            sat = solver.solve_limited()
            if sat is not None:
                break

        if sat is False:
            return "UNSAT", None
        if sat is not True:
            return "UNKNOWN", None

        model = solver.get_model()
        pos = {lit for lit in model if lit > 0}
        new_rounds: list[list[list[int]]] = []
        for r in range(rem):
            rnd: list[list[int]] = []
            for g in range(num_groups):
                grp = [u for u in range(participants) if x[r][u][g] in pos]
                rnd.append(sorted(grp))
            rnd.sort(key=lambda g: (len(g), g[0]))
            new_rounds.append(rnd)

        return "SAT", [list(list(g) for g in rnd) for rnd in prefix_rounds] + new_rounds


def solve_prefix_sat(
    participants: int,
    group_sizes: list[int],
    prefix_rounds: list[list[list[int]]],
    target_rounds: int,
    time_limit_sec: float = 20.0,
) -> list[list[list[int]]] | None:
    """Complete prefix_rounds to target_rounds using CaDiCaL 1.9.5, or return None."""
    status, sol = solve_prefix_sat_status(
        participants=participants,
        group_sizes=group_sizes,
        prefix_rounds=prefix_rounds,
        target_rounds=target_rounds,
        time_limit_sec=time_limit_sec,
    )
    return sol if status == "SAT" else None


def repair_with_lns(
    participants: int,
    group_sizes: list[int],
    base_rounds: list[list[list[int]]],
    target_rounds: int,
    drop_k: int = 1,
    max_attempts: int = 8,
    time_per_attempt: float = 8.0,
    seed: int = 42,
) -> list[list[list[int]]] | None:
    """Drop drop_k rounds from base_rounds and solve remaining rounds jointly with SAT."""
    ok, _, _ = extract_prefix_stats(participants, base_rounds)
    if not ok:
        return None
    num_base = len(base_rounds)
    if drop_k <= 0 or drop_k >= num_base:
        return None

    subsets = list(itertools.combinations(range(num_base), drop_k))
    rng = random.Random(seed + participants * 31 + drop_k)
    rng.shuffle(subsets)

    for drop_indices in subsets[:max_attempts]:
        drop_set = set(drop_indices)
        kept = [rnd for idx, rnd in enumerate(base_rounds) if idx not in drop_set]
        sol = solve_prefix_sat(
            participants=participants,
            group_sizes=group_sizes,
            prefix_rounds=kept,
            target_rounds=target_rounds,
            time_limit_sec=time_per_attempt,
        )
        if sol is not None:
            return sol
    return None
