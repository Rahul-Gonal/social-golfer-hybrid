#!/usr/bin/env python3
"""Universal pure-stdlib verifier for uniform SGP and arbitrary adjacent-size SGA."""

from __future__ import annotations

import argparse
import itertools
import json
import math
import pathlib
import sys
from typing import Any


MAX_PAYLOAD_BYTES = 8192


def parse_group_sizes(args: argparse.Namespace) -> list[int]:
    """Parse group sizes from --group-sizes or --fours/--fives."""
    if args.group_sizes is not None:
        parts = [p.strip() for p in args.group_sizes.split(",") if p.strip()]
        if not parts:
            raise ValueError("--group-sizes cannot be empty")
        sizes = [int(p) for p in parts]
    elif args.fours is not None or args.fives is not None:
        fours = args.fours or 0
        fives = args.fives or 0
        if fours < 0 or fives < 0 or (fours == 0 and fives == 0):
            raise ValueError("--fours and --fives must specify at least one group")
        sizes = [4] * fours + [5] * fives
    else:
        raise ValueError("Must specify either --group-sizes or --fours/--fives")

    if any(k < 2 for k in sizes):
        raise ValueError("All group sizes must be >= 2")
    return sizes


def compute_sharp_upper_bound(participants: int, group_sizes: list[int]) -> int:
    """Return exact min(R_pair, R_degree) upper bound on rounds."""
    pairs_per_round = sum(math.comb(k, 2) for k in group_sizes)
    if pairs_per_round <= 0:
        return 0
    r_pair = math.comb(participants, 2) // pairs_per_round
    min_deg_per_round = min(k - 1 for k in group_sizes)
    # Even a player always placed in the smallest group accumulates at least min(k-1) partners/round.
    # More tightly, average partners per round = 2 * pairs_per_round / participants.
    # Both r_pair and floor((participants - 1) / min_deg_per_round) hold strictly.
    r_degree = (participants - 1) // min_deg_per_round
    return min(r_pair, r_degree)


def verify_schedule_bytes(
    raw_bytes: bytes,
    participants: int,
    group_sizes: list[int],
    expected_rounds: int | None = None,
) -> tuple[bool, str]:
    """Validate a raw schedule payload in memory and return (ok, message)."""
    if len(raw_bytes) > MAX_PAYLOAD_BYTES:
        return (
            False,
            f"INVALID: payload size {len(raw_bytes)} exceeds {MAX_PAYLOAD_BYTES} bytes",
        )

    try:
        text = raw_bytes.decode("ascii")
    except UnicodeDecodeError as exc:
        return False, f"INVALID: payload is not valid ASCII ({exc})"

    try:
        data: Any = json.loads(text)
    except json.JSONDecodeError as exc:
        return False, f"INVALID: malformed JSON ({exc})"

    if not isinstance(data, list) or len(data) < 1:
        return False, "INVALID: top-level JSON must be a non-empty list of rounds"

    rounds = len(data)
    if expected_rounds is not None and rounds != expected_rounds:
        return (
            False,
            f"INVALID: expected {expected_rounds} rounds, got {rounds}",
        )

    if sum(group_sizes) != participants:
        return (
            False,
            f"INVALID: sum(group_sizes)={sum(group_sizes)} != participants={participants}",
        )

    r_max = compute_sharp_upper_bound(participants, group_sizes)
    if rounds > r_max:
        return (
            False,
            f"INVALID: rounds={rounds} exceeds theoretical upper bound {r_max}",
        )

    expected_sorted_sizes = sorted(group_sizes)
    expected_num_groups = len(group_sizes)
    seen_pairs: dict[tuple[int, int], int] = {}
    deg_used = [0] * participants

    for r_idx, rnd in enumerate(data):
        if not isinstance(rnd, list):
            return False, f"INVALID: round {r_idx} is not a list"
        if len(rnd) != expected_num_groups:
            return (
                False,
                f"INVALID: round {r_idx} has {len(rnd)} groups, expected {expected_num_groups}",
            )

        round_sizes: list[int] = []
        seen_in_round: set[int] = set()

        for g_idx, grp in enumerate(rnd):
            if not isinstance(grp, list):
                return False, f"INVALID: round {r_idx} group {g_idx} is not a list"
            round_sizes.append(len(grp))
            for member in grp:
                if type(member) is not int:
                    return (
                        False,
                        f"INVALID: round {r_idx} group {g_idx} contains non-int member {member!r} ({type(member).__name__})",
                    )
                if member < 0 or member >= participants:
                    return (
                        False,
                        f"INVALID: round {r_idx} group {g_idx} member {member} out of range 0..{participants - 1}",
                    )
                if member in seen_in_round:
                    return (
                        False,
                        f"INVALID: participant {member} appears multiple times in round {r_idx}",
                    )
                seen_in_round.add(member)

        if sorted(round_sizes) != expected_sorted_sizes:
            return (
                False,
                f"INVALID: round {r_idx} group sizes {sorted(round_sizes)} != {expected_sorted_sizes}",
            )

        if len(seen_in_round) != participants:
            missing = set(range(participants)) - seen_in_round
            return (
                False,
                f"INVALID: round {r_idx} missing participants {sorted(missing)}",
            )

        for grp in rnd:
            k = len(grp)
            for member in grp:
                deg_used[member] += k - 1
            for u, v in itertools.combinations(grp, 2):
                pair = (u, v) if u < v else (v, u)
                prev_r = seen_pairs.get(pair)
                if prev_r is not None:
                    return (
                        False,
                        f"INVALID: pair {pair} collides in rounds {prev_r} and {r_idx}",
                    )
                seen_pairs[pair] = r_idx

    for pid, deg in enumerate(deg_used):
        if deg > participants - 1:
            return (
                False,
                f"INVALID: participant {pid} cumulative partner degree {deg} > {participants - 1}",
            )

    total_pairs = math.comb(participants, 2)
    used_pairs = len(seen_pairs)
    min_d = min(deg_used)
    max_d = max(deg_used)
    return (
        True,
        f"VALID rounds={rounds} pairs_covered={used_pairs}/{total_pairs} "
        f"min_deg={min_d} max_deg={max_d} max_possible_deg={participants - 1}",
    )


def _make_gf_affine_rtd(q: int, k: int) -> list[list[list[int]]]:
    """Construct an exact RTD(k, q) for prime q via Z_q affine planes (k <= q)."""
    rounds: list[list[list[int]]] = []
    for s in range(q):
        rnd: list[list[int]] = []
        for b in range(q):
            grp = [c * q + ((b + s * c) % q) for c in range(k)]
            rnd.append(grp)
        rounds.append(rnd)
    return rounds


def _run_self_test() -> int:
    """Run built-in positive and negative verification tests."""
    # 1. Valid uniform (28, 4^7) -> 7 rounds via RTD(4, 7)
    rtd_4_7 = _make_gf_affine_rtd(7, 4)
    payload_28 = json.dumps(rtd_4_7, separators=(",", ":")).encode("ascii")
    ok, msg = verify_schedule_bytes(payload_28, 28, [4] * 7, expected_rounds=7)
    assert ok, f"Uniform (28, 4^7) self-test failed: {msg}"

    # 2. Valid (4, 5) adjacent-size schedule: puncture 1 point from RTD(5, 7) -> (34, [4]*1+[5]*6)
    rtd_5_7 = _make_gf_affine_rtd(7, 5)
    drop_pt = 34  # column 4, row 6
    sga_34 = [
        [[p for p in grp if p != drop_pt] for grp in rnd]
        for rnd in rtd_5_7
    ]
    payload_34 = json.dumps(sga_34, separators=(",", ":")).encode("ascii")
    ok, msg = verify_schedule_bytes(payload_34, 34, [4] * 1 + [5] * 6, expected_rounds=7)
    assert ok, f"(4, 5) adjacent-size self-test failed: {msg}"

    # 3. Valid (5, 6) adjacent-size schedule: puncture 1 point from RTD(6, 7) -> (41, [5]*1+[6]*6)
    rtd_6_7 = _make_gf_affine_rtd(7, 6)
    drop_pt_6 = 41
    sga_41 = [
        [[p for p in grp if p != drop_pt_6] for grp in rnd]
        for rnd in rtd_6_7
    ]
    payload_41 = json.dumps(sga_41, separators=(",", ":")).encode("ascii")
    ok, msg = verify_schedule_bytes(payload_41, 41, [5] * 1 + [6] * 6, expected_rounds=7)
    assert ok, f"(5, 6) adjacent-size self-test failed: {msg}"

    # Negative 1: oversized payload (> 8192 bytes)
    oversized = b" " * (MAX_PAYLOAD_BYTES + 1)
    ok, _ = verify_schedule_bytes(oversized, 28, [4] * 7)
    assert not ok, "Oversized payload must fail"

    # Negative 2: duplicate ID in a round
    bad_dup = json.loads(json.dumps(rtd_4_7))
    bad_dup[0][0][0] = bad_dup[0][1][0]
    ok, _ = verify_schedule_bytes(json.dumps(bad_dup).encode("ascii"), 28, [4] * 7)
    assert not ok, "Duplicate ID must fail"

    # Negative 3: wrong group sizes
    bad_sizes = [[list(range(0, 5)), list(range(5, 9)), list(range(9, 13)),
                  list(range(13, 17)), list(range(17, 21)), list(range(21, 25)),
                  list(range(25, 28))]]
    ok, _ = verify_schedule_bytes(json.dumps(bad_sizes).encode("ascii"), 28, [4] * 7)
    assert not ok, "Wrong group sizes must fail"

    # Negative 4: repeated pair across rounds
    bad_repeat = [rtd_4_7[0], rtd_4_7[0]]
    ok, _ = verify_schedule_bytes(json.dumps(bad_repeat).encode("ascii"), 28, [4] * 7)
    assert not ok, "Repeated pair must fail"

    # Negative 5: boolean and string IDs
    bad_bool = json.loads(json.dumps(rtd_4_7[:1]))
    bad_bool[0][0][0] = False
    ok, _ = verify_schedule_bytes(json.dumps(bad_bool).encode("ascii"), 28, [4] * 7)
    assert not ok, "Boolean ID must fail"

    bad_str = json.loads(json.dumps(rtd_4_7[:1]))
    bad_str[0][0][0] = "0"
    ok, _ = verify_schedule_bytes(json.dumps(bad_str).encode("ascii"), 28, [4] * 7)
    assert not ok, "String ID must fail"

    print("SELF-TEST PASSED: 3 valid schedules + 6 negative cases verified")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Universal pure-stdlib SGP / SGA schedule verifier"
    )
    parser.add_argument("schedule", nargs="?", help="Path to JSON schedule file")
    parser.add_argument("--participants", type=int, help="Total participants N")
    parser.add_argument("--group-sizes", type=str, help="Comma-separated group sizes")
    parser.add_argument("--fours", type=int, help="Shorthand count of size-4 groups")
    parser.add_argument("--fives", type=int, help="Shorthand count of size-5 groups")
    parser.add_argument("--expected-rounds", type=int, default=None, help="Require exact round count R")
    parser.add_argument("--self-test", action="store_true", help="Run internal validation suite")

    args = parser.parse_args(argv)

    if args.self_test:
        return _run_self_test()

    if not args.schedule or args.participants is None:
        parser.error("schedule path and --participants are required unless --self-test is given")

    try:
        group_sizes = parse_group_sizes(args)
    except ValueError as exc:
        print(f"INVALID: {exc}", file=sys.stderr)
        return 1

    path = pathlib.Path(args.schedule)
    try:
        raw_bytes = path.read_bytes()
    except OSError as exc:
        print(f"INVALID: cannot read {path}: {exc}", file=sys.stderr)
        return 1

    ok, msg = verify_schedule_bytes(
        raw_bytes=raw_bytes,
        participants=args.participants,
        group_sizes=group_sizes,
        expected_rounds=args.expected_rounds,
    )
    print(msg)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
