#!/usr/bin/env python3
"""Mandatory verification gates for the Universal SGP & SGA suite."""

from __future__ import annotations

import json
import pathlib
import subprocess
import sys
import tempfile
import time

ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from src.sgp_algebra import enumerate_group_bases, generate_punctured_rtd  # noqa: E402
from src.sgp_sat_finisher import solve_prefix_sat, verify_schedule_subprocess  # noqa: E402


ASAN_BIN = ROOT_DIR / "build" / "sgp_bitmask_asan"
VERIFIER = ROOT_DIR / "verifier" / "verify_sgp.py"


def test_asan_ubsan() -> None:
    print("[Gate 1] Running ASan + UBSan checks on build/sgp_bitmask_asan...")
    assert ASAN_BIN.exists(), f"Missing ASan binary: {ASAN_BIN}"

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = pathlib.Path(tmpdir)
        best_file = tmp / "best.json"
        jsonl_file = tmp / "prefixes.jsonl"

        # Test uniform (28, 4^7) at R=6 (easy exact)
        cmd_u = [
            str(ASAN_BIN),
            "--participants", "28",
            "--group-sizes", "4,4,4,4,4,4,4",
            "--rounds", "6",
            "--threads", "4",
            "--time", "2.0",
            "--export-best", str(best_file),
            "--export-jsonl", str(jsonl_file),
        ]
        res_u = subprocess.run(cmd_u, capture_output=True, text=True, check=False)
        assert res_u.returncode in (0, 2), f"ASan failed on uniform run: {res_u.stderr}"
        if res_u.returncode == 0:
            sched = json.loads(best_file.read_text(encoding="utf-8"))
            ok, msg, _ = verify_schedule_subprocess(sched, 28, [4] * 7, expected_rounds=6)
            assert ok, f"ASan uniform solution failed verifier: {msg}"

        # Test adjacent-size (25, [4]*5+[5]*1) at R=5
        best_a = tmp / "best_adj.json"
        jsonl_a = tmp / "prefixes_adj.jsonl"
        cmd_a = [
            str(ASAN_BIN),
            "--participants", "25",
            "--group-sizes", "4,4,4,4,4,5",
            "--rounds", "5",
            "--threads", "4",
            "--time", "2.0",
            "--export-best", str(best_a),
            "--export-jsonl", str(jsonl_a),
        ]
        res_a = subprocess.run(cmd_a, capture_output=True, text=True, check=False)
        assert res_a.returncode in (0, 2), f"ASan failed on adjacent-size run: {res_a.stderr}"
        assert jsonl_a.exists()
    print("  PASS: ASan/UBSan checks clean.")


def test_positive_control_1_35_5_3() -> None:
    print("[Gate 2] Positive Control 1: social-golfer-35-5-3 (5 x Z_7 + 2-round SAT -> R=9 in < 60s)...")
    t0 = time.monotonic()
    n = 35
    sizes = [4] * 5 + [5] * 3
    bases = enumerate_group_bases(n, sizes, "Z_7", r_target=9, max_bases=16)
    assert bases, "Expected valid Z_7 bases for (35, 4^5 5^3)"

    sol = None
    for idx, b in enumerate(bases):
        if time.monotonic() - t0 > 55.0:
            break
        sol = solve_prefix_sat(n, sizes, b, target_rounds=9, time_limit_sec=10.0)
        if sol is not None:
            print(f"  Solved at base #{idx} in {time.monotonic() - t0:.2f}s")
            break

    elapsed = time.monotonic() - t0
    assert sol is not None, f"Failed to reach R=9 for social-golfer-35-5-3 within {elapsed:.2f}s"
    assert elapsed < 60.0, f"Exceeded 60s budget: {elapsed:.2f}s"

    ok, msg, _ = verify_schedule_subprocess(sol, n, sizes, expected_rounds=9)
    assert ok, f"Verifier rejected 35-5-3 R=9 solution: {msg}"
    print(f"  PASS: {msg} ({elapsed:.2f}s)")


def test_positive_control_2_rtd_puncturing() -> None:
    print("[Gate 3] Positive Control 2: RTD(5,8) and RTD(5,7) puncturing verification...")
    rtd58_targets = [
        ("social-golfer-36-4-4", 36, [4] * 4 + [5] * 4),
        ("social-golfer-37-3-5", 37, [4] * 3 + [5] * 5),
        ("social-golfer-38-2-6", 38, [4] * 2 + [5] * 6),
        ("social-golfer-39-1-7", 39, [4] * 1 + [5] * 7),
        ("sgp-40-5", 40, [5] * 8),
    ]
    for slug, n, sizes in rtd58_targets:
        variants = generate_punctured_rtd(8, 5, n, sizes, max_variants=4)
        assert variants, f"No RTD(5,8) punctured variants for {slug}"
        ok, msg, _ = verify_schedule_subprocess(variants[0], n, sizes, expected_rounds=8)
        assert ok, f"RTD(5,8) failed verify_sgp.py for {slug}: {msg}"
        print(f"  {slug:22s} RTD(5,8) -> {msg}")

    rtd57_targets = [
        ("social-golfer-31-4-3", 31, [4] * 4 + [5] * 3),
        ("social-golfer-32-3-4", 32, [4] * 3 + [5] * 4),
        ("social-golfer-33-2-5", 33, [4] * 2 + [5] * 5),
        ("social-golfer-34-1-6", 34, [4] * 1 + [5] * 6),
        ("sgp-35-5", 35, [5] * 7),
    ]
    for slug, n, sizes in rtd57_targets:
        variants = generate_punctured_rtd(7, 5, n, sizes, max_variants=4)
        assert variants, f"No RTD(5,7) punctured variants for {slug}"
        ok, msg, _ = verify_schedule_subprocess(variants[0], n, sizes, expected_rounds=7)
        assert ok, f"RTD(5,7) failed verify_sgp.py for {slug}: {msg}"
        print(f"  {slug:22s} RTD(5,7) -> {msg}")

    print("  PASS: All 10 RTD(5,8) and RTD(5,7) punctured targets verified.")


def main() -> int:
    assert VERIFIER.exists(), f"Missing verifier: {VERIFIER}"
    test_asan_ubsan()
    test_positive_control_1_35_5_3()
    test_positive_control_2_rtd_puncturing()
    print("\nALL MANDATORY VERIFICATION GATES PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
