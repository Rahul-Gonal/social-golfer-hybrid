#!/usr/bin/env python3
"""Single-command pure-stdlib integrity runner for social-golfer-hybrid.

Runs:
  1. Self-tests for verifier/verify_sgp.py and verifier/verify_drat.py
  2. Schedule verification for every file in records/*.txt and results/BEST_*.json
  3. Complement-graph certification via verifier/verify_complements.py
  4. SHA-256 verification against paper_artifacts/unsat_certificates/unsat_audit.json
     and SHA256SUMS.txt
  5. (Optional, --with-drat) Full DRAT proof verification on both UNSAT certificates

Pure Python 3 standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys
import time
from typing import Any


ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
VERIFIER_DIR = ROOT_DIR / "verifier"
CATALOG_PATH = ROOT_DIR / "catalog" / "sgp_targets.json"
RECORDS_DIR = ROOT_DIR / "records"
RESULTS_DIR = ROOT_DIR / "results"
UNSAT_DIR = ROOT_DIR / "paper_artifacts" / "unsat_certificates"
UNSAT_AUDIT_PATH = UNSAT_DIR / "unsat_audit.json"
SHA256SUMS_PATH = ROOT_DIR / "SHA256SUMS.txt"


def _sha256(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _run_py(args: list[str]) -> tuple[bool, str]:
    proc = subprocess.run(
        [sys.executable, *args],
        cwd=str(ROOT_DIR),
        capture_output=True,
        text=True,
        check=False,
    )
    out = (proc.stdout + proc.stderr).strip()
    return proc.returncode == 0, out


def _load_catalog() -> dict[str, dict[str, Any]]:
    data = json.loads(CATALOG_PATH.read_text(encoding="utf-8"))
    return {t["slug"]: t for t in data["targets"]}


def _parse_params_fallback(slug: str) -> tuple[int, list[int]] | None:
    m = re.fullmatch(r"social-golfer-(\d+)-(\d+)-(\d+)", slug)
    if m:
        n, a, b = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if 4 * a + 5 * b == n:
            return n, [4] * a + [5] * b
    m = re.fullmatch(r"sga-(\d+)-(\d+)-(\d+)-k(\d)(\d)", slug)
    if m:
        n, a, b, k1, k2 = (int(m.group(i)) for i in range(1, 6))
        if k1 * a + k2 * b == n:
            return n, [k1] * a + [k2] * b
    m = re.fullmatch(r"sgp-(\d+)-(\d+)", slug)
    if m:
        n, k = int(m.group(1)), int(m.group(2))
        if k > 0 and n % k == 0:
            return n, [k] * (n // k)
    return None


def _schedule_spec(path: pathlib.Path, catalog: dict[str, dict[str, Any]]) -> tuple[int, list[int], int | None]:
    name = path.name
    expected_rounds: int | None = None
    if path.parent == RECORDS_DIR and name.endswith(".txt"):
        slug = name[:-4]
    elif name.startswith("BEST_") and name.endswith(".json"):
        stem = name[5:-5]
        m = re.fullmatch(r"(.+)_R(\d+)", stem)
        if not m:
            raise ValueError(f"Cannot parse round count from {name}")
        slug = m.group(1)
        expected_rounds = int(m.group(2))
    else:
        raise ValueError(f"Unexpected schedule filename: {path}")

    if slug in catalog:
        entry = catalog[slug]
        return int(entry["participants"]), [int(x) for x in entry["group_sizes"]], expected_rounds

    fallback = _parse_params_fallback(slug)
    if fallback is None:
        raise ValueError(f"Unknown target slug '{slug}' for {path}")
    return fallback[0], fallback[1], expected_rounds


def _check_self_tests() -> tuple[int, int]:
    passed = 0
    failed = 0
    for script in ("verify_sgp.py", "verify_drat.py"):
        ok, out = _run_py([str(VERIFIER_DIR / script), "--self-test"])
        if ok:
            passed += 1
            print(f"[PASS] {script} --self-test: {out}")
        else:
            failed += 1
            print(f"[FAIL] {script} --self-test: {out}", file=sys.stderr)
    return passed, failed


def _check_schedules(catalog: dict[str, dict[str, Any]]) -> tuple[int, int]:
    files = sorted(RECORDS_DIR.glob("*.txt")) + sorted(RESULTS_DIR.glob("BEST_*.json"))
    if not files:
        print("[FAIL] No schedule files found in records/ or results/", file=sys.stderr)
        return 0, 1

    passed = 0
    failed = 0
    for path in files:
        rel = path.relative_to(ROOT_DIR).as_posix()
        try:
            n, sizes, expected_rounds = _schedule_spec(path, catalog)
        except ValueError as exc:
            failed += 1
            print(f"[FAIL] {rel}: {exc}", file=sys.stderr)
            continue

        cmd = [
            str(VERIFIER_DIR / "verify_sgp.py"),
            str(path),
            "--participants",
            str(n),
            "--group-sizes",
            ",".join(str(x) for x in sizes),
        ]
        if expected_rounds is not None:
            cmd.extend(["--expected-rounds", str(expected_rounds)])
        ok, out = _run_py(cmd)
        if ok:
            passed += 1
        else:
            failed += 1
            print(f"[FAIL] {rel}: {out}", file=sys.stderr)

    status = "PASS" if failed == 0 else "FAIL"
    print(f"[{status}] schedules verified: {passed}/{len(files)}")
    return passed, failed


def _check_complements() -> tuple[int, int]:
    ok, out = _run_py([str(VERIFIER_DIR / "verify_complements.py"), str(RECORDS_DIR)])
    if not ok:
        print(f"[FAIL] verify_complements.py: {out}", file=sys.stderr)
        return 0, 1

    required = (
        "G_bar ~= 5 K_{3,3} + K_5",
        "G_bar ~= 4 K_{3,4} + K_4 + 4 K_1",
    )
    missing = [r for r in required if r not in out]
    if missing:
        print(f"[FAIL] verify_complements.py missing expected certification(s): {missing}", file=sys.stderr)
        return 0, 1

    print("[PASS] verify_complements.py: certified 5 K_{3,3} + K_5 and 4 K_{3,4} + K_4 + 4 K_1")
    for line in out.splitlines():
        print(f"       {line}")
    return 1, 0


def _check_unsat_audit_hashes() -> tuple[int, int]:
    if not UNSAT_AUDIT_PATH.is_file():
        print(f"[FAIL] Missing {UNSAT_AUDIT_PATH}", file=sys.stderr)
        return 0, 1

    audit = json.loads(UNSAT_AUDIT_PATH.read_text(encoding="utf-8"))
    passed = 0
    failed = 0
    for cert in audit.get("certificates", []):
        for key in ("primary_cnf", "drat_proof"):
            info = cert.get(key, {})
            rel = info.get("path")
            expected = info.get("sha256")
            if not rel or not expected:
                failed += 1
                print(f"[FAIL] unsat_audit.json missing path/sha256 for {cert.get('slug')}.{key}", file=sys.stderr)
                continue
            target = ROOT_DIR / rel
            if not target.is_file():
                failed += 1
                print(f"[FAIL] unsat_audit.json missing file: {rel}", file=sys.stderr)
                continue
            actual = _sha256(target)
            if actual != expected:
                failed += 1
                print(f"[FAIL] unsat_audit.json hash mismatch: {rel} ({actual} != {expected})", file=sys.stderr)
            else:
                passed += 1

    status = "PASS" if failed == 0 else "FAIL"
    print(f"[{status}] unsat_audit.json SHA-256 checks: {passed}/{passed + failed}")
    return passed, failed


def _check_sha256sums() -> tuple[int, int]:
    if not SHA256SUMS_PATH.is_file():
        print(f"[FAIL] Missing {SHA256SUMS_PATH}", file=sys.stderr)
        return 0, 1

    passed = 0
    failed = 0
    lines = [
        ln.strip()
        for ln in SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines()
        if ln.strip() and not ln.lstrip().startswith("#")
    ]
    if not lines:
        print("[FAIL] SHA256SUMS.txt is empty", file=sys.stderr)
        return 0, 1

    for idx, line in enumerate(lines, 1):
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not m:
            failed += 1
            print(f"[FAIL] SHA256SUMS.txt line {idx} malformed: {line!r}", file=sys.stderr)
            continue
        expected, rel = m.group(1), m.group(2)
        target = ROOT_DIR / rel
        if not target.is_file():
            failed += 1
            print(f"[FAIL] SHA256SUMS.txt missing file: {rel}", file=sys.stderr)
            continue
        actual = _sha256(target)
        if actual != expected:
            failed += 1
            print(f"[FAIL] SHA256SUMS.txt hash mismatch: {rel} ({actual} != {expected})", file=sys.stderr)
        else:
            passed += 1

    status = "PASS" if failed == 0 else "FAIL"
    print(f"[{status}] SHA256SUMS.txt checks: {passed}/{passed + failed}")
    return passed, failed


def _check_drat_proofs() -> tuple[int, int]:
    audit = json.loads(UNSAT_AUDIT_PATH.read_text(encoding="utf-8"))
    passed = 0
    failed = 0
    for cert in audit.get("certificates", []):
        cnf_rel = cert["primary_cnf"]["path"]
        drat_rel = cert["drat_proof"]["path"]
        t0 = time.monotonic()
        ok, out = _run_py([str(VERIFIER_DIR / "verify_drat.py"), cnf_rel, drat_rel])
        dt = time.monotonic() - t0
        if ok:
            passed += 1
            print(f"[PASS] DRAT {cert['slug']} ({dt:.2f}s): {out}")
        else:
            failed += 1
            print(f"[FAIL] DRAT {cert['slug']} ({dt:.2f}s): {out}", file=sys.stderr)
    return passed, failed


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run all pure-stdlib verification checks for social-golfer-hybrid"
    )
    parser.add_argument(
        "--with-drat",
        action="store_true",
        help="Also run pure-Python DRAT proof verification (~8.5 min)",
    )
    args = parser.parse_args(argv)

    t0 = time.monotonic()
    catalog = _load_catalog()

    checks = [
        ("self-tests", _check_self_tests()),
        ("schedules", _check_schedules(catalog)),
        ("complements", _check_complements()),
        ("unsat_audit hashes", _check_unsat_audit_hashes()),
        ("SHA256SUMS.txt", _check_sha256sums()),
    ]
    if args.with_drat:
        checks.append(("drat proofs", _check_drat_proofs()))

    total_passed = sum(p for _, (p, _) in checks)
    total_failed = sum(f for _, (_, f) in checks)
    elapsed = time.monotonic() - t0

    summary = ", ".join(f"{name}={p}/{p + f}" for name, (p, f) in checks)
    status = "PASSED" if total_failed == 0 else "FAILED"
    print(f"\nVERIFY_ALL {status} in {elapsed:.2f}s ({summary}; total {total_passed}/{total_passed + total_failed})")
    return 0 if total_failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
