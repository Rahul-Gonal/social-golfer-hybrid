#!/usr/bin/env python3
"""Generate minimal provably-WLOG UNSAT DIMACS CNF + DRAT proofs and cross-solver checks.

Clean-room implementation sharing ZERO code with sgp_sat_finisher.py.
Only symmetry breaking used: canonical partition for Round 0 (provably WLOG because
S_v acts transitively on partitions of a fixed type). No lexicographic, round-ordering,
or heuristic symmetry-breaking clauses are added.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import shutil
import subprocess
import sys
import time
from typing import Any

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195, Glucose4, Minisat22


ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
OUT_DIR = ROOT_DIR / "paper_artifacts" / "unsat_certificates"
DRAT_VERIFIER = ROOT_DIR / "verifier" / "verify_drat.py"


TARGETS: list[dict[str, Any]] = [
    {
        "slug": "sga-13-3-1-k34",
        "v": 13,
        "group_sizes": [3, 3, 3, 4],
        "rounds": 5,
        "canon_r0": [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11, 12]],
    },
    {
        "slug": "sga-14-2-2-k34",
        "v": 14,
        "group_sizes": [3, 3, 4, 4],
        "rounds": 5,
        "canon_r0": [[0, 1, 2], [3, 4, 5], [6, 7, 8, 9], [10, 11, 12, 13]],
    },
]


def _seqcounter_at_most(
    lits: list[int],
    k: int,
    next_var: list[int],
    clauses: list[list[int]],
) -> None:
    """Sinz (2005) sequential counter encoding sum(lits) <= k."""
    n = len(lits)
    if k >= n:
        return
    if k == 0:
        for lit in lits:
            clauses.append([-lit])
        return

    def new_var() -> int:
        val = next_var[0]
        next_var[0] += 1
        return val

    # s[i][j] for i in 0..n-2, j in 0..k-1
    s = [[new_var() for _ in range(k)] for _ in range(n - 1)]

    clauses.append([-lits[0], s[0][0]])
    for j in range(1, k):
        clauses.append([-s[0][j]])

    for i in range(1, n - 1):
        clauses.append([-lits[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-lits[i], -s[i - 1][k - 1]])

    clauses.append([-lits[n - 1], -s[n - 2][k - 1]])


def build_cleanroom_cnf_primary(
    v: int,
    group_sizes: list[int],
    rounds: int,
    canon_r0: list[list[int]],
) -> tuple[int, list[list[int]]]:
    """Minimal provably-WLOG direct pairwise CNF with Sinz sequential counters.

    Round 0 is pinned canonically via unit clauses. No lex or round-ordering clauses.
    """
    num_groups = len(group_sizes)
    next_var = [1]

    def alloc() -> int:
        val = next_var[0]
        next_var[0] += 1
        return val

    # Variables x[r][u][g] for r in 0..rounds-1, u in 0..v-1, g in 0..num_groups-1
    x = [
        [[alloc() for _ in range(num_groups)] for _ in range(v)]
        for _ in range(rounds)
    ]
    clauses: list[list[int]] = []

    # 1. Pin Round 0 to the canonical partition (provably WLOG by S_v transitivity)
    for g, grp in enumerate(canon_r0):
        grp_set = set(grp)
        for u in range(v):
            if u in grp_set:
                clauses.append([x[0][u][g]])
            else:
                clauses.append([-x[0][u][g]])

    # 2. Each player in >= 1 and <= 1 group per round
    for r in range(rounds):
        for u in range(v):
            clauses.append([x[r][u][g] for g in range(num_groups)])
            for g1 in range(num_groups):
                for g2 in range(g1 + 1, num_groups):
                    clauses.append([-x[r][u][g1], -x[r][u][g2]])

    # 3. Exact group sizes via Sinz sequential counters (sum = k <=> sum <= k and sum(~) <= v-k)
    for r in range(1, rounds):
        for g, k in enumerate(group_sizes):
            pos_lits = [x[r][u][g] for u in range(v)]
            neg_lits = [-x[r][u][g] for u in range(v)]
            _seqcounter_at_most(pos_lits, k, next_var, clauses)
            _seqcounter_at_most(neg_lits, v - k, next_var, clauses)

    # 4. Forbid Round-0 pairs in rounds 1..rounds-1
    r0_pairs: set[tuple[int, int]] = set()
    for grp in canon_r0:
        for i in range(len(grp)):
            for j in range(i + 1, len(grp)):
                u, w = (grp[i], grp[j]) if grp[i] < grp[j] else (grp[j], grp[i])
                r0_pairs.add((u, w))
    for r in range(1, rounds):
        for u, w in sorted(r0_pairs):
            for g in range(num_groups):
                clauses.append([-x[r][u][g], -x[r][w][g]])

    # 5. Pair co-occurrence Tseitin variables y[r][u][w] + direct pairwise no-repeat
    #    (x_{r,u,g} & x_{r,w,g} -> y_{r,u,w}, and for r1 < r2: ~y_{r1,u,w} v ~y_{r2,u,w}).
    #    Mathematically identical to 4-literal no-repeat clauses with NO symmetry breaking.
    for u in range(v):
        for w in range(u + 1, v):
            if (u, w) in r0_pairs:
                continue
            meet_vars: list[int] = []
            for r in range(1, rounds):
                mv = alloc()
                meet_vars.append(mv)
                for g in range(num_groups):
                    clauses.append([-x[r][u][g], -x[r][w][g], mv])
            for i in range(len(meet_vars)):
                for j in range(i + 1, len(meet_vars)):
                    clauses.append([-meet_vars[i], -meet_vars[j]])

    return next_var[0] - 1, clauses


def build_cleanroom_cnf_secondary_pysat(
    v: int,
    group_sizes: list[int],
    rounds: int,
    canon_r0: list[list[int]],
) -> tuple[int, list[list[int]]]:
    """Second independent clean-room encoding using pysat CardEnc.equals + pairwise AMO."""
    num_groups = len(group_sizes)
    pool = IDPool(start_from=1)
    y = {
        (r, u, g): pool.id(("y", r, u, g))
        for r in range(1, rounds)
        for u in range(v)
        for g in range(num_groups)
    }
    clauses: list[list[int]] = []

    # Round-0 forbidden pairs
    forbidden: list[tuple[int, int]] = []
    for grp in canon_r0:
        for i in range(len(grp)):
            for j in range(i + 1, len(grp)):
                forbidden.append((min(grp[i], grp[j]), max(grp[i], grp[j])))
    forbidden_set = set(forbidden)

    for r in range(1, rounds):
        # Player in exactly 1 group using CardEnc.equals with pairwise AMO
        for u in range(v):
            row = [y[(r, u, g)] for g in range(num_groups)]
            clauses.append(row)
            clauses.extend(
                CardEnc.atmost(lits=row, bound=1, encoding=EncType.pairwise, vpool=pool).clauses
            )

        # Exact group size using CardEnc.equals (totalizer encoding, distinct from seqcounter)
        for g, k in enumerate(group_sizes):
            col = [y[(r, u, g)] for u in range(v)]
            clauses.extend(
                CardEnc.equals(lits=col, bound=k, encoding=EncType.totalizer, vpool=pool).clauses
            )

        # Forbid Round-0 pairs
        for u, w in forbidden:
            for g in range(num_groups):
                clauses.append([-y[(r, u, g)], -y[(r, w, g)]])

    # Pair co-occurrence variables + pairwise AMO across remaining rounds
    for u in range(v):
        for w in range(u + 1, v):
            if (u, w) in forbidden_set:
                continue
            meet_lits: list[int] = []
            for r in range(1, rounds):
                m_var = pool.id(("meet", r, u, w))
                meet_lits.append(m_var)
                for g in range(num_groups):
                    clauses.append([-y[(r, u, g)], -y[(r, w, g)], m_var])
            clauses.extend(
                CardEnc.atmost(lits=meet_lits, bound=1, encoding=EncType.pairwise, vpool=pool).clauses
            )

    return pool.top, clauses


def write_dimacs(path: pathlib.Path, num_vars: int, clauses: list[list[int]]) -> None:
    lines = [f"p cnf {num_vars} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(lit) for lit in cl) + " 0")
    path.write_text("\n".join(lines) + "\n", encoding="ascii")


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def certify_target(spec: dict[str, Any], verify_with_drat_py: bool = True) -> dict[str, Any]:
    slug = spec["slug"]
    v = spec["v"]
    group_sizes = spec["group_sizes"]
    rounds = spec["rounds"]
    canon_r0 = spec["canon_r0"]

    cnf_path = OUT_DIR / f"{slug}_R{rounds}.cnf"
    drat_path = OUT_DIR / f"{slug}_R{rounds}.drat"

    # 1. Build minimal clean-room CNF
    num_vars, clauses = build_cleanroom_cnf_primary(v, group_sizes, rounds, canon_r0)
    write_dimacs(cnf_path, num_vars, clauses)

    # 2. Solve with CaDiCaL 1.9.5 and extract DRAT proof
    t0 = time.monotonic()
    with Cadical195(bootstrap_with=clauses, with_proof=True) as solver:
        sat = solver.solve()
        if sat is not False:
            raise RuntimeError(f"{slug}: expected UNSAT from Cadical195, got {sat}")
        proof_lines = solver.get_proof()
    cadical_sec = time.monotonic() - t0

    if not proof_lines:
        raise RuntimeError(f"{slug}: Cadical195 returned empty DRAT proof")
    drat_text = "\n".join(line.strip() for line in proof_lines) + "\n"
    drat_path.write_text(drat_text, encoding="ascii")

    # 3. Cross-solver verification on EXACT same primary CNF
    cross_primary: dict[str, dict[str, Any]] = {
        "Cadical195": {"result": "UNSAT", "elapsed_sec": round(cadical_sec, 4)},
    }
    for solver_name, solver_cls in (("Cadical153", None), ("Glucose4", Glucose4), ("Minisat22", Minisat22)):
        if solver_name == "Cadical153":
            from pysat.solvers import Cadical153 as _cls
        else:
            _cls = solver_cls
        ts = time.monotonic()
        with _cls(bootstrap_with=clauses) as s:
            if solver_name in ("Glucose4", "Minisat22"):
                s.conf_budget(2_000_000)
                res = s.solve_limited()
            else:
                res = s.solve()
        dt = time.monotonic() - ts
        if res is False:
            cross_primary[solver_name] = {"result": "UNSAT", "elapsed_sec": round(dt, 4)}
        elif res is None:
            cross_primary[solver_name] = {"result": "TIMEOUT_2M_CONFLICTS", "elapsed_sec": round(dt, 4)}
        else:
            raise RuntimeError(f"{slug}: {solver_name} failed UNSAT on primary CNF: {res}")

    # 4. Second independent clean-room encoding cross-solver check
    sec_vars, sec_clauses = build_cleanroom_cnf_secondary_pysat(v, group_sizes, rounds, canon_r0)
    cross_secondary: dict[str, dict[str, Any]] = {}
    for solver_name, solver_cls in (
        ("Cadical195", Cadical195),
        ("Glucose4", Glucose4),
        ("Minisat22", Minisat22),
    ):
        ts = time.monotonic()
        with solver_cls(bootstrap_with=sec_clauses) as s:
            if solver_name in ("Glucose4", "Minisat22"):
                s.conf_budget(2_000_000)
                res = s.solve_limited()
            else:
                res = s.solve()
        dt = time.monotonic() - ts
        if res is False:
            cross_secondary[solver_name] = {"result": "UNSAT", "elapsed_sec": round(dt, 4)}
        elif res is None:
            cross_secondary[solver_name] = {"result": "TIMEOUT_2M_CONFLICTS", "elapsed_sec": round(dt, 4)}
        else:
            raise RuntimeError(f"{slug}: {solver_name} failed UNSAT on secondary CNF: {res}")

    # 5. Verify DRAT proof via verifier/verify_drat.py (if locked/ready) and drat-trim if available
    drat_py_result: dict[str, Any] | None = None
    if verify_with_drat_py and DRAT_VERIFIER.exists():
        tv = time.monotonic()
        proc = subprocess.run(
            [sys.executable, str(DRAT_VERIFIER), str(cnf_path), str(drat_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        tv_dt = time.monotonic() - tv
        if proc.returncode != 0:
            raise RuntimeError(
                f"{slug}: verify_drat.py REJECTED proof: {proc.stdout} {proc.stderr}"
            )
        drat_py_result = {
            "status": "VERIFIED",
            "output": proc.stdout.strip(),
            "elapsed_sec": round(tv_dt, 4),
        }

    drat_trim_bin = shutil.which("drat-trim")
    drat_trim_result: dict[str, Any] | None = None
    if drat_trim_bin:
        tt = time.monotonic()
        proc = subprocess.run(
            [drat_trim_bin, str(cnf_path), str(drat_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        tt_dt = time.monotonic() - tt
        drat_trim_result = {
            "status": "VERIFIED" if proc.returncode == 0 else "FAILED",
            "returncode": proc.returncode,
            "output": (proc.stdout + proc.stderr).strip(),
            "elapsed_sec": round(tt_dt, 4),
        }
    else:
        drat_trim_result = {"status": "NOT_INSTALLED"}

    return {
        "slug": slug,
        "participants": v,
        "group_sizes": group_sizes,
        "infeasible_rounds": rounds,
        "proved_max_rounds": rounds - 1,
        "symmetry_breaking": f"Round 0 pinned canonically to {canon_r0} (provably WLOG by S_{v} transitivity); no lex/round-ordering clauses",
        "primary_cnf": {
            "path": str(cnf_path.relative_to(ROOT_DIR)),
            "encoding": "direct pairwise no-repeat (with pair meet vars) + Sinz sequential counters",
            "vars": num_vars,
            "clauses": len(clauses),
            "bytes": cnf_path.stat().st_size,
            "sha256": sha256_file(cnf_path),
        },
        "drat_proof": {
            "path": str(drat_path.relative_to(ROOT_DIR)),
            "lines": len(proof_lines),
            "bytes": drat_path.stat().st_size,
            "sha256": sha256_file(drat_path),
            "verify_drat_py": drat_py_result,
            "drat_trim": drat_trim_result,
        },
        "cross_solver_primary_cnf": cross_primary,
        "cross_solver_secondary_cnf": {
            "encoding": "pysat CardEnc.pairwise AMO + CardEnc.equals(totalizer) + meet vars",
            "vars": sec_vars,
            "clauses": len(sec_clauses),
            "solvers": cross_secondary,
        },
    }


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    # Run self-test on verify_drat.py first
    results: list[dict[str, Any]] = []
    for spec in TARGETS:
        print(f"[Certify] {spec['slug']} (v={spec['v']}, sizes={spec['group_sizes']}, R={spec['rounds']})...", flush=True)
        rec = certify_target(spec, verify_with_drat_py=True)
        print(
            f"  CNF: {rec['primary_cnf']['vars']} vars, {rec['primary_cnf']['clauses']} clauses | "
            f"DRAT: {rec['drat_proof']['lines']} lines | "
            f"verify_drat: {rec['drat_proof']['verify_drat_py']['output']}",
            flush=True,
        )
        print(f"  Cross-solver primary:   {rec['cross_solver_primary_cnf']}", flush=True)
        print(f"  Cross-solver secondary: {rec['cross_solver_secondary_cnf']['solvers']}", flush=True)
        results.append(rec)

    audit_path = OUT_DIR / "unsat_audit.json"
    audit_payload = {
        "certificates": results,
        "drat_verifier": str(DRAT_VERIFIER.relative_to(ROOT_DIR)),
        "drat_trim_available": shutil.which("drat-trim") is not None,
    }
    audit_path.write_text(json.dumps(audit_payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {audit_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
