#!/usr/bin/env python3
"""Standalone pure-stdlib DRAT proof verifier supporting RUP, RAT, and deletions.

Verifies that every added clause in a DIMACS CNF + ASCII DRAT proof is either
a Reverse Unit Propagation (RUP) step or a Resolution Asymmetric Tautology (RAT)
step on its first literal, handles clause deletion lines ('d ...'), and checks
that the proof derives the empty clause ('0').

No third-party dependencies. Pure Python 3 standard library only.
"""

from __future__ import annotations

import argparse
import pathlib
import sys
import tempfile
import time
from collections import defaultdict


def _normalize_clause(raw_lits: list[int]) -> tuple[tuple[int, ...], bool]:
    """Deduplicate literals while preserving the first literal (RAT pivot).

    Returns (clause_tuple, is_tautology).
    """
    seen: set[int] = set()
    out: list[int] = []
    for lit in raw_lits:
        if -lit in seen:
            return (), True
        if lit not in seen:
            seen.add(lit)
            out.append(lit)
    return tuple(out), False


def parse_dimacs_cnf(path: pathlib.Path) -> tuple[int, list[tuple[int, ...]]]:
    """Parse a DIMACS CNF file into (num_vars, clauses)."""
    num_vars = 0
    clauses: list[tuple[int, ...]] = []
    cur: list[int] = []
    with path.open("r", encoding="ascii") as fh:
        for line in fh:
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            if s.startswith("p"):
                parts = s.split()
                if len(parts) < 4 or parts[1] != "cnf":
                    raise ValueError(f"Invalid DIMACS header: {s!r}")
                num_vars = int(parts[2])
                continue
            for tok in s.split():
                lit = int(tok)
                if lit == 0:
                    clauses.append(tuple(cur))
                    cur = []
                else:
                    if abs(lit) > num_vars:
                        num_vars = abs(lit)
                    cur.append(lit)
    if cur:
        raise ValueError(f"Unterminated clause at end of CNF: {cur}")
    return num_vars, clauses


def parse_drat_proof(path: pathlib.Path) -> list[tuple[bool, tuple[int, ...]]]:
    """Parse an ASCII DRAT proof into a list of (is_deletion, raw_literals)."""
    steps: list[tuple[bool, tuple[int, ...]]] = []
    with path.open("r", encoding="ascii") as fh:
        for line_no, line in enumerate(fh, start=1):
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            is_del = False
            if s.startswith("d"):
                is_del = True
                s = s[1:].strip()
                if not s:
                    raise ValueError(f"DRAT line {line_no}: empty deletion line")
            parts = s.split()
            lits: list[int] = []
            for tok in parts:
                val = int(tok)
                if val == 0:
                    steps.append((is_del, tuple(lits)))
                    lits = []
                else:
                    lits.append(val)
            if lits:
                raise ValueError(f"DRAT line {line_no}: missing terminating 0")
    return steps


class DratFormula:
    """Active CNF database with 2-watched-literal unit propagation."""

    def __init__(self, num_vars: int) -> None:
        self.num_vars = num_vars
        self.clauses: list[tuple[int, ...]] = []
        self.alive: list[bool] = []
        self.watches: dict[int, list[int]] = defaultdict(list)
        # Map literal -> active clause IDs containing literal (for RAT checks).
        self.occ: dict[int, list[int]] = defaultdict(list)
        self.occ_dead_count = 0
        self.active_count = 0
        self.canon_to_cids: dict[frozenset[int], list[int]] = defaultdict(list)
        self.unit_counts: dict[int, int] = defaultdict(int)
        self.has_empty_clause = False

        # Assignment array: 0 = unassigned, 1 = True, -1 = False (indexed by var)
        self.assign: list[int] = [0] * (num_vars + 1)
        self.trail: list[int] = []

    def _ensure_var(self, var: int) -> None:
        if var > self.num_vars:
            self.assign.extend([0] * (var - self.num_vars))
            self.num_vars = var

    def _val(self, lit: int) -> int:
        v = self.assign[abs(lit)]
        return v if lit > 0 else -v

    def _enqueue(self, lit: int) -> bool:
        var = abs(lit)
        cur = self.assign[var]
        target = 1 if lit > 0 else -1
        if cur == target:
            return True
        if cur == -target:
            return False
        self.assign[var] = target
        self.trail.append(lit)
        return True

    def _undo_to(self, mark: int) -> None:
        trail = self.trail
        assign = self.assign
        while len(trail) > mark:
            lit = trail.pop()
            assign[abs(lit)] = 0

    def add_clause(self, raw_lits: tuple[int, ...] | list[int]) -> None:
        clause, is_taut = _normalize_clause(list(raw_lits))
        if is_taut:
            return
        for lit in clause:
            self._ensure_var(abs(lit))
        cid = len(self.clauses)
        self.clauses.append(clause)
        self.alive.append(True)
        self.active_count += 1
        key = frozenset(clause)
        self.canon_to_cids[key].append(cid)

        if len(clause) == 0:
            self.has_empty_clause = True
        elif len(clause) == 1:
            self.unit_counts[clause[0]] += 1
            self.occ[clause[0]].append(cid)
        else:
            self.watches[clause[0]].append(cid)
            self.watches[clause[1]].append(cid)
            for lit in clause:
                self.occ[lit].append(cid)

    def delete_clause(self, raw_lits: tuple[int, ...] | list[int]) -> bool:
        clause, is_taut = _normalize_clause(list(raw_lits))
        if is_taut:
            return False
        key = frozenset(clause)
        cids = self.canon_to_cids.get(key)
        if not cids:
            return False
        cid = cids.pop()
        if not cids:
            del self.canon_to_cids[key]
        if self.alive[cid]:
            self.alive[cid] = False
            self.active_count -= 1
            if len(clause) == 1:
                u = clause[0]
                cnt = self.unit_counts.get(u, 0) - 1
                if cnt <= 0:
                    self.unit_counts.pop(u, None)
                else:
                    self.unit_counts[u] = cnt
                self.occ_dead_count += 1
            elif len(clause) >= 2:
                self.occ_dead_count += len(clause)
            # Periodically prune dead occurrences if dead ratio gets high.
            if self.occ_dead_count > 100000 and self.occ_dead_count > 3 * (self.active_count + 1):
                self._compact_occ()
        return True

    def _compact_occ(self) -> None:
        alive = self.alive
        new_occ: dict[int, list[int]] = defaultdict(list)
        for lit, lst in self.occ.items():
            kept = [cid for cid in lst if alive[cid]]
            if kept:
                new_occ[lit] = kept
        self.occ = new_occ
        self.occ_dead_count = 0

    def _propagate(self, qhead: int) -> tuple[bool, int]:
        """Run 2-watched-literal unit propagation from trail[qhead:].

        Returns (ok, new_qhead). ok=False indicates conflict.
        """
        trail = self.trail
        assign = self.assign
        clauses = self.clauses
        alive = self.alive
        watches = self.watches

        while qhead < len(trail):
            p = trail[qhead]
            qhead += 1
            false_lit = -p
            wlist = watches.get(false_lit)
            if not wlist:
                continue

            i = 0
            n = len(wlist)
            while i < n:
                cid = wlist[i]
                if not alive[cid]:
                    n -= 1
                    wlist[i] = wlist[n]
                    wlist.pop()
                    continue

                cl = clauses[cid]
                if cl[0] == false_lit:
                    # Swap so cl[1] is the false watched literal (keep original in self.clauses?
                    # Wait: RAT pivot is only needed at clause addition time, never after.)
                    # Do NOT mutate self.clauses[cid] in place blindly? Safe since canon_to_cids
                    # uses frozenset and we never need order of stored clauses again!
                    c0, c1 = cl[1], cl[0]
                    if len(cl) == 2:
                        cl = (c0, c1)
                    else:
                        cl = (c0, c1) + cl[2:]
                    clauses[cid] = cl
                else:
                    c0 = cl[0]

                # Check if other watch c0 is already satisfied
                v0 = assign[abs(c0)]
                if (c0 > 0 and v0 == 1) or (c0 < 0 and v0 == -1):
                    i += 1
                    continue

                # Try to find a replacement watch in cl[2:]
                found_idx = -1
                cl_len = len(cl)
                for k in range(2, cl_len):
                    lit_k = cl[k]
                    vk = assign[abs(lit_k)]
                    if vk == 0 or (lit_k > 0 and vk == 1) or (lit_k < 0 and vk == -1):
                        found_idx = k
                        break

                if found_idx != -1:
                    rep = cl[found_idx]
                    lst = list(cl)
                    lst[1], lst[found_idx] = rep, false_lit
                    clauses[cid] = tuple(lst)
                    watches[rep].append(cid)
                    n -= 1
                    wlist[i] = wlist[n]
                    wlist.pop()
                    continue

                # No replacement: c0 must be unit or conflicting
                if v0 == 0:
                    assign[abs(c0)] = 1 if c0 > 0 else -1
                    trail.append(c0)
                    i += 1
                else:
                    # Conflict!
                    return False, qhead

        return True, qhead

    def _enqueue_units(self) -> bool:
        alive_units: list[int] = []
        # Check all alive unit clauses cleanly
        for cid, cl in enumerate(self.clauses):
            if self.alive[cid] and len(cl) == 1:
                alive_units.append(cl[0])
        for u in alive_units:
            if not self._enqueue(u):
                return False
        return True

    def check_rup_or_rat(self, raw_lits: tuple[int, ...] | list[int]) -> tuple[bool, str]:
        """Return (is_valid, method) where method in {'TAUT', 'EMPTY_DIRECT', 'RUP', 'RAT', 'FAIL'}."""
        if self.has_empty_clause:
            return True, "EMPTY_DIRECT"

        clause, is_taut = _normalize_clause(list(raw_lits))
        if is_taut:
            return True, "TAUT"

        for lit in clause:
            self._ensure_var(abs(lit))

        mark0 = len(self.trail)
        try:
            # Propagate existing alive unit clauses
            # (Maintain exactness even after unit deletions by scanning unit clauses?
            # Faster: keep active_units list/count; we'll check self.units lazily below.)
            for u in self.unit_counts:
                if not self._enqueue(u):
                    return True, "RUP"

            # Assume negation of every literal in clause
            for lit in clause:
                if not self._enqueue(-lit):
                    # Negating lit conflicted with existing unit or another lit
                    return True, "RUP"

            ok, qhead_after_c = self._propagate(mark0)
            if not ok:
                return True, "RUP"

            # Empty clause must be RUP (cannot be RAT)
            if len(clause) == 0:
                return False, "FAIL"

            # Try RAT on the first literal (pivot)
            pivot = clause[0]
            neg_pivot = -pivot
            mark_c = len(self.trail)
            occ_list = self.occ.get(neg_pivot, ())
            alive = self.alive
            clauses = self.clauses
            assign = self.assign

            for cid in occ_list:
                if not alive[cid]:
                    continue
                d_cl = clauses[cid]
                # Check F |-_1 C u (D \ {-pivot}) by extending ~C trail with ~(D \ {-pivot})
                # If any literal q in D \ {-pivot} is already TRUE under ~C propagation,
                # then setting ~q conflicts immediately -> tautological / subsumed resolvent.
                subsumed_or_conflict = False
                for q in d_cl:
                    if q == neg_pivot:
                        continue
                    vq = assign[abs(q)]
                    q_val = vq if q > 0 else -vq
                    if q_val == 1:
                        # q is already true under UP(F, ~C), so ~q immediately conflicts
                        subsumed_or_conflict = True
                        break
                    if q_val == 0:
                        assign[abs(-q)] = 1 if (-q) > 0 else -1
                        self.trail.append(-q)
                if not subsumed_or_conflict:
                    ok_r, _ = self._propagate(qhead_after_c)
                    subsumed_or_conflict = not ok_r

                self._undo_to(mark_c)
                if not subsumed_or_conflict:
                    return False, "FAIL"

            return True, "RAT"
        finally:
            self._undo_to(mark0)


def verify_drat(cnf_path: pathlib.Path, drat_path: pathlib.Path) -> dict[str, object]:
    """Verify that drat_path is a valid DRAT refutation of cnf_path."""
    t0 = time.monotonic()
    num_vars, init_clauses = parse_dimacs_cnf(cnf_path)
    steps = parse_drat_proof(drat_path)

    formula = DratFormula(num_vars)
    for cl in init_clauses:
        formula.add_clause(cl)

    rup_count = 0
    rat_count = 0
    taut_count = 0
    del_count = 0
    del_ignored = 0
    derived_empty = formula.has_empty_clause

    for step_idx, (is_del, raw_lits) in enumerate(steps, start=1):
        if is_del:
            del_count += 1
            if not formula.delete_clause(raw_lits):
                del_ignored += 1
            continue

        ok, method = formula.check_rup_or_rat(raw_lits)
        if not ok:
            raise ValueError(
                f"Invalid DRAT step #{step_idx}: clause {list(raw_lits)} 0 is neither RUP nor RAT"
            )
        if method == "RUP":
            rup_count += 1
        elif method == "RAT":
            rat_count += 1
        elif method == "TAUT":
            taut_count += 1

        formula.add_clause(raw_lits)
        if len(raw_lits) == 0:
            derived_empty = True
            break

    if not derived_empty:
        raise ValueError("Truncated DRAT proof: empty clause '0' was never derived")

    elapsed = time.monotonic() - t0
    return {
        "valid": True,
        "cnf_vars": num_vars,
        "cnf_clauses": len(init_clauses),
        "drat_steps": len(steps),
        "rup_additions": rup_count,
        "rat_additions": rat_count,
        "taut_additions": taut_count,
        "deletions": del_count,
        "deletions_ignored": del_ignored,
        "derived_empty_clause": True,
        "elapsed_sec": round(elapsed, 4),
    }


def run_self_test() -> None:
    """Self-test covering valid RUP+RAT+deletion, bad clause, and truncated proof."""
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = pathlib.Path(tmpdir)

        # (a) Valid UNSAT CNF with a deletion step and pure RUP steps:
        # PHP(2,1) / simple 2-var UNSAT: (1 v 2), (1 v -2), (-1 v 2), (-1 v -2)
        cnf_a = tmp / "valid.cnf"
        cnf_a.write_text(
            "p cnf 2 4\n"
            "1 2 0\n"
            "1 -2 0\n"
            "-1 2 0\n"
            "-1 -2 0\n",
            encoding="ascii",
        )
        drat_a = tmp / "valid.drat"
        drat_a.write_text(
            "1 0\n"
            "d 1 2 0\n"
            "d 1 -2 0\n"
            "0\n",
            encoding="ascii",
        )
        res_a = verify_drat(cnf_a, drat_a)
        assert res_a["valid"] and res_a["rup_additions"] == 2 and res_a["deletions"] == 2

        # (a2) Valid RAT steps (both fresh pivot and non-trivial UP-dependent RAT)
        f = DratFormula(3)
        f.add_clause((1, 2))
        f.add_clause((-1, -2))
        # Pivot 3 appears nowhere negated: (3, 1) is NOT RUP, IS RAT
        ok_r, m_r = f.check_rup_or_rat((3, 1))
        assert ok_r and m_r == "RAT", f"Expected RAT, got {(ok_r, m_r)}"
        # Non-trivial RAT with -3 present in F, requiring UP of ~C:
        # F = (1 v 2) & (-1 v -2) & (-3 v 1) & (-3 v -2).
        # For C = (3, -1): ~C = {-3, 1}, UP derives -2 from (-1, -2).
        # {-3, 1, -2} satisfies F, so C is NOT RUP.
        # Resolvent with (-3, 1) contains 1 (true under ~C);
        # resolvent with (-3, -2) contains -2 (true under UP(F, ~C)).
        f.add_clause((-3, 1))
        f.add_clause((-3, -2))
        ok_r2, m_r2 = f.check_rup_or_rat((3, -1))
        assert ok_r2 and m_r2 == "RAT", f"Expected non-trivial RAT, got {(ok_r2, m_r2)}"
        # Invalid clause (1,) is neither RUP nor RAT on F:
        ok_bad, _ = f.check_rup_or_rat((1,))
        assert not ok_bad, "Expected (1,) to be rejected"

        # (b) Corrupted / invalid clause addition rejected
        cnf_b = tmp / "corrupt.cnf"
        cnf_b.write_text(
            "p cnf 2 2\n"
            "1 2 0\n"
            "-1 -2 0\n",
            encoding="ascii",
        )
        drat_b = tmp / "corrupt.drat"
        drat_b.write_text(
            "1 0\n"
            "0\n",
            encoding="ascii",
        )
        try:
            verify_drat(cnf_b, drat_b)
        except ValueError as exc:
            assert "Invalid DRAT step" in str(exc)
        else:
            raise AssertionError("Corrupted DRAT proof was incorrectly accepted")

        # (c) Truncated proof missing empty clause rejected
        drat_c = tmp / "truncated.drat"
        drat_c.write_text("1 0\n", encoding="ascii")
        try:
            verify_drat(cnf_a, drat_c)
        except ValueError as exc:
            assert "empty clause" in str(exc)
        else:
            raise AssertionError("Truncated DRAT proof was incorrectly accepted")

    print("SELF-TEST PASS: valid RUP+deletion, non-trivial RAT, corrupted clause rejection, and truncated proof rejection all verified.")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Standalone pure-stdlib DRAT proof verifier (RUP + RAT + deletions)"
    )
    parser.add_argument("cnf", nargs="?", help="Input DIMACS CNF file")
    parser.add_argument("drat", nargs="?", help="Input ASCII DRAT proof file")
    parser.add_argument("--self-test", action="store_true", help="Run built-in verification tests")
    args = parser.parse_args(argv)

    if args.self_test:
        run_self_test()
        return 0

    if not args.cnf or not args.drat:
        parser.error("Provide <formula.cnf> <proof.drat> or --self-test")

    cnf_path = pathlib.Path(args.cnf)
    drat_path = pathlib.Path(args.drat)
    try:
        stats = verify_drat(cnf_path, drat_path)
    except ValueError as exc:
        print(f"REJECTED: {exc}", file=sys.stderr)
        return 1

    print(
        f"VERIFIED {drat_path.name}: vars={stats['cnf_vars']} clauses={stats['cnf_clauses']} "
        f"steps={stats['drat_steps']} (RUP={stats['rup_additions']}, RAT={stats['rat_additions']}, "
        f"TAUT={stats['taut_additions']}, DEL={stats['deletions']}, DEL_IGNORED={stats['deletions_ignored']}) "
        f"in {stats['elapsed_sec']:.3f}s"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
