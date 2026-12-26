#!/usr/bin/env python3
"""Finite-group Cayley action engine and GF(q) punctured RTD(k, q) generator."""

from __future__ import annotations

import itertools
import math
import random
import time
from collections import Counter
from typing import Any

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical195


# ---------------------------------------------------------------------------
# Finite Field GF(q) arithmetic for q in {5, 7, 8, 9, 11}
# ---------------------------------------------------------------------------

class GaloisField:
    """Exact finite field GF(q) for prime and prime-power orders."""

    def __init__(self, q: int) -> None:
        self.q = q
        if q in (2, 3, 5, 7, 11, 13):
            self.mode = "prime"
            self.elements = list(range(q))
        elif q == 8:
            # GF(2^3) modulo x^3 + x + 1 (0b1011 = 11)
            self.mode = "gf8"
            self.elements = list(range(8))
        elif q == 9:
            # GF(3^2) modulo x^2 + 1 over GF(3); element idx = c0 + 3*c1
            self.mode = "gf9"
            self.elements = list(range(9))
        else:
            raise ValueError(f"Unsupported GF(q) order: {q}")

        self._add = [[0] * q for _ in range(q)]
        self._mul = [[0] * q for _ in range(q)]
        self._build_tables()

    def _build_tables(self) -> None:
        q = self.q
        if self.mode == "prime":
            for a in range(q):
                for b in range(q):
                    self._add[a][b] = (a + b) % q
                    self._mul[a][b] = (a * b) % q
        elif self.mode == "gf8":
            for a in range(8):
                for b in range(8):
                    self._add[a][b] = a ^ b
                    prod = 0
                    x, y = a, b
                    for _ in range(3):
                        if y & 1:
                            prod ^= x
                        carry = x & 4
                        x = (x << 1) & 7
                        if carry:
                            x ^= 0b011  # x^3 = x + 1
                        y >>= 1
                    self._mul[a][b] = prod
        elif self.mode == "gf9":
            # (a0 + a1*i) + (b0 + b1*i), i^2 = -1 = 2 (mod 3)
            for a in range(9):
                a0, a1 = a % 3, a // 3
                for b in range(9):
                    b0, b1 = b % 3, b // 3
                    s0 = (a0 + b0) % 3
                    s1 = (a1 + b1) % 3
                    self._add[a][b] = s0 + 3 * s1
                    # (a0 + a1*i)(b0 + b1*i) = (a0*b0 - a1*b1) + (a0*b1 + a1*b0)*i
                    p0 = (a0 * b0 - a1 * b1) % 3
                    p1 = (a0 * b1 + a1 * b0) % 3
                    self._mul[a][b] = p0 + 3 * p1

    def add(self, a: int, b: int) -> int:
        return self._add[a][b]

    def mul(self, a: int, b: int) -> int:
        return self._mul[a][b]


def generate_rtd(q: int, k: int) -> list[list[list[int]]]:
    """Construct exact RTD(k, q): q rounds of q blocks of size k on k*q points."""
    if k < 2 or k > q:
        raise ValueError(f"RTD(k, q) requires 2 <= k <= q, got k={k}, q={q}")
    gf = GaloisField(q)
    rounds: list[list[list[int]]] = []
    for s in range(q):
        rnd: list[list[int]] = []
        for b in range(q):
            block = [c * q + gf.add(b, gf.mul(s, c)) for c in range(k)]
            rnd.append(block)
        rounds.append(rnd)
    return rounds


def generate_punctured_rtd(
    q: int,
    k: int,
    participants: int,
    group_sizes: list[int],
    max_variants: int = 64,
    seed: int = 42,
) -> list[list[list[list[int]]]]:
    """Generate up to max_variants distinct q-round schedules via punctured RTD(k, q)."""
    del_count = k * q - participants
    if del_count < 0 or del_count > q or len(group_sizes) != q:
        return []
    expected_sizes = sorted([k - 1] * del_count + [k] * (q - del_count))
    if sorted(group_sizes) != expected_sizes:
        return []

    base_rtd = generate_rtd(q, k)
    gf = GaloisField(q)
    rng = random.Random(seed + 1000 * q + 17 * k + participants)

    # Candidate point deletion sets:
    # Any subset D of size del_count inside a single column hits every block at most once.
    # For del_count == 0, there is the unpunctured uniform RTD(k, q) plus affine relabelings.
    # Also apply GF(q) affine row maps y -> a*y + b (a != 0) per column or globally
    # to yield structurally diverse labelings for downstream SAT/LNS.
    variants: list[list[list[list[int]]]] = []
    seen_sigs: set[tuple[tuple[tuple[int, ...], ...], ...]] = set()

    if del_count == 0:
        # Unpunctured RTD(k, q)
        col_perms = [list(range(k))]
        if k <= 5:
            all_perms = list(itertools.permutations(range(k)))
            rng.shuffle(all_perms)
            col_perms.extend(list(p) for p in all_perms[: min(16, len(all_perms))])
        affine_pairs = [(1, 0)] + [
            (a, b) for a in range(1, q) for b in range(q) if not (a == 1 and b == 0)
        ]
        rng.shuffle(affine_pairs[1:])

        for cperm in col_perms:
            for a, b in affine_pairs:
                if len(variants) >= max_variants:
                    break
                # Apply affine map y -> a*y + b within each column and permute columns
                remap: dict[int, int] = {}
                for old_c in range(k):
                    new_c = cperm[old_c]
                    for y in range(q):
                        new_y = gf.add(gf.mul(a, y), b)
                        remap[old_c * q + y] = new_c * q + new_y
                sched = [
                    [sorted(remap[pt] for pt in grp) for grp in rnd]
                    for rnd in base_rtd
                ]
                sched_sorted = [sorted(rnd, key=lambda g: (len(g), g[0])) for rnd in sched]
                sig = tuple(tuple(tuple(g) for g in rnd) for rnd in sched_sorted)
                if sig not in seen_sigs:
                    seen_sigs.add(sig)
                    variants.append(sched_sorted)
            if len(variants) >= max_variants:
                break
        return variants

    # del_count > 0: choose deletion sets from a single column (or multiple columns if compatible)
    all_subsets = list(itertools.combinations(range(q), del_count))
    rng.shuffle(all_subsets)
    cols_to_try = list(range(k))
    rng.shuffle(cols_to_try)

    # First pass: single-column deletions (guaranteed valid for any 0 < del_count <= q)
    for col in cols_to_try:
        for subset in all_subsets:
            if len(variants) >= max_variants:
                break
            deleted = {col * q + y for y in subset}
            kept_pts = [pt for pt in range(k * q) if pt not in deleted]
            remap = {pt: idx for idx, pt in enumerate(kept_pts)}
            sched = [
                sorted(
                    (sorted(remap[pt] for pt in grp if pt not in deleted) for grp in rnd),
                    key=lambda g: (len(g), g[0]),
                )
                for rnd in base_rtd
            ]
            # Validate exact group sizes before accepting
            if any(sorted(len(g) for g in rnd) != expected_sizes for rnd in sched):
                continue
            sig = tuple(tuple(tuple(g) for g in rnd) for rnd in sched)
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                variants.append(sched)
        if len(variants) >= max_variants:
            break

    # If still under max_variants, add affine-transformed column permutations
    if len(variants) < max_variants and variants:
        base_sched = variants[0]
        for trial in range(max_variants * 4):
            if len(variants) >= max_variants:
                break
            perm = list(range(participants))
            rng.shuffle(perm)
            sched = [
                sorted(
                    (sorted(perm[pt] for pt in grp) for grp in rnd),
                    key=lambda g: (len(g), g[0]),
                )
                for rnd in base_sched
            ]
            sig = tuple(tuple(tuple(g) for g in rnd) for rnd in sched)
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                variants.append(sched)

    return variants


def _generate_augmented_rtd4_q(
    q: int,
    participants: int,
    group_sizes: list[int],
    max_variants: int = 128,
    seed: int = 42,
) -> list[list[list[list[int]]]]:
    """Build RTD(4, q) (4q pts, q rounds of qx4) and add inf_count points to disjoint transversals."""
    inf_count = participants - 4 * q
    if inf_count <= 0 or len(group_sizes) != q:
        return []
    expected = sorted([4] * (q - inf_count) + [5] * inf_count)
    if sorted(group_sizes) != expected:
        return []

    gf = GaloisField(q)
    rng = random.Random(seed + 97 * q + participants)
    variants: list[list[list[list[int]]]] = []
    seen_sigs: set[tuple[tuple[tuple[int, ...], ...], ...]] = set()

    # Helper to construct RTD(4, q) over an arbitrary 4-element column subset C4 of GF(q)
    col_subsets = list(itertools.combinations(range(q), 4))
    rng.shuffle(col_subsets)
    # Always try canonical [0, 1, 2, 3] first
    if (0, 1, 2, 3) in col_subsets:
        col_subsets.remove((0, 1, 2, 3))
        col_subsets.insert(0, (0, 1, 2, 3))

    # 1. Algebraic transversals b_j(s) = b_{j,0} + y * s for y in GF(q) \ C4
    for c4 in col_subsets[:16]:
        rtd_c4: list[list[list[int]]] = []
        pt_block_map: list[list[int]] = [[0] * (4 * q) for _ in range(q)]
        for s in range(q):
            rnd: list[list[int]] = []
            for b in range(q):
                blk = [idx * q + gf.add(b, gf.mul(s, c_val)) for idx, c_val in enumerate(c4)]
                for pt in blk:
                    pt_block_map[s][pt] = b
                rnd.append(blk)
            rtd_c4.append(rnd)

        outside_y = [y for y in range(q) if y not in c4]
        for y in outside_y:
            for b0_tuple in itertools.combinations(range(q), inf_count):
                if len(variants) >= max_variants // 2:
                    break
                sched: list[list[list[int]]] = []
                for s in range(q):
                    rnd = [list(blk) for blk in rtd_c4[s]]
                    for j, b0 in enumerate(b0_tuple):
                        b_target = gf.add(b0, gf.mul(y, s))
                        rnd[b_target].append(4 * q + j)
                    rnd_sorted = sorted((sorted(g) for g in rnd), key=lambda g: (len(g), g[0]))
                    sched.append(rnd_sorted)
                sig = tuple(tuple(tuple(g) for g in rnd) for rnd in sched)
                if sig not in seen_sigs:
                    seen_sigs.add(sig)
                    variants.append(sched)
            if len(variants) >= max_variants // 2:
                break
        if len(variants) >= max_variants // 2:
            break

    # 2. General SAT-discovered (including non-linear) disjoint transversals of RTD(4, q)
    for c4 in col_subsets[:6]:
        if len(variants) >= max_variants:
            break
        rtd_c4 = []
        pt_block_map = [[0] * (4 * q) for _ in range(q)]
        for s in range(q):
            rnd = []
            for b in range(q):
                blk = [idx * q + gf.add(b, gf.mul(s, c_val)) for idx, c_val in enumerate(c4)]
                for pt in blk:
                    pt_block_map[s][pt] = b
                rnd.append(blk)
            rtd_c4.append(rnd)

        vpool = IDPool(start_from=1)
        z = [
            [[vpool.id(f"z_{j}_{s}_{b}") for b in range(q)] for s in range(q)]
            for j in range(inf_count)
        ]
        clauses: list[list[int]] = []
        for j in range(inf_count):
            for s in range(q):
                clauses.append(z[j][s][:])
                for b1 in range(q):
                    for b2 in range(b1 + 1, q):
                        clauses.append([-z[j][s][b1], -z[j][s][b2]])
            # Each point pt in 0..4q-1 covered exactly once across the q rounds
            for pt in range(4 * q):
                pt_lits = [z[j][s][pt_block_map[s][pt]] for s in range(q)]
                clauses.append(pt_lits)
                for a in range(q):
                    for b in range(a + 1, q):
                        clauses.append([-pt_lits[a], -pt_lits[b]])
        # At most 1 infinite point per block (s, b)
        if inf_count > 1:
            for s in range(q):
                for b in range(q):
                    for j1 in range(inf_count):
                        for j2 in range(j1 + 1, inf_count):
                            clauses.append([-z[j1][s][b], -z[j2][s][b]])
            # Symmetry break inf points in round 0
            for j in range(inf_count - 1):
                for b1 in range(q):
                    for b2 in range(b1 + 1):
                        clauses.append([-z[j][0][b1], -z[j + 1][0][b2]])

        with Cadical195(bootstrap_with=clauses) as solver:
            found_here = 0
            while len(variants) < max_variants and found_here < 24:
                solver.conf_budget(10000)
                if solver.solve_limited() is not True:
                    break
                pos = {lit for lit in solver.get_model() if lit > 0}
                sched = []
                block_clause: list[int] = []
                for s in range(q):
                    rnd = [list(blk) for blk in rtd_c4[s]]
                    for j in range(inf_count):
                        for b in range(q):
                            if z[j][s][b] in pos:
                                rnd[b].append(4 * q + j)
                                block_clause.append(-z[j][s][b])
                                break
                    rnd_sorted = sorted((sorted(g) for g in rnd), key=lambda g: (len(g), g[0]))
                    sched.append(rnd_sorted)
                solver.add_clause(block_clause)
                sig = tuple(tuple(tuple(g) for g in rnd) for rnd in sched)
                if sig not in seen_sigs:
                    seen_sigs.add(sig)
                    variants.append(sched)
                    found_here += 1

    return variants


def generate_augmented_rtd4_8(
    participants: int,
    group_sizes: list[int],
    max_variants: int = 128,
    seed: int = 42,
) -> list[list[list[list[int]]]]:
    """Generate exact 8-round seeds for N=33 (7x4+1x5) or N=34 (6x4+2x5) from RTD(4, 8)."""
    return _generate_augmented_rtd4_q(8, participants, group_sizes, max_variants=max_variants, seed=seed)


def generate_augmented_rtd4_9(
    participants: int,
    group_sizes: list[int],
    max_variants: int = 128,
    seed: int = 42,
) -> list[list[list[list[int]]]]:
    """Generate exact 9-round seeds for N=37 (8x4+1x5) from RTD(4, 9) + 1 point."""
    return _generate_augmented_rtd4_q(9, participants, group_sizes, max_variants=max_variants, seed=seed)


def generate_rbibd37_4_seeds(
    max_variants: int = 32,
    seed: int = 42,
) -> list[list[list[list[int]]]]:
    """Generate 9-round (37, 4^8 5^1) seeds from cyclic (37, 4, 1) difference family + SAT."""
    from src.sgp_sat_finisher import solve_prefix_sat  # local import to avoid cycle

    base_blocks = [[0, 1, 3, 24], [0, 4, 9, 15], [0, 7, 17, 25]]
    blocks = [tuple(sorted((x + t) % 37 for x in b)) for b in base_blocks for t in range(37)]
    pt_blocks: list[list[int]] = [[] for _ in range(37)]
    for idx, blk in enumerate(blocks):
        for x in blk:
            pt_blocks[x].append(idx)

    rng = random.Random(seed)
    seeds: list[list[list[list[int]]]] = []
    seen_sigs: set[tuple[tuple[tuple[int, ...], ...], ...]] = set()

    # 1. Include RTD(4, 9) + 1 point seeds (fast exact 9-round 8x4+1x5 schedules)
    rtd49_seeds = generate_augmented_rtd4_9(37, [4] * 8 + [5], max_variants=max_variants // 2, seed=seed)
    for s in rtd49_seeds:
        sig = tuple(tuple(tuple(g) for g in rnd) for rnd in s)
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            seeds.append(s)

    # 2. Cyclic (37, 4, 1) difference-family packing + SAT repair to 9 rounds
    for trial in range(max_variants * 2):
        if len(seeds) >= max_variants:
            break
        used_pairs: set[tuple[int, int]] = set()
        partial_rounds: list[list[list[int]]] = []
        block_order = list(range(len(blocks)))
        rng.shuffle(block_order)

        for _ in range(6):
            vpool = IDPool(start_from=1)
            y = [vpool.id(f"y_{i}") for i in range(len(blocks))]
            in5 = [vpool.id(f"in5_{p}") for p in range(37)]
            clauses: list[list[int]] = []
            for i, blk in enumerate(blocks):
                if any((blk[a], blk[b]) in used_pairs for a in range(4) for b in range(a + 1, 4)):
                    clauses.append([-y[i]])
            for p in range(37):
                lits = [y[i] for i in pt_blocks[p]] + [in5[p]]
                clauses.append(lits)
                for a in range(len(lits)):
                    for b in range(a + 1, len(lits)):
                        clauses.append([-lits[a], -lits[b]])
            clauses.extend(CardEnc.equals(in5, bound=5, vpool=vpool).clauses)
            for u, v in used_pairs:
                clauses.append([-in5[u], -in5[v]])
            # Force randomized selection among remaining blocks
            avail = [i for i in block_order if not any((blocks[i][a], blocks[i][b]) in used_pairs for a in range(4) for b in range(a + 1, 4))]
            with Cadical195(bootstrap_with=clauses) as solver:
                if avail:
                    solver.set_phases([y[avail[0]]] + [-y[i] for i in avail[1:5]])
                solver.conf_budget(10000)
                if solver.solve_limited() is not True:
                    break
                pos = {lit for lit in solver.get_model() if lit > 0}
                chosen = [i for i in range(len(blocks)) if y[i] in pos]
                g5 = sorted(p for p in range(37) if in5[p] in pos)
                rnd = sorted(([list(blocks[i]) for i in chosen] + [g5]), key=lambda g: (len(g), g[0]))
                partial_rounds.append(rnd)
                for grp in rnd:
                    for a in range(len(grp)):
                        for b in range(a + 1, len(grp)):
                            u, v = (grp[a], grp[b]) if grp[a] < grp[b] else (grp[b], grp[a])
                            used_pairs.add((u, v))

        if len(partial_rounds) >= 4:
            # Repair / complete to 9 rounds via SAT (keeping first 3-5 packed rounds)
            keep_n = min(len(partial_rounds), 5)
            completed = solve_prefix_sat(
                participants=37,
                group_sizes=[4] * 8 + [5],
                prefix_rounds=partial_rounds[:keep_n],
                target_rounds=9,
                time_limit_sec=2.0,
            )
            if completed is not None:
                sig = tuple(tuple(tuple(g) for g in rnd) for rnd in completed)
                if sig not in seen_sigs:
                    seen_sigs.add(sig)
                    seeds.append(completed)

    return seeds


# ---------------------------------------------------------------------------
# Finite Group Cayley Tables
# ---------------------------------------------------------------------------

def _direct_product_table(t1: list[list[int]], t2: list[list[int]]) -> list[list[int]]:
    n1, n2 = len(t1), len(t2)
    n = n1 * n2
    table = [[0] * n for _ in range(n)]
    for a1 in range(n1):
        for a2 in range(n2):
            a = a1 * n2 + a2
            for b1 in range(n1):
                for b2 in range(n2):
                    b = b1 * n2 + b2
                    table[a][b] = t1[a1][b1] * n2 + t2[a2][b2]
    return table


def _cyclic_table(p: int) -> list[list[int]]:
    return [[(a + b) % p for b in range(p)] for a in range(p)]


def _dihedral_d4_table() -> list[list[int]]:
    # Elements 0..3 = r^k (k=0..3), 4..7 = s * r^k (k=0..3)
    # Relation: r^4 = e, s^2 = e, r * s = s * r^{-1}
    # (s^a r^i) * (s^b r^j) = s^{a^b} r^{(i*(-1)^b + j) mod 4}
    table = [[0] * 8 for _ in range(8)]
    for x in range(8):
        a, i = x // 4, x % 4
        for y in range(8):
            b, j = y // 4, y % 4
            s_out = a ^ b
            r_out = (i * (-1 if b else 1) + j) % 4
            table[x][y] = s_out * 4 + r_out
    return table


def build_group_table(name: str) -> list[list[int]]:
    """Return exact Cayley multiplication table for named finite group."""
    if name.startswith("Z_"):
        p = int(name[2:])
        if not (2 <= p <= 16):
            raise ValueError(f"Cyclic order out of range 2..16: {p}")
        return _cyclic_table(p)

    named: dict[str, list[list[int]]] = {
        "Z2xZ2": _direct_product_table(_cyclic_table(2), _cyclic_table(2)),
        "Z2xZ3": _direct_product_table(_cyclic_table(2), _cyclic_table(3)),
        "Z2xZ4": _direct_product_table(_cyclic_table(2), _cyclic_table(4)),
        "Z2xZ2xZ2": _direct_product_table(
            _direct_product_table(_cyclic_table(2), _cyclic_table(2)),
            _cyclic_table(2),
        ),
        "D4": _dihedral_d4_table(),
        "Z3xZ3": _direct_product_table(_cyclic_table(3), _cyclic_table(3)),
        "Z2xZ5": _direct_product_table(_cyclic_table(2), _cyclic_table(5)),
        "Z2xZ6": _direct_product_table(_cyclic_table(2), _cyclic_table(6)),
        "Z3xZ4": _direct_product_table(_cyclic_table(3), _cyclic_table(4)),
    }
    if name not in named:
        raise ValueError(f"Unknown finite group: {name}")
    return named[name]


def groups_of_order(p: int) -> list[str]:
    """Return all supported finite group names of order p."""
    if not (2 <= p <= 16):
        return []
    res = [f"Z_{p}"]
    extras: dict[int, list[str]] = {
        4: ["Z2xZ2"],
        6: ["Z2xZ3"],
        8: ["Z2xZ4", "Z2xZ2xZ2", "D4"],
        9: ["Z3xZ3"],
        10: ["Z2xZ5"],
        12: ["Z2xZ6", "Z3xZ4"],
    }
    res.extend(extras.get(p, []))
    return res


def analyze_group_action(
    participants: int,
    group_sizes: list[int],
    group_name: str,
) -> dict[str, Any]:
    """Compute orbits, pair-orbits, forbidden pairs, and Round-0 capacity."""
    table = build_group_table(group_name)
    p = len(table)
    m = participants // p
    f = participants % p

    def act(x: int, t: int) -> int:
        if x >= m * p:
            return x
        orb = x // p
        g = x % p
        return orb * p + table[g][t]

    orbits = [list(range(o * p, (o + 1) * p)) for o in range(m)]
    fixed_points = list(range(m * p, participants))

    # Partition all unordered pairs {u, v} into right-translation orbits
    seen_pairs: set[tuple[int, int]] = set()
    valid_pair_orbits: list[list[tuple[int, int]]] = []
    forbidden_pairs: list[tuple[int, int]] = []

    for u in range(participants):
        for v in range(u + 1, participants):
            if (u, v) in seen_pairs:
                continue
            orb_pairs: list[tuple[int, int]] = []
            orb_set: set[tuple[int, int]] = set()
            for t in range(p):
                a, b = act(u, t), act(v, t)
                pair = (a, b) if a < b else (b, a)
                if pair not in orb_set:
                    orb_set.add(pair)
                    orb_pairs.append(pair)
            seen_pairs.update(orb_set)
            if len(orb_pairs) < p:
                forbidden_pairs.extend(orb_pairs)
            else:
                valid_pair_orbits.append(orb_pairs)

    pairs_per_round = sum(math.comb(k, 2) for k in group_sizes)
    capacity = len(valid_pair_orbits)

    return {
        "group_name": group_name,
        "order": p,
        "table": table,
        "m": m,
        "f": f,
        "orbits": orbits,
        "fixed_points": fixed_points,
        "valid_pair_orbits": valid_pair_orbits,
        "forbidden_pairs": forbidden_pairs,
        "capacity": capacity,
        "pairs_per_round": pairs_per_round,
        "feasible_capacity": capacity >= pairs_per_round,
    }


def expand_base_round(
    base_round: list[list[int]],
    table: list[list[int]],
    m: int,
) -> list[list[list[int]]]:
    """Expand a single Round-0 base into p = |G| shifted rounds."""
    p = len(table)

    def act(x: int, t: int) -> int:
        if x >= m * p:
            return x
        orb = x // p
        g = x % p
        return orb * p + table[g][t]

    rounds: list[list[list[int]]] = []
    for t in range(p):
        rnd = [sorted(act(x, t) for x in grp) for grp in base_round]
        rnd.sort(key=lambda g: (len(g), g[0]))
        rounds.append(rnd)
    return rounds


def _group_sizes_feasible_for_degree(
    participants: int,
    group_sizes: list[int],
    p: int,
    m: int,
    f: int,
    r_target: int,
) -> bool:
    """Quick arithmetic degree-quota feasibility check before SAT base search."""
    rem = max(0, r_target - p)
    min_k = min(group_sizes)
    max_allowed_deg = (participants - 1) - rem * (min_k - 1)
    if max_allowed_deg < 0:
        return False

    # Each fixed point sits in a distinct group in Round 0 (fixed-to-fixed pairs forbidden).
    # Sort group sizes ascending; assign the f smallest group sizes to the f fixed points
    # as best-case check.
    sorted_sizes = sorted(group_sizes)
    if f > len(sorted_sizes):
        return False
    for i in range(f):
        if p * (sorted_sizes[i] - 1) > max_allowed_deg:
            return False

    # Total degree accumulated across all m*p orbit players over p rounds
    # equals sum_g |g|*(|g|-1) - sum_{fp} (|g(fp)|-1) ... wait:
    # Each orbit player x contributes (|g_0(x)| - 1) to its orbit's p-round degree.
    # Each fixed point fp takes 1 slot in group g(fp), leaving sum_{x in orbits} (|g_0(x)|-1).
    # Minimum possible total orbit degree occurs when fixed points occupy the largest groups.
    total_deg_sum = sum(k * (k - 1) for k in group_sizes)
    max_fp_slot_deg = sum(k - 1 for k in sorted_sizes[len(sorted_sizes) - f :]) if f > 0 else 0
    min_total_orb_deg = total_deg_sum - max_fp_slot_deg
    if m > 0 and min_total_orb_deg > m * max_allowed_deg:
        return False
    return True


def enumerate_group_bases(
    participants: int,
    group_sizes: list[int],
    group_name: str,
    r_target: int,
    max_bases: int = 32,
    seed: int = 42,
    time_limit_sec: float = 5.0,
) -> list[list[list[list[int]]]]:
    """Enumerate up to max_bases valid p-round schedules generated by group_name."""
    info = analyze_group_action(participants, group_sizes, group_name)
    if not info["feasible_capacity"]:
        return []

    p = info["order"]
    m = info["m"]
    f = info["f"]
    if not _group_sizes_feasible_for_degree(participants, group_sizes, p, m, f, r_target):
        return []

    sizes = sorted(group_sizes)
    num_groups = len(sizes)
    rem = max(0, r_target - p)
    min_k = min(sizes)
    max_allowed_deg = (participants - 1) - rem * (min_k - 1)

    vpool = IDPool(start_from=1)
    x = [[vpool.id(f"x_{u}_{g}") for g in range(num_groups)] for u in range(participants)]

    clauses: list[list[int]] = []

    # 1. Each player in exactly 1 group
    for u in range(participants):
        clauses.append(x[u][:])
        for g1 in range(num_groups):
            for g2 in range(g1 + 1, num_groups):
                clauses.append([-x[u][g1], -x[u][g2]])

    # 2. Exact group sizes
    for g, k in enumerate(sizes):
        lits = [x[u][g] for u in range(participants)]
        cnf = CardEnc.equals(lits=lits, bound=k, vpool=vpool)
        clauses.extend(cnf.clauses)

    # 3. Fixed-point degree quota & symmetry breaking
    fixed_points = info["fixed_points"]
    if f > 0:
        for idx, fp in enumerate(fixed_points):
            allowed_g = [g for g in range(num_groups) if p * (sizes[g] - 1) <= max_allowed_deg]
            if not allowed_g:
                return []
            for g in range(num_groups):
                if g not in allowed_g:
                    clauses.append([-x[fp][g]])
        # Fixed points cannot share any group, so strictly order their assigned groups
        for idx in range(f - 1):
            fp_a, fp_b = fixed_points[idx], fixed_points[idx + 1]
            for g_a in range(num_groups):
                for g_b in range(g_a + 1):
                    clauses.append([-x[fp_a][g_a], -x[fp_b][g_b]])

    # 4. Forbidden pairs (orbit size < p)
    for u, v in info["forbidden_pairs"]:
        for g in range(num_groups):
            clauses.append([-x[u][g], -x[v][g]])

    # 5. Pair-orbit capacity <= 1
    # Define y_{u,v} <-> exists g: x[u][g] & x[v][g] for pairs appearing in valid_pair_orbits
    pair_vars: dict[tuple[int, int], int] = {}
    for orb_pairs in info["valid_pair_orbits"]:
        orb_lits: list[int] = []
        for u, v in orb_pairs:
            yv = vpool.id(f"y_{u}_{v}")
            pair_vars[(u, v)] = yv
            orb_lits.append(yv)
            for g in range(num_groups):
                clauses.append([-x[u][g], -x[v][g], yv])
        if len(orb_lits) > 1:
            cnf = CardEnc.atmost(lits=orb_lits, bound=1, vpool=vpool)
            clauses.extend(cnf.clauses)

    # 6. Per-orbit degree quota across p rounds:
    # sum_{u in orbit o} (|g_0(u)| - 1) <= max_allowed_deg
    # For adjacent sizes (k_min, k_max) = (min_k, min_k + 1):
    # total degree = p * (min_k - 1) + count(u in big groups).
    max_k = max(sizes)
    if max_k == min_k:
        if p * (min_k - 1) > max_allowed_deg:
            return []
    elif max_k == min_k + 1:
        max_big_slots = max_allowed_deg - p * (min_k - 1)
        big_groups = [g for g, sz in enumerate(sizes) if sz == max_k]
        if max_big_slots < 0:
            return []
        for orb in info["orbits"]:
            if max_big_slots < len(orb):
                big_lits = [x[u][g] for u in orb for g in big_groups]
                cnf = CardEnc.atmost(lits=big_lits, bound=max_big_slots, vpool=vpool)
                clauses.extend(cnf.clauses)

    # 7. Symmetry breaking: within identical-size groups, enforce increasing min player
    # Since player 0 must go somewhere, fix orbit-0 element 0 to a canonical position?
    # Better: order identical-size groups by smallest player index in each group.
    size_buckets: dict[int, list[int]] = {}
    for g, sz in enumerate(sizes):
        size_buckets.setdefault(sz, []).append(g)

    for sz, gs in size_buckets.items():
        for idx in range(len(gs) - 1):
            g1, g2 = gs[idx], gs[idx + 1]
            # If u is in g2, at least one v < u must be in g1
            for u in range(participants):
                clauses.append([-x[u][g2]] + [x[v][g1] for v in range(u)])

    # Additional symmetry breaking: within the first orbit (players 0..p-1),
    # element 0 may be fixed to the smallest group index of its chosen group size
    # Wait: right translation maps ANY element of orbit 0 to element 0, so we can
    # require element 0 to be the smallest element in its group among orbit 0?
    # Even safer and exact: element 0 is in some group, and we don't restrict its size,
    # just restrict that within its group size it's in the first bucket if orbit 0 has
    # an element there — actually min-player ordering of identical-size groups already
    # forces player 0 into the first group of whichever size it chooses!

    schedules: list[list[list[list[int]]]] = []
    seen_pair_sigs: set[frozenset[tuple[int, int]]] = set()

    # Classify valid pair-orbits into intra-orbit vs cross/fp-orbit
    intra_pair_lits: list[int] = []
    intra_orbits_lits: dict[int, list[int]] = {o: [] for o in range(m)}
    for orb_pairs in info["valid_pair_orbits"]:
        u0, v0 = orb_pairs[0]
        if u0 < m * p and v0 < m * p and (u0 // p) == (v0 // p):
            o_idx = u0 // p
            for u, v in orb_pairs:
                yv = pair_vars[(u, v)]
                intra_pair_lits.append(yv)
                intra_orbits_lits[o_idx].append(yv)

    enum_deadline = time.monotonic() + max(0.2, time_limit_sec)

    def _solve_until(solver: Cadical195, deadline: float, chunk_confs: int = 10000) -> bool | None:
        while time.monotonic() < deadline:
            solver.conf_budget(chunk_confs)
            res = solver.solve_limited()
            if res is not None:
                return res
        return None

    def _run_enum(
        extra_clauses: list[list[int]],
        limit: int,
        enum_seed: int,
        sub_deadline: float,
    ) -> None:
        if len(schedules) >= max_bases or limit <= 0 or time.monotonic() >= sub_deadline:
            return
        rng = random.Random(enum_seed)
        added_here = 0
        with Cadical195(bootstrap_with=clauses + extra_clauses) as solver:
            while len(schedules) < max_bases and added_here < limit:
                if time.monotonic() >= sub_deadline:
                    break
                sat = _solve_until(solver, sub_deadline)
                if sat is not True:
                    break
                model = solver.get_model()
                pos = {lit for lit in model if lit > 0}
                base_round: list[list[int]] = []
                for g in range(num_groups):
                    grp = [u for u in range(participants) if x[u][g] in pos]
                    base_round.append(grp)

                deg_ok = True
                for orb in info["orbits"]:
                    d = sum(len(grp) - 1 for grp in base_round for u in grp if u in orb)
                    if d > max_allowed_deg:
                        deg_ok = False
                        break
                if deg_ok:
                    for fp in fixed_points:
                        d = sum(p * (len(grp) - 1) for grp in base_round if fp in grp)
                        if d > max_allowed_deg:
                            deg_ok = False
                            break

                block_lits = [-x[u][g] for g, grp in enumerate(base_round) for u in grp]
                solver.add_clause(block_lits)

                if not deg_ok:
                    continue

                sched = expand_base_round(base_round, info["table"], m)
                covered = frozenset(
                    (u, v) if u < v else (v, u)
                    for rnd in sched
                    for grp in rnd
                    for u, v in itertools.combinations(grp, 2)
                )
                if covered not in seen_pair_sigs:
                    seen_pair_sigs.add(covered)
                    schedules.append(sched)
                    added_here += 1
                    chosen_pair_lits = [
                        -yv for yv in pair_vars.values() if yv in pos
                    ]
                    if chosen_pair_lits and rng.random() < 0.7:
                        solver.add_clause(chosen_pair_lits)

    total_budget = max(0.2, enum_deadline - time.monotonic())
    small_groups_count = sum(1 for sz in sizes if sz == min_k)
    fp_fits_small = f <= small_groups_count
    big_groups = [g for g, sz in enumerate(sizes) if sz == max_k] if max_k > min_k else []

    # Check if transversal (0 intra-orbit pairs) is pigeonhole-feasible
    max_fp_in_big = 0 if fp_fits_small else f
    if rem > 0 and max_k == min_k + 1:
        max_fp_in_big = sum(1 for _ in fixed_points if p * (max_k - 1) <= max_allowed_deg)
    transversal_feasible = (max_k <= m + min(1, max_fp_in_big))

    if rem > 0 and intra_pair_lits and transversal_feasible:
        # Tier 1: Transversal bases (0 intra-orbit pairs) preserve full K_p cliques
        t1_dl = min(enum_deadline, time.monotonic() + total_budget * 0.25)
        transversal_clauses = [[-yv] for yv in intra_pair_lits]
        _run_enum(transversal_clauses, max(1, max_bases // 2), seed, t1_dl)

    if rem > 0 and max_k == min_k + 1 and m > 0 and fp_fits_small and len(schedules) < max_bases:
        # Tier 1.5: Prioritize b_fp = 0 (fixed points in min_k-groups) and balanced max_k-group seats
        # across the m orbits first (e.g. [2,1,1,1] or [3,3,2,2]).
        tbal_dl = min(enum_deadline, time.monotonic() + total_budget * 0.30)
        total_big_slots = len(big_groups) * max_k
        lo_b = total_big_slots // m
        hi_b = (total_big_slots + m - 1) // m
        bal_clauses: list[list[int]] = []
        for fp in fixed_points:
            for g in big_groups:
                bal_clauses.append([-x[fp][g]])
        if hi_b <= max_allowed_deg - p * (min_k - 1):
            for orb in info["orbits"]:
                orb_big_lits = [x[u][g] for u in orb for g in big_groups]
                bal_clauses.extend(CardEnc.atmost(lits=orb_big_lits, bound=hi_b, vpool=vpool).clauses)
                if lo_b > 0:
                    bal_clauses.extend(CardEnc.atleast(lits=orb_big_lits, bound=lo_b, vpool=vpool).clauses)
        low_intra_clauses: list[list[int]] = []
        for o_lits in intra_orbits_lits.values():
            if len(o_lits) > 1:
                low_intra_clauses.extend(CardEnc.atmost(lits=o_lits, bound=1, vpool=vpool).clauses)
        tbal_low_dl = min(tbal_dl, time.monotonic() + max(0.15, (tbal_dl - time.monotonic()) * 0.45))
        _run_enum(bal_clauses + low_intra_clauses, max(1, max_bases // 3), seed + 55, tbal_low_dl)
        if len(schedules) < max_bases:
            _run_enum(bal_clauses, max(1, max_bases // 2) - len(schedules), seed + 77, tbal_dl)

    if rem > 0 and max_k == min_k + 1 and m > 0 and fp_fits_small and len(schedules) < max_bases:
        # Tier 2: Relax orbit split — allow any orbit 5-group count b_orb <= max_b - 1
        # (keeping b_fp = 0) so [4,2,2,2], [3,3,3,1], [3,2,0,0], etc. are all reachable.
        t2_dl = min(enum_deadline, time.monotonic() + total_budget * 0.35)
        max_b = (participants - 1) - r_target * (min_k - 1)
        relaxed_cap = max_b - 1
        total_big_slots = len(big_groups) * max_k
        rel_clauses: list[list[int]] = []
        for fp in fixed_points:
            for g in big_groups:
                rel_clauses.append([-x[fp][g]])
        if relaxed_cap >= (total_big_slots + m - 1) // m and relaxed_cap < len(info["orbits"][0]):
            for orb in info["orbits"]:
                orb_big_lits = [x[u][g] for u in orb for g in big_groups]
                rel_clauses.extend(CardEnc.atmost(lits=orb_big_lits, bound=relaxed_cap, vpool=vpool).clauses)
        _run_enum(rel_clauses, max_bases - len(schedules), seed + 101, t2_dl)

    if rem > 0 and intra_pair_lits and len(schedules) < max_bases:
        # Tier 2.5: Low-intra-orbit bases with b_fp = 0
        t25_dl = min(enum_deadline, time.monotonic() + total_budget * 0.15)
        low_intra_clauses = []
        if fp_fits_small and big_groups:
            for fp in fixed_points:
                for g in big_groups:
                    low_intra_clauses.append([-x[fp][g]])
        for o_lits in intra_orbits_lits.values():
            if len(o_lits) > 1:
                low_intra_clauses.extend(
                    CardEnc.atmost(lits=o_lits, bound=1, vpool=vpool).clauses
                )
        _run_enum(low_intra_clauses, max_bases - len(schedules), seed + 151, t25_dl)

    # Tier 3: General unconstrained bases (preferring b_fp = 0 if feasible) up to max_bases
    if len(schedules) < max_bases:
        t3_clauses: list[list[int]] = []
        if rem > 0 and fp_fits_small and big_groups:
            for fp in fixed_points:
                for g in big_groups:
                    t3_clauses.append([-x[fp][g]])
            _run_enum(t3_clauses, max_bases - len(schedules), seed + 181, enum_deadline)
        if len(schedules) < max_bases:
            _run_enum([], max_bases - len(schedules), seed + 202, enum_deadline)

    return schedules
