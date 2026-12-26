#!/usr/bin/env python3
"""Exact automorphism quotient & complement-graph audit of the 216-base 5xZ_7 census."""

from __future__ import annotations

import itertools
import json
import math
import pathlib
import sys
import time
from collections import Counter, defaultdict, deque
from typing import Any

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical195

ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from src.sgp_algebra import analyze_group_action, expand_base_round  # noqa: E402
from src.sgp_sat_finisher import solve_prefix_sat_status, verify_schedule_subprocess  # noqa: E402


ARTIFACTS_DIR = ROOT_DIR / "paper_artifacts"


def enumerate_216_bases() -> tuple[list[list[list[int]]], list[list[list[list[int]]]], dict[str, Any]]:
    """Re-enumerate all 216 canonical transversal 5xZ_7 bases (exact paper_audit.py norm)."""
    n = 35
    sizes = [4] * 5 + [5] * 3
    info = analyze_group_action(n, sizes, "Z_7")
    p, m = info["order"], info["m"]  # p=7, m=5

    vpool = IDPool(start_from=1)
    x = [[vpool.id(f"x_{u}_{g}") for g in range(8)] for u in range(n)]
    clauses: list[list[int]] = []

    for u in range(n):
        clauses.append(x[u][:])
        for g1 in range(8):
            for g2 in range(g1 + 1, 8):
                clauses.append([-x[u][g1], -x[u][g2]])
    for g, k in enumerate(sizes):
        clauses.extend(CardEnc.equals([x[u][g] for u in range(n)], bound=k, vpool=vpool).clauses)

    for orb in info["orbits"]:
        for i in range(len(orb)):
            for j in range(i + 1, len(orb)):
                for g in range(8):
                    clauses.append([-x[orb[i]][g], -x[orb[j]][g]])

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

    for o in range(5):
        clauses.append([x[o * 7][5]])
    for gs in ([0, 1, 2, 3, 4], [5, 6, 7]):
        for idx in range(len(gs) - 1):
            g1, g2 = gs[idx], gs[idx + 1]
            for u in range(n):
                clauses.append([-x[u][g2]] + [x[v][g1] for v in range(u)])
    clauses.append([x[1][6]])

    base_rounds: list[list[list[int]]] = []
    schedules: list[list[list[list[int]]]] = []
    all_raw_base_rounds: list[list[list[int]]] = []
    all_raw_schedules: list[list[list[list[int]]]] = []
    seen_sigs: set[frozenset[tuple[int, int]]] = set()

    with Cadical195(bootstrap_with=clauses) as solver:
        while solver.solve():
            pos = {lit for lit in solver.get_model() if lit > 0}
            br = [[u for u in range(n) if x[u][g] in pos] for g in range(8)]
            solver.add_clause([-x[u][g] for g, grp in enumerate(br) for u in grp])
            sched = expand_base_round(br, info["table"], m)
            all_raw_base_rounds.append(br)
            all_raw_schedules.append(sched)
            covered = frozenset(
                (u, v) if u < v else (v, u)
                for rnd in sched
                for grp in rnd
                for u, v in itertools.combinations(grp, 2)
            )
            if covered not in seen_sigs:
                seen_sigs.add(covered)
                base_rounds.append(br)
                schedules.append(sched)

    return base_rounds, schedules, all_raw_base_rounds, all_raw_schedules, info


def canonical_normalizer_rep(
    sched: list[list[list[int]]],
    check_all_21: bool = False,
) -> tuple[tuple[tuple[int, ...], ...], ...]:
    """Compute exact canonical representative under N = (Z_7^5 ><| Z_6^diag) ><| S_5
    combined with choosing any of the 21 five-groups across the 7 rounds.

    Each 5-group in round r determines a unique translation b in Z_7^5 mapping it to
    [0, 7, 14, 21, 28]; by diagonal Z_7 equivariance all 7 shifts of a round give the
    same canonical base-round orbit, and we can explicitly check all 21 if requested.
    """
    all_perms = list(itertools.permutations(range(5)))
    best: tuple[tuple[tuple[int, ...], ...], ...] | None = None

    rounds_to_check = range(len(sched)) if check_all_21 else (0,)
    # Precompute base groups in (orb, elem) form per round
    for r_idx in rounds_to_check:
        rnd = sched[r_idx]
        rnd_og = [[(u // 7, u % 7) for u in grp] for grp in rnd]
        five_groups = [grp for grp in rnd_og if len(grp) == 5]
        for fg in five_groups:
            # Unique translation b[o] = -elem mod 7 sending fg -> [0, 7, 14, 21, 28]
            b = [0] * 5
            for o, e in fg:
                b[o] = (-e) % 7
            # Shift every group by b
            shifted = [[(o, (e + b[o]) % 7) for o, e in grp] for grp in rnd_og]
            for a in range(1, 7):
                scaled = [[(o, (a * e) % 7) for o, e in grp] for grp in shifted]
                # Pre-split by size (4 vs 5) for fast canonical sorting
                for perm in all_perms:
                    cand = tuple(
                        sorted(
                            (tuple(sorted(perm[o] * 7 + e for o, e in grp)) for grp in scaled),
                            key=lambda t: (len(t), t),
                        )
                    )
                    if best is None or cand < best:
                        best = cand
    assert best is not None
    return best


def build_incidence_graph(
    sched: list[list[list[int]]],
    include_rounds: bool = False,
) -> tuple[list[list[int]], list[int]]:
    """Build point-block (or point-block-round) incidence graph with initial vertex colors.

    Color 0 = points (0..34)
    Color 1 = size-4 blocks
    Color 2 = size-5 blocks
    Color 3 = rounds (optional)
    """
    n_pts = 35
    blocks: list[list[int]] = []
    block_rounds: list[int] = []
    for r_idx, rnd in enumerate(sched):
        for grp in rnd:
            blocks.append(grp)
            block_rounds.append(r_idx)
    n_blk = len(blocks)
    n_rnd = len(sched) if include_rounds else 0
    total = n_pts + n_blk + n_rnd
    adj: list[list[int]] = [[] for _ in range(total)]
    colors = [0] * n_pts + [1 if len(b) == 4 else 2 for b in blocks] + [3] * n_rnd

    for bi, blk in enumerate(blocks):
        bv = n_pts + bi
        for pt in blk:
            adj[pt].append(bv)
            adj[bv].append(pt)
        if include_rounds:
            rv = n_pts + n_blk + block_rounds[bi]
            adj[bv].append(rv)
            adj[rv].append(bv)

    return adj, colors


def wl_refine(adj: list[list[int]], init_colors: list[int]) -> list[int]:
    """1-dimensional Weisfeiler-Leman color refinement."""
    colors = list(init_colors)
    while True:
        sigs = [
            (colors[u], tuple(sorted(colors[v] for v in adj[u])))
            for u in range(len(adj))
        ]
        unique = sorted(set(sigs))
        cmap = {s: i for i, s in enumerate(unique)}
        new_colors = [cmap[s] for s in sigs]
        if len(set(new_colors)) == len(set(colors)):
            return new_colors
        colors = new_colors


def wl_invariant(adj: list[list[int]], init_colors: list[int]) -> tuple[tuple[int, int, tuple[int, ...]], ...]:
    """Canonical color-histogram + neighbor-color-signature invariant."""
    colors = wl_refine(adj, init_colors)
    counts = Counter(colors)
    sigs = Counter(
        (colors[u], tuple(sorted(colors[v] for v in adj[u])))
        for u in range(len(adj))
    )
    return tuple(sorted((c, cnt, tuple(sorted(s[1]))) for s, cnt in sigs.items() for c in (s[0],)))


def are_colored_graphs_isomorphic(
    adj1: list[list[int]],
    col1_init: list[int],
    adj2: list[list[int]],
    col2_init: list[int],
) -> tuple[bool, list[int] | None]:
    """Exact isomorphism test via 1-WL color refinement + backtracking individualization."""
    if len(adj1) != len(adj2):
        return False, None
    n = len(adj1)

    def _refine_pair(c1: list[int], c2: list[int]) -> tuple[list[int], list[int]] | None:
        while True:
            s1 = [(c1[u], tuple(sorted(c1[v] for v in adj1[u]))) for u in range(n)]
            s2 = [(c2[u], tuple(sorted(c2[v] for v in adj2[u]))) for u in range(n)]
            if Counter(s1) != Counter(s2):
                return None
            unique = sorted(set(s1))
            cmap = {s: i for i, s in enumerate(unique)}
            nc1 = [cmap[s] for s in s1]
            nc2 = [cmap[s] for s in s2]
            if len(unique) == len(set(c1)):
                return nc1, nc2
            c1, c2 = nc1, nc2

    def _search(c1: list[int], c2: list[int]) -> list[int] | None:
        ref = _refine_pair(c1, c2)
        if ref is None:
            return None
        r1, r2 = ref
        groups1: dict[int, list[int]] = defaultdict(list)
        groups2: dict[int, list[int]] = defaultdict(list)
        for u in range(n):
            groups1[r1[u]].append(u)
            groups2[r2[u]].append(u)

        # Find smallest non-singleton color class
        nonsingle = [c for c, vs in groups1.items() if len(vs) > 1]
        if not nonsingle:
            # Verify exact bijection
            mapping = [0] * n
            for c in groups1:
                u = groups1[c][0]
                v = groups2[c][0]
                mapping[u] = v
            for u in range(n):
                mu = mapping[u]
                if sorted(mapping[w] for w in adj1[u]) != sorted(adj2[mu]):
                    return None
            return mapping

        pick_c = min(nonsingle, key=lambda c: len(groups1[c]))
        u_fix = groups1[pick_c][0]
        next_c = max(r1) + 1
        for v_cand in groups2[pick_c]:
            nc1 = list(r1)
            nc2 = list(r2)
            nc1[u_fix] = next_c
            nc2[v_cand] = next_c
            res = _search(nc1, nc2)
            if res is not None:
                return res
        return None

    mapping = _search(col1_init, col2_init)
    return (mapping is not None), mapping


def classify_complement_graph(n: int, sched: list[list[list[int]]]) -> dict[str, Any]:
    """Compute missing-pair complement graph G_bar and exact component classification."""
    used: set[tuple[int, int]] = set()
    for rnd in sched:
        for grp in rnd:
            for u, v in itertools.combinations(sorted(grp), 2):
                used.add((u, v))

    adj: list[set[int]] = [set() for _ in range(n)]
    edges = 0
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) not in used:
                adj[u].add(v)
                adj[v].add(u)
                edges += 1

    visited = [False] * n
    comp_labels: list[str] = []
    for s in range(n):
        if visited[s]:
            continue
        comp: list[int] = []
        q = deque([s])
        visited[s] = True
        while q:
            u = q.popleft()
            comp.append(u)
            for w in adj[u]:
                if not visited[w]:
                    visited[w] = True
                    q.append(w)
        cset = set(comp)
        k = len(comp)
        degs = [len(adj[v] & cset) for v in comp]
        ecnt = sum(degs) // 2
        if k == 1:
            comp_labels.append("K_1")
        elif all(d == k - 1 for d in degs) and ecnt == math.comb(k, 2):
            comp_labels.append(f"K_{k}")
        else:
            color: dict[int, int] = {comp[0]: 0}
            q2 = deque([comp[0]])
            bip = True
            while q2:
                u = q2.popleft()
                for w in adj[u]:
                    if w not in cset:
                        continue
                    if w not in color:
                        color[w] = 1 - color[u]
                        q2.append(w)
                    elif color[w] == color[u]:
                        bip = False
            if bip:
                p0 = [v for v in comp if color[v] == 0]
                p1 = [v for v in comp if color[v] == 1]
                a, b = sorted((len(p0), len(p1)))
                if ecnt == a * b and all(len(adj[v] & set(p1)) == len(p1) for v in p0):
                    comp_labels.append(f"K_{{{a},{b}}}")
                else:
                    comp_labels.append(f"BIP_{k}(e={ecnt})")
            else:
                comp_labels.append(f"C_{k}(e={ecnt})")

    counts = dict(sorted(Counter(comp_labels).items()))
    deg_counts = dict(sorted(Counter(len(adj[u]) for u in range(n)).items()))
    is_5k33_k5 = (counts == {"K_5": 1, "K_{3,3}": 5} and edges == 55)
    return {
        "missing_edges": edges,
        "component_counts": counts,
        "deg_counts": deg_counts,
        "is_5K33_plus_K5": is_5k33_k5,
    }


def check_non_diagonal_scalings(sched: list[list[list[int]]]) -> dict[str, Any]:
    """Explicitly test all 6^5 - 6 = 7,770 non-diagonal orbit scalings (a0..a4) in (Z_7*)^5
    on a 7-round schedule to verify whether they preserve zero repeated pairs and/or
    are isomorphic to the original design.
    """
    orig_pairs = set()
    for rnd in sched:
        for grp in rnd:
            for u, v in itertools.combinations(sorted(grp), 2):
                orig_pairs.add((u, v))

    # Build base round (round 0) and apply independent orbit scalings to the whole 7-round schedule
    nondiag_total = 0
    zero_collision_count = 0
    z7_equivariant_count = 0
    sample_preserving: list[list[int]] = []

    for vec in itertools.product(range(1, 7), repeat=5):
        if len(set(vec)) == 1:
            continue
        nondiag_total += 1
        # Map every point (o, g) -> (o, (vec[o]*g) % 7) on the 7-round schedule.
        # Notice a bijection ALWAYS preserves zero repeated pairs as a set partition,
        # so the key question is whether it preserves the diagonal Z_7 shift (i.e. stays
        # a valid diagonal Z_7-generated schedule whose shifted base round has 0 collisions)!
        # Check whether shifting round 0 by +1 mod 7 maps EVERY round of the scaled schedule
        # to another round of the scaled schedule!
        def map_pt(u: int) -> int:
            return (u // 7) * 7 + (vec[u // 7] * (u % 7)) % 7

        scaled_sched = [
            frozenset(frozenset(map_pt(u) for u in grp) for grp in rnd)
            for rnd in sched
        ]
        scaled_set = set(scaled_sched)
        # Check if diagonal +1 shift preserves the set of 7 rounds
        shifted_r0 = frozenset(
            frozenset((u // 7) * 7 + ((u % 7) + 1) % 7 for u in grp)
            for grp in scaled_sched[0]
        )
        if shifted_r0 in scaled_set:
            z7_equivariant_count += 1
            if len(sample_preserving) < 5:
                sample_preserving.append(list(vec))

        # Check whether shifting the SCALED base round by Z_7 yields 0 repeated pairs
        r0_scaled = [[map_pt(u) for u in grp] for grp in sched[0]]
        seen: set[tuple[int, int]] = set()
        coll = False
        for t in range(7):
            for grp in r0_scaled:
                sgrp = sorted((u // 7) * 7 + ((u % 7) + t) % 7 for u in grp)
                for a, b in itertools.combinations(sgrp, 2):
                    if (a, b) in seen:
                        coll = True
                        break
                    seen.add((a, b))
                if coll:
                    break
            if coll:
                break
        if not coll:
            zero_collision_count += 1

    return {
        "total_non_diagonal_scalings": nondiag_total,
        "preserve_diagonal_z7_action": z7_equivariant_count,
        "collision_free_when_re_expanded_by_z7": zero_collision_count,
        "sample_preserving_scalings": sample_preserving,
    }


def main() -> int:
    t0 = time.monotonic()
    print("[Track 2] Re-enumerating 5xZ_7 transversal bases...", flush=True)
    base_rounds, schedules, all_raw_brs, all_raw_scheds, _ = enumerate_216_bases()
    raw_count = len(schedules)
    raw_unfiltered_count = len(all_raw_scheds)
    dup_covered_pairs = raw_unfiltered_count - raw_count
    print(
        f"  Enumerated {raw_unfiltered_count} canonical base rounds "
        f"({raw_count} distinct covered-pair sets, {dup_covered_pairs} duplicate covered-pair sets; "
        f"{time.monotonic() - t0:.2f}s).",
        flush=True,
    )
    assert raw_count == 216, f"Expected 216 distinct covered-pair sets, got {raw_count}"

    # Verify all 240 raw canonical base rounds collapse into the exact same normalizer class(es)
    raw_norm_classes: dict[tuple[tuple[tuple[int, ...], ...], ...], list[int]] = defaultdict(list)
    for idx, sched in enumerate(all_raw_scheds):
        raw_norm_classes[canonical_normalizer_rep(sched, check_all_21=False)].append(idx)

    # Exact stabilizer order of sched[0] inside the (3 x 6 x 120 = 2,160) base-round group
    # and the (21 x 6 x 120 = 15,120) 7-round group
    s0 = schedules[0]
    r0_set = frozenset(frozenset(g) for g in s0[0])
    stab_base = 0
    stab_21 = 0
    all_perms = list(itertools.permutations(range(5)))
    for r_idx, rnd in enumerate(s0):
        rnd_og = [[(u // 7, u % 7) for u in g] for g in rnd]
        for fg in (g for g in rnd_og if len(g) == 5):
            b = [0] * 5
            for o, e in fg:
                b[o] = (-e) % 7
            sh = [[(o, (e + b[o]) % 7) for o, e in g] for g in rnd_og]
            for a in range(1, 7):
                sc = [[(o, (a * e) % 7) for o, e in g] for g in sh]
                for perm in all_perms:
                    cand = frozenset(frozenset(perm[o] * 7 + e for o, e in g) for g in sc)
                    if cand == r0_set:
                        if r_idx == 0:
                            stab_base += 1
                        stab_21 += 1

    # 2. Exact normalizer quotient over (Z_7^5 ><| Z_6^diag) ><| S_5 + choice of any of 21 five-groups
    t_q = time.monotonic()
    norm_classes: dict[tuple[tuple[tuple[int, ...], ...], ...], list[int]] = defaultdict(list)
    for idx, sched in enumerate(schedules):
        rep = canonical_normalizer_rep(sched, check_all_21=False)
        norm_classes[rep].append(idx)

    # Verify explicitly on first 10 bases (and one from each class) that checking ALL 21 five-groups
    # yields the exact same canonical representative as checking the 3 base five-groups in round 0.
    class_reps = sorted(norm_classes.items(), key=lambda kv: (-len(kv[1]), kv[1][0]))
    for rep, idxs in class_reps:
        rep21 = canonical_normalizer_rep(schedules[idxs[0]], check_all_21=True)
        assert rep21 == rep, f"21-group check differed from 3-group check on base {idxs[0]}"

    class_sizes = [len(idxs) for _, idxs in class_reps]
    norm_elapsed = time.monotonic() - t_q
    print(
        f"  Normalizer quotient: {len(class_reps)} classes, sizes={class_sizes} "
        f"(sum={sum(class_sizes)}, {norm_elapsed:.2f}s).",
        flush=True,
    )

    # 3. Full design-isomorphism check (unlabeled block design AND resolvable design)
    t_d = time.monotonic()
    n_cls = len(class_reps)
    rep_scheds = [schedules[idxs[0]] for _, idxs in class_reps]
    inc_unres = [build_incidence_graph(s, include_rounds=False) for s in rep_scheds]
    inv_unres = [wl_invariant(adj, col) for adj, col in inc_unres]

    # Exact union-find merging under exact unlabeled block-design isomorphism
    parent = list(range(n_cls))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra

    colliding_invariant_pairs = 0
    iso_merged_pairs = 0
    iso_pairs_detail: list[dict[str, Any]] = []
    for i in range(n_cls):
        for j in range(i + 1, n_cls):
            if inv_unres[i] != inv_unres[j]:
                continue
            colliding_invariant_pairs += 1
            is_iso, _ = are_colored_graphs_isomorphic(
                inc_unres[i][0], inc_unres[i][1],
                inc_unres[j][0], inc_unres[j][1],
            )
            if is_iso:
                iso_merged_pairs += 1
                union(i, j)
                iso_pairs_detail.append({"class_i": i, "class_j": j})

    design_groups: dict[int, list[int]] = defaultdict(list)
    for i in range(n_cls):
        design_groups[find(i)].append(i)
    design_classes = list(design_groups.values())
    design_class_sizes = sorted(
        (sum(class_sizes[c] for c in grp) for grp in design_classes),
        reverse=True,
    )

    # Also check resolvable design isomorphism (preserving parallel classes / rounds)
    inc_res = [build_incidence_graph(s, include_rounds=True) for s in rep_scheds]
    inv_res = [wl_invariant(adj, col) for adj, col in inc_res]
    res_colliding = 0
    res_merged = 0
    for i in range(n_cls):
        for j in range(i + 1, n_cls):
            if inv_res[i] != inv_res[j]:
                continue
            res_colliding += 1
            is_iso, _ = are_colored_graphs_isomorphic(
                inc_res[i][0], inc_res[i][1],
                inc_res[j][0], inc_res[j][1],
            )
            if is_iso:
                res_merged += 1

    # Also test all 6^5 - 6 = 7,770 non-diagonal orbit scalings on class 0
    nondiag_check = check_non_diagonal_scalings(rep_scheds[0])
    print(
        f"  Design-iso check: {len(design_classes)} unlabeled design classes "
        f"(colliding WL pairs={colliding_invariant_pairs}, merged={iso_merged_pairs}; "
        f"resolvable WL collisions={res_colliding}, merged={res_merged}; "
        f"non-diag Z7-equiv={nondiag_check['preserve_diagonal_z7_action']}/{nondiag_check['total_non_diagonal_scalings']}, "
        f"re-expand-clean={nondiag_check['collision_free_when_re_expanded_by_z7']}, "
        f"{time.monotonic() - t_d:.2f}s).",
        flush=True,
    )

    # 4. For each true non-isomorphic design class representative, verify 2-round SAT -> R=9 & G_bar
    sat_extension_by_class: list[dict[str, Any]] = []
    complement_graphs_by_class: list[dict[str, Any]] = []
    all_5k33_k5 = True
    all_sat = True

    for d_idx, norm_members in enumerate(design_classes):
        rep_norm_idx = norm_members[0]
        base_idx = class_reps[rep_norm_idx][1][0]
        sched7 = schedules[base_idx]
        ts = time.monotonic()
        status, sol9 = solve_prefix_sat_status(
            participants=35,
            group_sizes=[4] * 5 + [5] * 3,
            prefix_rounds=sched7,
            target_rounds=9,
            time_limit_sec=30.0,
        )
        dt = time.monotonic() - ts
        if status != "SAT" or sol9 is None:
            all_sat = False
            sat_extension_by_class.append({
                "design_class": d_idx,
                "normalizer_classes": norm_members,
                "representative_base_idx": base_idx,
                "total_bases_in_class": sum(class_sizes[c] for c in norm_members),
                "sat_status": status,
                "elapsed_sec": round(dt, 4),
            })
            continue

        ok, vmsg, _ = verify_schedule_subprocess(
            sol9, 35, [4] * 5 + [5] * 3, expected_rounds=9
        )
        assert ok, f"Class {d_idx} (base {base_idx}) failed verify_sgp.py: {vmsg}"
        comp = classify_complement_graph(35, sol9)
        if not comp["is_5K33_plus_K5"]:
            all_5k33_k5 = False

        sat_extension_by_class.append({
            "design_class": d_idx,
            "normalizer_classes": norm_members,
            "representative_base_idx": base_idx,
            "representative_base_round": base_rounds[base_idx],
            "total_bases_in_class": sum(class_sizes[c] for c in norm_members),
            "sat_status": "SAT",
            "verified": True,
            "verify_msg": vmsg,
            "elapsed_sec": round(dt, 4),
        })
        complement_graphs_by_class.append({
            "design_class": d_idx,
            "representative_base_idx": base_idx,
            **comp,
        })
        print(
            f"  Class {d_idx} (bases={sum(class_sizes[c] for c in norm_members)}, rep={base_idx}): "
            f"SAT ({dt:.3f}s) | G_bar={comp['component_counts']} deg={comp['deg_counts']} "
            f"5K33+K5={comp['is_5K33_plus_K5']}",
            flush=True,
        )

    out = {
        "problem": "social-golfer-35-5-3",
        "group": "5 x Z_7",
        "raw_bases_enumerated": raw_count,
        "raw_canonical_base_rounds_without_pair_dedup": raw_unfiltered_count,
        "duplicate_covered_pair_sets": dup_covered_pairs,
        "raw_240_normalizer_isomorphism_classes": len(raw_norm_classes),
        "raw_240_normalizer_class_sizes": sorted((len(v) for v in raw_norm_classes.values()), reverse=True),
        "stabilizer_order_base_round_in_2160": stab_base,
        "stabilizer_order_7round_in_15120": stab_21,
        "normalizer_group": "(Z_7^5 ><| Z_6^diag) ><| S_5 with choice of any of 21 five-groups",
        "normalizer_transforms_per_base": 21 * 6 * 120,
        "normalizer_isomorphism_classes": len(class_reps),
        "class_sizes": class_sizes,
        "design_isomorphism_classes": len(design_classes),
        "design_class_sizes": design_class_sizes,
        "design_wl_collisions": colliding_invariant_pairs,
        "design_iso_merged_pairs": iso_merged_pairs,
        "resolvable_design_wl_collisions": res_colliding,
        "resolvable_design_iso_merged_pairs": res_merged,
        "non_diagonal_scaling_check": nondiag_check,
        "all_classes_extend_to_R9": all_sat,
        "all_classes_yield_5K33_plus_K5": all_5k33_k5,
        "sat_extension_by_class": sat_extension_by_class,
        "complement_graphs_by_class": complement_graphs_by_class,
        "total_elapsed_sec": round(time.monotonic() - t0, 2),
    }

    ARTIFACTS_DIR.mkdir(parents=True, exist_ok=True)
    quot_path = ARTIFACTS_DIR / "z7_census_quotient.json"
    quot_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")

    # Update z7_census_35_5_3.json with quotient summary fields
    c_path = ARTIFACTS_DIR / "z7_census_35_5_3.json"
    census = json.loads(c_path.read_text(encoding="utf-8")) if c_path.exists() else {}
    census.update({
        "raw_canonical_base_rounds_without_pair_dedup": raw_unfiltered_count,
        "duplicate_covered_pair_sets": dup_covered_pairs,
        "normalizer_isomorphism_classes": len(class_reps),
        "normalizer_class_sizes": class_sizes,
        "raw_240_normalizer_class_sizes": sorted((len(v) for v in raw_norm_classes.values()), reverse=True),
        "stabilizer_order_base_round_in_2160": stab_base,
        "stabilizer_order_7round_in_15120": stab_21,
        "design_isomorphism_classes": len(design_classes),
        "design_class_sizes": design_class_sizes,
        "all_classes_yield_5K33_plus_K5": all_5k33_k5,
        "quotient_artifact": "paper_artifacts/z7_census_quotient.json",
    })
    c_path.write_text(json.dumps(census, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {quot_path} and updated {c_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
