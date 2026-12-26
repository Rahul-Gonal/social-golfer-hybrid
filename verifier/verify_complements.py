#!/usr/bin/env python3
"""Independent pure-stdlib verifier and missing-pair complement graph certifier.

Validates the four accepted solveopenproblems.com SGP/SGA records:
  - social-golfer-35-5-3.txt (N=35, 4^5 5^3, R=9) -> G_bar ~= 5 K_{3,3} + K_5
  - social-golfer-36-4-4.txt (N=36, 4^4 5^4, R=9) -> G_bar ~= 4 K_{3,4} + K_4 + 4 K_1
  - social-golfer-33-7-1.txt (N=33, 4^7 5^1, R=9) -> component & degree diagnostics
  - social-golfer-34-6-2.txt (N=34, 4^6 5^2, R=9) -> component & degree diagnostics
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
import itertools
import json
import math
import pathlib
import sys
from typing import Any


MAX_PAYLOAD_BYTES = 8192

TARGETS: tuple[tuple[str, int, list[int], int], ...] = (
    ("social-golfer-35-5-3.txt", 35, [4] * 5 + [5] * 3, 9),
    ("social-golfer-36-4-4.txt", 36, [4] * 4 + [5] * 4, 9),
    ("social-golfer-33-7-1.txt", 33, [4] * 7 + [5] * 1, 9),
    ("social-golfer-34-6-2.txt", 34, [4] * 6 + [5] * 2, 9),
)


def verify_and_build_complement(
    path: pathlib.Path,
    participants: int,
    group_sizes: list[int],
    expected_rounds: int,
) -> tuple[list[set[int]], list[tuple[int, int]]]:
    """Independently verify schedule JSON and build its missing-pair complement graph."""
    raw = path.read_bytes()
    if len(raw) > MAX_PAYLOAD_BYTES:
        raise ValueError(f"{path.name}: payload {len(raw)} bytes > {MAX_PAYLOAD_BYTES}")

    text = raw.decode("ascii")
    data: Any = json.loads(text)
    if not isinstance(data, list) or len(data) != expected_rounds:
        raise ValueError(
            f"{path.name}: expected {expected_rounds} rounds, got {type(data).__name__}"
        )

    expected_sorted_sizes = sorted(group_sizes)
    used_pairs: set[tuple[int, int]] = set()
    deg_used = [0] * participants

    for r_idx, rnd in enumerate(data):
        if not isinstance(rnd, list) or len(rnd) != len(group_sizes):
            raise ValueError(f"{path.name}: round {r_idx} malformed group count")
        seen_in_round: set[int] = set()
        sizes_in_round: list[int] = []
        for grp in rnd:
            if not isinstance(grp, list):
                raise ValueError(f"{path.name}: round {r_idx} contains non-list group")
            sizes_in_round.append(len(grp))
            for member in grp:
                if type(member) is not int or member < 0 or member >= participants:
                    raise ValueError(f"{path.name}: invalid participant {member!r} in round {r_idx}")
                if member in seen_in_round:
                    raise ValueError(f"{path.name}: duplicate participant {member} in round {r_idx}")
                seen_in_round.add(member)
            for member in grp:
                deg_used[member] += len(grp) - 1
            for u, v in itertools.combinations(grp, 2):
                pair = (u, v) if u < v else (v, u)
                if pair in used_pairs:
                    raise ValueError(f"{path.name}: repeated pair {pair} in round {r_idx}")
                used_pairs.add(pair)

        if sorted(sizes_in_round) != expected_sorted_sizes:
            raise ValueError(
                f"{path.name}: round {r_idx} sizes {sorted(sizes_in_round)} != {expected_sorted_sizes}"
            )
        if len(seen_in_round) != participants:
            raise ValueError(f"{path.name}: round {r_idx} missing participants")

    adj: list[set[int]] = [set() for _ in range(participants)]
    edges: list[tuple[int, int]] = []
    for u in range(participants):
        for v in range(u + 1, participants):
            if (u, v) not in used_pairs:
                adj[u].add(v)
                adj[v].add(u)
                edges.append((u, v))

    expected_edges = math.comb(participants, 2) - len(used_pairs)
    if len(edges) != expected_edges:
        raise ValueError(f"{path.name}: complement edge count mismatch")
    for v in range(participants):
        if deg_used[v] + len(adj[v]) != participants - 1:
            raise ValueError(f"{path.name}: degree complementarity failed for vertex {v}")

    return adj, edges


def connected_components(adj: list[set[int]]) -> list[list[int]]:
    """Return sorted list of connected component vertex lists."""
    n = len(adj)
    visited = [False] * n
    comps: list[list[int]] = []
    for start in range(n):
        if visited[start]:
            continue
        comp: list[int] = []
        q = deque([start])
        visited[start] = True
        while q:
            u = q.popleft()
            comp.append(u)
            for w in sorted(adj[u]):
                if not visited[w]:
                    visited[w] = True
                    q.append(w)
        comp.sort()
        comps.append(comp)
    comps.sort(key=lambda c: (-len(c), c[0]))
    return comps


def classify_component(adj: list[set[int]], comp: list[int]) -> str:
    """Certify exact isomorphism type (K_1, K_m, K_{a,b}) or general diagnostic label."""
    k = len(comp)
    if k == 1:
        return "K_1"

    comp_set = set(comp)
    degs = [len(adj[v] & comp_set) for v in comp]
    edge_count = sum(degs) // 2

    if all(d == k - 1 for d in degs) and edge_count == math.comb(k, 2):
        return f"K_{k}"

    # Check exact bipartiteness and completeness between parts
    color: dict[int, int] = {comp[0]: 0}
    q = deque([comp[0]])
    bipartite = True
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in comp_set:
                continue
            if w not in color:
                color[w] = 1 - color[u]
                q.append(w)
            elif color[w] == color[u]:
                bipartite = False

    if bipartite:
        part0 = [v for v in comp if color[v] == 0]
        part1 = [v for v in comp if color[v] == 1]
        a, b = sorted((len(part0), len(part1)))
        is_complete_bip = (
            edge_count == a * b
            and all(len(adj[v] & set(part1)) == len(part1) for v in part0)
            and all(len(adj[v] & set(part0)) == len(part0) for v in part1)
        )
        if is_complete_bip:
            return f"K_{{{a},{b}}}"

    return f"C_{k}(e={edge_count})"


def compute_graph_diagnostics(adj: list[set[int]], edges: list[tuple[int, int]]) -> dict[str, Any]:
    """Compute exact degree counts, triangle count, girth, and bipartiteness."""
    n = len(adj)
    deg_seq = sorted((len(adj[v]) for v in range(n)), reverse=True)
    deg_counts = dict(sorted(Counter(deg_seq).items()))

    tri_count = 0
    for u, v in edges:
        common = adj[u] & adj[v]
        tri_count += sum(1 for w in common if w > v)

    bipartite = True
    color = [-1] * n
    for start in range(n):
        if color[start] != -1:
            continue
        color[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if color[w] == -1:
                    color[w] = 1 - color[u]
                    q.append(w)
                elif color[w] == color[u]:
                    bipartite = False

    best_girth: int | None = None
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if best_girth is not None and 2 * dist[u] + 1 >= best_girth:
                break
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    parent[w] = u
                    q.append(w)
                elif parent[u] != w:
                    cyc = dist[u] + dist[w] + 1
                    if best_girth is None or cyc < best_girth:
                        best_girth = cyc

    return {
        "vertices": n,
        "missing_edges": len(edges),
        "deg_counts": deg_counts,
        "triangle_count": tri_count,
        "girth": best_girth,
        "bipartite": bipartite,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify accepted Social Golfer records and certify complement graphs G_bar"
    )
    default_records = pathlib.Path(__file__).resolve().parent.parent / "records"
    parser.add_argument(
        "records_dir",
        nargs="?",
        default=str(default_records),
        help="Path to directory containing social-golfer-*.txt records",
    )
    args = parser.parse_args(argv)
    records_dir = pathlib.Path(args.records_dir)

    for filename, n, sizes, rounds in TARGETS:
        path = records_dir / filename
        if not path.is_file():
            print(f"ERROR: missing record file {path}", file=sys.stderr)
            return 1

        adj, edges = verify_and_build_complement(path, n, sizes, rounds)
        comps = connected_components(adj)
        labels = [classify_component(adj, c) for c in comps]
        label_counts = Counter(labels)
        diag = compute_graph_diagnostics(adj, edges)

        if filename == "social-golfer-35-5-3.txt":
            if label_counts != Counter({"K_{3,3}": 5, "K_5": 1}) or diag["missing_edges"] != 55:
                print(f"ERROR: {filename} complement mismatch: {dict(label_counts)}", file=sys.stderr)
                return 1
            print(
                f"CERTIFIED {filename}: R={rounds}, |V|=35, |E_miss|=55, "
                f"G_bar ~= 5 K_{{3,3}} + K_5, deg_counts={diag['deg_counts']}"
            )
        elif filename == "social-golfer-36-4-4.txt":
            if (
                label_counts != Counter({"K_{3,4}": 4, "K_4": 1, "K_1": 4})
                or diag["missing_edges"] != 54
            ):
                print(f"ERROR: {filename} complement mismatch: {dict(label_counts)}", file=sys.stderr)
                return 1
            print(
                f"CERTIFIED {filename}: R={rounds}, |V|=36, |E_miss|=54, "
                f"G_bar ~= 4 K_{{3,4}} + K_4 + 4 K_1, deg_counts={diag['deg_counts']}"
            )
        else:
            comp_sizes = [len(c) for c in comps]
            print(
                f"DIAGNOSED {filename}: R={rounds}, |V|={n}, |E_miss|={diag['missing_edges']}, "
                f"components={len(comps)} {comp_sizes}, deg_counts={diag['deg_counts']}, "
                f"triangles={diag['triangle_count']}, girth={diag['girth']}, bipartite={diag['bipartite']}"
            )

    return 0


if __name__ == "__main__":
    sys.exit(main())
