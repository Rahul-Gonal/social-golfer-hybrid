# Walkthrough: `social-golfer-35-5-3` (`R = 9`, Optimal)

This annotated walkthrough was extracted directly from [`records/social-golfer-35-5-3.txt`](../records/social-golfer-35-5-3.txt) and verified using [`verifier/verify_sgp.py`](../verifier/verify_sgp.py) and [`verifier/verify_complements.py`](../verifier/verify_complements.py).

## 1. Parameters & Verification

| Property | Value |
| :--- | :--- |
| Participants ($v$) | `35` (`0..34`) |
| Group sizes per round | `4^5 5^3` (`[4, 4, 4, 4, 4, 5, 5, 5]`) |
| Pairs per round | $5\binom{4}{2} + 3\binom{5}{2} = 30 + 30 = 60$ |
| Total pairs $\binom{35}{2}$ | `595` |
| Rounds achieved ($R$) | `9` (optimal ceiling $R_{\max} = \lfloor 595/60 \rfloor = 9$) |
| Pairs covered | `540 / 595` (`55` missing edges in $\overline{G}_{35}$) |
| Size-5 memberships per player ($b_g$) | `b_g ∈ {3, 4}` (`5` hub players with `b_g = 3`; `30` players with `b_g = 4`) |
| `verify_sgp.py` output | `VALID rounds=9 pairs_covered=540/595 min_deg=30 max_deg=31 max_possible_deg=34` |
| Complement graph $\overline{G}_{35}$ | $5\,K_{3,3} \sqcup K_5$ (`degree counts {3: 30, 4: 5}`, `6` components) |

Partition the 35 players into 5 regular $\mathbb{Z}_7$-orbits:

$$O_i = \{7i, 7i+1, \dots, 7i+6\} \quad (i = 0, 1, 2, 3, 4).$$

---

## 2. Round 0 (Cyclic Base Round) & Rounds 1–6 ($\mathbb{Z}_7$ Orbit Action)

Programmatic checking confirms that **every round $r \in \{0, 1, 2, 3, 4, 5, 6\}$ is the exact diagonal $\mathbb{Z}_7$ cyclic shift** of Round 0 by $+r \pmod 7$ within each orbit $O_i$:

$$\sigma_r(7i + x) = 7i + ((x + r) \bmod 7).$$

Notice that every group in Round 0 is a **transversal** of the 5 orbits (it meets each $O_i$ in at most one player), so zero intra-orbit pairs are consumed in Rounds 0–6.

**Round 0 (base round):**
- Size-4 groups: `[0, 10, 19, 34]`, `[3, 11, 24, 32]`, `[4, 17, 21, 30]`, `[5, 12, 20, 27]`, `[9, 14, 23, 28]`
- Size-5 groups: `[1, 7, 18, 26, 29]`, `[2, 13, 16, 22, 33]`, `[6, 8, 15, 25, 31]`

**Rounds 1–6 (exact shifts $\sigma_1, \dots, \sigma_6$ of Round 0):**
- **Round 1 ($\sigma_1$):** `[[1, 11, 20, 28], [4, 12, 25, 33], [5, 18, 22, 31], [6, 13, 14, 21], [10, 15, 24, 29], [0, 9, 16, 26, 32], [2, 8, 19, 27, 30], [3, 7, 17, 23, 34]]`
- **Round 2 ($\sigma_2$):** `[[0, 7, 15, 22], [2, 12, 14, 29], [5, 13, 26, 34], [6, 19, 23, 32], [11, 16, 25, 30], [1, 10, 17, 27, 33], [3, 9, 20, 21, 31], [4, 8, 18, 24, 28]]`
- **Round 3 ($\sigma_3$):** `[[0, 20, 24, 33], [1, 8, 16, 23], [3, 13, 15, 30], [6, 7, 27, 28], [12, 17, 26, 31], [2, 11, 18, 21, 34], [4, 10, 14, 22, 32], [5, 9, 19, 25, 29]]`
- **Round 4 ($\sigma_4$):** `[[0, 8, 21, 29], [1, 14, 25, 34], [2, 9, 17, 24], [4, 7, 16, 31], [13, 18, 27, 32], [3, 12, 19, 22, 28], [5, 11, 15, 23, 33], [6, 10, 20, 26, 30]]`
- **Round 5 ($\sigma_5$):** `[[1, 9, 22, 30], [2, 15, 26, 28], [3, 10, 18, 25], [5, 8, 17, 32], [7, 19, 21, 33], [0, 11, 14, 27, 31], [4, 13, 20, 23, 29], [6, 12, 16, 24, 34]]`
- **Round 6 ($\sigma_6$):** `[[2, 10, 23, 31], [3, 16, 27, 29], [4, 11, 19, 26], [6, 9, 18, 33], [8, 20, 22, 34], [0, 13, 17, 25, 28], [1, 12, 15, 21, 32], [5, 7, 14, 24, 30]]`

After Rounds 0–6, all $7 \times 60 = 420$ inter-orbit pairs are covered, and **every** intra-orbit pair inside each $O_i$ remains completely unused.

---

## 3. Rounds 7–8 (Hub-Sharing $K_4$s & Transversal 5-Groups)

Rounds 7 and 8 select one **hub vertex** $h_i \in O_i$ per orbit — exactly the 5 vertices with `b_g = 3` (`[1, 13, 19, 24, 31]`) — and partition the remaining 6 vertices of each $O_i$ into two triples $A_i, B_i$:

| Orbit $O_i$ | Hub $h_i$ ($b_g=3$) | Round 7 $K_4$ ($\{h_i\} \cup A_i$) | Round 8 $K_4$ ($\{h_i\} \cup B_i$) | Missing $K_{3,3}$ ($A_i \times B_i$) |
| :--- | :---: | :--- | :--- | :--- |
| $O_0 = \{0..6\}$ | `1` | `[0, 1, 2, 6]` | `[1, 3, 4, 5]` | `{0, 2, 6} \| {3, 4, 5}` |
| $O_1 = \{7..13\}$ | `13` | `[7, 11, 12, 13]` | `[8, 9, 10, 13]` | `{7, 11, 12} \| {8, 9, 10}` |
| $O_2 = \{14..20\}$ | `19` | `[17, 18, 19, 20]` | `[14, 15, 16, 19]` | `{14, 15, 16} \| {17, 18, 20}` |
| $O_3 = \{21..27\}$ | `24` | `[22, 23, 24, 25]` | `[21, 24, 26, 27]` | `{21, 26, 27} \| {22, 23, 25}` |
| $O_4 = \{28..34\}$ | `31` | `[29, 30, 31, 32]` | `[28, 31, 33, 34]` | `{28, 33, 34} \| {29, 30, 32}` |

The three **transversal 5-groups** in each final round pack the remaining 15 non-hub vertices across the 5 orbits (avoiding all 5 hubs):

- **Round 7 transversal 5-groups:**
  - `[3, 8, 14, 26, 33]`
  - `[4, 9, 15, 27, 34]`
  - `[5, 10, 16, 21, 28]`
- **Round 8 transversal 5-groups:**
  - `[0, 12, 18, 23, 30]`
  - `[2, 7, 20, 25, 32]`
  - `[6, 11, 17, 22, 29]`

Notice why this closes the remaining pairs so cleanly: in Rounds 0–6, every inter-orbit pair not yet covered forms a matching-free set of 30 inter-orbit edges covered by those 6 transversal 5-groups, leaving **only** the 10 hub-to-hub pairs and the $5 \times 9 = 45$ intra-orbit cross-pairs uncovered ($10 + 45 = 55$).

---

## 4. Exact Vertex Sets of $\overline{G}_{35} \cong 5\,K_{3,3} \sqcup K_5$

Extracted directly from [`verifier/verify_complements.py`](../verifier/verify_complements.py):

- **5 copies of $K_{3,3}$ (45 edges total):**
  1. `[0, 2, 3, 4, 5, 6]` — bipartition `[0, 2, 6]` $\leftrightarrow$ `[3, 4, 5]`
  2. `[7, 8, 9, 10, 11, 12]` — bipartition `[7, 11, 12]` $\leftrightarrow$ `[8, 9, 10]`
  3. `[14, 15, 16, 17, 18, 20]` — bipartition `[14, 15, 16]` $\leftrightarrow$ `[17, 18, 20]`
  4. `[21, 22, 23, 25, 26, 27]` — bipartition `[21, 26, 27]` $\leftrightarrow$ `[22, 23, 25]`
  5. `[28, 29, 30, 32, 33, 34]` — bipartition `[28, 33, 34]` $\leftrightarrow$ `[29, 30, 32]`
- **1 copy of $K_5$ (10 edges total):**
  - `[1, 13, 19, 24, 31]` (the 5 hub vertices, each with $b_g = 3$ and complement degree `4`).

Total missing edges: $5 \times 9 + 10 = 55$, matching $\binom{35}{2} - 9 \times 60 = 595 - 540 = 55$.
