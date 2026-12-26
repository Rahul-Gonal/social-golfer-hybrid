# social-golfer-hybrid

[![CI](https://github.com/Rahul-Gonal/social-golfer-hybrid/actions/workflows/ci.yml/badge.svg)](https://github.com/Rahul-Gonal/social-golfer-hybrid/actions/workflows/ci.yml)

Hybrid algebraic + C++23 bitmask + CaDiCaL 1.9.5 SAT/LNS solver suite for the Social Golfer Problem (`SGP`) and Social Golfer Problem with Adjacent Group Sizes (`SGA`), establishing:

- **18 verified Adjacent-Size SGA improvements** over Miller, Valkov & Abel (*Symmetry*, 2026, 18, 269), including **4 accepted `solveopenproblems.com` records** and **3 targets closed to the pair-counting ceiling**.
- **2 independent uniform SGP rediscoveries** matching/improving Table 4 (`sgp-45-5` at `R=10`, `sgp-66-6` at `R=12`; prior art: Witt-Dörring, Sept 28, 2026, DOI [`10.5281/zenodo.23022519`](https://doi.org/10.5281/zenodo.23022519)).
- **2 DRAT-certified exact UNSAT maximality proofs** (`sga-13-3-1-k34` and `sga-14-2-2-k34`, proving `R=5` impossible and `max R=4`).
- **1 unique `5 × Z_7` normalizer quotient class** collapsing all 240 raw canonical base rounds (216 distinct covered-pair sets) for `social-golfer-35-5-3` into a single isomorphism class with complement graph `5 K_{3,3} ⊔ K_5`.

For a step-by-step annotated construction of the headline record, see [`examples/social-golfer-35-5-3-walkthrough.md`](examples/social-golfer-35-5-3-walkthrough.md).

---

## Repository Layout: `records/` vs `results/`

- **`records/*.txt` (6 files):** Compact ASCII JSON site-submission payloads (`≤ 8,192` bytes each) for the `solveopenproblems.com` targets (`social-golfer-25-5-1`, `26-4-2`, `33-7-1`, `34-6-2`, `35-5-3`, `36-4-4`).
- **`results/BEST_*.json` (20 files):** All 20 verified best schedules (the 18 SGA improvements plus the 2 uniform SGP rediscoveries).
- **`paper_artifacts/`:** Consolidated audit JSON (`master_results.json`), LaTeX summary table (`results_table.tex`), `5 × Z_7` census and quotient artifacts, and committed DRAT UNSAT certificates (`unsat_certificates/*.{cnf,drat,json}`).
- **`verifier/`:** Pure Python 3 stdlib verifiers (`verify_sgp.py`, `verify_complements.py`, `verify_drat.py`, and single-command runner `verify_all.py`).

---

## 1. Methodology

1. **Finite-Group Cayley Action (`m × G + f`):**
   - Decomposes $v = m p + f$ participants into $m$ regular $G$-orbits ($|G| = p \le r$) plus $f$ fixed points (supporting $\mathbb{Z}_p$, $D_4$, $\mathbb{Z}_2 \times \mathbb{Z}_4$, $\mathbb{Z}_2^3$, etc. in [`src/sgp_algebra.py`](src/sgp_algebra.py)).
   - Single-orbit $\mathbb{Z}_v$ only prohibits $c_d > 1$ when all $v$ shifts are used; using a proper subset $T \subset \mathbb{Z}_v$ couples shift spacing directly to group partitions. Decomposing $v = mp + f$ with $|G| = p \le r$ and applying all $p$ elements of $G$ yields clean, independent orbit-incidence rules whose collision-free base rounds are enumerated by CaDiCaL 1.9.5.
2. **Finite-Field `GF(q)` Punctured & Augmented `RTD(k, q)`:**
   - Constructs exact resolvable transversal designs $\mathrm{RTD}(k, q)$ over $\mathrm{GF}(q)$ ($q \in \{5, 7, 8, 9, 11, 13\}$), then punctures or augments points/blocks (`RBIBD(37, 4, 1)` seeds, `RTD(4, 8)`, `RTD(4, 9)`) to seed adjacent-size `(4, 5)` and `(5, 6)` schedules.
   - `social-golfer-33-7-1`, `34-6-2`, `35-5-3`, and `36-4-4` baselines in Miller, Valkov & Abel (2026) are obtained by puncturing `RTD(5, 8)` (`RTD(5, 8) - 7`, `- 6`, `- 5`, and `- 4`, respectively), verified in [`paper_artifacts/master_results.json`](paper_artifacts/master_results.json).
3. **C++23 Bitmask Local Search & Tabu/LNS ([`src/sgp_bitmask_search.cpp`](src/sgp_bitmask_search.cpp)):**
   - Multi-threaded 64-bit bitmask collision/degree tracking with incremental swap evaluation, Zobrist deduplication, and prefix export (`--export-jsonl`). Automatically skipped in [`src/run_suite.py`](src/run_suite.py) whenever $v > 64$.
4. **CaDiCaL 1.9.5 SAT Finisher & SAT-LNS Repair ([`src/sgp_sat_finisher.py`](src/sgp_sat_finisher.py)):**
   - Extends algebraic or bitmask prefixes to exact $0$-collision schedules using sequential counter cardinality constraints and iterative subset-destruction LNS.
5. **Independent Pure-Stdlib Verifiers (`verifier/`, pure Python 3 stdlib only; locked `0o444` locally):**
   - [`verifier/verify_sgp.py`](verifier/verify_sgp.py): validates ASCII JSON ($\le 8192$ bytes), group sizes, round partitions, zero repeated pairs, and theoretical upper bound $\min(R_{\text{pair}}, R_{\text{degree}})$.
   - [`verifier/verify_complements.py`](verifier/verify_complements.py): independently verifies the 4 `solveopenproblems.com` records and certifies exact missing-pair complement graph decompositions $\overline{G}$.
   - [`verifier/verify_drat.py`](verifier/verify_drat.py): standalone DRAT proof verifier supporting RUP, RAT, and clause deletions (`d ...`), with `--self-test` coverage for valid RUP/deletion, non-trivial RAT, corrupted clause rejection, and truncated proof rejection.
   - [`verifier/verify_all.py`](verifier/verify_all.py): single-command integrity runner covering verifier self-tests, all 26 schedule files, complement certifications, `unsat_audit.json` hashes, `SHA256SUMS.txt`, and optional `--with-drat` proof checking.

---

## 2. Headline Results

### A. 18 Verified Adjacent-Size SGA Improvements (Miller, Valkov & Abel, 2026)

Records marked **`★ Accepted`** are verified `solveopenproblems.com` records (`records/social-golfer-*.txt`).

| Target | $v$ | Group Sizes | Prev Best / Baseline | Achieved $R$ | Bound | $\|E_{\text{miss}}\|$ | Status / Notes |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :--- |
| `sga-16-4-1-k34` | 16 | $3^4, 4^1$ | 5 | **6** | 6 | 12 | **Closed** ($R = R_{\max}$) |
| `social-golfer-25-5-1` | 25 | $4^5, 5^1$ | 5 | **6** | 7 | 60 | New Record |
| `social-golfer-26-4-2` | 26 | $4^4, 5^2$ | 5 | **6** | 7 | 61 | New Record |
| `sga-31-5-1-k56` | 31 | $5^5, 6^1$ | 2 | **6** | 7 | 75 | New Record |
| `sga-32-4-2-k56` | 32 | $5^4, 6^2$ | 3 | **4** | 7 | 216 | New Record |
| `sga-33-3-3-k56` | 33 | $5^3, 6^3$ | 3 | **4** | 7 | 228 | New Record |
| **`social-golfer-33-7-1`** | 33 | $4^7, 5^1$ | 8 (`RTD(5,8) - 7`) | **9** | 10 | 60 | **★ Accepted** (`solveopenproblems.com`) |
| `sga-34-2-4-k56` | 34 | $5^2, 6^4$ | 3 | **4** | 7 | 241 | New Record |
| **`social-golfer-34-6-2`** | 34 | $4^6, 5^2$ | 8 (`RTD(5,8) - 6`) | **9** | 10 | 57 | **★ Accepted** (`solveopenproblems.com`) |
| **`social-golfer-35-5-3`** | 35 | $4^5, 5^3$ | 8 (`RTD(5,8) - 5`) | **9** | 9 | 55 | **★ Accepted & Closed** ($R = R_{\max}$) |
| **`social-golfer-36-4-4`** | 36 | $4^4, 5^4$ | 8 (`RTD(5,8) - 4`) | **9** | 9 | 54 | **★ Accepted & Closed** ($R = R_{\max}$) |
| `sga-42-8-2-k45` | 42 | $4^8, 5^2$ | 8 | **10** | 12 | 181 | New Record |
| `sga-43-7-3-k45` | 43 | $4^7, 5^3$ | 8 | **10** | 12 | 183 | New Record |
| `sga-44-6-4-k45` | 44 | $4^6, 5^4$ | 8 | **10** | 12 | 186 | New Record |
| `sga-45-5-5-k45` | 45 | $4^5, 5^5$ | 8 | **10** | 12 | 190 | New Record |
| `sga-46-4-6-k45` | 46 | $4^4, 5^6$ | 8 | **10** | 12 | 195 | New Record |
| `sga-47-3-7-k45` | 47 | $4^3, 5^7$ | 8 | **9** | 12 | 289 | New Record |
| `sga-48-2-8-k45` | 48 | $4^2, 5^8$ | 8 | **9** | 12 | 300 | New Record |

### B. 2 Uniform SGP Improvements over Miller, Valkov & Abel (2026) Table 4 (Prior Art Cited)

Our generic `RTD(k, q) + LNS(drop=1)` engine independently rediscovered two uniform SGP constructions that improve upon Table 4 of Miller, Valkov & Abel (2026), without encoding any splitting lemma:

| Target | $v$ | Group Sizes | Table 4 Best | Achieved $R$ | Table 4 / Pair Bound | $\|E_{\text{miss}}\|$ | Stage / Notes |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :--- |
| `sgp-45-5` | 45 | $5^9$ | 9 (`RTD(5,9)`) | **10** | $10^*$ | 90 | `RTD(5,9)+LNS(drop=1)` (`30.46s`); see caveat below |
| `sgp-66-6` | 66 | $6^{11}$ | 11 (`RTD(6,11)`) | **12** | 13 | 165 | `RTD(6,11)+LNS(drop=1)` (`36.43s`) |

- **Prior Art:** Guido Witt-Dörring, *Parallel-Class Splitting and Constructive Lower Bounds for the Social Golfer Problem* (Zenodo preprint, Sept 28, 2026, DOI [`10.5281/zenodo.23022519`](https://doi.org/10.5281/zenodo.23022519)), proved $W(2p - 1, p) \ge 2p$, covering both `(45, 5)` at $R = 10$ and `(66, 6)` at $R = 12$.
- **`sgp-45-5` Caveat:** While Section 6.3 and Table 4 of Miller, Valkov & Abel (2026) list `MAX = 10*` (treating $\mathrm{RBIBD}(45, 5)$ as nonexistent), Lemma 3 lists $v = 45$ among *possible* exceptions (`except possibly when v ∈ {45, 345, 465, 645}`). Accordingly, `sgp-45-5` at $R = 10$ matches the paper's tabulated $10^*$ bound and is **not** claimed as a proof that $R = 11$ is impossible.

### C. Negative Results (No Improvement Within Budget)

- **Uniform SGP sweep** ([`results/uniform_sgp_sweep_summary.json`](results/uniform_sgp_sweep_summary.json), 120s/target budget): `sgp-55-5` ($R=11$, bound 13), `sgp-60-5` ($R=12$, bound 14), `sgp-42-6` ($R=7$, bound 8), `sgp-48-6` ($R=8$, bound 9), `sgp-54-6` ($R=9$, bound 10), and `sgp-72-6` ($R=13$, bound 14).
- **Table S3 finish pass** ([`results/table_s3_frontier_summary.json`](results/table_s3_frontier_summary.json), 90s/target budget): `sga-17-3-2-k34` ($R=5$, bound 6), `sga-18-2-3-k34` ($R=5$, bound 6), and `sga-19-1-4-k34` ($R=5$, bound 6) — all returned `DirectSAT(R=6) = UNKNOWN` within budget.
- **Small gaps** ([`results/small_gaps_summary.json`](results/small_gaps_summary.json)): `sga-22-3-2-k45` ($R=5$, bound 6) and `sga-23-2-3-k45` ($R=5$, bound 6) yielded `NO_IMPROVEMENT` within budget.

### D. DRAT-Certified Exact UNSAT Maximality Proofs (`paper_artifacts/unsat_certificates/`)

Minimal provably-WLOG clean-room CNFs ([`src/certify_unsat.py`](src/certify_unsat.py), zero code shared with `sgp_sat_finisher.py`; only Round 0 pinned canonically via $S_v$ transitivity, with no lexicographic or round-ordering symmetry-breaking clauses), solved by CaDiCaL 1.9.5 with DRAT proof logging and verified end-to-end by locked [`verifier/verify_drat.py`](verifier/verify_drat.py). Both `.cnf` and `.drat` files are under 50 MB and committed directly in `paper_artifacts/unsat_certificates/` (`drat-trim` / `cake_lpr` were not installed locally).

| Target | $v$ | Group Sizes | Pairs / Rd (`R=4` / `R=5` req) | Proved Max $R$ | Infeasible $R$ | CNF (vars / cls / bytes) | DRAT Steps (`RUP` / `RAT` / `DEL`, bytes) | `verify_drat.py` |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `sga-13-3-1-k34` | 13 | $3^3, 4^1$ | 15 (`60/78` / `75/78`) | **4** | 5 | 3,008 / 7,301 / 100,701 B | 336,843 (174,334 / 0 / 162,509; `DEL_IGNORED=0`; 24,674,827 B) | `VERIFIED` (`210.004s`) |
| `sga-14-2-2-k34` | 14 | $3^2, 4^2$ | 18 (`72/91` / `90/91`) | **4** | 5 | 3,484 / 8,456 / 117,829 B | 444,388 (229,377 / 0 / 215,011; `DEL_IGNORED=0`; 41,445,657 B) | `VERIFIED` (`301.480s`) |

**Cross-solver matrix** ([`paper_artifacts/unsat_certificates/unsat_audit.json`](paper_artifacts/unsat_certificates/unsat_audit.json)):
- **`sga-13-3-1-k34` (`R=5`)** — Primary CNF (pair meet vars + Sinz sequential counters): `Cadical195` UNSAT (`4.3717s`), `Cadical153` UNSAT (`3.5364s`), `Glucose4` UNSAT (`5.3356s`), `Minisat22` UNSAT (`33.2194s`). Secondary CNF (`CardEnc.pairwise` AMO + `CardEnc.equals(totalizer)`): `Cadical195` UNSAT (`4.3758s`), `Glucose4` UNSAT (`5.2031s`), `Minisat22` `TIMEOUT_2M_CONFLICTS` (`35.5883s`).
- **`sga-14-2-2-k34` (`R=5`)** — Primary CNF: `Cadical195` UNSAT (`6.5601s`), `Cadical153` UNSAT (`6.6918s`), `Glucose4` UNSAT (`13.1179s`), `Minisat22` `TIMEOUT_2M_CONFLICTS` (`34.087s`). Secondary CNF: `Cadical195` UNSAT (`5.2184s`), `Glucose4` UNSAT (`20.0435s`), `Minisat22` `TIMEOUT_2M_CONFLICTS` (`24.0136s`).

---

## 3. Canonical $5 \times \mathbb{Z}_7$ Census, Automorphism Quotient & Complement Graphs

- **Complete $5 \times \mathbb{Z}_7$ Transversal Census & Exact Quotient ([`paper_artifacts/z7_census_35_5_3.json`](paper_artifacts/z7_census_35_5_3.json), [`paper_artifacts/z7_census_quotient.json`](paper_artifacts/z7_census_quotient.json)):**
  Under `group_5 = [0, 7, 14, 21, 28]`, `x[1][6] = True`, and canonical group min-ordering, exhaustive CaDiCaL enumeration yields **240 raw canonical base rounds** covering **216 distinct covered-pair sets** (24 duplicate covered-pair sets). Every base (**216 / 216**, `100.0%` SAT rate in `12.08s`) extends to an optimal **$R = 9$** schedule for `social-golfer-35-5-3`.
  Under the full normalizer $\mathcal{N} = (\mathbb{Z}_7^5 \rtimes \mathbb{Z}_6^{\text{diag}}) \rtimes S_5$ combined with choosing any of the 21 five-groups across the 7 rounds (`15,120` transforms), all 240 raw canonical base rounds (and all 216 distinct covered-pair sets) collapse into **exactly 1 unique isomorphism class** (base-round stabilizer order `3` in `2,160`; 7-round design stabilizer order `21` in `15,120`). Unlabeled and resolvable 7-round design isomorphism checks confirm **1 unique design class** (`0` WL collisions), extending to $R = 9$ in `0.0337s` with $\overline{G}_{35} \cong 5\,K_{3,3} \sqcup K_5$. All `7,770` non-diagonal orbit scalings in $(\mathbb{Z}_7^\times)^5$ fail to preserve the diagonal $\mathbb{Z}_7$ action (`0 / 7,770`) and fail collision-free $\mathbb{Z}_7$ re-expansion (`0 / 7,770`).
- **Certified Missing-Pair Complement Graphs $\overline{G}$ ([`verifier/verify_complements.py`](verifier/verify_complements.py)):**
  - [`records/social-golfer-35-5-3.txt`](records/social-golfer-35-5-3.txt) ($R = 9$, $|E_{\text{miss}}| = 55$): $\overline{G}_{35} \cong 5\,K_{3,3} \sqcup K_5$, degree counts `{3: 30, 4: 5}` (6 components).
  - [`records/social-golfer-36-4-4.txt`](records/social-golfer-36-4-4.txt) ($R = 9$, $|E_{\text{miss}}| = 54$): $\overline{G}_{36} \cong 4\,K_{3,4} \sqcup K_4 \sqcup 4\,K_1$, degree counts `{0: 4, 3: 20, 4: 12}` (9 components).
  - [`records/social-golfer-33-7-1.txt`](records/social-golfer-33-7-1.txt) ($R = 9$, $|E_{\text{miss}}| = 60$): connected (1 component of size 33), triangle-free (girth 5, non-bipartite), degree counts `{2: 4, 3: 12, 4: 9, 5: 8}`.
  - [`records/social-golfer-34-6-2.txt`](records/social-golfer-34-6-2.txt) ($R = 9$, $|E_{\text{miss}}| = 57$): connected (1 component of size 34), 8 triangles (girth 3, non-bipartite), degree counts `{2: 12, 3: 4, 4: 12, 5: 6}`.

---

## 4. Quick Verification Commands

All four scripts under `verifier/` require **pure Python 3 stdlib only** (`requirements.txt` is needed only for the solver scripts). Run from the repository root:

```bash
# 1. Single-command integrity verification (self-tests + all 26 schedules + complements + SHA-256)
python3 verifier/verify_all.py

# 2. Same check plus full pure-Python DRAT proof verification (~8.5 min)
python3 verifier/verify_all.py --with-drat

# 3. Verify an individual schedule (example: 35-5-3 R=9)
python3 verifier/verify_sgp.py records/social-golfer-35-5-3.txt --participants 35 --fours 5 --fives 3 --expected-rounds 9

# 4. Build C++23 bitmask engine (with ASan+UBSan) and run full verification test suite
# (Requires python-sat from requirements.txt)
make asan && make test
```

See [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for toolchain versions, external `drat-trim` / `cake_lpr` commands, and artifact regeneration instructions.

---

## 5. References, Citation & License

- A. Miller, I. Valkov & R. J. R. Abel, *The Social Golfer Problem with Adjacent Group Sizes*, *Symmetry*, 2026, 18(2), 269.
- G. Witt-Dörring, *Parallel-Class Splitting and Constructive Lower Bounds for the Social Golfer Problem*, Zenodo preprint, Sept 28, 2026, DOI [`10.5281/zenodo.23022519`](https://doi.org/10.5281/zenodo.23022519).
- **Citation:** See [`CITATION.cff`](CITATION.cff).
- **License:** MIT — see [`LICENSE`](LICENSE).
