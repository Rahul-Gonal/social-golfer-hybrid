# Changelog

All notable changes to `social-golfer-hybrid` are documented in this file.

## [1.0.0] - 2026-12-26

Initial standalone publication-ready release.

### Highlights
- **18 verified Adjacent-Size SGA improvements** over Miller, Valkov & Abel (*Symmetry*, 2026, 18, 269), including **4 accepted `solveopenproblems.com` records** (`social-golfer-33-7-1`, `34-6-2`, `35-5-3`, `36-4-4`) and **3 targets closed to the theoretical ceiling** (`sga-16-4-1-k34`, `social-golfer-35-5-3`, `social-golfer-36-4-4`).
- **2 independent uniform SGP rediscoveries** (`sgp-45-5` at `R=10`, `sgp-66-6` at `R=12`) via `RTD(k, q) + LNS(drop=1)`, with explicit prior-art attribution to Witt-Dörring (Zenodo, Sept 28, 2026, DOI `10.5281/zenodo.23022519`).
- **2 DRAT-certified exact UNSAT maximality proofs** (`sga-13-3-1-k34` and `sga-14-2-2-k34`, proving `R=5` impossible and `max R=4`) verified end-to-end by locked pure-stdlib `verifier/verify_drat.py`.
- **Exact `5 x Z_7` normalizer quotient** for `social-golfer-35-5-3`, collapsing all 240 raw canonical base rounds (216 distinct covered-pair sets) into 1 unique isomorphism class with complement graph `5 K_{3,3} ⊔ K_5`.
- **Packaging & integrity:** Added `verifier/verify_all.py`, `SHA256SUMS.txt`, `CITATION.cff`, `LICENSE` (MIT), `REPRODUCIBILITY.md`, `examples/social-golfer-35-5-3-walkthrough.md`, and GitHub Actions CI.

### Methodological Audit Fixes
- Removed any full-cycle-only `Z_v` impossibility claim; clarified that only full-orbit shift sets prohibit `c_d > 1`, whereas proper subsets `T ⊂ Z_v` couple shift spacing to group partitions.
- Added standalone DRAT proof generation and pure-stdlib DRAT verification (`src/certify_unsat.py`, `verifier/verify_drat.py`, `paper_artifacts/unsat_certificates/`).
- Computed and documented the exact `5 x Z_7` normalizer quotient (`paper_artifacts/z7_census_quotient.json`).
- Updated `sgp-45-5` / `sgp-66-6` attribution to cite Witt-Dörring (Zenodo, Sept 28, 2026, DOI `10.5281/zenodo.23022519`) and documented the Lemma 3 `RBIBD(45, 5)` caveat for `sgp-45-5`.
- Verified `RTD(5,8) - {7,6,5,4}` baselines for `33-7-1` through `36-4-4` and exact pair counts for `sga-13-3-1-k34` (`60/78` at `R=4`, `75/78` required at `R=5`) and `sga-14-2-2-k34` (`72/91` at `R=4`, `90/91` required at `R=5`).
- Replaced historical absolute directory paths in `results/*_summary.json` with repo-relative paths.
