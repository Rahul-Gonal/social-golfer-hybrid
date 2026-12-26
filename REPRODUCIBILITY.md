# Reproducibility Guide

This guide documents the exact local toolchain used to package and verify `social-golfer-hybrid` and provides offline commands for reproducing every verification check, build, and artifact.

## 1. Reference Toolchain (Observed Locally)

| Component | Version / Platform |
| :--- | :--- |
| OS / Architecture | `Darwin 24.3.0 arm64` |
| Python | `3.14.8` |
| `python-sat` (solver scripts only) | `1.9.dev27` |
| C++ Compiler | `Apple clang version 17.0.0 (clang-1700.0.13.5)` (`arm64-apple-darwin24.3.0`) |
| `drat-trim` / `cake_lpr` | Not installed locally |

> **Note on file permissions:** Locally, all four scripts under `verifier/` are locked read-only (`0o444`). Git does not preserve `0o444` permissions on clone, so tamper-evidence after cloning comes from `SHA256SUMS.txt` and `python3 verifier/verify_all.py`.

All verifiers in `verifier/` depend on the **pure Python 3 standard library only**. `requirements.txt` (`python-sat`) is only required for running the solver scripts, tests, or artifact generators.

---

## 2. Offline Verification Workflows

### (a) Fast Schedule, Complement, and Checksum Verification (~1 s)

Validates verifier self-tests, all 26 schedule files (`records/*.txt` and `results/BEST_*.json`), complement-graph certifications (`5 K_{3,3} ⊔ K_5` and `4 K_{3,4} ⊔ K_4 ⊔ 4 K_1`), every hash in `paper_artifacts/unsat_certificates/unsat_audit.json`, and every entry in `SHA256SUMS.txt`:

```bash
python3 verifier/verify_all.py
```

### (b) Full Pure-Python DRAT Proof Verification (~8.5 min)

Runs everything in (a) plus full RUP/RAT/deletion checking of both committed DRAT proofs via `verifier/verify_drat.py`:

```bash
python3 verifier/verify_all.py --with-drat
```

Individual proofs can also be checked directly:

```bash
python3 verifier/verify_drat.py paper_artifacts/unsat_certificates/sga-13-3-1-k34_R5.cnf paper_artifacts/unsat_certificates/sga-13-3-1-k34_R5.drat
python3 verifier/verify_drat.py paper_artifacts/unsat_certificates/sga-14-2-2-k34_R5.cnf paper_artifacts/unsat_certificates/sga-14-2-2-k34_R5.drat
```

Recorded reference timings on the local machine:
- `sga-13-3-1-k34_R5.drat`: `VERIFIED` (`336,843` steps; `210.004s`)
- `sga-14-2-2-k34_R5.drat`: `VERIFIED` (`444,388` steps; `301.480s`)

### (c) External DRAT Verification (`drat-trim` / `cake_lpr`)

Neither `drat-trim` nor `cake_lpr` was installed on the reference machine, so independent external verification was not executed locally. If you have either tool installed on `PATH`, run:

```bash
# drat-trim
drat-trim paper_artifacts/unsat_certificates/sga-13-3-1-k34_R5.cnf paper_artifacts/unsat_certificates/sga-13-3-1-k34_R5.drat
drat-trim paper_artifacts/unsat_certificates/sga-14-2-2-k34_R5.cnf paper_artifacts/unsat_certificates/sga-14-2-2-k34_R5.drat

# cake_lpr (if built with binary/ASCII support appropriate to your release)
cake_lpr paper_artifacts/unsat_certificates/sga-13-3-1-k34_R5.cnf paper_artifacts/unsat_certificates/sga-13-3-1-k34_R5.drat
cake_lpr paper_artifacts/unsat_certificates/sga-14-2-2-k34_R5.cnf paper_artifacts/unsat_certificates/sga-14-2-2-k34_R5.drat
```

### (d) C++23 Build, ASan/UBSan, and Full Test Suite

Requires `python-sat` (from `requirements.txt`) and a C++23 compiler (`clang++` or `g++`):

```bash
make asan && make test
```

On Linux (or when overriding the compiler/Python interpreter):

```bash
make CXX=g++ PYTHON=python3 all asan test
```

To remove compiled binaries after testing:

```bash
make clean
```

### (e) Regenerating `paper_artifacts/`

Requires `python-sat` (`requirements.txt`). Note that regenerating `.cnf`/`.drat` certificates may change SHA-256 hashes if a different CaDiCaL version or platform is used.

```bash
# 1. Regenerate master_results.json and verify RTD(5,8) baselines
python3 src/paper_audit.py

# 2. Recompute the exact 5 x Z_7 normalizer quotient for social-golfer-35-5-3
python3 src/quotient_z7_census.py

# 3. Regenerate clean-room CNFs, CaDiCaL 1.9.5 DRAT proofs, and cross-solver matrix
python3 src/certify_unsat.py
```

---

## 3. Repository Integrity Manifest

- `SHA256SUMS.txt` uses standard POSIX-sorted `sha256sum` format (`<hex>  <relative-path>`) covering the three core verifiers (`verify_sgp.py`, `verify_complements.py`, `verify_drat.py`), all 26 schedule files, the JSON/TeX artifacts in `paper_artifacts/`, and all `.cnf`, `.drat`, and `.json` files in `paper_artifacts/unsat_certificates/`.
- Verify independently with coreutils on Linux/macOS:

```bash
sha256sum -c SHA256SUMS.txt   # Linux
shasum -a 256 -c SHA256SUMS.txt   # macOS
```
