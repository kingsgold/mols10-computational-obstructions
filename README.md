# Computational Obstructions, Exact Mate Ceilings, and Low-Symmetry Closures for `3-MOLS(10)`

Companion source-only verification and proof-regeneration archive for **`kingsgold/mols10-computational-obstructions`**.

This package provides self-contained C99/C++17 solvers and verifiers, deterministic Python verification and SAT/DRAT proof-regeneration routines, and all certified almost-orthogonal triple (`AOT`) and calibration `3-MOLS` witnesses supporting three computational pillars on mutually orthogonal Latin squares of order 10:

1. **Pillar 1 (`data/witnesses/p1/`, `data/summaries/p1_summary.json`)** — Exact transversal-cover Branch-and-Bound mate ceilings (`d_BC*`) across all `10/10` four-row turn `2-MOLS(10)` orbits with top-left defect `e_TL = 3` (`orbit_4row_e3_00..09`), together with canonical Totalizer SAT positive recoveries and cold-verified DRAT upper-bound certificates (`U_drat`) on `orbit_4row_e3_00..04`.
2. **Pillar 2 (`data/witnesses/p2_cals/`, `data/summaries/p2_algebra.json`, `data/summaries/p2_summary.json`)** — Unconditional UNSAT closure of the `|Aut| = 1` parastrophe-group class `6b_sw4_c3_3` (`Phi(H) ~= S_3 <= A_5`, `sw = 4, c_3 = 3`, completing `20/24` Type-6B `(sw, c_3)` classes) and order-2 parastrophe reductions for `C_2 <= A_5` (`c2_n10_sw5` and `c2_n10_no_m8_sw0..4`), backed by live group/orbit certification (`40,320 / 40,320` `orb00` bijection cover) and `39` deletion-free DRAT leaves.
3. **Pillar 3 (`data/witnesses/p3/`, `data/summaries/p3_summary.json`)** — Unconditional `d_BC*` mate ceilings on trivial-autotopism (`|Aut| = [1, 1, 1]`) high-transversal `2-MOLS(10)` hubs (`hub_2024`, `hub_d80`, `hub_c2`) and exact `6`-parastrophe (`S_3 x S_10^3`) main-class novelty certification of `data/witnesses/p3/best_aot_aut1_candidate_r10.json`.

## Explicit Scope and Non-Claim

- **Global `3-MOLS(10)` existence (`N(10) >= 3`) remains OPEN.** Nothing in this repository claims a global proof or disproof of `N(10) >= 3`.
- Every `UNSAT` theorem and `PROVEN_OPTIMAL` mate ceiling holds strictly under its stated symmetry action, orbit family, or fixed `2-MOLS(10)` pair `(A, B)`.
- Any search reaching a conflict or wall-clock cap without complete tree exhaustion is strictly classified as `TIMEOUT_OPEN` (with `d_bc_opt = null`) and never conflated with mathematical impossibility.

---

## Quickstart

### Prerequisites

- POSIX shell (`bash`), C99/C11 compiler (`cc`: GCC or Clang), and C++17 compiler (`c++`: `g++` or `clang++`).
- Python 3.10+ (`python3`).
- Optional (recommended): [`python-sat`](https://pypi.org/project/python-sat/) (`pip install python-sat`) for live SAT positive recoveries, `verifier/self_test.py` baseline generation, and DRAT proof regeneration (`CaDiCaL 1.9.5` / `Glucose 4.2`). Without `python-sat`, `--mode core` still runs all standalone verifier tamper checks, all `41` witness + `15` input verifications, all `17` live C++ Branch-and-Bound proofs, and the full Pillar 2 group-algebra certification using only the Python standard library.

### 1. Core Verification (`< 30 s`, `< 512 MiB` virtual memory)

```bash
./reproduce_all.sh
```

`reproduce_all.sh` compiles `verifier/drat_check.c`, `src/exact_mate_bnb.cpp`, and `src/fast_drat_trim.cpp` with `-O2` and executes `src/reproduce_verify.py --mode core`:

1. Runs positive and adversarial negative tamper tests on `verifier/verify_mols.py`, `verifier/drat_check`, and `verifier/verify_sat_unsat.py` (`verifier/self_test.py`).
2. Verifies all `41` packaged witnesses (`25` in `data/witnesses/p1/`, `6` in `data/witnesses/p2_cals/`, `10` in `data/witnesses/p3/`) and `15` input files (`data/inputs/`) via `verifier/verify_mols.py --check-aut`, independent `pair_distinct` checks, exact `6B` (`(pi o rho)^2 = id`) and `C_2 <= A_5` OA invariance checks, and full `6`-parastrophe (`S_3 x S_10^3`) non-paratopy of `data/witnesses/p3/best_aot_aut1_candidate_r10.json` against `data/inputs/hub_{2024,d80,c2}_r05.json` and `data/inputs/turned_z10_r04.json`.
3. Executes `build/exact_mate_bnb` live across `17` exact optimizations (`n = 7` `Z_7` calibration, `orbit_4row_e3_00..04` in `T(A)` and `T(B)`, `hub_d80_r05`, and `hub_2024_r05`).
4. Certifies all Pillar 2 finite-group and orbit reductions live (`156` subgroups of `S_5`, `15` order-2 subgroups of `A_5` in `1` conjugacy class, `2,620` involutions on `{0..8}` partitioning into `38` `C_{S_9}(pi)`-orbits, `40,320 / 40,320` `orb00` bijection coverage under `|C_{S_9}(pi) x Stab_{C(q)}(0)| = 384 * 18 = 6,912`, and syntactic CNF gauge automorphisms).
5. When `python-sat` is installed, regenerates, trims to deletion-free RUP, and cold-verifies `13` fast representative UNSAT DRAT proofs (`c2_n10_sw5`, `c2_n10_no_m8_sw0..4`, `4` Type-6B reduction lemmas, `6b_sw4_c3_3_orb00_a`, and `2` `n = 4` negative controls) plus the `n = 7` `Z_7` Totalizer `d_BC >= 49` SAT positive recovery.

Custom toolchains can be specified via environment variables:

```bash
CC=clang CXX=clang++ PYTHON=python3 ./reproduce_all.sh
```

### 2. Full Cold-Verified DRAT Regeneration

To keep this verification archive compact (`< 200 KB`, zero binary or multi-megabyte proof blobs), raw `.cnf` and `.drat` proof files are omitted from the archive and deterministically regenerated from source into `build/proofs/`:

```bash
./reproduce_all.sh --full-drat
```

`--full-drat` executes all core checks above and additionally regenerates, trims via `build/fast_drat_trim` (deletion-free, zero `d ` lines), checks dyadic split-tree completeness (`sum 2^{-depth} = 1` and syntactic non-circular AMO on `6b_sw4_c3_3_orb00_b`), and cold-verifies via `verifier/drat_check` + `verifier/verify_sat_unsat.py`:

- All **`5`** Pillar 1 canonical Totalizer SAT positive recoveries (`D_target = 75, 75, 78, 80, 78`) and **`5`** Pillar 1 Totalizer UNSAT DRAT upper bounds (`U_drat = 82, 82, 84, 83, 83` on `orbit_4row_e3_00..04`).
- All **`39`** Pillar 2 main deletion-free UNSAT DRAT leaves across all **`31`** closed cases (`4` Type-6B lemmas + `orb00_a` + `9`-leaf binary cell-partition `orb00_b` + `orb01..19` + `c2_n10_sw5` + `c2_n10_no_m8_sw0..4`) plus **`2`** `n = 4` negative calibration DRATs.

---

## Archive Layout

```text
mols10-r10-verification/
├── README.md
├── reproduce_all.sh                  # Portable POSIX/Bash build & verification runner
├── verifier/
│   ├── drat_check.c                  # Standalone zero-dependency C99 RUP+RAT DRAT checker
│   ├── verify_mols.py                # Stdlib-only verifier for MOLS, AOT, Partial OA, & |Aut|
│   ├── verify_sat_unsat.py           # Cold UNSAT verifier (drat_check + fresh solver rc=20)
│   └── self_test.py                  # Positive baseline & adversarial tamper test suite
├── src/
│   ├── exact_mate_bnb.cpp            # Exact 3n-partition bitset MRV Branch-and-Bound mate solver
│   ├── fast_drat_trim.cpp            # Backward-RUP deletion-free DRAT proof trimmer
│   └── reproduce_verify.py           # End-to-end verification & proof-regeneration engine
└── data/
    ├── inputs/                       # 15 input JSONs (orbit_4row_e3_00..09, 3 r05 hubs, turned_z10_r04, n7_z7)
    ├── witnesses/
    │   ├── p1/                       # 25 exact B&B AOT witnesses across orbit_4row_e3_00..09
    │   ├── p2_cals/                  # 6 positive-recovery 3-MOLS witnesses (Type-6B & C_2, n in {4,5,7})
    │   └── p3/                       # 10 trivial-autotopism (|Aut|=[1,1,1]) AOT witnesses
    └── summaries/
        ├── p1_summary.json           # Pillar 1 exact mate bounds & DRAT upper-bound summary
        ├── p2_algebra.json           # Pillar 2 certified group/orbit & 40,320-bijection data
        ├── p2_summary.json           # Pillar 2 closed UNSAT cases, calibrations, & open frontier
        └── p3_summary.json           # Pillar 3 |Aut|=[1,1,1] hub ceilings & main-class census
```

---

## Summary of Certified Results

### Pillar 1 — Exact Mate Bounds & Totalizer DRAT Upper Bounds (`e_TL = 3` Orbits)

For a `2-MOLS(10)` pair `(A, B)`, any third square `C` orthogonal to `A` decomposes into `10` disjoint transversals of `A`; `d_BC` counts the distinct ordered symbol pairs between `B` and `C` (`d_BC = 100` iff `(A, B, C)` is a `3-MOLS(10)`). Note that in `T(B)` (`--swap`) witnesses, squares are ordered `[B, A, C]` so `squares[2]` is orthogonal to `squares[0] = B`.

| Orbit (`data/inputs/`) | `|T_7(A)| / |T(A)|` | `T(A), w >= 7` `d_BC*` | `T(B), w >= 1` `d_BC*` | `T(A), w >= 1` `d_BC*` | Cold DRAT `U_drat` (`T_7(A)`) |
|---|---:|---:|---:|---:|---:|
| `orbit_4row_e3_00.json` | `1360 / 3968` | **`75`** (`PROVEN_OPTIMAL`) | **`59`** (`PROVEN_OPTIMAL`) | **`76`** (`PROVEN_OPTIMAL`, `> w>=7`) | `<= 82` (`1` leaf) |
| `orbit_4row_e3_01.json` | `1370 / 3968` | **`75`** (`PROVEN_OPTIMAL`) | **`12`** (`PROVEN_OPTIMAL`) | **`75`** (`PROVEN_OPTIMAL`) | `<= 82` (`1` leaf) |
| `orbit_4row_e3_02.json` | `2025 / 5504` | **`78`** (`PROVEN_OPTIMAL`) | **`10`** (`PROVEN_OPTIMAL`) | **`79`** (`PROVEN_OPTIMAL`, `> w>=7`) | `<= 84` (`1` leaf) |
| `orbit_4row_e3_03.json` | `2029 / 5504` | **`80`** (`PROVEN_OPTIMAL`) | **`61`** (`PROVEN_OPTIMAL`) | **`80`** (`PROVEN_OPTIMAL`) | `<= 83` (`1` leaf) |
| `orbit_4row_e3_04.json` | `1606 / 4352` | **`78`** (`PROVEN_OPTIMAL`) | **`57`** (`PROVEN_OPTIMAL`) | **`78`** (`PROVEN_OPTIMAL`) | `<= 83` (`1` leaf) |
| `orbit_4row_e3_05.json` | `1563 / 4352` | **`79`** (`PROVEN_OPTIMAL`) | **`59`** (`PROVEN_OPTIMAL`) | — | — |
| `orbit_4row_e3_06.json` | `1595 / 4352` | **`78`** (`PROVEN_OPTIMAL`) | **`10`** (`PROVEN_OPTIMAL`) | — | — |
| `orbit_4row_e3_07.json` | `1549 / 4352` | **`78`** (`PROVEN_OPTIMAL`) | **`10`** (`PROVEN_OPTIMAL`) | — | — |
| `orbit_4row_e3_08.json` | `1624 / 4352` | **`78`** (`PROVEN_OPTIMAL`) | **`64`** (`PROVEN_OPTIMAL`) | — | — |
| `orbit_4row_e3_09.json` | `1571 / 4352` | **`79`** (`PROVEN_OPTIMAL`) | **`62`** (`PROVEN_OPTIMAL`) | — | — |

- Relaxing `w_min` from `7` to `1` in `T(A)` strictly increases `d_BC*` on `orbit_4row_e3_00` (`75 -> 76`) and `orbit_4row_e3_02` (`78 -> 79`), demonstrating that `w >= 7`-filtered ceilings must never be conflated with unconditional `w >= 1` ceilings.
- On `orbit_4row_e3_02`, `06`, and `07`, `T(B)` has `d_BC* = 10`: every disjoint transversal cover of `B` coincides up to symbol permutation with `A` itself.

### Pillar 2 — Low-Symmetry `S_3 <= A_5` (`6b_sw4_c3_3`) and `C_2 <= A_5` Closures

- **Theorem 2A (`6b_sw4_c3_3`, `sw = 4, c_3 = 3`)**: Closed **UNSAT** across `4` reduction lemmas (`lemma_6b_sw4_no_swap_idem`, `lemma_6b_sw4_no_two_fix_idem`, `lemma_6b_sw4_no_zero_idem`, `lemma_6b_sw4_tau8_fixed`, forcing `I = {9}` and `tau(8) = 8`) plus all `20` canonical `C_{S_9}(pi)`-orbits of involutions fixing `8` (`orb00_a`, `9`-leaf binary cell-partition `orb00_b`, and `orb01..19` = `29` deletion-free DRAT leaves for Theorem 2A). This eliminates all `4/4` `c_3 in {0, 1, 2, 3}` for `sw = 4`, bringing Type-6B closure to **`20/24`** full `(sw, c_3)` classes (`sw = 5` and `sw = 4` completely closed).
- **Theorem 2B (`C_2 <= A_5`, `|Par| = 2, |Aut| = 1`)**: All `15` order-2 subgroups of `A_5` form `1` conjugacy class `<(0 1)(2 3)(4)>`, normalizing to `L_0` idempotent `SOLS(10)`, `L_1 = L_0^T`, `L_2[c][r] = pi(L_2[r][c])`. Closed `c2_n10_sw5` (`Fix(pi) = empty`) and `c2_n10_no_m8_sw0..4` (`6` deletion-free DRAT leaves), ruling out the `(8, 2)` diagonal multiplicity profile on `sw = 4`.

#### Honest Open Frontier (`TIMEOUT_OPEN` at `30,000`-Conflict Probe Cap)

| Case ID | Symmetry Family | Description | Verdict |
|---|---|---|---|
| `c2_n10_sw4_m10_0` | `C_2 <= A_5` (`sw = 4`) | Diagonal multiset `(10, 0)` on `L_2` | `TIMEOUT_OPEN` |
| `c2_n10_sw4_m6_4` | `C_2 <= A_5` (`sw = 4`) | Diagonal multiset `(6, 4)` on `L_2` | `TIMEOUT_OPEN` |
| `c2_n10_sw0` | `C_2 <= A_5` (`sw = 0`) | Unbroken `SOLSSOM(10)` (`pi = id`) | `TIMEOUT_OPEN` |
| `6b_sw3_c3_3` | `Type-6B` (`sw = 3, c_3 = 3`) | `3` swaps, `3` symbol 3-cycles (`I = {9}`) | `TIMEOUT_OPEN` |

### Pillar 3 — Exact `d_BC*` Ceilings on `|Aut| = [1, 1, 1]` Hubs & Main-Class Novelty

| Input Hub (`data/inputs/`) | `|Aut|` | `|T(A)|` | `|T(B)|` | `T(A), w >= 7` `d_BC*` | `T(A), w >= 1` `d_BC*` | `T(B), w >= 1` `d_BC*` |
|---|---|---:|---:|---:|---:|---:|
| `hub_2024_r05.json` | `[1, 1, 1]` | `2024` | `880` | **`78`** (`PROVEN_OPTIMAL`) | **`78`** (`PROVEN_OPTIMAL`) | **`58`** (`PROVEN_OPTIMAL`) |
| `hub_d80_r05.json` | `[1, 1, 1]` | `1840` | `852` | **`80`** (`PROVEN_OPTIMAL`) | **`80`** (`PROVEN_OPTIMAL`) | **`66`** (`PROVEN_OPTIMAL`) |
| `hub_c2_r05.json` | `[1, 1, 1]` | `1740` | `836` | **`79`** (`PROVEN_OPTIMAL`) | **`79`** (`PROVEN_OPTIMAL`) | **`64`** (`PROVEN_OPTIMAL`) |

- **`data/witnesses/p3/best_aot_aut1_candidate_r10.json`**: Trivial-autotopism (`|Aut| = [1, 1, 1]`) AOT witness (`|T(A)| = 1712`, `d_BC = 72`), verified non-paratopic under all `6` `S_3` parastrophes to `hub_2024_r05.json`, `hub_d80_r05.json`, `hub_c2_r05.json`, and `turned_z10_r04.json` (`|T| = 5504, |Aut| = 8`).

---

## License

- **Code** (`verifier/`, `src/`, `reproduce_all.sh`): Released under the **MIT License**.
- **Data, Witnesses, and Summaries** (`data/`): Released under **Creative Commons Attribution 4.0 International (CC-BY-4.0)**.
