# Wave N1c Verified `lr-genum` Relation-Cell Caps & Pre-Wave-N2 Final Bounds (`k = 18..21`)

**Date:** 2026-12-14  
**Runner:** [`scripts/run_n1c_genum_sailbox.py`](../scripts/run_n1c_genum_sailbox.py) (`python3 -m py_compile` PASS, Python 3.9+ stdlib) + native `b0abe5d` `tools/genum/target/release/lr-genum`  
**Lean Module:** [`LonelyRunner/Sieve/GenumCapsN2.lean`](../LonelyRunner/Sieve/GenumCapsN2.lean) (`lake build LonelyRunner.Sieve.GenumCapsN2` PASS, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`)

---

## 1. Executive Summary & Sailbox Cleanup Verification

All **`18/18` Wave N1c `lr-genum` target cells** (`17` direct runs + `1` verified universal `0`-orbit carryover `(19, 6, 10) → (20, 6, 10)` with `20p ⊂ 21p`) completed with **100% canonical `surviving_profiles(n, r, a, g_min)` coverage**:
- **`11` cells proved `PROVED_0_ORBIT`** (every single `k = 19, 20, 21` target hit its full target cap with `0` admitted orbits!).
- **`1` universal `0`-orbit carryover** (`(19, 6, 10) → (20, 6, 10)`).
- **`3` strictly tightened `n = 17` `r = 5` cells** (`(5, 10): 1149 → 1140`, `(5, 11): 1349 → 1287`, `(5, 13): 1599 → 1553`) plus `3` confirmed exact-tight `n = 17` `r = 5` cells (`(5, 9) = 1021`, `(5, 12) = 1406`, `(5, 14) = 1672`).
- **Sailbox billing & cleanup:** Initial parallel `8v` Sailbox burst (`21` boxes created, `42` sharded jobs) spent `+$4.4362` total org delta (including concurrent `lr-fleet` `tree-pure` boxes) and terminated with **`0` leftover `lr-genum-n1c` boxes**; the final `5` heavy `a = 11` profiles ran locally on `14T` with the freshly rebuilt `b0abe5d` (`6.67×` faster) Rust `lr-genum` binary (`0` orbits across all `5`, `$0.00` extra Sailbox spend).

---

## 2. Complete 18-Cell Verified `lr-genum` Results Table

| `k` | `(n, r, a)` | Old Cap | Target Cap | **Final Proved `maxg`** | Canonical Profiles | Total Leaves | Orbits (`thmk_fail`) | Status |
|---:|---|---:|---:|---:|---:|---:|---:|---|
| `18` | `(17, 5, 9)` | `1,021` | `859` | `1,021` | `16 / 16` | `0.15B` | `5 (5)` | `PROVED_MAX_UNREFUTED` (exact tight) |
| `18` | `(17, 5, 10)` | `1,149` | `969` | **`1,140`** | `17 / 17` | `0.35B` | `6 (6)` | `PROVED_MAX_UNREFUTED` |
| `18` | `(17, 5, 11)` | `1,349` | `1,139` | **`1,287`** | `21 / 21` | `0.36B` | `3 (3)` | `PROVED_MAX_UNREFUTED` |
| `18` | `(17, 5, 12)` | `1,406` | `1,189` | `1,406` | `21 / 21` | `0.26B` | `7 (7)` | `PROVED_MAX_UNREFUTED` (exact tight) |
| `18` | `(17, 5, 13)` | `1,599` | `1,349` | **`1,553`** | `24 / 24` | `0.13B` | `5 (5)` | `PROVED_MAX_UNREFUTED` |
| `18` | `(17, 5, 14)` | `1,672` | `1,419` | `1,672` | `24 / 24` | `0.10B` | `11 (11)` | `PROVED_MAX_UNREFUTED` (exact tight) |
| `18` | `(17, 6, 9)` | `17,499` | `15,299` | **`15,299`** | `11 / 11` | `0.46B` | `0 (0)` | **`PROVED_0_ORBIT`** |
| `19` | `(18, 5, 11)` | `999` | `839` | **`839`** | `20 / 20` | `0.36B` | `0 (0)` | **`PROVED_0_ORBIT`** |
| `19` | `(18, 5, 13)` | `1,199` | `1,009` | **`1,009`** | `23 / 23` | `0.07B` | `0 (0)` | **`PROVED_0_ORBIT`** |
| `19` | `(18, 5, 14)` | `1,199` | `1,009` | **`1,009`** | `23 / 23` | `0.05B` | `0 (0)` | **`PROVED_0_ORBIT`** |
| `19` | `(18, 6, 9)` | `13,399` | `11,699` | **`11,699`** | `15 / 15` | `3.21B` | `0 (0)` | **`PROVED_0_ORBIT`** |
| `19` | `(18, 6, 10)` | `18,249` | `15,999` | **`15,999`** | `18 / 18` | `13.35B` | `0 (0)` | **`PROVED_0_ORBIT`** |
| `19` | `(18, 6, 11)` | `21,453` | `18,799` | **`18,799`** | `24 / 24` | `58.89B` | `0 (0)` | **`PROVED_0_ORBIT`** |
| `20` | `(19, 6, 10)` | `14,499` | `12,699` | **`12,699`** | `21 / 21` | `40.51B` | `0 (0)` | **`PROVED_0_ORBIT`** |
| `20` | `(19, 6, 11)` | `18,622` | `16,299` | **`16,299`** | `27 / 27` | `83.11B` | `0 (0)` | **`PROVED_0_ORBIT`** |
| `21` | `(20, 6, 9)` | `10,299` | `8,999` | **`8,999`** | `16 / 16` | `9.35B` | `0 (0)` | **`PROVED_0_ORBIT`** |
| `21` | `(20, 6, 10)` | `14,499` | `12,699` | **`12,699`** | `20 / 20` | `0.00B` | `0 (0)` | **`CARRYOVER_0_ORBIT_FROM_N19`** (`20p ⊂ 21p`) |
| `21` | `(20, 6, 11)` | `17,136` | `14,999` | **`14,999`** | `26 / 26` | `92.50B` | `0 (0)` | **`PROVED_0_ORBIT`** |

---

## 3. Final Pre-Wave-N2 Stage-2 Closed Waterfall (`k = 18..21`, Pure Quartic `Mix(.50, 1/4)`, RAW `baseLcm`)

| `k` (`n`) | `W17Sound` Cert | Wave N1c `0`-Enum (`Δ`) | **Wave N1c + Verified `GenumCapsN2` (`Δ vs W17`)** | Track `G` Hybrid Primes (`3-PC` / **`5-PC`** ETA) |
|---:|---:|---:|---:|---|
| **`18` (`17`)** | `483.30` | `467.72` (`-15.58`) | **`467.47`** (**`-15.83`**) | `-2p` (`78 → 76p`), `18.7h` 3-PC / **`11.2h` 5-PC** |
| **`19` (`18`)** | `560.78` | `543.09` (`-17.69`) | **`541.70`** (**`-19.08`**) | `-3p` (`92 → 89p`), `7.5d` 3-PC / **`4.5d` 5-PC** (`0.762×`) |
| **`20` (`19`)** | `644.60` | `624.88` (`-19.72`) | **`623.93`** (**`-20.67`**) | `-3p` (`102 → 99p`), `4.8 mo` 3-PC / **`87.5d` 5-PC** (`0.761×`) |
| **`21` (`20`)** | `738.10` | `714.12` (`-23.98`) | **`713.30`** (**`-24.80`**) | **`-4p` (`116 → 112p`)**, `3.30y` 3-PC / **`1.98y` 5-PC** (`0.708×`) |

---

## 4. Wave N2 Lean One-Shot Build Status

- [`LonelyRunner/Sieve/QuarticN2Kernel.lean`](../LonelyRunner/Sieve/QuarticN2Kernel.lean): **BUILT & COMMITTED (`0c53e47`)** — `0` errors, `0` warnings, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
- [`LonelyRunner/Sieve/GenumCapsN2.lean`](../LonelyRunner/Sieve/GenumCapsN2.lean): **BUILT (`0` errors, `0` warnings)** — `108` LOC, `15` tightened entries kernel-checked via `decide +kernel`.
- `LonelyRunner/Sieve/RelationCapsSpecConeV5.lean`: in progress (`n2-lean-speccone-v5` finishing `r = 6, 7` `67` cells on top of already-built Stage-1 `r = 12, 13` + `exactGram5Core_sound`).
- Next (automatic): integrate `RelationCapsSpecConeV5.lean`, emit & parallel-build 16-way sharded `StagedCellsN2Delta{18,19,20,21}.lean` (`0` edits to `StagedCellsW17Sound12..21.lean`!).
