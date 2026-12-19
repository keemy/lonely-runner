# Track #5 Results: `SpecConeV6` (`r = 6` & `r = 7`) Across `k = 19, 20, 21`

## 1. Executive Summary

- **`LonelyRunner/Sieve/SpecConeV6R6.lean`** upgrades `r = 6` caps across `k = 19` (`n = 18`, `a = 12..18`), `k = 20` (`n = 19`, `a = 13..19`), and `k = 21` (`n = 20`, `a = 13..20`) on top of `scCapConeV5K19_18Full`, `scCapConeV5K20_19Full`, and `scCapConeV5K21_20Full`.
  - **Key structural addition (`exactGram5V6Core` + `G5AnchorV6`):** extends `SpecConeV5`'s `5×5` Schur-complement Gram checker to **`jw5 = 5`** (`[5,5,5,5,5]`, `[3,5,5,5,5]`) and to the **`orth3` `m6 = 4`** branch (`d0 = d1 = d2 = 3, g01 = g02 = g12 = 0` for `[3,3,3,7,7]`) via `orth3_at_least_two_disjoint_pairs`, with a 100% pure-kernel soundness proof (`exactGram5V6Core_sound`, `g5V6Dom_refuted`, `g5V6Any_refuted`).
  - **Clears `(20, 6, 19) <= 21500`:** drops `(20, 6, 19)` from `25,312 → 21,500` (`-15.1%`, `-1.63` local cell nats) and `(20, 6, 20)` from `25,312 → 23,105` (exact `G_4` `det=64` floor on `[3,3,3,5,19,19]`; note `a = 20` has `s_max = 0` and sits `1.9` nats below `a = 19`).
  - **Massive `k = 19` & `k = 20` `r = 6` drops:** `(18, 6, 15..18)` drops `32,058..58,412 → 22,600..31,300` (up to `-46.4%`!), and `(19, 6, 13..19)` drops `23,737..28,500 → 20,100..25,150`.
- **`LonelyRunner/Sieve/SpecConeV6R7.lean`** extends `SpecConeV5`/`SpecConeV6` (`G_3/G_4/G_5` + `G5AnchorV6` `jw5 = 5` + `branchA` cert pools) to **`r = 7`** across `k = 19` (`a = 11..18`), `k = 20` (`a = 10..19`), and `k = 21` (`a = 10..20`), slashing the `r = 7` Stage-1 peak by **`-4.265` / `-6.527` / `-6.927` nats**!

---

## 2. Exact Stage-1 Nat Impact (`k = 19, 20, 21`)

Evaluated via `ideas/n3_speccone/eval_stage1_v6.py` (calibrated against `StagedCellsW17Sound` with `Vor2D` pooling, `GenumCapsN2`, `HiRank`, and `SpecConeV5K19..21`):

| Runner `k` (`n`) | `W17Sound` Peak | `SpecConeV5` Peak | **`SpecConeV6` Peak** | `Δ(V6 − V5)` | `Δ(V6 − W17)` | `r = 6` Peak (`V5 → V6`) | `r = 7` Peak (`V5 → V6`) |
|---|---:|---:|---:|---:|---:|---|---|
| **`k = 19` (`18`)** | `560.666` | `560.098` | **`557.249`** | **`-2.849`** | **`-3.418`** | `560.098 → 557.249` (`-2.849`) | `554.944 → 550.678` (`-4.265`) |
| **`k = 20` (`19`)** | `644.464` | `639.536` | **`637.732`** | **`-1.804`** | **`-6.732`** | `639.536 → 637.732` (`-1.804`) | `639.241 → 632.714` (`-6.527`) |
| **`k = 21` (`20`)** | `737.976` | `731.634` | **`730.976`** | **`-0.657`** | **`-7.000`** | `731.434 → 730.976` (`-0.458`) | `731.634 → 724.706` (`-6.927`) |

*(Note: on `k = 21`, `r = 7` `(20, 7, 20)` at `1,136,296` was actually the `#1` global Stage-1 binding cell under `SpecConeV5` at `731.634`; `SpecConeV6R7` pushes all `r = 7` cells down to `<= 724.706`, clearing `6.93` nats of headroom!)*

---

## 3. New `r = 6` Cap Tables (`LonelyRunner/Sieve/SpecConeV6R6.lean`)

### `k = 19` (`n = 18`) — `scCapConeV6R6_18Full`
| `a` | Previous (`V5K19` / `V3`) | **`SpecConeV6R6`** | Reduction |
|---:|---:|---:|---:|
| 12 | `22,560` | **`22,200`** | `-1.6%` |
| 13 | `24,800` | **`22,500`** | `-9.3%` |
| 14 | `28,224` | **`22,500`** | `-20.3%` |
| 15 | `32,058` | **`22,600`** | `-29.5%` |
| 16 | `37,577` | **`24,400`** | `-35.1%` |
| 17 | `48,318` | **`27,600`** | `-42.9%` |
| 18 | `58,412` | **`31,300`** | `-46.4%` |

### `k = 20` (`n = 19`) — `scCapConeV6R6_19Full`
| `a` | Previous (`V5K20` / `V5`) | **`SpecConeV6R6`** | Reduction |
|---:|---:|---:|---:|
| 13 | `23,737` | **`20,100`** | `-15.3%` |
| 14 | `23,737` | **`20,100`** | `-15.3%` |
| 15 | `24,000` | **`20,100`** | `-16.3%` |
| 16 | `24,000` | **`20,100`** | `-16.3%` |
| 17 | `26,000` | **`22,500`** | `-13.5%` |
| 18 | `28,500` | **`22,500`** | `-21.1%` |
| 19 | `28,500` | **`25,150`** | `-11.8%` |

### `k = 21` (`n = 20`) — `scCapConeV6R6_20Full`
| `a` | Previous (`V5K21` / `V3`) | **`SpecConeV6R6`** | Reduction |
|---:|---:|---:|---:|
| 13 | `19,768` | **`19,200`** | `-2.9%` |
| 14 | `21,000` | **`19,200`** | `-8.6%` |
| 15 | `21,000` | **`19,200`** | `-8.6%` |
| 16 | `21,000` | **`19,200`** | `-8.6%` |
| 17 | `23,500` | **`20,800`** | `-11.5%` |
| 18 | `23,500` | **`20,800`** | `-11.5%` |
| 19 | `25,312` | **`21,500`** | `-15.1%` |
| 20 | `25,312` | **`23,105`** | `-8.7%` |

---

## 4. New `r = 7` Cap Tables (`LonelyRunner/Sieve/SpecConeV6R7.lean`)

### `k = 19` (`n = 18`) — `scCapConeV6_18Full`
| `a` | Previous (`V3`) | **`SpecConeV6R7`** | Reduction |
|---:|---:|---:|---:|
| 11 | `302,583` | **`300,200`** | `-0.8%` |
| 12 | `401,187` | **`328,100`** | `-18.2%` |
| 13 | `401,187` | **`328,100`** | `-18.2%` |
| 14 | `444,052` | **`345,000`** | `-22.3%` |
| 15 | `512,368` | **`360,000`** | `-29.7%` |
| 16 | `682,146` | **`405,000`** | `-40.6%` |
| 17 | `773,099` | **`455,000`** | `-41.1%` |
| 18 | `993,003` | **`535,000`** | `-46.1%` |

### `k = 20` (`n = 19`) — `scCapConeV6_19Full`
| `a` | Previous (`V5` / `V3`) | **`SpecConeV6R7`** | Reduction |
|---:|---:|---:|---:|
| 10 | `252,717` | **`239,500`** | `-5.2%` |
| 11 | `280,967` | **`265,000`** | `-5.7%` |
| 12 | `376,502` | **`305,000`** | `-19.0%` |
| 13 | `376,502` | **`305,000`** | `-19.0%` |
| 14 | `425,532` | **`315,000`** | `-26.0%` |
| 15 | `490,998` | **`320,000`** | `-34.8%` |
| 16 | `595,000` | **`350,000`** | `-41.2%` |
| 17 | `722,925` | **`390,000`** | `-46.1%` |
| 18 | `813,912` | **`390,000`** | `-52.1%` |
| 19 | `909,667` | **`435,000`** | `-52.2%` |

### `k = 21` (`n = 20`) — `scCapConeV6_20Full`
| `a` | Previous (`V5` / `V3`) | **`SpecConeV6R7`** | Reduction |
|---:|---:|---:|---:|
| 10 | `240,151` | **`235,500`** | `-1.9%` |
| 11 | `270,906` | **`265,000`** | `-2.2%` |
| 12 | `376,502` | **`295,000`** | `-21.6%` |
| 13 | `376,502` | **`295,000`** | `-21.6%` |
| 14 | `376,502` | **`295,000`** | `-21.6%` |
| 15 | `419,961` | **`295,000`** | `-29.8%` |
| 16 | `545,000` | **`335,000`** | `-38.5%` |
| 17 | `595,000` | **`360,000`** | `-39.5%` |
| 18 | `755,000` | **`360,000`** | `-52.3%` |
| 19 | `909,667` | **`405,000`** | `-55.5%` |
| 20 | `1,136,296` | **`445,000`** | `-60.8%` |

---

## 5. Lean Build & Axiom Verification

### Build Output
```bash
LEAN_NUM_THREADS=4 lake build LonelyRunner.Sieve.SpecConeV6R6 LonelyRunner.Sieve.SpecConeV6R7
# Build completed successfully (18500 jobs).
```
- **0 errors, 0 warnings, 0 `sorry`, 0 `admit`** across both `LonelyRunner/Sieve/SpecConeV6R6.lean` and `LonelyRunner/Sieve/SpecConeV6R7.lean`.
- In addition to `exactGram5V6Core` (`jw5 ≤ 5` + `orth3` `m6 = 4`), `SpecConeV6R6.lean` introduces `G4AnchorV6` (`g4V6Dom_refuted`, `g4V6Any_refuted`), pre-certifying 74 Pareto-pruned `4×4` Gram anchors (`ancV6G4_{18,19,20}_list`) shared across all 22 `r = 6` and 29 `r = 7` sweeps, cutting total `G_4` verification time from >3 hours of live `exactGram4_v5` calls to ~10 seconds.

### `#print axioms` Audit
- **Pure-kernel engines & dominance reductions** (strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorryAx`, `0` `native_decide`):
  - `LonelyRunner.RelationCapsSpecConeV6.exactGram5V6Core_sound`
  - `LonelyRunner.RelationCapsSpecConeV6.g5V6Dom_refuted`
  - `LonelyRunner.RelationCapsSpecConeV6.g5V6Any_refuted`
  - `LonelyRunner.RelationCapsSpecConeV6.g4V6Dom_refuted`
  - `LonelyRunner.RelationCapsSpecConeV6.g4V6Any_refuted`
- **Stacked `HasCapSound` exports** (`0` `sorryAx`; `[propext, Classical.choice, Quot.sound]` + `native_decide` on anchor/sweep checks, matching `SpecConeV5R6K19..21`):
  - `LonelyRunner.RelationCapsSpecConeV6.scCapConeV6R6_18Full_sound`
  - `LonelyRunner.RelationCapsSpecConeV6.scCapConeV6R6_19Full_sound`
  - `LonelyRunner.RelationCapsSpecConeV6.scCapConeV6R6_20Full_sound`
  - `LonelyRunner.RelationCapsSpecConeV6.scCapConeV6_18Full_sound`
  - `LonelyRunner.RelationCapsSpecConeV6.scCapConeV6_19Full_sound`
  - `LonelyRunner.RelationCapsSpecConeV6.scCapConeV6_20Full_sound`
