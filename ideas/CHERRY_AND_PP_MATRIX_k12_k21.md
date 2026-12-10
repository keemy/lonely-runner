# Master Decision Matrix: Low-Value Cherry Primes & Prime-Power Gates (`k = 12..21`, Track `G`)

Every cell states **TAKE** (with exact `+nats`, measured/projected cost, and status) or **NO** (with exact mathematical or empirical exclusion reason). All `k ≥ 13` rows reference **Track `G`** (`StagedCellsWSqrt13..21` / `Deg2`).

Sources: [`small_prime_cherries_k13_k15.json`](lists/small_prime_cherries_k13_k15.json), [`small_prime_cherries_k16_k21.json`](lists/small_prime_cherries_k16_k21.json), [`RESULTS_w11_high_pp_gates.md`](RESULTS_w11_high_pp_gates.md), [`RESULTS_w11_pow2_solver.md`](RESULTS_w11_pow2_solver.md), [`proof_bundles/pp_gates/README.md`](../proof_bundles/pp_gates/README.md).

---

## Table 1 — Low-Value Cherry Primes (`k = 12..21`)

| `k` (`n`) | `17` | `19` | `23` | `29` | `31` | `37` | `41` | `43..89` Cherries | `97..181` Hybrid GPU Floor |
|---:|---|---|---|---|---|---|---|---|---|
| **12** (`11`) | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **TAKE** *(already in `B47` floor `47..239`, `3s`)* | Already in `B47` floor |
| **13** (`12`) | **TAKE** (`0.29s`, `+2.83`) | **TAKE** (`0.03s`, `+2.94`) | **TAKE** (`0.03s`, `+3.14`) | **NO** *(surv=1024)* | **NO** *(ROI `<1×`, `3.35s` vs `389` `1.78s`)* | **TAKE** (`0.43s`, `+3.61`) | **NO** *(surv=600)* | **NO** *(ROI `<1×`: `47` `2.6s`, `61` `1.8s`, `67` `22s`, `71` `3.2s`, `83` `105s`)* | **TAKE `97..149 \ {109}`** (`10p`, `0.22–1.16s` GPU, `+47.9`; `109` `8.7s` ROI `<1×`) |
| **14** (`13`) | **NO** *(TO `>30s`)* | **TAKE** (`0.53s`, `+2.94`) | **TAKE** (`0.14s`, `+3.14`) | **NO** *(surv=1024)* | **NO** *(TO `>30s`)* | **NO** *(TO `>30s`)* | **TAKE** (`3.94s`, `+3.71`) | **TAKE** `53` (`1.92s`, `+3.97`); `59,67,79,83` surv | `97,103,107,109` surv; floor starts `p ≥ 131` |
| **15** (`14`) | **NO** *(surv=1024)* | **NO** *(surv=25)* | **TAKE** (`10.1s`, `+3.14`) | **TAKE** (`1.00s`, `+3.37`) | **NO** *(surv=1024)* | **NO** *(TO `>30s`)* | **NO** *(TO `>30s`)* | **TAKE** `43,59,89` (`3.5–9.3s`, `+12.3`); `73` `44.4s` ROI `<1×`; `47` surv | **TAKE** `149,157,163,167,173,179` (`1.3–16.8s` GPU, `+30.6`) |
| **16** (`15`) | **NO** *(coll. TO)* | **NO** *(coll. TO)* | **TAKE** (`4.86s`, `+3.14`) | **TAKE** (`1.92s`, `+3.37`) | **TAKE** (`0.03s`, `+3.43`) | **NO** *(Band-2 TO)* | **NO** *(Band-2 TO)* | **NO** *(Band-2 TO `>60s`)* | `p ≥ 127` (`lr_hybrid --gpu`) |
| **17** (`16`) | **NO** *(`17=k`, via `289`)* | **NO** *(coll. TO)* | **NO** *(coll. TO)* | **TAKE** (`9.77s`, `+3.37`) | **TAKE** (`2.42s`, `+3.43`, **bundled**) | **NO** *(Band-2 TO)* | **NO** *(Band-2 TO)* | **NO** *(Band-2 TO `>60s`)* | `p ≥ 131` (`lr_hybrid --gpu`) |
| **18** (`17`) | **NO** *(in `baseLcm`)* | **NO** *(coll. `L=32`)* | **NO** *(coll. `L=32`)* | **TAKE** (`157s`, `+3.37`) | **TAKE** (`10.0s`, `+3.43`) | **NO** *(Band-2 TO)* | **NO** *(Band-2 TO)* | **NO** *(Band-2 TO `>60s`)* | **`p ≥ 131`** (`lr_hybrid --gpu`, `131..251`) |
| **19** (`18`) | **NO** *(in `baseLcm`)* | **NO** *(`19=k`, via `361`)* | **NO** *(coll. TO)* | **NO** *(coll. TO)* | **TAKE** (**closed `TIGHT`** `19.96m`, `+3.43`, `2/2` `1T` parity) | **TAKE** (`0.56s`, `+3.61`) | **NO** *(Band-2 TO)* | **NO** *(Band-2 TO `>60s`; `{53,71,73}` 3-PC candidates)* | **`p ≥ 127`** (`lr_hybrid --gpu`, excl. `139,229,233`) |
| **20** (`19`) | **NO** *(in `baseLcm`)* | **NO** *(in `baseLcm`)* | **NO** *(coll. TO)* | **NO** *(coll. TO)* | **NO** *(coll. TO)* | **TAKE** (`34.7s`, `+3.61`) | **NO** *(Band-2 TO)* | **NO** *(Band-2 TO `>60s`)* | **`p ≥ 127`** (`lr_hybrid --gpu`) |
| **21** (`20`) | **NO** *(in `baseLcm`)* | **NO** *(in `baseLcm`)* | **NO** *(coll. TO)* | **NO** *(coll. TO)* | **NO** *(coll. TO)* | **NO** *(coll. TO)* | **TAKE** (`3.49s`, `+3.71`) | **NO** *(Band-2 TO `>60s`)* | **`p ≥ 127`** (`lr_hybrid --gpu`) |

---

## Table 2A — Prime-Power Gates: Powers of `2, 3, 5, 7` (`k = 12..21`)

| `k` (`n`) | `2⁶=64` | `2⁷=128` | `2⁸=256` | `2⁹=512` | `3⁴=81` | `3⁵=243` | `3⁶=729` | `5³=125` | `5⁴=625` | `7³=343` |
|---:|---|---|---|---|---|---|---|---|---|---|
| **12** (`11`) | **NO** *(dom. by `512`)* | **NO** *(dom. by `512`)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×`: `8.8s` vs `251` `0.3s`; feasible)* | **NO** *(dom. by `243`; bundled `1.4s`)* | **TAKE** (**bundled** `0.96s`, `+3.30`) | **NO** *(`> p_max`)* | **NO** *(ROI `<1×`: `2.96s` vs `251`; bundled)* | **NO** *(`> p_max`)* | **NO** *(lift `c=7` >1h)* |
| **13** (`12`) *(prime)* | **NO** *(dom. by `512`)* | **NO** *(dom. by `512`)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×`: `6.4s` vs `389` `1.8s`; feasible)* | **NO** *(lift-heavy, dom. by `243`)* | **TAKE** (**bundled** `1.05s`, `+3.30`) | **NO** *(`> p_max`)* | **NO** *(tight obstr. `13∤ℓ`)* | **NO** *(`> p_max` + tight obstr.)* | **NO** *(tight obstr. `13∤ℓ`)* |
| **14** (`13`) | **NO** *(dom. by `512`)* | **NO** *(dom. by `512`)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×`: `49.2s` vs `401` `20.2s`; feasible)* | **NO** *(lift-heavy)* | **NO** *(ROI `<1×`: `17.5s` vs `401`; bundled)* | **NO** *(`> p_max`)* | **NO** *(`v5=2` surv / lift-heavy)* | **NO** *(`> p_max`)* | **NO** *(lift `c=7` >50m)* |
| **15** (`14`) | **NO** *(dom. by `512`)* | **NO** *(dom. by `512`)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×`: `263s` vs `509` `~40s`; feasible)* | **NO** *(lift-heavy)* | **NO** *(ROI `<1×`: `182s` vs `509`; bundled)* | **NO** *(`> p_max`)* | **NO** *(lift-heavy vs `343`)* | **NO** *(`> p_max`)* | **TAKE** (**bundled** `12.6s`, `+3.89`) |
| **16** (`15`) | **NO** *(lift expl.)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×` on `hybrid p≥127` `p_max=491`; unobstr.)* | **NO** *(lift expl.)* | **NO** *(ROI `<1×` on `hybrid p≥127` `p_max=491`; unobstr.)* | **NO** *(`> p_max`)* | **NO** *(ROI `<1×` on `hybrid p≥127`; bundled `8.3m`)* | **NO** *(`> p_max`)* | **NO** *(ROI `<1×` on `hybrid p≥127`; unobstr.)* |
| **17** (`16`) *(prime)* | **NO** *(lift expl.)* | **NO** *(lift-heavy)* | **NO** *(dom. by `512`; `3.8m`)* | **TAKE** (`~5m` 3-GPU, `+3.47`, `~6×` ROI) | **NO** *(lift expl.)* | **NO** *(ROI `<1×`: `2.45h` 1n, drops `0` primes on `hybrid`)* | **NO** *(`> p_max`)* | **NO** *(stalls on `c=17`)* | **NO** *(tight obstr. `v5(16!)=3<4`)* | **NO** *(stalls on `c=17`)* |
| **18** (`17`) | **NO** *(lift expl.)* | **NO** *(lift-heavy)* | **NO** *(dom. by `512`; `~2m`)* | **TAKE** (`~20m` 3-GPU, `+3.47`, 0-lift) | **NO** *(lift expl.)* | **TAKE** (`0.51h` 3-GPU, `+3.30`, `13.3×` ROI) | **NO** *(ROI `0.2×`)* | **NO** *(dom. by 0-lift `625`)* | **TAKE** (`2.66h` 3-GPU, `+4.83`, `3.7×` ROI) | **TAKE** (`2,3,3`, `+3.89`) |
| **19** (`18`) *(prime)* | **NO** *(lift expl.)* | **NO** *(lift-heavy)* | **NO** *(dom. by `512`; `~9m`)* | **TAKE** (`~1.8h` 3-GPU, `+3.47`, 0-lift) | **NO** *(lift expl.)* | **TAKE** (`20.4h` 3-GPU, `+3.30`, `6.4×` ROI) | **NO** *(ROI `0.5×`)* | **TAKE** (`v5(18!)=3`, `+3.22`, fleet) | **NO** *(tight obstr. `v5(18!)=3<4`)* | **NO** *(tight obstr. `v7(18!)=2<3`)* |
| **20** (`19`) | **NO** *(lift expl.)* | **NO** *(lift-heavy)* | **NO** *(dom. by `512`; `~1h`)* | **TAKE** (`~1–6h` 3-GPU, `+3.47`, 0-lift) | **NO** *(lift expl.)* | **OPT** (`55d`, `+3.30`, `1.1×` ROI) | **NO** *(ROI `0.8×`)* | **NO** *(dom. by 0-lift `625`)* | **TAKE** (`21.1d` 3-GPU, `+4.83`, `4.2×` ROI) | **TAKE** (`+3.89`) |
| **21** (`20`) | **NO** *(lift expl.)* | **NO** *(lift-heavy)* | **NO** *(dom. by `512`; `~2h`)* | **TAKE** (`~3–12h` 3-GPU, `+3.47`, 0-lift) | **NO** *(lift expl.)* | **NO** *(superseded by `729`)* | **TAKE** (`33.7d` 3-GPU, `+4.39`, `23.2×` ROI) | **NO** *(dom. by 0-lift `625`)* | **TAKE** (`12.6d` 3-GPU, `+4.83`, `68.2×` ROI) | **TAKE** (`+3.89`) |

---

## Table 2B — Prime-Power Gates: Squares `q²` (`k = 12..21`)

| `k` (`n`) | `11²=121` | `13²=169` | `17²=289` | `19²=361` | `23²=529` | `29²=841` |
|---:|---|---|---|---|---|---|
| **12** (`11`) | **TAKE** (**bundled**, `+2.40`) | **NO** *(`0.85·p_max`, marginal)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* |
| **13** (`12`) *(prime)* | **NO** *(`q²`-obstr., `13≥11+2`)* | **TAKE** (**bundled**, `+2.56`) | **NO** *(`≈ p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* |
| **14** (`13`) | **NO** *(`q²`-obstr.)* | **NO** *(ROI `<1×` vs `401` `20.2s`; bundled `34s`)* | **NO** *(`0.74·p_max`, marginal)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* |
| **15** (`14`) | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr., `15≥13+2`)* | **NO** *(lift-heavy vs `343`)* | **NO** *(`0.71·p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* |
| **16** (`15`) | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **NO** *(obstructed under `[2,2,2,2]`: surv `33.7ms`)* | **NO** *(`0.65·p_max`)* | **NO** *(`≈ p_max`)* | **NO** *(`> p_max`)* |
| **17** (`16`) *(prime)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **TAKE** (**bundled** `48s`, `+2.83`) | **NO** *(tight obstr. `v19(16!)=0<2`)* | **NO** *(tight obstr. `v23(16!)=0<2`)* | **NO** *(`> p_max`)* |
| **18** (`17`) | **NO** *(`q²`-obstr., surv `12ms`; `c=11` `1.5B` lifts/cov)* | **NO** *(`q²`-obstr., surv `51ms`; `c=13` `2.5M–1.6B` lifts/cov)* | **TAKE** (`2,3,3`, `+2.83`) | **NO / MARGINAL** *(unobstr., `+5.89`, `4.0e12` nodes = `~10–15h` 3-GPU due to `361≡1 mod 18` resonance; `~1.0×` on `safe_p211`, `<0.6×` on `hybrid_p131`)* | **TAKE** (`2.08h` 3-GPU, `+6.27`, `6.2×` ROI) | **NO** *(`> p_max`)* |
| **19** (`18`) *(prime)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr., `19≥17+2`)* | **TAKE** (`+2.94`, `360≢0 mod 19`) | **NO** *(tight obstr. `v23(18!)=0<2`)* | **NO** *(`> p_max` + tight obstr.)* |
| **20** (`19`) | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **TAKE** (`+2.94`) | **TAKE** (`6.3d` 3-GPU, `+6.27`, `18.4×` ROI) | **NO** *(ROI `0.7×`)* |
| **21** (`20`) | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr., `21≥19+2`)* | **TAKE** (`24.0d` 3-GPU, `+6.27`, `46.5×` ROI) | **TAKE** (`1.25y`, `+6.73`, `2.6×` ROI) |
