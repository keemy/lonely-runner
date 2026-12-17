# Master Cherry Prime & Prime-Power Gate Report (`k = 12..21`, Track `G`)

**Updated:** 2026-12-17 *(End-to-End `k = 18` Proved `EighteenRunnersN2` + `proof_bundles/k18/` (`76p + 529 = 23²`), Wave N2 lowered to **`466.50 / 542.00 / 625.60 / 720.00`** (`StagedCellsN2Delta20` → `625.60`, `StagedCellsN2Delta21` → `720.00`), **`k = 20 p = 31` CLOSED `TIGHT`** on Sailboxes (`k20_cherry_p31_e8`, `2,048/2,048`, `2` `TIGHT`, `0` bad, giving `6` cherries `{29, 31, 37, 59, 73, 79}` = `+23.15` nats), and `k = 19` live on 5-PC fleet (`k19_fs_hyb + k19_fs_tail`).)*

Every cell states **TAKE** (with exact `+nats`, measured/projected cost, and live status), **HOLD**, or **NO** (with exact mathematical or empirical exclusion reason). All `k ≥ 13` rows reference **Track `G`** (`StagedCellsW17Sound{13..17}` and Wave N2 `StagedCellsN2Delta{18..21}` at **`466.50 / 542.00 / 625.60 / 720.00`**; `k = 12` stays Track `P`). Under `fb3e42c`/`a8093aa` coupled multi-divisor dyadic `WShift` + Sailbox CPU-only burst (`tools/fleet/sail_runner.py`), **every high-ROI `GO` cherry across `k = 16..21` is CLOSED (`0` bad survivors)**.

Related sources: [`RESULTS_coupled_wshift.md`](RESULTS_coupled_wshift.md), [`RESULTS_adaptive_lift_probe.md`](RESULTS_adaptive_lift_probe.md), [`k18_p625_split_sat.py`](k18_p625_split_sat.py), [`small_prime_cherries_k13_k15.json`](lists/small_prime_cherries_k13_k15.json), [`small_prime_cherries_k16_k21.json`](lists/small_prime_cherries_k16_k21.json), [`k20_k21_cherry_probe.json`](lists/k20_k21_cherry_probe.json), [`RESULTS_w11_high_pp_gates.md`](RESULTS_w11_high_pp_gates.md), [`RESULTS_w11_pow2_solver.md`](RESULTS_w11_pow2_solver.md), [`proof_bundles/pp_gates/README.md`](../proof_bundles/pp_gates/README.md).

---

## 1. Master Decision Matrix — Low-Value Cherry Primes (`k = 12..21`)

| `k` (`n`) | `17` | `19` | `23` | `29` | `31` | `37` | `41` | `43..89` Band-2 Cherries (`fb3e42c` Coupled `WShift` + Sailbox Burst) | `97..181` Band-2/3 Boundary & Hybrid GPU Floor |
|---:|---|---|---|---|---|---|---|---|---|
| **12** (`11`) | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **NO** *(in `B13` floor)* | **TAKE** *(already in `B47` floor `47..239`, `3s`)* | Already in `B47` floor |
| **13** (`12`) | **TAKE** (`0.29s`, `+2.83`) | **TAKE** (`0.03s`, `+2.94`) | **TAKE** (`0.03s`, `+3.14`) | **NO** *(surv=1024)* | **NO** *(ROI `<1×`, `3.35s` vs `389` `1.78s`)* | **TAKE** (`0.43s`, `+3.61`) | **NO** *(surv=600)* | **NO** *(ROI `<1×`: `47` `2.6s`, `61` `1.8s`, `67` `22s`, `71` `3.2s`, `83` `105s`)* | **TAKE `97..149 \ {109}`** (`10p`, `0.22–1.16s` GPU, `+47.9`; `109` `8.7s` ROI `<1×`) |
| **14** (`13`) | **NO** *(TO `>30s`)* | **TAKE** (`0.53s`, `+2.94`) | **TAKE** (`0.14s`, `+3.14`) | **NO** *(surv=1024)* | **NO** *(TO `>30s`)* | **NO** *(TO `>30s`)* | **TAKE** (`3.94s`, `+3.71`) | **TAKE** `53` (`1.92s`, `+3.97`); `59,67,79,83` surv | `97,103,107,109` surv; floor starts `p ≥ 131` |
| **15** (`14`) | **NO** *(surv=1024)* | **NO** *(surv=25)* | **TAKE** (`10.1s`, `+3.14`) | **TAKE** (`1.00s`, `+3.37`) | **NO** *(surv=1024)* | **NO** *(TO `>30s`)* | **NO** *(TO `>30s`)* | **TAKE** `43,59,89` (`3.5–9.3s`, `+12.3`); `73` `44.4s` ROI `<1×`; `47` surv | **TAKE** `149,157,163,167,173,179` (`1.3–16.8s` GPU, `+30.6`) |
| **16** (`15`) | **NO** *(coll. TO)* | **NO** *(coll. TO)* | **TAKE** (`4.86s`, `+3.14`) | **TAKE** (`1.92s`, `+3.37`) | **TAKE** (`0.03s`, `+3.43`) | **NO** *(Band-2 TO)* | **NO** *(Band-2 TO)* | **NO** *(Band-2 TO `>60s`)* | `p ≥ 127` (`lr_hybrid --gpu`) |
| **17** (`16`) | **NO** *(`17=k`, via `289`)* | **NO** *(coll. TO)* | **NO** *(`surv=1024` @ `e=7`)* | **TAKE** (`9.77s`, `+3.37`) | **TAKE** (`2.42s`, `+3.43`, **bundled**) | **NO** *(`0` surv, ROI `≤1.2×`)* | **NO** *(`0` surv, `~22m`, ROI `0.3×`)* | **TAKE** **`67`** (**CLOSED `TIGHT`** `16/16`, `25.8s` sum, `+4.205`), **`59`** (**CLOSED `TIGHT`** `128/128`, `0.89h` sum, `+4.078`), **`47`** (**CLOSED `TIGHT`** `256/256`, `0.39h` sum, `+3.850`); `53,61` HOLD; `43,71` NO-GO | `p ≥ 131` (`lr_hybrid --gpu`) |
| **18** (`17`) | **NO** *(in `baseLcm`)* | **NO** *(coll. `L=32`)* | **NO** *(coll. `L=32`)* | **TAKE** (`157s`, `+3.37`) | **TAKE** (`10.0s`, `+3.43`) | **NO** *(obstr. `surv=32`)* | **NO** *(obstr. `surv=24`)* | **TAKE** **`71`** (**CLOSED `TIGHT`** `64/64`, `0.02h` sum, `+4.263`), **`53`** (**CLOSED `TIGHT`** `128/128`, `0.14h` sum, `+3.970`), **`67`** (**CLOSED `TIGHT`** `256/256`, `4.17h` sum, `+4.205`); `43,47,59,61,73` NO-GO (`0` surv) | **`p ≥ 131`** (`lr_hybrid --gpu`, `131..251`) |
| **19** (`18`) | **NO** *(in `baseLcm`)* | **NO** *(`19=k`, via `361`)* | **NO** *(coll. TO)* | **NO** *(coll. TO)* | **TAKE** (**CLOSED `TIGHT`** `19.96m`, `+3.43`) | **TAKE** (`0.56s`, `+3.61`) | **NO** *(`0` surv, deep `2q`)* | **TAKE** **`73`** (**CLOSED `TIGHT`** `128/128`, `8.36h` sum, `+4.290`), **`71`** (**CLOSED `TIGHT`** `512/512`, `4.23h` sum, `+4.263`), **`53`** (**CLOSED `TIGHT`** `512/512`, `12.06h` sum, `+3.970`); **`67` & `89` NO-GO** *(single-item `wi=1` >60m timeouts on Sailbox; needs `LR_E1_SHARD`)*; `43,47,59,61,79,83` NO-GO (`0` surv) | `97,101,103` Band-2 NO-GO (`~15–52h+`); **`103 → 107` exact Band-2/3 wall** (`107..113` L1 `>60s`); **`p ≥ 127`** (`lr_hybrid --gpu`, excl. `139,229,233`) |
| **20** (`19`) | **NO** *(in `baseLcm`)* | **NO** *(in `baseLcm`)* | **NO** *(dom. by `529`)* | **TAKE** (**CLOSED `TIGHT`** @ `e=8`, `+3.37`) | **TAKE** (**CLOSED `TIGHT`** `k20_cherry_p31_e8`, `2,048/2,048`, `2` `TIGHT`, `+3.434`) | **TAKE** (`34.7s`, `+3.61`) | **NO** *(obstr. `surv=1024` @ `e=7`)* | **TAKE** **`59`** (**CLOSED `TIGHT`** `120/120`, `2.62h` sum, `+4.078`), **`73`** (**CLOSED `TIGHT`** `512/512`, `217.6h` sum, `+4.290`), **`79`** (**CLOSED `TIGHT`** `512/512`, `2.56h` sum, `+4.369`); **`71` NO-GO** *(single-item `wi=1` >60m timeouts on Sailbox)*; `67` deep HOLD (`2/8` back quantiles); `43,47,53,61` NO-GO (`0/4` @ `45–60s`) | **`p ≥ 127`** (`lr_hybrid --gpu`) |
| **21** (`20`) | **NO** *(in `baseLcm`)* | **NO** *(in `baseLcm`)* | **NO** *(coll. TO)* | **HOLD** *(`3.48M` items, `~6–10d` 3-PC, overlaps `841`)* | **TAKE** (**CLOSED `TIGHT`** `256/256`, `73.74h` sum, `+3.434`) | **TAKE** (**CLOSED `TIGHT`** `256/256`, `2.18h` sum, `+3.611`) | **TAKE** (`3.49s`, `+3.714`) | **`79` NO-GO** *(single-item `wi=1` >60m timeouts on Sailbox; `ConcreteQCertsK21` gives `0` Band-2 speedup)*; `43,47,53,59,61,67,71,73` NO-GO (`0` surv) | **`p ≥ 127`** (`lr_hybrid --gpu`) |

---

## 2. Master Decision Matrix — Prime-Power Gates (`k = 12..21`)

### 2A — Powers of `2, 3, 5, 7`

*(Wall-clock estimates below show original 3-GPU `ded5d4b` reference unless marked with live 5-GPU `b038fb1` measurements; divide legacy 3-GPU estimates by **`~2.5×`** on the 5-PC GPU fleet running Campaign E `7f7e327` + `b038fb1` divisible-prime CEGAR SAT lifting.)*

| `k` (`n`) | `2⁶=64` | `2⁷=128` | `2⁸=256` | `2⁹=512` | `3⁴=81` | `3⁵=243` | `3⁶=729` | `5³=125` | `5⁴=625` | `7³=343` |
|---:|---|---|---|---|---|---|---|---|---|---|
| **12** (`11`) | **NO** *(dom. by `512`)* | **NO** *(dom. by `512`)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×`: `8.8s` vs `251` `0.3s`; feasible)* | **NO** *(dom. by `243`; bundled `1.4s`)* | **TAKE** (**bundled** `0.96s`, `+3.30`) | **NO** *(`> p_max`)* | **NO** *(ROI `<1×`: `0.34s` w/ `b038fb1` vs `251`; bundled)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`; was `c=7` >1h)* |
| **13** (`12`) *(prime)* | **NO** *(dom. by `512`)* | **NO** *(dom. by `512`)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×`: `6.4s` vs `389` `1.8s`; feasible)* | **NO** *(lift-heavy, dom. by `243`)* | **TAKE** (**bundled** `1.05s`, `+3.30`) | **NO** *(`> p_max`)* | **NO** *(tight obstr. `13∤ℓ`)* | **NO** *(`> p_max` + tight obstr.)* | **NO** *(tight obstr. `13∤ℓ`)* |
| **14** (`13`) | **NO** *(dom. by `512`)* | **NO** *(dom. by `512`)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×`: `49.2s` vs `401` `20.2s`; feasible)* | **NO** *(lift-heavy)* | **NO** *(ROI `<1×`: `17.5s` vs `401`; bundled)* | **NO** *(`> p_max`)* | **RE-PROBE (`b038fb1`)** *(was `v5=2` surv / lift-heavy)* | **NO** *(`> p_max`)* | **RE-PROBE (`b038fb1`)** *(was `c=7` >50m)* |
| **15** (`14`) | **NO** *(dom. by `512`)* | **NO** *(dom. by `512`)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×`: `263s` vs `509` `~40s`; feasible)* | **NO** *(lift-heavy)* | **NO** *(ROI `<1×`: `182s` vs `509`; bundled)* | **NO** *(`> p_max`)* | **RE-PROBE (`b038fb1`)** *(was lift-heavy vs `343`)* | **NO** *(`> p_max`)* | **TAKE** (**bundled** `12.6s`, `+3.89`) |
| **16** (`15`) | **NO** *(lift expl.)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×`)* | **NO** *(ROI `<1×` on `hybrid p≥127` `p_max=491`; unobstr.)* | **NO** *(lift expl.)* | **NO** *(ROI `<1×` on `hybrid p≥127` `p_max=491`; unobstr.)* | **NO** *(`> p_max`)* | **NO** *(ROI `<1×` on `hybrid p≥127`; bundled `8.3m`)* | **NO** *(`> p_max`)* | **NO** *(ROI `<1×` on `hybrid p≥127`; unobstr.)* |
| **17** (`16`) *(prime)* | **NO** *(lift expl.)* | **NO** *(lift-heavy)* | **NO** *(dom. by `512`; `3.8m`)* | **TAKE** (`~5m` 3-GPU, `+3.47`, `~6×` ROI) | **NO** *(lift expl.)* | **NO** *(ROI `<1×`: `2.45h` 1n, drops `0` primes on `hybrid`)* | **NO** *(`> p_max`)* | **NO** *(stalls on `c=17`)* | **NO** *(tight obstr. `v5(16!)=3<4`)* | **NO** *(stalls on `c=17`)* |
| **18** (`17`) | **NO** *(lift expl.)* | **NO** *(lift-heavy)* | **NO** *(dom. by `512`; `~2m`)* | **TAKE — CLOSED `EMPTY`** (`64/64`, `1.06h` 1-GPU sum, `+3.47`) | **NO** *(lift expl.)* | **NO** *(cancelled: `18∤6` non-tight surv on `2,3`/`3,2` + `251s/sh` ≈ `19.5k s/nat`)* | **NO** *(ROI `0.2×`, GPU cover bound)* | **NO** *(dom. by `625`)* | **TAKE — CLOSED `EMPTY` (`b038fb1`)** (`512/512`, `8.22h` 1-GPU sum, `57.8s` avg / `111.5s` max, `+4.83`) | **NO** *(`7²`-abs. non-tight surv under `2,3,3`/`2,2,3,3`/`2,3,3,2`; `2,3,3,7` TO `>35s` on `1/256`)* |
| **19** (`18`) *(prime)* | **NO** *(lift expl.)* | **NO** *(lift-heavy)* | **NO** *(dom. by `512`; `~9m`)* | **TAKE** (`2,2`, `27.3h` M5 / `~2.0h` 5-GPU, `+3.47`, `7.9×` ROI, `0`-lift; `2¹⁰=1024` NO `0.10×`) | **NO** *(lift-heavy `48.5` l/c, dom. by `243`)* | **TAKE** (`3`/`3,2`, `LR_Q0=325` + `b038fb1`, `70h` M5 / `~10–14h` 5-GPU, `+3.30`, `3.0×` ROI, `0` surv) | **NO** *(`720h` M5, `0.38×` ROI)* | **NO** *(dom. by `0`-lift `625`: `125` `ch=5` CPU-lift TO `7/12` `>96h` M5 CPU)* | **TAKE (`LR_Q0=325`)** *(unlocked by `hasLR_tightLift18_ge325`; `ch=5`, `0`-lift, `0` surv, `248h` M5 / `~17.5h` 5-GPU, `+4.83`, `1.21×` ROI vs `641..653`, `1.81×` vs `647`)* | **NO** *(unobstr. `ch=7` `LR_Q0=325`, `0` surv, but `c=7` lift blowup: `>879h` M5, `13/64` TO, `22.6` l/c, `<0.28×` ROI)* |
| **20** (`19`) | **NO** *(lift expl.)* | **NO** *(lift-heavy)* | **NO** *(dom. by `512`; `~1h`)* | **TAKE** (`~1–6h` 3-GPU, `+3.47`, 0-lift) | **RE-PROBE (`b038fb1`)** *(was lift expl.; `+2.20`, `10×` fewer cover nodes than `243`)* | **OPT / RE-PROBE (`b038fb1`)** (`55d`, `+3.30`, `1.1×` ROI, was lift-active on `3∣243`) | **NO** *(ROI `0.8×`)* | **NO** *(dom. by `625`)* | **TAKE** (`21.1d` 3-GPU / `~8.5d` 5-GPU, `+4.83`, `4.2×` ROI; `b038fb1` kills `5∣625` outliers) | **TAKE** (`+3.89`; verify `7²`-abs. free) |
| **21** (`20`) | **NO** *(lift expl.)* | **NO** *(lift-heavy)* | **NO** *(dom. by `512`; `~2h`)* | **TAKE** (`~3–12h` 3-GPU, `+3.47`, 0-lift) | **NO** *(superseded by `729`)* | **NO** *(superseded by `729`)* | **TAKE** (`33.7d` 3-GPU, `+4.39`, `23.2×` ROI; `b038fb1` kills `3∣729` outliers) | **NO** *(dom. by `625`)* | **TAKE** (`12.6d` 3-GPU, `+4.83`, `68.2×` ROI; `b038fb1` kills `5∣625` outliers) | **TAKE** (`+3.89`; verify `7²`-abs. free) |

### 2B — Squares `q²`

| `k` (`n`) | `11²=121` | `13²=169` | `17²=289` | `19²=361` | `23²=529` | `29²=841` |
|---:|---|---|---|---|---|---|
| **12** (`11`) | **TAKE** (**bundled**, `+2.40`) | **NO** *(`0.85·p_max`, marginal)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* |
| **13** (`12`) *(prime)* | **NO** *(`q²`-obstr., `13≥11+2`)* | **TAKE** (**bundled**, `+2.56`) | **NO** *(`≈ p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* |
| **14** (`13`) | **NO** *(`q²`-obstr.)* | **NO** *(ROI `<1×` vs `401` `20.2s`; bundled `34s`)* | **NO** *(`0.74·p_max`, marginal)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* |
| **15** (`14`) | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr., `15≥13+2`)* | **NO** *(lift-heavy vs `343`)* | **NO** *(`0.71·p_max`)* | **NO** *(`> p_max`)* | **NO** *(`> p_max`)* |
| **16** (`15`) | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **NO** *(obstructed under `[2,2,2,2]`: surv `33.7ms`)* | **NO** *(`0.65·p_max`)* | **NO** *(`≈ p_max`)* | **NO** *(`> p_max`)* |
| **17** (`16`) *(prime)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **TAKE** (**bundled** `48s`, `+2.83`) | **NO** *(tight obstr. `v19(16!)=0<2`)* | **NO** *(tight obstr. `v23(16!)=0<2`)* | **NO** *(`> p_max`)* |
| **18** (`17`) | **NO** *(`q²`-obstr., surv `12ms`; `c=11` `1.5B` lifts/cov)* | **NO** *(`q²`-obstr., surv `51ms`; `c=13` `2.5M–1.6B` lifts/cov)* | **TAKE — CLOSED `EMPTY`** (`128/128`, `1.42h` 1-GPU sum, `+2.83`) | **NO / MARGINAL** *(unobstr., `+5.89`, `4.0e12` nodes = `~10–15h` 3-GPU due to `361≡1 mod 18` resonance; `~1.0×` on `safe_p211`, `<0.6×` on `hybrid_p131`)* | **TAKE — CLOSED `EMPTY`** (`512/512`, `5.59h` 1-GPU sum, `+6.27`) | **NO** *(`> p_max`)* |
| **19** (`18`) *(prime)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr., `19≥17+2`)* | **TAKE** (`ch=2,2` — `ch=2` has surv!; `7.4h` M5 / `~0.5h` 5-GPU, `+2.94`, `24.8×` ROI) | **TAKE (`LR_Q0=325`)** *(unlocked by `hasLR_tightLift18_ge325`; `ch=2`, `0`-lift, `0` surv, `73.7h` M5 / `~5.3h` 5-GPU, `+6.27`, **`5.3×` ROI** vs `641..653`, `7.9×` vs `647`!)* | **NO** *(`> p_max`)* |
| **20** (`19`) | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **TAKE** (`+2.94`) | **TAKE** (`6.3d` 3-GPU, `+6.27`, `18.4×` ROI) | **NO** *(ROI `0.7×`)* |
| **21** (`20`) | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr.)* | **NO** *(`q²`-obstr., `21≥19+2`)* | **TAKE** (`24.0d` 3-GPU, `+6.27`, `46.5×` ROI) | **TAKE** (`1.25y`, `+6.73`, `2.6×` ROI) |

---

## 3. Complete Closed `lr_tree_pure` Cherry Ledger (`k = 16..21`, `0` Bad Survivors)

### 3.1 Band-1 Local Full-Tree Closures (`10/10` Scalar `1T --no-wgain` Bit-Exact `l1_hash` Parity)

| `k` (`n`) | Prime `p` | Certified `Q` (`L`, Source) | Local Wall | Total Nodes | `2q` Orbits (`l1`) | Exact 128-bit `l1_hash` | Extra Nats |
|---:|---:|---|---:|---:|---:|---|---:|
| **16** (`15`) | **`23`** | `184` (`L=8`, `K12_16`) | `4.86s` (`16T`) | `75,339,130` | `20,878` | `3415a1b722e5ea2d061aef425baafff6` | `+3.1355` |
| **16** (`15`) | **`29`** | `232` (`L=8`, `K12_16`) | `1.92s` (`6T`) | `2,573,753` | `3,637` | `df411179cbbec6de951be6743f61d49b` | `+3.3673` |
| **16** (`15`) | **`31`** | `248` (`L=8`, `K12_16`) | `0.03s` (`6T`) | `70,608` | `186` | `5b4f7f4592cc63ff70ece882173bf031` | `+3.4340` |
| **17** (`16`) | **`29`** | `256` (`L=16`, `K17`) | `9.77s` (`6T`) | `26,832,634` | `47,281` | `17e735262fa61c55de006853f8458bda` | `+3.3673` |
| **17** (`16`) | **`31`** | `256` (`L=16`, `K17`) | `2.42s` (`6T`) | `6,842,471` | `5,230` | `3e856cd7d66c73dcf2c22813e2382b64` | `+3.4340` |
| **18** (`17`) | **`29`** | `464` (`L=16`, `K18`) | `157.15s` (`16T`) | `2,321,450,560` | `421,791` | `b166c1eb36ef23de68c5fb4ce582ede3` | `+3.3673` |
| **18** (`17`) | **`31`** | `496` (`L=16`, `K18`) | `10.01s` (`6T`) | `56,099,853` | `75,545` | `7bbf3b668aeadf7e69da9b41b5d5e8da` | `+3.4340` |
| **19** (`18`) | **`31`** | `325` (`L=16`, `Q0`) | `19.96m` (fleet) | — | `740,681` | `cca93d63639882841d6ec6ba7816ff03` | `+3.4340` |
| **19** (`18`) | **`37`** | `325` (`L=16`, `Q0`) | `0.56s` (`6T`) | `1,836,236` | `905` | `3fea4b3661574d3970d00a15b1a2a761` | `+3.6109` |
| **20** (`19`) | **`37`** | `296` (`L=8`, `K20`) | `34.69s` (`6T`) | `173,074,439` | `29,436` | `5bd921cc35334e26b0fc498a98996226` | `+3.6109` |
| **21** (`20`) | **`41`** | `2311` (`L=64`, `Q0`) | `3.49s` (`6T`) | `14,735,422` | `2,272` | `0c1f647fd64f93ee5d4880f5cdc38923` | `+3.7136` |

### 3.2 Fleet & Sailbox Closed Band-1/2 Runs (`fleet.db`, `0` Bad Survivors)

| `k` (`n`) | Prime `p` | `fleet.db` `run_id` | Band / `Q₀` | Shards | `1`-Node Sum | Extra Nats | Notes |
|---:|---:|---|---|---:|---:|---:|---|
| **17** (`16`) | **`47`** | `k17_cherry_47` | Band-2 (`256`) | `256/256` | `0.39h` | `+3.850` | `2,080,994` `2q` items; `tight=3` |
| **17** (`16`) | **`59`** | `k17_cherry_59` | Band-2 (`256`) | `128/128` | `0.89h` | `+4.078` | `1,985` covers; `tight=1` |
| **17** (`16`) | **`67`** | `k17_cherry_67` | Band-2 (`256`) | `16/16` | `0.01h` (`25.8s`) | `+4.205` | `7,215` covers; `l1_hash = c3598be83f29ed112931a27b56033e0a` |
| **18** (`17`) | **`53`** | `k18_cherry_53_v2` | Band-2 (`848`) | `128/128` | `0.14h` | `+3.970` | `1,034,818` `2q` items; `tight=2` |
| **18** (`17`) | **`67`** | `k18_cherry_67` | Band-2 (`268`) | `256/256` | `4.17h` | `+4.205` | `7,979` covers; `tight=2` |
| **18** (`17`) | **`71`** | `k18_cherry_71` | Band-2 (`284`) | `64/64` | `0.02h` | `+4.263` | `12,801` covers |
| **19** (`18`) | **`53`** | `k19_cherry_53_v3` | Band-2 (`325`) | `512/512` | `12.06h` | `+3.970` | `15,975,314` `2q` items (`60` `G_{53}` roots) |
| **19** (`18`) | **`71`** | `k19_cherry_71_v3` | Band-2 (`325`) | `512/512` | `4.23h` | `+4.263` | `fb3e42c` coupled `WShift` |
| **19** (`18`) | **`73`** | `k19_cherry_73` | Band-2 (`325`) | `128/128` | `8.36h` | `+4.290` | `fb3e42c` coupled `WShift` |
| **20** (`19`) | **`31`** | `k20_cherry_p31_e8` | Band-1 (`1901`) | `2,048/2,048` | `4h 18m` wall (Sail) | `+3.434` | `tight=2` (`1984 ≥ 1901`, `3968 ≥ 2081`); eliminates `733` |
| **20** (`19`) | **`59`** | `k20_cherry_p59` | Band-2 (`472`) | `120/120` | `2.62h` | `+4.078` | `120` covers (`--split-level 1`); `tight=4` |
| **20** (`19`) | **`73`** | `k20_cherry_p73` | Band-2 (`292`) | `512/512` | `217.63h` | `+4.290` | `21,005` covers; saves `~7d` 5-PC GPU |
| **20** (`19`) | **`79`** | `k20_cherry_p79` | Band-2 (`316`) | `512/512` | `2.56h` | `+4.369` | `57,149` covers; `tight=3` |
| **21** (`20`) | **`31`** | `k21_cherry_p31` | Band-1 (`2311`) | `256/256` | `73.74h` | `+3.434` | `886,780` `2q` items; `tight=1`; saves `~55d` 5-PC GPU |
| **21** (`20`) | **`37`** | `k21_cherry_p37` | Band-1 (`2311`) | `256/256` | `2.18h` | `+3.611` | `493,456` `2q` items |

---

## 4. Key Technical Findings & Eliminated Candidates

1. **`lr_tree_pure` Band-2 Turbo & Coupled `WShift` (`fb3e42c`, `a8093aa`):**
   - Fixing the sharded `num_workers = threads.min(shard_len)` `19×` core-waste bug, fusing `lift_and_complete_partial_fast` (`Mask512` + `FxHash`), adding automatic parallel level-`2q` global `G_{2q}` sharding (`--split-level auto`), and implementing exact coupled multi-divisor dyadic `WShift` (`fb3e42c`) delivered **`177×–492×`** Band-2 speedups and eliminated `100%` of uncoupled partial-tuple `WShift` survivors across all 48 `k = 17..21` Band-2 probes.
   - `a8093aa` added `--e1-shard` (`LR_E1_SHARD`) level-2 sub-sharding with 128-bit `e1_hash` parity for single-item (`wi=1`) stragglers.
2. **Confirmed `--max-e 7` Obstructions (`SURVIVOR` — Do Not Enqueue at `max_e = 7`):**
   - `k = 17, p = 23` (`surv = 1,024`), `k = 18, p = 37` (`surv = 32`), `k = 18, p = 41` (`surv = 24`), `k = 20, p = 29` (`surv = 8` on `1/32768`), and `k = 20, p = 41` (`surv = 1,024` on `2048/4096`).
3. **Exact `k = 19` Band-2 → Band-3 Boundary (`p = 103 → 107`):**
   - `p = 97, 101, 103` (`2.08M–6.64M` covers) have `0` survivors but heavy fronts (`~15–52h+` 3-PC, `NO-GO` on CPU). At `p = 107, 109, 113`, L1 cover enumeration alone exceeds `60s @ 2T` (`>10M` covers), pinning `103 → 107` as the exact Band-2 (`lr_tree_pure`) to Band-3 (`lr_hybrid --gpu`) boundary.
4. **`ConcreteQCertsK21` Controlled Experiment:**
   - Testing `q0 = 4p` and `q0 = 8p` on `k = 21` `p ∈ {59, 67, 71, 73, 79}` produced **zero speedup** over `q0 = 2311` (`L = 32`) because `verify_c2_tight_cert` (Toner Prop C.2) already closes the tight orbit at `e = 0` and all non-tight covers close via `WShift`/`divLeaf`/`unsat` independent of `q0`. `ConcreteQCertsK21` leverage is strictly on GPU floor primes `p ≥ 127` in `lr_hybrid --gpu`.
5. **Overnight Sailbox Eliminations (Single-Item `wi = 1` > 60m Wall):**
   - **`k = 19, p = 67`**, **`k = 19, p = 89`**, **`k = 20, p = 71`**, and **`k = 21, p = 79`** all auto-split down to single L1 items (`wi = 1`) or the `262,144` split cap and still exceeded 60 minutes per single item on 8-vCPU Sailboxes (`[AUTO-PAUSED WI1]`). Do not re-queue without Level-2 `LR_E1_SHARD` sharding or stronger solver pruning.
   - The **only** remaining untried borderline `HOLD` candidate is **`k = 21, p = 29`** (`+3.367` nats, `3,484,474` `2q` items, est. `~6–10d` 3-PC / `~400–700` Sailbox box-hours, overlapping optional `29² = 841`).
6. **Divisible-Prime CEGAR SAT Lifter (`b038fb1`, `sat_prime_lift_divisible`, `c ∣ q_old`) & `k = 19` `hasLR_tightLift18_ge325` Prime Powers:**
   - Previously, `solver.rs` skipped both `dom_dfs_prime_lift` and `sat_prime_lift` whenever `c ∣ q_old`, causing prime-power lifts like `×5` on `M = 625` (`5 ∣ 11250`) to fall back to brute-force `coord_rec` (`10.68T` lifts / `11.52h` on `k = 18, p = 625` shard `93/512`; `19h+` stalls on shards `79/173/252`).
   - Adding in-process `sat_prime_lift_divisible` (`c ∈ {3, 5, 7}`, zero-division additive stepping, exact Hensel stabilizer `s_m = 1 + m·q_old`, lazy CEGAR with completeness fallback; inspired by [`k18_p625_split_sat.py`](k18_p625_split_sat.py)) cut a single `k = 18 p = 625` factor-18 survivor to **`3.16 ms`** (`471` conflicts) and closed the full `k18_fs_pp p = 625` re-run (**`512/512` `EMPTY`, `0` bad survivors**) in **`8.22h` 1-GPU sum** (`57.8s` avg / `111.5s` max vs `>250+` GPU-h and `11.5h–19h` single-shard stalls pre-`b038fb1` — **`> 30×` total compute cut**). Final `k = 18` closed PP set is **`{289, 512, 529, 625}`** (`1,216/1,216` shards, `16.29h` 1-GPU sum, **`+17.40` nats**); `k = 18 p = 243` was cancelled (`18 ∤ 6` non-tight survivors on `2,3`/`3,2` + `251s/sh` ≈ `19.5k s/nat`).
   - Confirmed `k = 18 p = 343` (`7³`) is genuinely obstructed by a `7² = 49` absorption non-tight survivor (`14/17` speeds in `{±1, ±2}·9 mod 49`, persisting through `2,3,3`, `2,2,3,3`, `2,3,3,2`).
   - **Completed `k = 19` (`n = 18`, `B_target = 542`, ref `p = 641..653`) Re-Test with `LR_Q0=325` (`hasLR_tightLift18_ge325`) + `b038fb1` (M5 Max Metal HT-200 + `shard 0/2048` audit):**
     - **NEW STRONG TAKE — `23² = 529` (`ch = 2`, `+6.27` nats):** `0` lifts, `0` survivors, `73.7h ± 15%` M5 Max (`~5.3h` 5-GPU, **`5.3×` ROI** vs `641..653`, `7.9×` vs resonant `647 ≡ 1 mod 19`).
     - **NEW TAKE (knapsack/replaces `125`) — `5⁴ = 625` (`ch = 5`, `+4.83` nats):** `0` lifts, `0` survivors, `247.8h ± 15%` M5 Max (`~17.5h` 5-GPU, **`1.21×` ROI** vs `641..653` avg, **`1.81×`** vs `647`, `1.42×` vs `653`, `0.81×` vs fast `641/643`); strictly beats CPU-lift-bound `125` (`7/12` depth-10 TO, `>96h` M5 CPU) on 5-GPU wall time and adds `+1.61` extra nats.
     - **Confirmed TAKEs:** `19² = 361` (`ch = 2,2` required — `ch = 2` hits `SURVIVOR` in `373ms`!; `7.4h` M5 / `~0.5h` 5-GPU, `24.8×` ROI, `+2.94`), `2⁹ = 512` (`ch = 2,2`, `27.3h` M5 / `~2.0h` 5-GPU, `7.9×` ROI, `+3.47`), `3⁵ = 243` (`ch = 3`/`3,2`, `70h` M5 / `~10–14h` 5-GPU, `3.0×` ROI, `+3.30`, `0` surv). **Total `k = 19` PP suite `{361, 512, 529, 243, 625}` = `+20.80` nats** (`+7.88` net over old `[125, 243, 361, 512]`).
     - **Confirmed NOs:** `7³ = 343` (`ch = 7`, `0` surv, but `c = 7` lift blowup `>879h` M5, `13/64` TO, `<0.28×` ROI), `5³ = 125` (CPU-lift-bound, dominated by `625`), `3⁶ = 729` (`720h` M5, `0.38×`), `2¹⁰ = 1024` (`2,629h` M5, `0.10×`), `3⁴ = 81` (`48.5` lifts/cov, dominated by `243`).
