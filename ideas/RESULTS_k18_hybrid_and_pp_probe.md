# `k = 18` (`n = 17`) Prime-Power Gates & `lr_hybrid --gpu` Per-Prime Probe Report

**Date:** 2026-12-13  
**Hardware / Binaries:** Idle `cafe-2` (`RTX 5060 Ti sm_120`, `19T @ 95%`), deployed Campaign F (`41e198c`) `lr-solver-fast.exe` (`sm_120`) and `lr_hybrid.exe` (`sm_120`, built-in `ConcreteQCertsK18` schedule).  
**Decision Cutoffs (1-GPU `sm_120` equivalent):**
- Top marginal `k = 18` `lr-solver` primes (`p ∈ [593..661]`) cost `~3,000–12,000 s/nat` (1-GPU).
- **`pp_gates` KEEP rule:** `verdict = EMPTY` (`0` survivors) AND `<= 3,500–4,500 s/nat` (1-GPU).
- **`lr_hybrid --gpu` KEEP rule:** `verdict ∈ {EMPTY, TIGHT}` (`0` non-tight), `<= 2,000 s/nat` (1-GPU), AND faster than `lr-solver` for crossover primes `p ≥ 211`.

---

## 1. `k = 18` Prime-Power Gates (`k18_fs_pp`, `LR_INB_PROD=1`, `LR_ORDERLY=5`)

All 6 unobstructed Wave 11 prime-power gate candidates were probed live on `cafe-2` using exact production `lr-solver-fast.exe solve 17 <p> <chain> --threads 19 --max-survivors 1`:

| Gate `q^e` | Chain (`ℓ`) | `+nats` vs `baseLcm(17)` | Probe Shard | Measured Wall | Verdict / Lifts | Est. 1-GPU Sum | Est. 5-PC Wall | `s/nat` (1-GPU) | Shards Enqueued | Decision & Reason |
|---:|---|---:|---|---:|---|---:|---:|---:|---:|---|
| **`512` (`2^9`)** | `2,2` (`4`) | `+3.47` | `200/512` | `1.82s` | **`EMPTY`** (`0` covers, `0` lifts) | `~15–25m` | **`~4–5m`** | `~350` | `64` | **KEEP (`k18_fs_pp`)** — zero-lift, highest ROI |
| **`243` (`3^5`)** | `3,2` (`6`) | `+3.30` | `74/128` + live `0..13/64` | `9.32s` (`1,410s` sh 1) | **`SURVIVOR`** (`non_tight=1` on sh 1, 6, 9; `2.05B` lifts) | — | — | — | `0` | **DISCARD** — `18 ∤ 6` leaves non-tight survivors + `2.05B` lift blowup on early shards (removed from `k18_fs_pp`) |
| **`289` (`17^2`)** | `2,3,3` (`18`) | `+2.83` | `200/512` | `8.25s` | **`EMPTY`** (`7.7M` cov, `11.9M` lifts) | `~70m` | **`~14m`** | `~1,490` | `128` | **KEEP (`k18_fs_pp`)** — clean `EMPTY` (`2,2` failed with non-tight survivor, so `2,3,3` required) |
| **`529` (`23^2`)** | `2,3,3` (`18`) | `+6.27` | `500/2048` | `15.74s` | **`EMPTY`** (`6` cov, `0` lifts) | `~6.5–8.9h` | **`~1.3–1.8h`** | `~3,700–5,100` | `512` | **KEEP (`k18_fs_pp`)** — zero-lift, huge `+6.27` nats (beats `p ≥ 631`) |
| **`625` (`5^4`)** | `2,3,3,5` (`90`) | `+4.83` | `500/2048` | `23.29s` | **`EMPTY`** (`0` cov, `0` lifts) | `~8–13h` | **`~1.6–2.6h`** | `~6,000–9,700` | `512` | **KEEP (`k18_fs_pp`)** — zero-lift, displaces `p ≥ 647` |
| **`343` (`7^3`)** | `2,3,3` (`18`) | `+3.89` | `10/256`, `138/256` | `11.63s`, `1.13s` | **`SURVIVOR`** (`non_tight=1` on both!) | — | — | — | `0` | **DISCARD** — `7 ∤ 18` leaves `v_7`-absorbed non-tight survivors (`c=7` lift-explodes) |

**Kept `k18_fs_pp` Summary:** `4` gates (`289, 512, 529, 625`), **`+17.40` nats**, `1,216` shards total, **`~3.2–4.4h` projected 5-PC wall** (`512` `64/64` & `289` `128/128` already **100% DONE, `bad = 0`**; `529` & `625` queued after `k18_fs_hyb`; `243` & `343` discarded).

---

## 2. `k = 18` `lr_hybrid --gpu` Per-Prime Sweep (All 26 Primes `[127..263]`)

Every prime in `[127..263]` was probed with unbiased round-robin sharding (`idx % shard_total == 31`, `--threads 19 --gpu --max-e 6` for `p ≤ 251`, `--max-e 5` for `p ≥ 257`, `--timeout-ms 25000`, `LR_GPU_UTIL=95`). Primes that timed out on `31/64` were re-probed on finer unbiased shards (`31/128` for `p ≤ 199`, `31/256` for `p ≥ 211`). Crossover primes `211, 227, 233, 251, 257, 263` were also head-to-head checked against Campaign F `lr-solver-fast.exe` (`2,3,3`, `20/64`).

| `p` | `ln(p)` | `max_e` | Probe Shard (`wi/tot`) | Wall (`P1 / P2`) | Verdict | `tree_covers` (shard) | Est. 1-GPU Sum | Est. 5-PC Wall | `s/nat` (1-GPU) | Decision & Exact Reason |
|---:|---:|---:|---|---:|---|---:|---:|---:|---:|---|
| `127` | `4.844` | `6` | `31/128` (`1/123`) | `>100.6s` (`0.27s / 100.4s`) | `TIMEOUT` | `62,312` | `>12,880s` | `>43m` | `>2,659` | **DISCARD** — Phase-2 CPU `tree_half` timeout at `100s` cap (`>2,659 s/nat`) |
| `131` | `4.875` | `6` | `31/128` (`1/126`) | `>107.3s` (`0.32s / 107.0s`) | `TIMEOUT` | `78,239` | `>13,740s` | `>46m` | `>2,818` | **DISCARD** — Phase-2 CPU `tree_half` timeout at `100s` cap (`>2,818 s/nat`) |
| `137` | `4.920` | `6` | `31/128` (`1/134`) | `>100.4s` (`0.27s / 100.1s`) | `TIMEOUT` | `59,249` | `>12,850s` | `>43m` | `>2,612` | **DISCARD** — Phase-2 CPU `tree_half` timeout at `100s` cap (`>2,612 s/nat`) |
| `139` | `4.934` | `6` | `31/128` (`1/144`) + live `9/32` | `13.48s` (`avg 6m36s` live, max `16m01s`) | **`SURVIVOR`** (`bad=3`: sh `4, 6, 10/32`) | `14,706` (`166k–447k` live) | `~3.5h` | `~42m` | `~2,550` | **DISCARD (dropped from `k18_fs_hyb`)** — `bad = 3` real non-tight survivors at `--max-e 6` (shards `4/32, 6/32, 10/32`) + heavy front-loaded `wi = 0..20` skew (`~2,550 s/nat` even before `--max-e 7`) |
| `149` | `5.004` | `6` | `31/128` (`2/194`) | `>100.1s` (`0.27s / 99.8s`) | `TIMEOUT` | `59,330` | `>12,810s` | `>43m` | `>2,560` | **DISCARD** — Phase-2 CPU `tree_half` timeout at `100s` cap (`>2,560 s/nat`) |
| `151` | `5.017` | `6` | `31/128` (`2/168`) | `>100.1s` (`0.35s / 99.8s`) | `TIMEOUT` | `143,292` | `>12,815s` | `>43m` | `>2,554` | **DISCARD** — Phase-2 CPU `tree_half` timeout at `100s` cap (`>2,554 s/nat`) |
| `157` | `5.056` | `6` | `31/128` (`2/206`) | `>100.7s` (`0.38s / 100.3s`) | `TIMEOUT` | `120,231` | `>12,890s` | `>43m` | `>2,550` | **DISCARD** — Phase-2 CPU `tree_half` timeout at `100s` cap (`>2,550 s/nat`) |
| `163` | `5.094` | `6` | `31/128` (`2/252`) | `>25.0s` (`1.43s / 23.6s`) | `TIMEOUT` | `924,571` | `>>3,200s` | `>>11m` | `>>629` | **DISCARD** — severe Phase-2 explosion (`925k` tree covers in 1/128 shard) |
| `167` | `5.118` | `6` | `31/128` (`3/290`) | `>25.0s` (`1.10s / 23.9s`) | `TIMEOUT` | `412,246` | `>>3,200s` | `>>11m` | `>>626` | **DISCARD** — severe Phase-2 explosion (`412k` tree covers/shard) |
| `173` | `5.153` | `6` | `31/128` (`2/272`) | `>100.0s` (`0.76s / 99.3s`) | `TIMEOUT` | `200,596` | `>12,800s` | `>43m` | `>2,485` | **DISCARD** — Phase-2 CPU `tree_half` timeout at `100s` cap (`>2,485 s/nat`) |
| **`179`** | **`5.187`** | **`6`** | **`31/64` (`4/282`) + live `32/32`** | **`21.61s` (`13m34s` 1-GPU live)** | **`TIGHT` (`100%` DONE, `bad=0`)** | **`83,474`** | **`13.6m` (actual)** | **`~2.7m`** | **`157`** | **DONE (`k18_fs_hyb`, 32/32)** — 100% clean `bad = 0`, `tight = 1`, `157 s/nat`! |
| `181` | `5.198` | `6` | `31/128` (`3/405`) | `>25.2s` (`5.85s / 19.4s`) | `TIMEOUT` | `4,322,052` | `>>>3,200s` | `>>>11m` | `>>>621` | **DISCARD** — massive Phase-2 blowup (`4.32M` tree covers in 1/128 shard!) |
| `191` | `5.252` | `6` | `31/128` (`3/383`) | `>107.2s` (`1.46s / 105.7s`) | `TIMEOUT` | `202,685` | `>13,720s` | `>46m` | `>2,612` | **DISCARD** — Phase-2 CPU `tree_half` timeout at `100s` cap (`>2,612 s/nat`) |
| `193` | `5.263` | `6` | `31/128` (`3/373`) + live `8/32` | `14.87s` (max `17m42s` live) | **`SURVIVOR`** (`bad=4` in 8 sh) | `51,136` | — | — | — | **DISCARD (dropped from `k18_fs_hyb`)** — `bad = 4` real non-tight survivors at `--max-e 6` across first 8 shards |
| **`197`** | **`5.283`** | **`6`** | **`31/64` (`6/411`)** | **`8.61s` (`2.06s / 6.55s`)** | **`EMPTY`** | **`49,460`** | **`~551s` (`9.2m`)** | **`~1.8m`** | **`104`** | **KEEP (`k18_fs_hyb`, 16 sh)** — #2 fastest prime (`104 s/nat`!) |
| `199` | `5.293` | `6` | `31/128` (`4/514`) | `>25.0s` (`8.87s / 16.1s`) | `TIMEOUT` | `2,154,465` | `>>>3,200s` | `>>>11m` | `>>>605` | **DISCARD** — massive Phase-2 blowup (`2.15M` tree covers in 1/128 shard!) |
| **`211`** | **`5.352`** | **`6`** | **`31/256` (`2/485`)** | **`10.03s` (`2.17s / 7.85s`)** | **`EMPTY`** | **`53,627`** | **`~2,567s` (`42.8m`)** | **`~8.6m`** | **`480`** | **KEEP (`k18_fs_hyb`, 64 sh)** — clean `EMPTY`, `480 s/nat` (beats `lr-solver` `20/64 >20s`) |
| `223` | `5.407` | `6` | `31/256` (`3/696`) | `>25.0s` (`7.18s / 17.8s`) | `TIMEOUT` | `619,818` | `>6,400s` | `>21m` | `>1,185` | **DISCARD** — Phase-2 blowup (`620k` tree covers/shard); route to `lr-solver` |
| **`227`** | **`5.425`** | **`6`** | **`31/256` (`3/660`)** | **`22.15s` (`2.31s / 19.8s`)** | **`EMPTY`** | **`65,789`** | **`~5,670s` (`94.5m`)** | **`~18.9m`** | **`1,045`** | **KEEP (`k18_fs_hyb`, 128 sh)** — clean `EMPTY`, `1,045 s/nat` (beats `lr-solver` `20/64 >20s`) |
| `229` | `5.434` | `6` | `31/256` (`3/602`) | `>25.0s` (`5.40s / 19.6s`) | `TIMEOUT` | `321,094` | `>6,400s` | `>21m` | `>1,178` | **DISCARD** — Phase-2 timeout (`321k` tree covers/shard); route to `lr-solver` |
| **`233`** | **`5.451`** | **`6`** | **`31/64` (`12/740`)** | **`11.56s` (`2.86s / 8.71s`)** | **`EMPTY`** | **`57,680`** | **`~740s` (`12.3m`)** | **`~2.5m`** | **`136`** | **KEEP (`k18_fs_hyb`, 16 sh)** — #3 fastest prime (`136 s/nat`, crushes `lr-solver` `>1,280s`) |
| `239` | `5.476` | `6` | `31/256` (`4/857`) | `>25.0s` (`17.5s / 7.5s`) | `TIMEOUT` | `897,620` | `>>6,400s` | `>>21m` | `>>1,169` | **DISCARD** — both Phase-1 & Phase-2 heavy (`898k` tree covers); route to `lr-solver` |
| `241` | `5.485` | `6` | `31/256` (`4/807`) | `>25.0s` (`11.9s / 13.1s`) | `TIMEOUT` | `776,224` | `>>6,400s` | `>>21m` | `>>1,167` | **DISCARD** — both Phase-1 & Phase-2 heavy (`776k` tree covers); route to `lr-solver` |
| **`251`** | **`5.525`** | **`6`** | **`31/64` (`13/845`)** | **`5.39s` (`4.23s / 1.17s`)** | **`EMPTY`** | **`9,829`** | **`~345s` (`5.8m`)** | **`~1.2m`** | **`62`** | **KEEP (`k18_fs_hyb`, 16 sh)** — #1 fastest prime (`62 s/nat`, `2.14×` faster than `lr-solver` `738s`!) |
| `257` | `5.549` | `5` | `31/256` (`5/1140`) | `22.64s` (`14.3s / 8.34s`) | `EMPTY` | `70,063` | `~5,797s` (`96.6m`) | `~19.3m` | `1,045` | **DISCARD (route to `lr-solver`)** — at crossover `p* = 257–263`; `lr-solver` handles `p ≥ 257` efficiently |
| `263` | `5.572` | `5` | `31/256` (`5/1137`) | `21.12s` (`18.0s / 3.08s`) | `EMPTY` | `44,789` | `~5,407s` (`90.1m`) | `~18.0m` | `970` | **DISCARD (route to `lr-solver`)** — `lr-solver` (`~1,100s` on Campaign F) is `~4.9×` faster than `lr_hybrid` (`5,407s`) |

---

## 3. Combined Impact on `k = 18` Budget (`B_target = 483.30`)

- **`k18_fs_pp` (`4` gates: `289, 512, 529, 625`):** **`+17.40` nats**, `1,216` shards (`~3.2–4.4h` on 5 GPUs); `512` (`64/64`) & `289` (`128/128`) are **100% DONE (`bad = 0`)**, `529` & `625` queued after `k18_fs_hyb`.
- **`k18_fs_hyb` (`6` primes: `179, 197, 211, 227, 233, 251`):** **`+32.23` nats**, `272` shards (`179` `32/32` **100% DONE `bad = 0`**; `197..251` `240` shards LIVE now; `139` & `193` dropped after `bad = 3 / 4` at `--max-e 6`).
- **Closed `k = 18` `tree-pure` cherries (`29, 31, 53, 67, 71`):** **`+19.24` nats** (already `100%` DONE in `fleet.db`).
- **Combined head-start before `k18_fs_main` (`lr-solver`):** `ln(baseLcm 17) = 16.32` + `17.40` (`pp`) + `19.24` (`cherries`) + `32.23` (`hybrid`) = **`85.19` nats already covered**, leaving `~398.1` nats (or `~382` nats post-Wave-N1b!) for `lr-solver`.
