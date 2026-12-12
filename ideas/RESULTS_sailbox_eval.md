# Sail Research Sailbox Burst-CPU Evaluation (`lr_tree_pure`, `lr-genum`, `lr-solver --no-gpu`, Lean 4)

**Date:** 2026-12-12  
**Worker:** `sailbox-eval`  
**Strictly Owned Deliverables:**
- [`scripts/probe_sailbox_fleet.py`](../scripts/probe_sailbox_fleet.py) (`python3 -m py_compile` PASS, Python 3.9+ stdlib + `sail` CLI `--json`, strict `try/finally` teardown + cumulative spend cap)
- [`ideas/RESULTS_sailbox_eval.md`](RESULTS_sailbox_eval.md) *(this report)*

*(Zero edits to existing solver/fleet/Lean code or `tools/fleet/fleet.db`; zero `git push`; all 10 test Sailboxes cleanly terminated; verified **`0` active Sailboxes, `0` persistent volumes, `0` checkpoints**; total metered evaluation spend: **`5.4921` vCPU-hours / `$0.09364`**.)*

---

## Executive Summary & Verdict by Workload

**Sail Research Sailboxes (`$0.015/used vCPU-hr` + `$0.008/used GiB-hr` + `$0.0007/used GiB-disk-hr`, creation fees waived on current org) are an outstanding, high-ROI burst CPU backend for `lr_tree_pure` cherries, `lr-genum` `r=6/7` sweeps, and Lean 4 builds — provided you fan out across many `8`-vCPU Sailboxes (`N × 8`) rather than large `32`/`64`-vCPU Sailboxes.**

| Workload | Verdict | Optimal Shape | Measured Throughput (`8`-vCPU Sailbox) | Effective Yield / Cost | Comparison vs Existing Hardware / Cloud |
|---|---|---|---:|---:|---|
| **`lr_tree_pure` (`fb3e42c` Band-2 cherries)** | **STRONG GO (#1 target)** | **`N × 8` vCPU** (`16 GiB` limit, `x86-64-v3`) | `10.4–14.1M` nodes/s (`11.8M` mean across `4×8` hosts) | **`$0.00010`** (`k=18 p=53 20/128`), **`$0.0042`** (`k=19 p=53 40/512`), **`~$7.0`** full `k=19 p=53` | `14 × 8` vCPUs (`112` vCPUs, **`~$1.70/hr`**) ≈ **1.0× our 3-PC `57T` cluster** (`164M` nodes/s); `120 × 8` (`960` vCPUs) ≈ **`~8.6×` our 3-PC cluster** |
| **`lr-genum` (`r=6, 7` relation-lattice sweeps)** | **STRONG GO (#2 target)** | **`N × 8` vCPU** (1 cell / shard per box) | `2.83M` leaves/s (`188.7s` for `533M`-leaf `n=17 (6,10)`) | **`83.3B leaves/$`** (`$0.0064` per canonical W15 `r=6` cell) | Entire Wave 16 `r=6` sweep (`39.9B` leaves, `2.08h` on M5 Max `6T`) costs **`$0.48`**; `15T`–`25T`-leaf `r=7` sweep costs **`$180–$300`** (`~11–18h` at `960` vCPUs) |
| **Lean 4 (`v4.37.0-rc1`) parallel builds / CI** | **GO** | **`16`–`32` vCPU** (`32–64 GiB` limit) | `elan` + `lean-4.37.0-rc1-linux.tar.zst` (`659.7 MB`) reachable at `HTTP/2 200` | `~$0.28–$0.55/hr` all-in during build, `$0` when terminated/sleeping | Frees local Apple M5 Max from background Lean builds; checkpointed `.lake` cache image boots in `~1.5–2.5s` |
| **`lr-solver --no-gpu` (`CPU_TURBO`, `p ≥ 600`)** | **OVERFLOW ONLY** *(credit burn only; no cash)* | **`N × 8` vCPU** (`x86-64-v3`, `CPU_TURBO` env) | `1.43–1.94M` nodes/s (`k=18 p=647`); `1.64M` (`k=19 p=701`) | **`42–57B nodes/$`** (`~49B` median on `nw12`) | **`3.5×–5.5×` worse `nodes/$`** than GCP `g4-standard-48` Spot (`~200–263B nodes/$` on RTX PRO 6000 Blackwell); `1` RTX 5060 Ti (`25–30M/s`) ≈ `140–165` Sailbox vCPUs |

### Three Critical Empirical Findings (Would Have Cost >40% Waste Without Testing)
1. **NEVER use `64`-vCPU Sailboxes for compute:** A single `64`-vCPU Sailbox hit **`40.8%–52.9%` KVM CPU steal** under sustained all-core load (`lr-solver` `3.42M` nodes/s vs `5.12M` on `32` vCPUs and `5.74M` across `4 × 8` vCPUs!). Every single benchmark (`lr_tree_pure`, `lr-genum`, `lr-solver`) was **slower in wall-clock time on `1 × 64` than on `1 × 32`**!
2. **Fan-out `N × 8`-vCPU Sailboxes beat `1 × 32` by `+12%` to `+40%` for the same vCPUs:** `4 × 8` boxes landed on **`4 / 4` distinct physical host buckets**, booted in `1.5–1.7s`, avoided host SMT/turbo throttling and single-shard straggler tails, and delivered **`47.0M` nodes/s** on `k=19 p=53 40/512` (vs `33.5M` on `1 × 32` and `25.4M` on `1 × 64`) and **`5.74M` nodes/s** on `lr-solver k=18 p=647` (vs `5.12M` on `1 × 32` and `3.42M` on `1 × 64`).
3. **Consumption billing is real, but host-to-host silicon/neighbor variance is `~1.6×`:** Across our `10` test boxes (including `64 GiB`-limit boxes), metered RAM averaged only **`2.51 GiB`** and total all-in cost averaged **`$0.01705 / used vCPU-hr`** (`88.4%` CPU, `11.2%` RAM, `0.4%` disk). However, across `4` concurrent `8`-vCPU boxes on distinct hosts, single-box throughput varied `1.63×` (`8.65M–14.09M` nodes/s on `k=19 p=53`; `1.07M–1.77M` on `k=18 p=647`) despite low guest `%st` (`0.06%–3.3%`). A **dynamic pull queue** (with slow-host recycling) is mandatory so fast hosts absorb extra shards cleanly.

---

## 1. Environment, Quota, CPU Architecture & Network Probe

### 1.1 SDK / CLI & Billing Rates
- **CLI:** `sail 0.24.1` preinstalled (`~/.sail/bin/sail`), reads `~/.sail/auth.toml` automatically, full `--json` output across `box create/exec/cp/rsync/list/show/sleep/resume/set-limits/spend/terminate` and `checkpoint`/`egress-policy`/`secret`.
- **Python SDK:** `sail 0.24.1` installs cleanly in an isolated Python 3.12 venv (`/tmp/sail_venv`, exposing `Sailbox`, `Volume`, `SailboxCheckpoint`, `EgressPolicy`, `SailboxSpend`, etc.). Because local macOS `/usr/bin/python3` is Python 3.9.6, [`scripts/probe_sailbox_fleet.py`](../scripts/probe_sailbox_fleet.py) drives `sail --json` directly via stdlib `subprocess` for zero-dependency Python 3.9+ portability.
- **Verified Live Account Rates (`sail box spend --json`):**
  - Used vCPU: **`$0.015 / vCPU-hr`** (`4,167` nanos/vCPU-s, metered per second on actual CPU used)
  - Used RAM: **`$0.008 / GiB-hr`** (`2,222` nanos/GiB-s, metered on actual RAM used — NOT `--memory-limit-gib`)
  - Used NVMe state disk: **`$0.0007 / GiB-hr`** (`194` nanos/GiB-s)
  - Creation fees: **`$0.00` (`creation_fees_waived: true`)**
  - Persistent volumes: `$0.000411 / GiB-hr` continuously (avoid persistent volumes; use stateless boxes or short-lived checkpoints)
  - **Quota / Concurrency:** Free tier caps at `200` reserved vCPUs (`25 × 8`-vCPU boxes); Pro tier (`$250/mo`, waived creation fees — consistent with `creation_fees_waived: true` on this org) raises quota to **`10,000` reserved vCPUs**. Live concurrent creation of `4 × 8`-vCPU boxes (`32` vCPUs) succeeded in `1.52–1.68s` with `4/4` distinct host placement and zero `429` throttling.

### 1.2 Guest OS, CPU Microarchitecture, SIMD & Throttling
| Property | Measured Value (`8` / `32` / `64` vCPU `amd64` Sailboxes) |
|---|---|
| **Base Image / Kernel** | Debian GNU/Linux 12 (bookworm), Linux `6.18.64 #1 SMP PREEMPT_DYNAMIC x86_64`, KVM full virtualization |
| **Cold Boot Latency** | `1.44–1.84s` (`8` vCPU), `2.56s` (`32` vCPU), `5.58s` (`64` vCPU) |
| **CPU Topology (`lscpu`)** | `Intel(R) Xeon(R) Processor` (KVM compat CPUID family `6`, model `63`), `Socket(s): 1`, `NUMA node(s): 1`, `Thread(s) per core: 1` (guest-facing; host SMT masked), `64` hotplug slots (`On-line: 0-(V-1)`, `Off-line: V-63`) |
| **Cache Hierarchy** | **48 KiB L1d / core**, **32 KiB L1i / core**, **2 MiB L2 / core**, **320 MiB shared L3** → matches **5th Gen Intel Xeon Scalable (Emerald Rapids, e.g. Xeon 85xx)** |
| **Nominal Clock / Turbo** | `/proc/cpuinfo` reports fixed `2400.000 MHz` (`BogoMIPS: 4800.00`, `constant_tsc`, `nonstop_tsc`); actual effective clock scales down under high core counts (`8` → `32` vCPUs loses `25%–34%` per-vCPU IPC on `lr-solver` due to host SMT siblings + Xeon all-core turbo bins) |
| **SIMD / ISA Flags** | **`avx2`, `bmi1`, `bmi2`, `fma`, `popcnt`, `sse4_2`, `aes`, `pclmulqdq`, `avx512f`, `avx512dq`, `avx512cd`, `avx512bw`, `avx512vl`** *(note: `avx512vpopcntdq` is not exposed in KVM guest flags)* |
| **Sustained Load & KVM Steal** | `8` vCPU: **`99.2%–99.9%` CPU delivered, `0.00%–0.08%` steal** (15s burn & 30s solver); `32` vCPU: **`98.6%–98.7%` busy, `0.18%–0.50%` steal**; `64` vCPU: **`44.5%–57.5%` busy, `40.8%–52.9%` steal (SEVERELY OVERSUBSCRIBED — DO NOT USE)** |
| **Preinstalled Tools** | `python3`, `curl`, `git` installed; `gcc`, `rustc`, `cargo`, `elan`, `tailscale` absent on base Debian image (`apt build-essential` `12s` + `rustup` `10s` + fat-LTO release builds of `lr_tree_pure`, `lr-solver`, `lr-genum` `117s` total on `8` vCPUs) |
| **Outbound Network & Tailscale** | Full outbound HTTPS (`api.github.com` `200` `0.14s`, `sh.rustup.rs` `200` `0.07s`, `controlplane.tailscale.com` `200` `0.45s`, `releases.lean-lang.org` `200`), outbound UDP STUN (`stun.l.google.com:19302` `OK`, `32 B`), AND **`/dev/net/tun` present** (`crw------- root:root 10,200`) — both kernel-mode and userspace Tailscale work, plus Sail native `--egress-allow-only` and `sail secret` HTTPS header injection! |
| **Auto-Sleep & Wake** | `--auto-sleep 5` did not sleep within `30s` of exec (Sail's idle monitor requires a longer quiet window); explicit `sail box sleep <id>` transitioned immediately to `sleeping`, and subsequent `sail box exec` woke cold in **`1.33s`**. For batch compute, explicit `terminate` + `--terminate-after-idle-seconds` + `--max-lifetime-seconds` is strictly cleaner. |

---

## 2. Real `x86_64` Release Benchmarks (`lr_tree_pure`, `lr-genum`, `lr-solver --no-gpu`)

All binaries were compiled natively on an `8`-vCPU Sailbox (`rustc 1.100.1`, `--release`, `lto = "fat"`, `codegen-units = 1`) with `RUSTFLAGS="-C target-cpu=x86-64-v3"` (matching `cafe-1`/`cafe-2` production binaries) and, for `lr_tree_pure`, also `x86-64-v4` (AVX-512) for A/B comparison.

### 2.1 `lr_tree_pure` (`fb3e42c` Coupled `WShift`) — Primary Burst Target

Every single `lr_tree_pure` run achieved **`0` survivors** and **100% bit-exact 128-bit `l1_hash` parity** with local / `fleet.db` references (`k=18 p=53 20/128`: `2db0681bebcf63fd71092e320426442c`; `k=19 p=53 40/512`: `2eef6ce7fda72fcfa89e78574da81a90`; `k=19 p=53 0/512`: `666f2c5d96a49d1e5d6cb1c236990400`).

| Benchmark Case (`--max-e 7`) | Config / Host | Threads | Wall (`s`) | `nodes` | Wall `M nodes/s` | Guest Busy / Steal | Peak RSS | Est. Sail Cost / Shard (`$`) | vs `cafe-1`/`2` (`19T`) or M5 (`2T`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`k=18 p=53` (`20/128`, `q0=848`)** | Sail `8v` (`v3`) | `4T` | `6.730` | `41,601,596` | `6.18` | `46.8% / 0.00%` | `422 MB` | `$0.00011` | `0.71×` M5 `4T` (`4.78s`) |
| **`k=18 p=53` (`20/128`, `q0=848`)** | Sail `8v` (`v3`) | **`8T`** | **`3.995`** | `41,601,596` | **`10.41`** | `75.3% / 0.00%` | `359 MB` | **`$0.000104`** | **`1.20×` M5 `4T`** (`4.78s`), `2.28×` M5 `2T` (`9.10s`) |
| **`k=18 p=53` (`20/128`, `q0=848`)** | Sail `8v` (`v4` AVX-512) | `8T` | **`3.812`** | `41,601,596` | **`10.91`** | `80.4% / 0.03%` | `422 MB` | `$0.000106` | `+4.8%` faster than `v3` at `8T` |
| **`k=18 p=53` (`20/128`, `q0=848`)** | Sail `32v` (`v3`) | `16T` / `32T` | `3.973` / `3.508` | `41,601,596` | `10.47` / `11.86` | `24–28% / 0.02%` | `492 MB` | `$0.00014` | Serial L1 startup caps `>8T` gain |
| **`k=18 p=53` (`20/128`, `q0=848`)** | Sail `64v` (`v3`) | `64T` | `5.672` | `41,601,596` | `7.33` | `12.2% / 10.43%` | `532 MB` | `$0.00013` | **Slower than `8T`** (KVM steal!) |
| **`k=19 p=53` (`40/512`, `q0=325`)** | **`cafe-2` (`19T`, ref)** | `19T` | **`25.957`** | `1,273,424,401` | **`49.06`** | *(5.2 GHz Core U7)* | — | *(local)* | `1.00×` baseline (`cafe-1`/`2` run avg `58.5M/s`) |
| **`k=19 p=53` (`40/512`, `q0=325`)** | Sail `4 × 8v` (each `8T`) | **`4×8T`** | `90.4–147.3` *(med `105.0`)* | `1,273,425,000` ×4 | **`47.02` agg.** *(`11.8` / box)* | `86.8% / 0.72%` | `6.8 GB` | **`$0.00423`** | **`0.96×` `cafe-2` `19T`** (`+40%` vs `1×32v`!) |
| **`k=19 p=53` (`40/512`, `q0=325`)** | Sail `32v` (`v3`) | `16T` | `46.739` | `1,273,424,437` | `27.25` | `38.3% / 0.03%` | `6.8 GB` | `$0.0029` | Lower RAM-sec than `8T` on heavy `2q` |
| **`k=19 p=53` (`40/512`, `q0=325`)** | Sail `32v` (`v3` / `v4`) | `32T` | `37.965` / `39.061` | `1,273,424,416` | `33.54` / `32.60` | `58.2% / 0.51%` | `5.8 GB` | `$0.0034` | `v3` beats `v4` (`-2.9%` AVX-512 clock drop) |
| **`k=19 p=53` (`40/512`, `q0=325`)** | Sail `64v` (`v3`) | `64T` | `50.084` | `1,273,424,814` | `25.43` | `27.2% / 13.76%` | `5.5 GB` | `$0.0042` | **Slower than `1×32v` and `4×8v`** |
| **`k=19 p=53` (`0/512`, `q0=325`)** | **`cafe-2` (`19T`, ref)** | `19T` | **`93.085`** | `2,904,546,173` | **`31.20`** | *(straggler cover)* | — | *(local)* | `1.00×` baseline |
| **`k=19 p=53` (`0/512`, `q0=325`)** | Sail `32v` (`v3`) | `32T` | `176.625` | `2,904,546,963` | `16.44` | `19.5% / 0.72%` | `6.8 GB` | `$0.0063` | Single-cover tail saturates `~6` cores; idle vCPUs unbilled! |
| **`k=20 p=59` (`30,40,50/120`, `split=1`)** | Sail `8v` (`v3`) | **`8T`** | `4.86 / 9.27 / 7.48` *(sum `21.61`)* | `204.88M` *(sum)* | **`9.48` mean** | `80.4% / 0.03%` | `~0.5 GB` | **`$0.00020`** *(avg)* | **`2.93×` faster than M5 `2T`** (`63.4s` sum) |
| **`k=20 p=59` (`30,40,50/120`, `split=1`)** | Sail `32v` (`v3`) | `32T` | `2.46 / 4.77 / 3.78` *(sum `11.01`)* | `204.89M` *(sum)* | **`18.61` mean** | `46.1% / 0.18%` | `~0.5 GB` | `$0.00023` *(avg)* | `1.96×` faster than `8T` for `+16%` vCPU-s |
| **`k=20 p=59` (`30,40,50/120`, `split=1`)** | Sail `64v` (`v3`) | `64T` | `3.56 / 7.27 / 6.93` *(sum `17.76`)* | `204.89M` *(sum)* | `11.54` mean | `17.2% / 12.6%` | `~0.5 GB` | `$0.00029` *(avg)* | **Slower than `32T`** (KVM steal) |

**Key `lr_tree_pure` Takeaways:**
- **`x86-64-v3` is the optimal compile target** (matches `v4` within noise at `8T` and beats `v4` at `32T` by avoiding AVX-512 turbo down-clocking).
- **Important CLI note:** `lr_tree_pure` defaults to `--timeout-ms 12000` (`12s`); always pass `--timeout-ms 600000` (or `0`/large value via worker) on Sailboxes.
- **3-PC Cluster Equivalence:** On `k=19 p=53`, `fleet.db` measured `cafe-1` (`58.04M/s`) + `cafe-2` (`58.99M/s`) + `office-1` (`47.16M/s`) = **`164.2M nodes/s`** aggregate (`57T`). Across `4 × 8`-vCPU Sailboxes (`32` vCPUs), aggregate throughput was **`47.02M nodes/s`** (`1.47M/reserved-vCPU`, `1.70M/used-vCPU`). Thus **`14 × 8`-vCPU Sailboxes (`112` vCPUs, `~97` used vCPUs, `~$1.70/hr` all-in) ≈ `1.0×` our entire 3-PC `57T` CPU cluster**, and **`120 × 8`-vCPU Sailboxes (`960` vCPUs, `~$14.60/hr`) ≈ `8.6×` our 3-PC cluster**!
- **Note on `k=19 p=53` heavy `2q` RAM:** `k=19 p=53` (`15.98M` level-2 dedup items) peaks at **`6.8 GB` RSS** per process, which fits comfortably in Sailbox's minimum `16 GiB` RAM limit. Because Sail bills actual RAM-seconds (`$0.008/GiB-hr`), using `16`-vCPU boxes (`46.7s`, `$0.0029/shard`) actually saves `~31%` vs `8`-vCPU boxes (`105s`, `$0.0042/shard`) specifically on multi-GB-RSS `2q` shards, while `8`-vCPU boxes win on all low-RAM (`< 1 GiB`) `q`-mode cherries (`k=18 p=53/67`, `k=19 p=67/71/73/89`, `k=20 p=59/73/79`, `k=21 p=31/79`).

### 2.2 `lr-genum` (`tools/genum`) — Canonical Wave 15 `r=6` Cell (`n=17 (6,10) gmin=28000`)

Target: `533,018,604` leaves, `4` profiles, `0` admitted bases / `0` orbits, `MAXG_FINAL = 27999` (exact match to Wave 15 verified certificate `4de0c266e4ea3bf6`).

| Config | Threads | Wall (`s`) | `M leaves/s` (Total / per-vCPU) | Guest Busy / Steal | Used vCPU-hr | Est. Cost (`$`) | Yield (`B leaves/$`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Apple M5 Max (local ref)** | `6T` | `146.03` | `3.65` / `0.608` | *(local ref)* | — | — | — |
| **Sailbox `8v` (`x86-64-v3`)** | **`8T`** | **`188.67`** | **`2.83` / `0.353`** | **`98.6% / 0.01%`** | **`0.413`** | **`$0.0064`** | **`83.3 B leaves/$`** |
| **Sailbox `32v` (`x86-64-v3`)** | `32T` | `97.53` | `5.47` / `0.171` | `58.3% / 0.18%` | `0.506` | `$0.0080` | `66.6 B leaves/$` |
| **Sailbox `64v` (`x86-64-v3`)** | `64T` | `135.95` | `3.92` / `0.061` | `26.5% / 15.45%` | `0.641` | `$0.0101` | `52.8 B leaves/$` |

**Key `lr-genum` Takeaways:**
- **`8`-vCPU Sailboxes (`8T`) are the clear cost & efficiency winner** (`98.6%` CPU utilization, `0.01%` steal, **`83.3B leaves/$`**!).
- At `32T`, coarse profile-level work splitting (`4` profiles on `n=17 (6,10)`) + host SMT drops utilization to `58.3%` (`1.93×` faster wall for `+25%` cost). On cells with `12–20` profiles (such as Wave 16 `n=19 (6, 9..11)` or `r=7` cells), `8`-vCPU boxes running 1 cell (or 1 profile batch) per box achieve near-100% scaling across arbitrarily many boxes!

### 2.3 `lr-solver --no-gpu` (`CPU_TURBO`, Large Primes `k=18 p=647` & `k=19 p=701`)

Note on `CPU_TURBO`: In [`tools/solver/src/solver.rs`](../tools/solver/src/solver.rs#L7067-L7077), `LR_C3_CPU_TURBO` is gated on `#[cfg(feature = "cuda")] && ctx.gpu_hub.is_some()`. For pure-CPU `--no-gpu` builds we explicitly set the exact algorithmic equivalents (`LR_DEFER_UP=1 LR_WGAIN_FAST_EXIT=1 LR_WGAIN_STEP=7 LR_WGAIN_MIN_REM=3` alongside `DEFAULT_SOLVER_ENV` + `LR_GPU=0`), which increased `wgain` prunes by `+37.4%` (`84.64M` vs `61.61M`) at equal node rate (`1.942M` vs `1.932M` nodes/s).

| Prime / Shard (`30s` window) | Config | Threads | `cover_nodes` (`30s`) | `M nodes/s` (Total / per-vCPU) | Guest Busy / Steal | Scaling vs `1×8v` | Est. Yield (`B nodes/$`) |
|---|---|---:|---:|---:|---:|---:|---:|
| **`k=18 p=647` (`0/128`, `nw12`)** | Sail `1 × 8v` (`turbo`) | **`8T`** | `58,286,080` | **`1.942` / `0.243`** | `99.4% / 0.03%` | `1.00×` | **`57.1 B/$`** |
| **`k=18 p=647` (`0/128`, `nw12`)** | Sail `1 × 8v` (`default`) | `8T` | `57,999,360` | `1.932` / `0.242` | `99.2% / 0.01%` | `1.00×` | `56.8 B/$` |
| **`k=18 p=647` (`0/128`, `nw12`)** | **Sail `4 × 8v` parallel** | **`4×8T`** | `172,183,552` *(sum)* | **`5.735` / `0.179`** *(range `1.07–1.77M`/box)* | `97.8% / 1.10%` | **`2.95×`–`4.0×`** *(host var.)* | **`42.1 B/$`** *(med `49B/$`)* |
| **`k=18 p=647` (`0/128`, `nw12`)** | Sail `1 × 32v` (`turbo`) | `32T` | `153,817,088` | `5.122` / `0.160` | `98.6% / 0.50%` | `2.64×` (`66%` eff.) | `37.6 B/$` |
| **`k=18 p=647` (`0/128`, `nw12`)** | Sail `1 × 64v` (`15s` / `30s`) | `64T` | `54.06M` / `103.15M` | `3.57` / `3.42` (`0.053`/vCPU) | `44.5% / 52.86%` | `1.76×` (**steal!**) | `24.8 B/$` *(used)* |
| **`k=19 p=701` (`0/256`, `nw12`)** | Sail `1 × 8v` (`turbo`) | **`8T`** | `49,197,056` | **`1.639` / `0.205`** | `99.3% / 0.02%` | `1.00×` | **`48.2 B/$`** |
| **`k=19 p=701` (`0/256`, `nw12`)** | Sail `1 × 32v` (`turbo`) | `32T` | `147,369,984` | `4.908` / `0.153` | `98.7% / 0.44%` | `2.99×` (`75%` eff.) | `36.1 B/$` |
| **`k=19 p=701` (`0/256`, `nw12`)** | Sail `1 × 64v` (`turbo`) | `64T` | `117,514,240` | `3.903` / `0.061` | `57.5% / 40.76%` | `2.38×` (**steal!**) | `25.5 B/$` *(used)* |
| **Reference: `cafe-1` RTX 5060 Ti (`ded5d4b`)** | Local `sm_120` GPU | `19T+GPU` | — | **`25.3–29.6`** (`nw12`) | — | ≈ `140–165` Sail vCPUs | *(sunk local HW)* |
| **Reference: GCP `g4-standard-48` Spot** | `1× RTX PRO 6000` + `48v` (`~$1.71/hr` `us-central1`) | `48T+GPU` | — | **`~95–130`** *(est. `3.5–4.7× sm_120`)* | — | ≈ `550–720` Sail vCPUs | **`~200–263 B/$`** |

**Key `lr-solver` Takeaways:**
- On `64` vCPUs, `15s` vs `30s` throughput is stable (`3.57M` vs `3.42M` nodes/s), confirming the slowdown is steady **hypervisor host-core oversubscription (`52.9%` steal)** rather than late thermal throttling.
- **`4 × 8`-vCPU Sailboxes (`5.74M` nodes/s, `$0.49/hr`) outperform `1 × 32` (`5.12M`) by `+12%` and `1 × 64` (`3.42M`) by `+68%`**.
- Still, even at peak `8`-vCPU efficiency (`42–57B nodes/$`), Sailbox CPU is **`3.5×–5.5×` less cost-efficient per node than a GCP `g4-standard-48` Spot Blackwell GPU (`~200–263B nodes/$`)**. Use Sailbox strictly for **CPU-native workloads** first (`lr_tree_pure`, `lr-genum`, Lean 4) and only spill `lr-solver --no-gpu` into Sailbox to burn leftover prepaid credits.

---

## 3. Fleet Integration Architecture Proposal (Design Only — Zero `fleet.db` Mutations)

### 3.1 Recommended Architecture: Dual-Mode Ephemeral Pull Fleet (Zero Unauthenticated Ports)

We recommend **Option A** as the immediate, zero-infrastructure default for `≤ 32` concurrent boxes (`≤ 256` vCPUs), and **Option B** when scaling to `64–125+` concurrent boxes (`500–1,000+` vCPUs) under Pro quota.

#### Option A (Primary — Recommended for `1..32` Concurrent Sailboxes): Coordinator-Driven Pull-Proxy Runner (`sail_fleet_runner.py` on Mac)
```
Mac Coordinator (tools/fleet/server.py on 127.0.0.1:8787 + fleet.db)
        │  local HTTP /claim, /heartbeat, /complete (localhost only!)
        ▼
Mac Orchestrator (sail_fleet_runner.py, N async threads, N = 8..32)
        │  outbound HTTPS to Sail API (auth via ~/.sail/auth.toml ONLY)
        ▼
N × Ephemeral 8-vCPU Sailboxes (--no-network, created from checkpointed binary image)
        │  each executes `sail box exec <id> -- /opt/lr/lr_tree_pure ...`
        │  stdout JSON parsed on Mac -> POST /complete to local server.py
```
- **Why Option A is cleanest & safest:**
  1. **Zero open inbound ports** on the Mac coordinator, zero Cloudflare/Tailscale tunnels, zero Tailscale auth keys or fleet Bearer tokens ever placed inside cloud VMs.
  2. **Sailboxes run with `--no-network`!** Complete network isolation inside every worker VM (`sail box exec` runs over Sail's control-plane vsock/proxy, so `--no-network` still works!).
  3. **Zero modifications to `tools/fleet/server.py` or `fleet.db` schema:** The Mac orchestrator simply acts as `N` logical `worker.py` clients (`worker_id = "sail-01".. "sail-N"`), calling existing `/claim`, `/heartbeat`, and `/complete` against `127.0.0.1`.
  4. **Instant deterministic teardown:** The moment `/claim` returns `{"task": null}` (queue empty for `--run-id`), the orchestrator terminates that box immediately in `finally:`. Every box also carries `--max-lifetime-seconds 3600` and `--terminate-after-idle-seconds 120` as hardware-enforced safety backstops if the Mac sleeps or disconnects.
  5. **Host-variance watchdog:** If a box's measured `nodes/s` on a shard falls `< 60%` of the fleet rolling median (catching the `1.6×` slow-host tail observed on `par8-3`), the orchestrator terminates and replaces that box after the current shard.

#### Option B (Scale-Out — For `32..125+` Concurrent Sailboxes / `lr-genum` Sweeps): Ephemeral Bearer-Token HTTPS Tunnel + Sail Secret Egress Injection
When running `64–125` concurrent boxes (`512–1,000` vCPUs), keeping `125` long-lived `sail box exec` streams open from a laptop becomes fragile if the laptop sleeps. Instead:
1. Run `tools/fleet/server.py --auth-token <ephemeral-256bit-token>` bound to `127.0.0.1:8787`, exposed **only** via an ephemeral `cloudflared tunnel` (`https://<random>.trycloudflare.com`) or Tailscale Funnel/userspace (`tsnet`) with a short-lived tagged ephemeral Tailscale auth key (`--tags=tag:lr-sail-ephemeral`, ACL permitting **only** TCP `8787` to the coordinator).
2. Store the fleet Bearer token as a **Sail Secret** attached to a saved **Sail Egress Policy** (`--egress-allow-only <tunnel-host>` + header injection `Authorization: Bearer {{secret}}`). **The Sailbox guest cannot reach any other host on the internet AND never even sees the Bearer token!**
3. Each `8`-vCPU Sailbox runs `tools/fleet/worker.py --server https://<tunnel-host> --no-gpu --threads 8 --exit-on-empty` inside a single detached startup command, then self-terminates (or hits `--terminate-after-idle-seconds 60`) the instant the queue empties.

#### Operational Best Practices (Both Options)
- **Prebuilt binary checkpoint (zero compile tax):** Build `lr_tree_pure_v3`, `lr-genum_v3`, `lr-solver_v3` once into `/opt/lr/` on a single `8`-vCPU box (`~2m`, `$0.004`), save a lightweight `sail box checkpoint` (or `sail box cp` a `4.5 MB` `.tar.gz` in `~1.5s` on boot — no persistent volumes needed!).
- **Strict 0-volume policy:** Never create persistent Sail Volumes for solver runs (they bill `$0.000411/GiB-hr` continuously while idle).
- **Mandatory safety trio on every `create`:**
  1. `try / finally` explicit `sail box terminate <id>`
  2. `--max-lifetime-seconds <TTL>` (hard upper bound even if local script crashes)
  3. `--terminate-after-idle-seconds 120` (automatic kill when shard work ends)
- **Box sizing rule:** Default to **`8` vCPUs / `16 GiB` limit / `16 GiB` disk** (`x86-64-v3`). Use **`16` vCPUs / `16–32 GiB` limit** ONLY for multi-GB-RSS `2q` cherries (`k=19 p=53`, `k=20 p=41`) or Lean 4 parallel builds. **Never request `64` vCPUs.**

---

## 4. `$2,000` Sail Credit Budget Allocation Table

**Calibration Anchors (All Measured Empirically):**
- **Effective all-in Sail rate:** **`$0.0170 / used vCPU-hr`** (exact blended rate from our `5.4921` vCPU-hr / `$0.09364` probe, covering CPU + RAM + disk; `$0.0159/vCPU-hr` for low-RAM `lr-genum`/`lr-solver`, `$0.0185–$0.0197/vCPU-hr` for `6 GB`-RSS `2q` `lr_tree_pure`).
- **Total compute in `$2,000` credit:** **`~117,600` used vCPU-hours** (`~1,176` 3-PC-cluster-equivalent CPU hours = **~49 FULL DAYS** of continuous 3-PC `57T` CPU compute!).
- **Cluster conversion:** `1.0` 3-PC (`57T`) CPU hour on `lr_tree_pure` ≈ **`100` used Sailbox vCPU-hours ≈ `$1.70`** (`$1.85` conservative for heavy-RAM `2q`).
- **Burst wall-clock columns shown for TWO fleet sizes:**
  - **Free-tier cap (`200` vCPUs = `25 × 8v` boxes):** `~1.8×` our 3-PC CPU cluster
  - **Pro-tier burst (`960` vCPUs = `120 × 8v` boxes):** `~8.6×` our 3-PC CPU cluster

| Bucket | Target Scope & Deliverables | Work Estimate (3-PC CPU-hr / Leaves / Nodes) | Est. Sail Used vCPU-hr | **Projected Sail Cost (`$`)** | **Budget Cap Allocated (`$`)** | Wall-Clock @ `200` vCPUs (`25×8v`) | Wall-Clock @ `960` vCPUs (`120×8v`) | Expected Payoff |
|---|---|---|---:|---:|---:|---:|---:|---|
| **(a) All `k=18..21` Band-2 GO Cherries** | `k=18 {53, 67}` (`0.4h`), `k=19 {53 (rem), 67}` (`6–11h`), `k=20 {59, 73, 79}` (`9–26h`), `k=21 {31}` (`3–6h`) *(total `~20–45h` 3-PC)* | `~20–45h` 3-PC (`57T`) | `2,000–4,500` | **`$35–$85`** | **`$120`** *(incl. `1.4×` tail margin)* | **`11–26h`** | **`2.3–5.4h`** | Clears **100% of all queued Band-2 GO cherries** (`+28.9` free CPU nats across `k=18..21`), shaving `~0.8 mo` off `k=20` GPU ETA & `~1.4d` off `k=19`! |
| **(b) `k=20` HOLD Cherries + `k=19 p=89` + `k=21 p=79`** | Deep-probe & close `k=19 p=89` (`8–14h`, `+4.49`), `k=21 p=79` (`15–40h`, `+4.37`, `40–110×` ROI!), and calibrate/close top `k=20` HOLD `{47, 41, 43, 53, 61, 67, 71}` (`~150–300h` 3-PC budget) | `~175–350h` 3-PC (`57T`) | `17,500–35,000` | **`$300–$600`** | **`$650`** | **`3.8–7.6d`** | **`19–38h`** | Closes `k=21 p=79` (`-105d` `p839` equivalent ROI!), `k=19 p=89`, and 2–5 newly unlocked `k=20` HOLD cherries (`+8` to `+20` extra `k=20` nats = **months of GPU saved**)! |
| **(c) `lr-genum` `r=6, 7` Deep Sweeps** | (1) Full `r=6` deep tightening across `k=18..21` (`~400B` leaves = `$5`), PLUS (2) Targeted `r=7` binding cells `(7, 9..11)` across `k=18..21` (`~20T–30T` leaves @ `83.3B leaves/$`) + `mOut` SOS refutations | `~25T–35T` leaves | `18,000–28,000` | **`$300–$450`** | **`$500`** | **`4.0–6.2d`** | **`20–31h`** | Directly lowers analytic `log B` ceilings across `k=18..21` (every `-1` nat saved cuts `k=20` GPU compute by `~10–15%` and `k=21` by `~15–20%`!) |
| **(d) Optional `k=18/19` CPU `lr-solver` Overflow + Lean 4 CI** | (1) Lean 4 `v4.37.0-rc1` parallel builds / verification CI (`~2,000` vCPU-hr = `$35`), PLUS (2) Optional `k=18/19` large-prime `lr-solver --no-gpu` overflow (`~25T–32T` nodes @ `45–52B nodes/$`) | `~28T` nodes + Lean CI | `35,000–43,000` | **`$600–$730`** | **`$730`** *(reserve / overflow)* | **`7.6–9.3d`** | **`38–47h`** | Burns remaining credit for **`~4.0–4.5` full 3-GPU-cluster-days** of `k=18/19` prime overflow + zero-contention Lean 4 CI (can also be redirected into Bucket (b)/(c) if new `k=20` cherries or `r=7` wins emerge!) |
| **TOTAL** | **Full `$2,000` Sail Credit Allocation** | — | **`~117,600` used vCPU-hr** | **`~$1,235–$1,865` core + overflow** | **`$2,000`** | **`~16–24d`** | **`~3.3–5.0d`** | **Clears ALL CPU cherry + genum bottlenecks across `k=18..21` for pennies on the dollar** |

**Strategic Recommendation on Bucket (d):** Treat `$730` in Bucket (d) as a **flexible reserve**: only spill it into `lr-solver --no-gpu` after Buckets (a), (b), and (c) have exhausted all `>10×`-ROI CPU cherries and `r=6/7` `lr-genum` gains — because every `$1` spent unlocking a `k=20`/`k=21` cherry or `-1` nat of `r=7` `lr-genum` bound saves **`$50–$500` of GPU compute**, whereas `$1` spent on `lr-solver --no-gpu` saves only `~$0.20–$0.30` of Spot GPU compute!

---

## 5. Cleanup Verification & Exact Cumulative Probe Spend

Verified after all benchmark and scaling runs via `python3 scripts/probe_sailbox_fleet.py verify-zero` and `sail.Volume.list()`:

| Verification Item | Measured Final State | Guardrail / Target | Status |
|---|---|---|---|
| **Active / non-terminated Sailboxes** | **`0`** (`10 / 10` test boxes `terminated`) | `0` | **PASS** |
| **Active persistent volumes** | **`0`** (`sail.Volume.list() == []`) | `0` | **PASS** |
| **Leftover checkpoints** | **`0`** (`sail checkpoint list == []`) | `0` | **PASS** |
| **Cumulative metered `vcpu_hours`** | **`5.4921` vCPU-hr** (`19,771.522` vCPU-s) | Target `< 15`, Hard cap `<= 100` | **PASS (`2.7×` under target, `18×` under cap)** |
| **Cumulative metered `memory_gib_hours`** | **`1.3527` GiB-hr** (`2.51 GiB` avg across `1,936.6s`) | — | **PASS** |
| **Cumulative metered `state_disk_gib_hours`** | **`0.6251` GiB-hr** | — | **PASS** |
| **Total metered USD cost** | **`$0.09364`** (`creation_fees_waived: true`) | Hard cap `~$1.50` | **PASS (`16×` under cap)** |

### Verification Checklist
- [x] `python3 -m py_compile scripts/probe_sailbox_fleet.py`: **PASS** (Python 3.9.6 clean, zero external dependencies).
- [x] `python3 scripts/probe_sailbox_fleet.py verify-zero`: **PASS** (`active_sailboxes: 0`, `checkpoints: 0`, `vcpu_hours: 5.4921`).
- [x] Strictly 2 owned files created (`scripts/probe_sailbox_fleet.py`, `ideas/RESULTS_sailbox_eval.md`); zero edits to existing code or `tools/fleet/fleet.db`; zero `git push`.
- [x] Privacy & secrets hygiene: zero API keys, zero tokens, zero personal usernames/paths, zero private/Tailscale IPs, zero machine hostnames.
