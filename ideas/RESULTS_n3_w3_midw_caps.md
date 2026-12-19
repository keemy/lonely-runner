# Wave N3-W3 Investigation: `k = 21` Mid-`W` Bottleneck, `--ge` Cut Tuning, and `SpecConeV6`/`V7` `r = 6` Caps

**Scope:** Pure-Rust quantitative audit of `ideas/RESULTS_n3_w2_frontier.md` §5.2 items 2 & 3 (zero Python, zero edits to `.lean` or `tools/n2synth/src/`). All measurements use the standalone pure-Rust probe crate `ideas/n3_w3_midw/`, which imports `tools/n2synth/src/` read-only for 100% bit-for-bit parity with the production synthesizer.

---

## Executive Summary & Ranked ROI Recommendations (Wave N3-W3 / W4)

| Rank | Lever | Lean Kernel Change? | Rust Change | Exact Nat Gain (`k = 19` / `k = 20` / `k = 21`) | New Frontier (`reg[17..18]` / `k=21 reg[11..12]`) |
|---:|---|---|---|---|---|
| **1** | **Fix 3-line `sjm1` pre-split bug (`tools/n2synth/src/hw_rpp.rs:3579`: `lo_r.is_zero()` → `lo_r < &p2`) + clean `s_t = 5, 6` `--ge` cuts** | **ZERO** | 3 lines (`hw_rpp.rs:3579`) | **`k=19`: `-0.64 / -0.81`** (`default`), eliminates `+0.53..+1.03` `clean56` regression;<br>**`k=20`: `-0.32 / -0.49`** (`default`), `-1.35 / -1.53` vs broken `clean56`;<br>**`k=21`: `-0.77` (`cas9`) / `-1.43` (`clean56`)** on `reg[11..12]`, **`-2.04`** on `reg[18]` (`cas9`) | `k=19`: **`530.88 / 530.80`**<br>`k=20`: **`610.54 / 610.66`**<br>`k=21 reg[11]`: **`695.58`** (non-ov)<br>`k=21 reg[18]`: **`697.16`** |
| **2** | **Clear `k = 21` `ov_cell (r = 14, s_max = 5, d = 19^14)` `698.79 / 699.19` wall on `low_w_s2_cascade` `tl = (6, 1e-13)`** | **ZERO** (bypass `1e-22→1e-13` ladder on `W ≥ 0.975`) **OR** 1-line `HiRank.lean` `r = 14` + `r_hi = 15` | ~10 lines (`solver.rs` / `caps.rs`) | **`k=21 reg[11..12]`: `-2.0` to `-3.4` nats** (`ov_cell` drops `698.79 → 681.24` with `ge=(5,1e-2)` or **`→ 674.42`** (`-24.37` nats) with `r_hi = 15`) | Unlocks `k = 21 reg[11..12]` from **`699.0` → `696.3` / `695.6`** immediately |
| **3** | **Existing `SpecConeV6` (`G_3..G_5 + branchA`, ZERO `G_6`!) on omitted `k = 20` `r = 6, a = 12` (`20208 → 17500`) + `a = 13` (`20100 → 19200`)** | **ZERO new kernel** (existing `SpecConeV6R6` cert pipeline, `1.33s` in Rust) | Cap preset entry | **`k=20`: `-1.367` nats on `a=12` (`-1.015` global!)**; `a=13` `-0.435` nats;<br>*(Also `k=21 a=13`: `19200 → 17500`, `-0.927` nats pure V6)* | **`k=20 reg[17..18]`**: **`609.42 / 609.65`** (combined with #1: **`-1.51` nats** below `611.15`!) |
| **4** | **Wave N3-W4 Lean Kernel: `Vor2D` (`vor2dCert16N3`) pooling on `.anisoN3Deep` steps** (`QuarticN3DeepKernel.lean:1622-1623` currently forces `.hkz3`) | New Lean kernel lemma (aniso + `Vor2D` pooling) | Small (`solver.rs`) | **`k=19`: `-0.59 to -0.65`**;<br>**`k=20`: `-1.54 to -1.59`**;<br>**`k=21 reg[11..12]`: `-2.33`**, **`reg[18]`: `-2.64`** | `k=19`: **`530.20`**<br>`k=20`: **`609.07`** (**`608.33`** w/ #3!)<br>`k=21 reg[11]`: **`693.25`**, `reg[18]`: **`694.52`** |
| **5** | **`SpecConeV7` (`G_6`, sub-2s in Rust) on `k = 21 a = 12` (`17396 → 15000`), `a = 11` (`14999 → 14500`), `k = 19 a = 12` (`22200 → 21000`)** | New Lean `exactGram6` checker (1–2 profiles per cell) | Cap preset entry | `k=21 a=12`: `-1.482` nats (`0.83s` Rust), `a=11`: `-0.338` nats (`1.29s`), net **`-0.17` to `-0.36`** global on `reg[11]` (capped by `a=10` at `695.40`); `k=19 a=12`: `-0.500` nats (`2.95s`) | Useful only after #1–#4 (because `a = 10` caps `k = 19` and `k = 21` `reg[17..18]`) |
| **—** | **`s3Skip` on `s = 0` and `1 ≤ s ≤ s_dir_f` (and `s = j - 3` `.iso`)** | Already proved (`#1095`) | — | **`0.000` nats** on ALL binding cells across `k = 19, 20, 21` (even at `s_max = 3`) | **No nat gain** (blocked by `r2_ok` rank-2 flat handoff before `ρ = 3` binds; see §1.3(a)) |

---

## 1. Question 1: `k = 21` Mid-`W` Bottleneck (`reg[11..12]`, `W ∈ [0.975, 1.025]`, `B = 699.0 → 697.0`)

### 1.1 The True Wall at `B = 698.5`: Overflow Cell `ov_cell (r = 14, a = 20, d = 19^14, s_max = 5)`

Live `LR_SYNTH_DEBUG=1` traces on `k = 21 reg[11] = [0.975, 1.000]` at `699.5 → 698.5` combined with `probe_ov14` prove that **`r = 6` is NOT what blocks `reg[11..12]` at `698.5`**:

- In `low_w_s2_cascade()` (`tools/n2synth/src/solver.rs:77-89`), layer 0 closes `tl = (6, 1e-22), ge = []` cleanly (`ov_cell = 694.770` on `reg[11]`, `694.910` on `reg[12]`).
- On layer 1 (`tl = (6, 1e-13), ge = [(6, 1e-22)]`), every regular cell `r = 1..=13` passes, **but the overflow cell `ov_cell` (`r = 14, a = 20, d = 19^14 = 799,006,685,782,884,121, s_max = 5`) stalls at `698.791` (`reg[11]`) and `699.190` (`reg[12]`)!**
- **Exact mechanism:** Relaxing the tail upper bound from `tl = (6, 1e-22)` to `tl = (6, 1e-13)` lets `w_6` grow from `1e-22` to `1e-13`, inflating `ov_cell`'s ignition baseline `ignV2D` by **`+3.106` nats** (`700.199 → 703.305` on `reg[11]`; `700.340 → 703.533` on `reg[12]`). Meanwhile, `ge = [(6, 1e-22)]` is far too small to lift `F_0` on `ov_cell`, so `ov_cell` stays pinned at `698.791 / 699.190` across all intermediate `1e-13 / 1e-8 / 1e-5` steps. Failing those layers prevents `low_w_s2_cascade` from accumulating `s_t = 6` floors, collapsing the entire cascade.

Exact `probe_ov14` measurements on `k = 21` (`699.5 → 698.5`, `D_0`, `K21_V6`):

| Layer / Configuration | `r_hi` | `s_max` | `reg[11]` `ignV2D` | `reg[11]` `REACHED` | `reg[12]` `ignV2D` | `reg[12]` `REACHED` |
|---|---:|---:|---:|---:|---:|---:|
| `cur step0`: `tl=(6,1e-22) ge=[]` | 14 | 5 | `700.199` | `694.770` | `700.340` | `694.910` |
| **`cur step1`: `tl=(6,1e-13) ge=[(6,1e-22)]`** | **14** | **5** | **`703.305`** | **`698.791`** | **`703.533`** | **`699.190`** |
| `cur step2`: `tl=(6,1e-8) ge=[(6,1e-13)]` | 14 | 5 | `703.305` | `698.791` | `703.533` | `699.190` |
| `cur step3`: `tl=(6,1e-5) ge=[(6,1e-8)]` | 14 | 5 | `703.305` | `698.791` | `703.446` | `699.189` |
| `FIX-A4`: `tl=(5,1e-2) ge=[(5,1e-5)]` | 14 | 5 | `701.615` | `697.402` | `701.755` | `697.815` |
| **`FIX-A5`: `tl=(6,1e-13) ge=[(5,1e-2)]`** | **14** | **5** | **`692.288`** | **`681.237`** | **`692.428`** | **`681.377`** |
| **`FIX-B3`: `tl=(6,1e-13) ge=[(4,1e-2)]`** | **14** | **5** | **`692.288`** | **`681.237`** | **`692.428`** | **`681.377`** |
| **`FIX-C0`: `r_hi=15`, `tl=(6,1e-13) ge=[(6,1e-22)]`** | **15** | **4** | **`676.702`** | **`674.424`** | **`677.154`** | **`674.800`** |
| `FIX-C1`: `r_hi=15`, `tl=None ge=[(6,1e-2)]` | 15 | 4 | `666.805` | `655.872` | `666.964` | `656.032` |

**Two clean fixes:**
1. **Zero Lean kernel changes (cascade fix):** Once `ge` contains `(5, 1e-2)` or `(4, 1e-2)` (or by running clean `(4, 1e-2), (5, 1e-2), (6, 1e-2)` without the `1e-22 → 1e-13` tail ladder on `W ≥ 0.975`), `ov_cell (r = 14)` drops to **`681.237` (`reg[11]`) / `681.377` (`reg[12]`)** (`-17.6` nats).
2. **Permanent high-rank fix (`r_hi = 15`, 1-line `HiRank.lean`):** `LonelyRunner/Sieve/SpecConeV5Shards/HiRank.lean` currently stops at `r = 12, 13` via `checkCapRowRangeConeUltra 20 r 12008 1000 ... = true` (`decide +kernel`, zero new theorems). Adding `r = 14` (tightening `d` by `~100×` below `19^14`) and raising `KConfig.r_hi` from `14 → 15` drops `ov_cell` by **`-24.37` nats** (`698.791 → 674.424`), permanently eliminating `ov_cell` across every `W` region and every `tail_le` step.

---

### 1.2 Exact Non-Overflow Binding Cells on `k = 21 reg[11]` and `reg[12]`

All 67 Pareto cells across `r = 1..=14` were scanned (`probe_exact_wall`, `probe_sjm1_fix`). Once `ov_cell` is cleared, **every non-overflow cell already closes below `697.01` under production `cas9`, below `696.26` under `clean56`, and below `695.58` under `clean56 + sjm1_fix`**:

| Rank | Cell `(r, a, d, s_max)` | `reg[11]` `cas9` (prod) | `reg[11]` `clean56` (prod) | **`reg[11]` `clean56 + sjm1_fix`** | `reg[11]` `fix + hypV2D` | `reg[12]` `cas9` (prod) | `reg[12]` `clean56` (prod) |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1 | `(6, 12, 17396, 8)` | `697.011` | `696.264` | **`695.577`** | **`693.250`** | `697.008` | `696.247` (`695.605` fix) |
| 2 | `(6, 11, 14999, 9)` | `696.754` | `695.927` | **`695.563`** | **`693.023`** | `696.558` | `695.744` |
| 3 | `(6, 10, 12699, 10)` | `696.565` | `695.639` | **`695.403`** | **`692.827`** | `696.616` | `695.675` |
| 4 | `(6, 13, 19200, 7)` | `696.475` | `695.616` | **`694.785`** | **`692.132`** | `696.434` | `695.568` |
| 5 | `(6, 9, 8155, 11)` | `696.437` | `695.443` | **`695.385`** | **`692.432`** | `696.389` | `695.385` |
| 6 | `(7, 10, 235500, 10)` | `695.937` | `695.011` | **`694.775`** | **`692.199`** | `695.993` | `695.052` |
| 7 | `(6, 19, 21500, 1)` | `692.422` | `692.422` | `692.422` | `679.292` | `692.392` | `692.392` |
| 8 | `(7, 11, 265000, 9)` | `692.365` | `691.538` | — | `689.683` | `692.175` | `691.361` |
| 9 | `(6, 17, 20800, 3)` | `692.091` | `692.091` | `692.091` | `683.031` | `692.061` | `692.061` |
| 10 | `(5, 9, 199, 11)` | `~687.1` | `686.370` | — | `684.202` | — | `686.328` |

Key structural observations on `reg[11..12]`:
- **`r = 5` is completely non-binding** (`686.37`, `~10` nats below `r = 6`).
- **`--d512` vs `D_0` gives `0.000` nats** on `reg[11]` Stage 1 (identical `697.011` to 3 decimal places; `s2 = []` on all 67 cells once `ge` is active).
- **The top 5 cells are tightly clustered within `0.80` nats** (`695.58, 695.56, 695.40, 695.39, 694.79` after `clean56 + sjm1_fix`), so tightening only a single `r = 6` cap (`a = 12`) shifts the wall immediately to `a = 11` (`695.56`) and `a = 10` (`695.40`).

---

### 1.3 Lever-by-Lever Nat Savings on `k = 21 reg[11..12]`

#### (a) `s3Skip` on `s = 0` & `1 ≤ s ≤ s_dir_f` (and `s = j - 3` `.iso`): **`0.000` nats**

Using `s3skip_probe.rs` (calling `qmath::check_tang_edge` and `qmath::check_tang_quad_pair` directly, with `assert_eq!` parity verified against `qmath::check_rpp_s0_tang_skip`), enabling `s3Skip` on `s = 0`, `1 ≤ s ≤ s_dir_f`, and `s = j - 3` `.iso` produces **exact `0.000` nats gain (`ratio = 1.0000` on every `F_j`)** across all binding cells on `k = 19 reg[17..18]`, `k = 20 reg[17..18]`, and `k = 21 reg[11..12]`, including low-`s_max` cells (`s_max = 3`).

Exact level-by-level root cause (`probe_q1_q2 s3-audit`):
- **For `j ≤ s_max + 3`** (`j = 3..11` on `k = 21 r = 6 a = 12, s_max = 8`; `j = 3..9` on `k = 19 s_max = 6`; `j = 3..6` on `s_max = 3`): the binding constraint at `+5%` above `F_base` is ALWAYS `s = j - 1` (`j ≤ s_max + 1`), `s = j - 2` (`j = s_max + 2`), or `s = j - 3` (`j = s_max + 3`), never `s = 0` or `1 ≤ s ≤ s_dir_f`.
- **For `j ≥ s_max + 4`** (`j = 12..13` on `k = 21 s_max = 8`, `j = 10..11` on `k = 19 s_max = 6`, `j = 7..13` on `s_max = 3`): at `+5%` above `F_base`, `check_rpp_s0_tang_skip` with `s3_skip = n + 1` (**NO `s3Skip`!**) **already passes** (`iso_no_s3 = Some(sk2)`!). The actual constraint that fails first is **`r2_ok = false`** — the rank-2 flat handoff cell `synthesize_rpp_n3_rank2_deep_entries` (which *already* uses `rank3First = true` in `QuarticN3DeepKernel`!), NOT the `ρ = 3` isotropic branch!
  - Example (`k = 21 n = 20 r = 6 s_max = 8`, `reg[11]`): at `j = 12`, `F_base = 0.083578`, at `+5%` (`r = 0.1482`): `iso_no_s3 = Some(7)`, `iso_s3 = Some((7, 21))`, `r3_ok = true`, **`r2_ok = false`**. At `j = 13`, `F_base = 0.104188`, at `+5%` (`r = 0.1654`): `iso_no_s3 = Some(6)`, `iso_s3 = Some((6, 21))`, `r3_ok = true`, **`r2_ok = false`**.
  - Example (`k = 19 n = 18 r = 6 s_max = 3`, `reg[17]`): at `j = 8`, `F_base = 0.047474` (`r = 0.109`), already capped by `r2_ok = false` well below the `r = 0.130` regime where `ρ = 3` `s3Skip` activates!

#### (b) Clean `s_t = 5, 6` `--ge` cuts + `sjm1` pre-split bugfix: **`-1.43` nats** (`697.011 → 695.577`)

- Switching `cas9 → clean56` (`(5, 1/100), (6, 1/100)` added to `default`) saves **`-0.747` nats** (`697.011 → 696.264` on `reg[11]`, `697.008 → 696.247` on `reg[12]`).
- Adding the 3-line `hw_rpp.rs:3579` `sjm1` pre-split fix saves another **`-0.667` nats** on `reg[11]` (`696.245 → 695.577`) and **`-0.623` nats** on `reg[12]` (`696.228 → 695.605`).

#### (c) Tighter `r = 6` caps (`GenumCapsN2_K21_702` / `SpecConeV6` / `SpecConeV7`): **`-0.17` to `-0.51` nats** on `reg[11..12]`

- `k = 21` `r = 6` has slope `10.0` nats/ln. Tightening `a = 12` (`17396 → 15000`, `-1.482` nats on `a=12`) via `SpecConeV7 (G_6)` drops `a = 12` from `695.58 → 694.10`, exposing `a = 11` (`695.56`). Also tightening `a = 11` (`14999 → 14500`, `-0.338` nats) drops `a = 11` to `695.23`, leaving `a = 10` (`695.40`, `d = 12699`) and `a = 9` (`695.39`, `d = 8155`) as the next floor (`-0.17` nats net on `reg[11]`).

#### (d) Other Analytic Slack in `reg[11..12]` — **`Vor2D` (`vor2dCert16N3`) Pooling on Anisotropic Steps is MASSIVE (`-2.33` nats!)**

- Currently, `QuarticN3DeepKernel.lean:1622-1623` restricts `.anisoN3` and `.anisoN3Deep` advances to `mode == .hkz3`, forfeiting `Vor2D` (`vor2dCert16N3`) pooling on every cell that uses anisotropic `F_j` advances.
- Computing the exact `Vor2D` pooling bound (`eval_pooling_log_plast_mode(..., vor2d=true)`) on the **identical** `F_j` vector already certified under `sjm1_fix + clean56` yields:
  - **`k = 21 reg[11]` `r = 6 a = 12`:** `695.577 → 693.250` (**`-2.327` nats!!**); `reg[12]`: `695.605 → 693.240` (**`-2.365` nats!!**); `reg[18] a = 10`: `697.159 → 694.520` (**`-2.639` nats!!**).
  - **`k = 20 reg[17..18]` `r = 6 a = 12`:** `610.542 → 608.999` (**`-1.543` nats!!**) and `610.661 → 609.074` (**`-1.587` nats!!**); `a = 10`: `609.646 → 608.328` (**`-1.318` nats!!**).
  - **`k = 19 reg[17..18]` `r = 6 a = 10`:** `530.876 → 530.228` (**`-0.648` nats**) and `530.795 → 530.203` (**`-0.592` nats**); `a = 12`: `530.293 → 529.336` (**`-0.957` nats**).
- **This is by far the highest-ROI Wave N3-W4 Lean kernel target**, beating every remaining cap or `s3Skip` tweak across `k = 20` and `k = 21`.

---

## 2. Question 2: Zero-Lean-Change `--ge` Cut Tuning & Root Cause of `low_w_s2_cascade` / `clean56` Regressions

### 2.1 Root Cause Discovered: 3-Line Pre-Split Bug in `tools/n2synth/src/hw_rpp.rs:3579`

In `synthesize_rpp_n3_sjm1_wf_row` (`tools/n2synth/src/hw_rpp.rs:3579`), the interval pre-split before binary subdivision checks:

```rust
// tools/n2synth/src/hw_rpp.rs:3579 (BUG!)
if lo_r.is_zero() && hi_r > &p2 {
    // splits at p1 = 1/2000 and p2 = 1/40
}
```

By contrast, `synthesize_rpp_n3_sjm2_wf_row` (`hw_rpp.rs:5134`) and `synthesize_rpp_n3_sjm3_wf_row` (`hw_rpp.rs:5342`) already use `lo_r < &p1` / `lo_r < &p2`.

Because of `lo_r.is_zero()`, **ANY** `--ge` cut `(s, w_cut)` with `0 < w_cut < 1/40 = 0.025` — **including `default`'s own `(4, 1/100)`, `clean56`'s `(5, 1/100), (6, 1/100)`, and `low_w_s2_cascade`'s `(10, 1e-9)`** — sets `lo_r = w_cut > 0`, **bypassing the `1/2000` and `1/40` pre-split completely!** With recursion depth `≤ 5` on `[0.01, 1.25]`, bisection stalls at `[0.01, 0.04875]`, where `lam = 1` pays `1 + 0.5/0.01 = 51×` and `lam = 0` fails at `ch = 0.04875`, costing `+0.32` to `+2.04` nats on `s = j - 1`!

**3-line fix (ZERO Lean changes):** replace `if lo_r.is_zero() && hi_r > &p2` at `tools/n2synth/src/hw_rpp.rs:3579` with inserting every breakpoint in `{1/2000, 1/40, 1/10}` strictly between `lo_r` and `hi_r` (`p > lo_r && p < hi_r`).

### 2.2 Exact Nat Comparison Across `k = 19, 20, 21` (`reg[11..12]` & `reg[17..18]`)

Cut presets tested (`probe_exact_wall` + `probe_sjm1_fix`):
- **`default`**: `(4, 1/100), (3, 1/200), (3, 1/1000)`
- **`clean56`**: `(6, 1/100), (5, 1/100)` + `default`
- **`clean16`**: `(6, 1/100), (5, 1/100)` + `default` + `(2, 1/500), (1, 1/500)`
- **`cas9`**: `default` + `(14, 1e-18), (10, 1e-9), (6, 1e-5..1e-22)` (exact `low_w_s2_cascade` terminal minus `(6, 1e-2)/(6, 1e-3)`)
- **`cas11`**: full `low_w_s2_cascade` + `default` (including `(6, 1e-2), (6, 1e-3), (10, 1e-9), (14, 1e-18)`)

#### Table 2A — Production `sjm1` (BEFORE 3-line fix): Why `clean56` Alone Regresses

| Case (Binding Cell) | `default` (prod) | `clean56` (prod) | `clean16` (prod) | `cas11` (prod) | `clean56 − default` |
|---|---:|---:|---:|---:|---:|
| `k=19 reg[17] r=6 a=10 d=15999` | `531.533` (`S1: 531.511`) | `532.061` | `532.061` | `531.970` | **`+0.528` (REGRESS)** |
| `k=19 reg[18] r=6 a=10 d=15999` | `531.623` (`S1: 531.608`) | `532.244` | `532.244` | `532.113` | **`+0.621` (REGRESS)** |
| `k=20 reg[17] r=6 a=12 d=20208` | `610.889` (`S1: 610.864`) | `611.917` | `611.917` | `611.901` | **`+1.028` (REGRESS)** |
| `k=20 reg[18] r=6 a=12 d=20208` | `611.154` (`S1: 611.154`) | `612.188` | `612.188` | `612.186` | **`+1.034` (REGRESS)** |
| `k=21 reg[11] r=6 a=12 d=17396` | `696.224` (`S1`, S2 needs `ge6`) | `696.264` (`S1: 696.245`) | `696.264` | `696.252` (`cas9: 697.011`) | **`-0.747` vs `cas9`** |
| `k=21 reg[17] r=6 a=10 d=12699` | `S2 FAIL` (`S1: 696.928`) | `697.405` (`s2=[]`!) | `697.405` | `697.405` | Fixes Stage 2 (`S1: +0.477`) |
| `k=21 reg[18] r=6 a=10 d=12699` | `S2 FAIL` (`S1: 697.203`) | `698.303` (`S1: 698.277`, `s2=[]`!) | `698.303` | `698.290` (`cas9: 699.243`) | Fixes Stage 2 (`S1: +1.074`) |

#### Table 2B — WITH 3-Line `hw_rpp.rs:3579` Pre-Split Fix (`sjm1_fix`, ZERO Lean Changes!)

| Case (Binding Cell) | `default` prod → **`sjm1_fix`** (`Δ`) | `clean56` prod → **`sjm1_fix`** (`Δ`) | `cas9` prod → **`sjm1_fix`** (`Δ`) | `fix + hypV2D` (`clean56`) |
|---|---:|---:|---:|---:|
| `k=19 reg[17] r=6 a=10 d=15999` | `531.511 →` **`530.876`** (`-0.635`) | `532.039 →` **`530.875`** (`-1.164`) | `531.800 → 530.878` (`-0.922`) | **`530.227`** |
| `k=19 reg[17] r=6 a=12 d=22200` | `530.564 →` **`530.187`** (`-0.377`) | `531.282 →` **`530.186`** (`-1.097`) | `531.073 → 530.188` (`-0.885`) | **`529.259`** |
| `k=19 reg[17] r=6 a=11 d=18799` | `530.436 →` **`529.801`** (`-0.636`) | `530.964 →` **`529.799`** (`-1.165`) | `530.681 → 529.802` (`-0.879`) | **`529.108`** |
| `k=19 reg[17] r=6 a=13 d=22500` | `529.724 →` **`529.344`** (`-0.381`) | `530.557 →` **`529.342`** (`-1.215`) | — | **`527.110`** |
| `k=19 reg[18] r=6 a=10 d=15999` | `531.608 →` **`530.795`** (`-0.814`) | `532.230 →` **`530.795`** (`-1.435`) | `532.091 → 530.793` (`-1.298`) | **`530.203`** |
| `k=19 reg[18] r=6 a=12 d=22200` | `530.712 →` **`530.293`** (`-0.419`) | `531.531 →` **`530.293`** (`-1.238`) | `531.486 → 530.292` (`-1.195`) | **`529.336`** |
| `k=19 reg[18] r=6 a=13 d=22500` | `529.832 →` **`529.409`** (`-0.423`) | `530.821 →` **`529.409`** (`-1.411`) | — | **`527.142`** |
| `k=19 reg[11] r=6 a=10 d=15999` | `529.430 →` **`529.058`** (`-0.372`) | `529.810 →` **`529.061`** (`-0.749`) | `529.741 → 529.059` (`-0.681`) | **`528.480`** |
| `k=20 reg[17] r=6 a=12 d=20208` | `610.864 →` **`610.542`** (`-0.322`) | `611.892 →` **`610.542`** (`-1.350`) | `611.631 → 610.545` (`-1.086`) | **`608.999`** |
| `k=20 reg[17] r=6 a=10 d=12699` | `609.792 →` **`609.420`** (`-0.372`) | `610.906 →` **`609.420`** (`-1.486`) | `610.627 → 609.424` (`-1.204`) | **`608.091`** |
| `k=20 reg[17] r=6 a=11 d=16299` | `609.733 →` **`609.415`** (`-0.318`) | `610.812 →` **`609.415`** (`-1.397`) | — | **`608.073`** |
| `k=20 reg[17] r=6 a=13 d=20100` | `609.615 →` **`609.249`** (`-0.366`) | `610.943 →` **`609.249`** (`-1.693`) | — | **`606.748`** |
| `k=20 reg[18] r=6 a=12 d=20208` | `611.154 →` **`610.661`** (`-0.493`) | `612.188 →` **`610.662`** (`-1.525`) | `612.138 → 610.661` (`-1.478`) | **`609.074`** |
| `k=20 reg[18] r=6 a=10 d=12699` | `610.216 →` **`609.646`** (`-0.570`) | `611.341 →` **`609.648`** (`-1.693`) | `611.335 → 609.646` (`-1.689`) | **`608.328`** |
| `k=20 reg[18] r=6 a=11 d=16299` | `609.914 →` **`609.383`** (`-0.531`) | `610.979 →` **`609.385`** (`-1.594`) | — | **`608.073`** |
| `k=20 reg[18] r=6 a=13 d=20100` | `609.758 →` **`609.267`** (`-0.491`) | `611.228 →` **`609.268`** (`-1.960`) | — | **`606.773`** |
| `k=20 reg[11] r=6 a=12 d=20208` | `609.418 →` **`609.376`** (`-0.041`) | `610.232 →` **`609.379`** (`-0.852`) | `609.937 → 609.381` (`-0.556`) | **`607.864`** |
| `k=21 reg[11] r=6 a=12 d=17396` | `696.224 →` `696.224` (`+0.000`) | `696.245 →` **`695.577`** (`-0.667`) | `696.993 → 696.228` (`-0.765`) | **`693.250`** |
| `k=21 reg[12] r=6 a=12 d=17396` | `696.222 →` `696.222` (`+0.000`) | `696.228 →` **`695.605`** (`-0.623`) | `696.990 → 696.226` (`-0.764`) | **`693.240`** |
| `k=21 reg[17] r=6 a=10 d=12699` | `696.928 →` `696.928` (`+0.000`) | `697.405 →` **`696.789`** (`-0.616`) | `698.376 → 696.931` (`-1.445`) | **`694.127`** |
| `k=21 reg[18] r=6 a=10 d=12699` | `697.203 →` `697.203` (`+0.000`) | `698.277 →` **`697.159`** (`-1.118`) | `699.243 → 697.205` (`-2.038`) | **`694.520`** |

**Q2 Verdict:**
1. **Without `sjm1_fix`**, clean `s_t = 5, 6` cuts **still regress** `k = 19` (`+0.53..+0.62`) and `k = 20` (`+1.03`), because the culprit was never `(10, 1e-9)` — it was `hw_rpp.rs:3579`'s `lo_r.is_zero()` guard firing on `(5, 1/100)` and `(6, 1/100)`!
2. **With `sjm1_fix`**, `clean56` has **ZERO regression anywhere** (`0.000` penalty vs `default` on `k = 19, 20`), delivers **`-0.64` to `-0.81` nats free on `k = 19`** and **`-0.32` to `-0.49` nats free on `k = 20`** even on `default`, AND delivers **`-0.67` nats on `k = 21 reg[11..12]`** plus Stage-2 closure on `k = 21 reg[17..18]` (`696.79 / 697.16`)!
3. **`clean16`** (`(1, 1/500), (2, 1/500)` added to `clean56`) is bit-for-bit identical (`±0.000` nats) to `clean56` on every tested cell — stick to `clean56`.

---

## 3. Question 3: `SpecConeV6` / `SpecConeV7` / `lr-genum` `r = 6` Tightening Feasibility

### 3.1 Current `K19_V6` / `K20_V6` / `K21_V6` `r = 6` Pareto Caps & Binding Order

Current active caps (`probe_q1_q2 caps`):
- **`k = 19` (`n = 18`, slope `9.0` nats/ln):** `a=9: 8366`, **`a=10: 15999` (#1)**, `a=11: 18799` (#3), **`a=12: 22200` (#2)**, `a=13..14: 22500` (#4), `a=15: 22600`, `a=16: 24400`, `a=17: 27600`, `a=18: 31300`.
- **`k = 20` (`n = 19`, slope `9.5` nats/ln):** `a=9: 7560`, **`a=10: 12699` (#2)**, `a=11: 16299` (#3), **`a=12: 20208` (#1 — OMITTED from `SpecConeV6R6`!)**, `a=13..16: 20100` (#4), `a=17..18: 22500`, `a=19: 25150`.
  - **Pareto anomaly:** Because `SpecConeV6R6.lean` tightened `a = 13..19` to `20100` but skipped `a = 12` (`20208`), `a = 12` Pareto-dominates `a = 13..16` and forces `s_max = 3..7` onto `20208`!
- **`k = 21` (`n = 20`, slope `10.0` nats/ln):** `a=9: 8155` (#5), **`a=10: 12699` (#3 `reg[11]`, #1 `reg[17..18]`)**, **`a=11: 14999` (#2 `reg[11]`)**, **`a=12: 17396` (#1 `reg[11..12]` — OMITTED from `SpecConeV6R6`!)**, `a=13..16: 19200` (#4), `a=17..18: 20800`, `a=19: 21500`, `a=20: 23105`.

### 3.2 Exact `SpecConeV6` (`G_3..G_5 + branchA`) vs `SpecConeV7` (`+ G_6`) Floors & Rust Timings

Using `probe_q3_exact` (calibrated against `SpecConeV6R6.lean`, separating `G_3`, `G_4`, `G_5 (s[4]≤7<s[5])`, `branchA (s[5]≤7)`, and `G_6 (s[4]>7)` with full equal-diagonal symmetry breaking at `100M` nodes/sec single-threaded in Rust):

| Cell (`k`, `a`, `cur_cap`) | Binding Role (post `sjm1_fix`) | Pure **`SpecConeV6`** Floor (ZERO new Lean!) | **`SpecConeV7` (`+ G_6`)** Floor | Cell Nat Gain (`V6` / `V7`) | Rust Wall-Clock (`G_3..G_5` / `G_6` 1-thread) | First Hard Blocker |
|---|---|---:|---:|---:|---:|---|
| **`k=20 a=12` (`20208`)** | **#1 global `k=20`** (`610.66`) | **`17500`** (`0` `G_6`!) | `17500` | **`-1.367`** / `-1.367` (**`-1.015` global!**) | **`1.33s`** / `0s` | `FAIL_G5 [3,3,5,7,7,9]` at `17000` |
| **`k=20 a=13` (`20100`)** | #4 `k=20` (`609.27`) | **`19200`** (`0` `G_6`!) | `19200` | **`-0.435`** / `-0.435` | **`2.23s`** / `0s` | `SURV_G6 [3,3,5,5,11,13]` at `19000` |
| **`k=21 a=12` (`17396`)** | **#1 `k=21 reg[11..12]`** (`695.58`) | `17396` (`0` `G_6`) | **`15000`** (`2` `G_6`!) | `0.000` / **`-1.482`** | `0.99s` / **`0.84s`** (`59.7M` nodes) | `SURV_G6 [3,3,3,5,11,11]` at `14500` |
| **`k=21 a=13` (`19200`)** | #4 `k=21 reg[11]` (`694.79`) | **`17500`** (`0` `G_6`!) | **`17000`** (`1` `G_6`!) | **`-0.927`** / **`-1.217`** | **`2.21s`** / **`0.085s`** (`9.1M` nodes) | `SURV_G6 [3,3,3,5,11,13]` at `16500` |
| **`k=21 a=11` (`14999`)** | #2 `k=21 reg[11]` (`695.56`) | — | **`14500`** (`2` `G_6`!) | — / **`-0.338`** | `3.35s` / **`1.29s`** (`85.6M` nodes) | `[3,3,3,9,9,9]` + `[3,3,5,5,9,9]` grow at `≤14000` |
| **`k=19 a=12` (`22200`)** | #2 `k=19 reg[17..18]` (`530.29`) | `22200` | **`21000`** (`2` `G_6`!) | `0.000` / **`-0.500`** | `0.42s` / **`2.95s`** (`223M` nodes) | `SURV_G6 [3,3,3,7,11,11]` at `19500` |
| **`k=19 a=13` (`22500`)** | #4 `k=19 reg[17..18]` (`529.41`) | `22500` | **`21600`** | `0.000` / **`-0.367`** | `1.10s` / `~1–2s` | `SURV_G6 [3,3,5,5,11,13]` at `21000` |
| **`k=19 a=10` (`15999`)** | **#1 `k=19 reg[17..18]`** (`530.88`) | **blocked** | **blocked** | `0.000` | — | `FAIL_G5 [3,3,5,7,7,9],[3,3,7,7,7,9]` at `15999`; **`4T < p` at `≤15006`** (`[5,5,7,7,7,7]`) |
| **`k=20 a=10` (`12699`)** | #2 `k=20` (`609.65`) | **blocked** | **blocked** | `0.000` | — | `FAIL_G5 [3,3,5,5,7,9],[3,3,5,7,7,9]` at `12699`; **`4T < p` at `≤12605`** (`[3,7,7,7,7,7]`) |
| **`k=21 a=10` (`12699`)** | #3 `reg[11]`, **#1 `reg[17..18]`** | **blocked** | **blocked** | `0.000` | — | `FAIL_G5 [3,3,5,5,7,9],[3,3,5,7,7,9]` at `12000`; **`4T < p` at `≤12605`** (`[3,7,7,7,7,7]`) |
| **`k=19 a=11` (`18799`)** | #3 `k=19` (`529.80`) | **blocked** | `~17500` | — / `-0.644` | `~2.6s` / `>5s` | `FAIL_G5 [3,3,5,7,7,9]` at `17000`; `SURV_G6 [3,3,3,7,9,11]` at `16500` |
| **`k=20 a=11` (`16299`)** | #3 `k=20` (`609.42`) | **blocked** | **blocked** | `0.000` | — | `FAIL_G5 [3,3,5,7,7,9]` already at `16299` |

### 3.3 Key `SpecConeV6` / `SpecConeV7` / `lr-genum` Feasibility Takeaways

1. **Immediate Zero-New-Kernel Jackpot (`k = 20 a = 12`):** `k = 20 r = 6 a = 12` was simply omitted when `SpecConeV6R6.lean` was generated (`synth_v6_r6.py` started at `a = 15` and added `13, 14`). It closes down to **`T = 17500` (`-1.367` nats on `a = 12`)** using **ZERO `G_6` profiles** — strictly existing `G_3..G_5` + 6 `branchA` profiles (`[3,3,7,7,7,7]`, `[3,5,5,7,7,7]`, `[3,5,7,7,7,7]`, `[3,7,7,7,7,7]`, `[5,5,5,5,7,7]`, `[5,5,5,7,7,7]`) in `1.33s`! Combined with `a = 13: 20100 → 19200` (`2.23s`, `0` `G_6`) and `sjm1_fix`, this drops **`k = 20` on `reg[17..18]` from `611.15 → 609.65` (`-1.51` nats global)** with ZERO new Lean kernel theorems!
2. **`SpecConeV7 (G_6)` IS Fast in Rust (`< 1.3s` single-threaded!):** For `k = 21 a = 12` (`17396 → 15000`, `-1.482` nats), `k = 21 a = 13` (`19200 → 17000`, `-1.217` nats), `k = 21 a = 11` (`14999 → 14500`, `-0.338` nats), and `k = 19 a = 12` (`22200 → 21000`, `-0.500` nats), the ONLY profiles beyond `SpecConeV6` are `1–2` `s[4] = 9` profiles (`[3,3,3,9,9,9]`, `[3,3,5,5,9,9]`, `[3,3,5,7,9,9]`, `[3,3,5,9,9,9]`), and symmetry-broken `G_6` refutes every one of them in **`0.03s–2.17s` single-threaded in pure Rust** (`3.4M–148M` nodes).
   - *Lean kernel caveat:* `SpecConeV7` requires a Lean `exactGram6` checker (`native_decide`), whereas `k = 20 a = 12, 13` and `k = 21 a = 13 (17500)` need **only existing `SpecConeV6`**!
3. **`a = 10` Is the Hard Cap Floor (`SpecCone` + `lr-genum`):**
   - `SpecConeV6`/`V7` hits the structural `4 * T < p` guard (`[5,5,7,7,7,7]` `p = 60025` at `k = 19`, `[3,7,7,7,7,7]` `p = 50421` at `k = 20, 21`) and `FAIL_G5 [3,3,5,7,7,9]` / `[3,3,5,5,7,9]`.
   - `lr-genum` is impractical for `a ≥ 10`: in `GenumCapsN2_K19_532.lean`, `GenumCapsN2_K20_611.lean`, and `GenumCapsN2_K21_702.lean`, `r = 6, a = 9` already required `6.62B`–`27.09B` leaves (`3880s`–`4203s` per cell), and `a = 10` has exponentially wider off-diagonal bounds.
   - Therefore, once `k = 20 a = 12` is lowered via existing `SpecConeV6`, **further global drops on `k = 19`, `k = 20`, and `k = 21` MUST come from analytic/kernel levers** — primarily **`sjm1_fix` (Rank #1, `-0.32..-0.81` nats, zero Lean)** and **`Vor2D` pooling on anisotropic steps (Rank #4, `-0.6..-2.6` nats)**.

---

## 4. Reproducibility: Pure-Rust Probe Crate (`ideas/n3_w3_midw/`)

Zero Python scripts were written or run; zero tracked files (`.lean` or `tools/n2synth/src/`) were modified. Every table above is reproduced directly by:

```bash
# 1. Exact Q1/Q2/s3Skip parity audit and V6 cap dump:
cargo run --release --manifest-path ideas/n3_w3_midw/Cargo.toml --bin probe_q1_q2 -- caps
cargo run --release --manifest-path ideas/n3_w3_midw/Cargo.toml --bin probe_q1_q2 -- s3-audit

# 2. Full all-rank (67-cell) Q1 & Q2 scans (default, clean56, clean16, cas9, cas11):
cargo run --release --manifest-path ideas/n3_w3_midw/Cargo.toml --bin probe_exact_wall

# 3. Exact 3-line hw_rpp.rs:3579 sjm1 pre-split bugfix + hypV2D impact across k=19,20,21:
cargo run --release --manifest-path ideas/n3_w3_midw/Cargo.toml --bin probe_sjm1_fix
cargo run --release --manifest-path ideas/n3_w3_midw/Cargo.toml --bin probe_sjm1_fix -- --extra

# 4. Exact k=21 overflow cell (r=14 vs r_hi=15) diagnosis & cascade fixes:
cargo run --release --manifest-path ideas/n3_w3_midw/Cargo.toml --bin probe_ov14

# 5. Exact SpecConeV6 (G_3..G_5 + branchA) vs SpecConeV7 (+ G_6) floors & Rust timings:
cargo run --release --manifest-path ideas/n3_w3_midw/Cargo.toml --bin probe_q3_exact
cargo run --release --manifest-path ideas/n3_w3_midw/Cargo.toml --bin probe_q3_exact -- --g6-deep
```
