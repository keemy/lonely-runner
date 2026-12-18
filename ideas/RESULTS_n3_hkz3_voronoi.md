# Wave N3 Track #2: Unified HKZ-3 + Multi-Dim Voronoi Covering Radius & Tighter `L = 9..16` Pooling (`k = 18..21`)

## 1. Executive Summary & Verdicts

We audited all three Track #2 sub-ideas on the exact `k = 18..21` `n2synth` Stage-1/Stage-2 pipeline and ran **40,000 adversarial Monte Carlo soundness trials** (`4 x 10,000` in Rust, **`0` violations**):

| Sub-Idea | Mathematical Gain | Exact `k = 18..21` Nat Impact | MC Audit (`10k` each) | Pure-Kernel Lean 4 | Verdict |
|---|---|---|---|---|---|
| **(2a-pool) Tighter `Vor2D` `L = 9..16` Pooling (`vor2dCert16N3`)** | `2.92x` (`L = 9`) to `11.82x` (`L = 16`) tighter than `VOR2D_CERT16`'s `HKZ-3` fallback | **Stage-2 Boost Breakthrough:** Flips **BOTH** `k = 20 boost(745->710) @ 609.5` (`reg[6]`) and `k = 21 boost(920->860) @ 703.0` (`reg[6]`) from **HARD FAIL -> DEFAULT PASS** (5.0x / 2.7x faster, 3.6x / 2.3x smaller certs on `reg[5]`), directly unclogging the universal `k = 20` (`> 2.0` nats) and `k = 21` (`> 2.25` nats) Boost choke points! | `0` violations (`max_ratio = 1.000000`) | `LonelyRunner/Sieve/Hkz3VoronoiN3.lean` (§2) | **STRONG GO (1-line table swap in `n2synth`)** |
| **(2a-tail) Exact 3-Step HKZ-3 `hkz3TailConstN3` & `hkz3AdjConstN3` (`L = 1..16`)** | `+3.1%` (`L = 4`) to `+19.2%` (`L = 16`) on `c_tail`; `+1.2%` to `+14.7%` on `c_adj` (within `0.002` of convex-opt optimum via 5-line AM-GM recurrence) | Stage-1 peak `0.00` nats (`-0.09` nats at `k = 18, W = [2.00, 2.05]`), because `lift_aniso1`/`lift_aniso2` bind at `a = j - 1, j - 2` (`L ∈ {1, 2, 3}`) | `0` violations (`min_margin = 0.000000`) | `LonelyRunner/Sieve/Hkz3VoronoiN3.lean` (§1) | **PROVED (Drop-in, low ROI solo)** |
| **(2b) Block-Anisotropic 2D-Voronoi (`voronoi2_aniso_block_bound`) & `Q_theta` Hybrid Potential** | Eliminates global `21/16` tax across non-anisotropic blocks; exact 2D Cauchy–Schwarz bound in `D_α` metric | Stage-1 `anisoFull` has `F_aniso > F_ign` at every `j = 2..m` (no non-anisotropic interior blocks); local adjacent-`top2` tax + Stage-2 `etaSq` penalty offset pooling gains for `k = 18..20` (`-0.66..-1.60` nats on `k = 21` at `theta = 0.20` before Stage-2 `etaSq = 25/27` tax) | `0` violations (`max_ratio = 0.973627`) | `LonelyRunner/Sieve/Hkz3VoronoiN3.lean` (§3) | **THEOREM PROVED; Stage-1 `Q_theta` NO-GO on `k = 18..20`** |
| **(2c) 3D-Block Voronoi (`A_3*`/BCC `φ_3`) on HKZ-3 Triples** | `φ_3(1, 1, 1) = 3 = φ_2(1, 1) + 1`, `φ_3(1, 3/4, 2/3) = 2 = dpVor2D`; `vor2dBlockConst(L) = L^L` already hits the AM-GM ceiling on HKZ-3 for `L = 1..11` | **`0.00` nats** over `2b` ceiling across all `k = 18..21` (`2c_ceil == 2b_ceil` identically to `0.00` nats) | N/A | N/A | **NO-GO (Provably 0.00 nats over 2b)** |

---

## 2. Exact `k = 18..21` Quantitative Waterfall

### 2.1 Stage-2 Boost Choke-Point A/B Test (`vor2dCert16` vs `vor2dCert16N3`, `L = 9..16`)

In `tools/n2synth/src/hw_rpp.rs:23-41`, `VOR2D_CERT16[9..16]` falls back to `HKZ3_CERT_NUM16[8..15]`, imposing a `2.92x` to `11.82x` penalty on `PoolMode::Vor2D` blocks of length `L = 9..16`. Because `k = 20` (`m = 13` at `r = 5`) and `k = 21` (`m = 14` at `r = 5`) Stage-2 Boost rounds use `PoolMode::Vor2D` with partial prefix lifts, this fallback was the exact cause of the `k = 20` and `k = 21` Boost failures:

| Benchmark Case | `VOR2D_CERT16` (Wave N2 Baseline) | `vor2dCert16N3` (Wave N3 Track #2) | Speedup / Size / Nat Impact |
|---|---|---|---|
| `k = 20`, `boost(745->710)` @ `B = 609.5`, `reg[5]` (`[1.12, 1.26]`) | `default failed` -> `ext+quarter` (4 ivs), `57.4s`, `2.68 MB` | **DEFAULT PASS** (1 iv), `11.4s`, `743 KB` | **5.0x faster, 3.6x smaller** |
| `k = 20`, `boost(745->710)` @ `B = 609.5`, `reg[6]` (`[1.26, 1.45]`) | **HARD FAIL** (`ERROR: Failed to close region`) | **DEFAULT PASS** (1 iv), `14.0s`, `743 KB` | **FAIL -> PASS (`> 2.0` nats unlocked)** |
| `k = 21`, `boost(920->860)` @ `B = 703.0`, `reg[5]` (`[1.12, 1.26]`) | `default failed` -> `ext` (2 ivs), `84.6s`, `1.59 MB` | **DEFAULT PASS** (1 iv), `31.4s`, `705 KB` | **2.7x faster, 2.3x smaller** |
| `k = 21`, `boost(920->860)` @ `B = 703.0`, `reg[6]` (`[1.26, 1.45]`) | **HARD FAIL** (`ERROR: Failed to close region`) | **DEFAULT PASS** (1 iv), `41.0s`, `1.42 MB` | **FAIL -> PASS (`> 2.25` nats unlocked)** |

### 2.2 `vor2dCert16N3` Table (`L = 9..16`) vs Old `VOR2D_CERT16`

| Block Length `L` | Old `VOR2D_CERT16[L]` (`HKZ-3` fallback) | New `vor2dCert16N3 L` (Pure-Kernel Proved) | Tightening Factor | Rational Intervals (`decide +kernel`) |
|---:|---:|---:|---:|---:|
| `9` | `1,852,559,191` | `635,000,000` | `2.92x` | `16` |
| `10` | `84,149,659,974` | `24,000,000,000` | `3.51x` | `13` |
| `11` | `4,746,203,859,144` | `1,120,000,000,000` | `4.24x` | `12` |
| `12` | `332,274,225,323,762` | `64,500,000,000,000` | `5.15x` | `11` |
| `13` | `28,875,843,235,296,767` | `4,580,000,000,000,000` | `6.30x` | `10` |
| `14` | `3,117,595,285,750,683,081` | `402,000,000,000,000,000` | `7.76x` | `11` |
| `15` | `418,587,598,521,110,169,008` | `43,800,000,000,000,000,000` | `9.56x` | `12` |
| `16` | `69,978,243,607,628,398,543,942` | `5,920,000,000,000,000,000,000` | `11.82x` | `12` |

### 2.3 Stage-1 `anisoFull` Waterfall (`k = 18..21`, `W ∈ [1.00, 3.05]`)

| `k` (`n`) | Binding Peak Cell & `W` | Baseline (`N2 HKZ-3`) | `2a` (`hkz3TailConstN3`) | `2b_ceil` (Ideal `Vor2D` on `F_aniso`) | `2c_ceil` (AM-GM `L^L` all `L`) |
|---|---|---:|---:|---:|---:|
| `18` (`17`) | `(r=5, a=9)`, `W=[1.50,1.55]` | `466.90` | `466.90` (`+0.00`) | `466.23` (`-0.67`) | `466.23` (`0.00` vs `2b`) |
| `19` (`18`) | `(r=6, a=9)`, `W=[1.25,1.30]` | `534.26` | `534.26` (`+0.00`) | `533.34` (`-0.92`) | `533.34` (`0.00` vs `2b`) |
| `20` (`19`) | `(r=6, a=9)`, `W=[1.25,1.30]` | `614.49` | `614.49` (`+0.00`) | `612.24` (`-2.25`) | `612.24` (`0.00` vs `2b`) |
| `21` (`20`) | `(r=6, a=9)`, `W=[1.00,1.05]` | `703.42` | `703.42` (`+0.00`) | `697.85` (`-5.57`) | `697.85` (`0.00` vs `2b`) |

*Key findings:*
- `HKZ3_CERT_NUM16[8..15]` is **already** the exact `hkz3BlockConst(L)` (relative slack `3.1e-4` to `7.9e-4`, `< 0.008` nats). The fallback was in `VOR2D_CERT16[9..16]`, not `HKZ3_CERT_NUM16`.
- `2c_ceil == 2b_ceil` to `0.00` nats across all `k = 18..21`, proving 3D-block Voronoi (`φ_3`) has zero net nat upside over 2D-block Voronoi (`φ_2`).

### 2.4 Exact 3-Step `hkz3TailConstN3` & `hkz3AdjConstN3` (`L = 1..16`)

| `L` | Old `hkz3TailConst` | New `hkz3TailConstN3` | Gain | Old `hkz3AdjConst` | New `hkz3AdjConstN3` | Gain |
|---:|---:|---:|---:|---:|---:|---:|
| `4` | `2.8125` | `2.8990` | `+3.08%` | `1.6071` | `1.6071` | `+0.00%` |
| `6` | `3.3320` | `3.6220` | `+8.70%` | `1.9040` | `1.9909` | `+4.56%` |
| `8` | `3.6243` | `4.0760` | `+12.46%` | `2.0710` | `2.2334` | `+7.84%` |
| `10` | `3.7887` | `4.3610` | `+15.11%` | `2.1649` | `2.3869` | `+10.25%` |
| `12` | `3.8811` | `4.5400` | `+16.98%` | `2.2178` | `2.4833` | `+11.97%` |
| `14` | `3.9331` | `4.6530` | `+18.30%` | `2.2475` | `2.5441` | `+13.20%` |
| `16` | `3.9624` | `4.7240` | `+19.22%` | `2.2642` | `2.5827` | `+14.07%` |

---

## 3. Adversarial Monte Carlo Soundness Audits (`ideas/n3_hkz3_voronoi/mc_audit_n3.rs`)

40,000 adversarial trials in Rust (targeting exact reversed `hkz3Seq`, `t_0 = t_1` `secantSum` maximizers, geometric `2^{-1/3}` decay, boundary `3/4` & `1/2` steps, and random Gauss-reduced 2D blocks with arbitrary 1D/2D subspaces):

- `[Audit 1] hkz3TailConstN3 (10,000 trials, L=2..16): viol=0, min_margin=-0.000000` (**PASS**)
- `[Audit 2] hkz3AdjConstN3  (10,000 trials, L=2..16): viol=0, min_margin=+0.000000` (**PASS**)
- `[Audit 3] vor2dCert16N3   (10,000 trials, L=1..16): viol=0, max_ratio=1.000000` (**PASS**)
- `[Audit 4] voronoi2_aniso_block_bound (10,000 trials): viol=0, max_ratio=0.973627` (**PASS**)

---

## 4. Pure-Kernel Lean 4 Theorems (`LonelyRunner/Sieve/Hkz3VoronoiN3.lean`)

Exported theorems ready for Phase B `n2synth` integration (1-line table swap `vor2dCert16 -> vor2dCert16N3` in `tools/n2synth/src/hw_rpp.rs` & `QuarticFlagDispatchExt.lean`):

1. `LonelyRunner.Hkz3VoronoiN3.hkz3_tail_sum_ge_n3` — 3-step HKZ-3 tail-sum lower bound for `hkz3TailConstN3` (`L ≥ 1`).
2. `LonelyRunner.Hkz3VoronoiN3.hkz3_adj_sum_ge_n3` — 3-step HKZ-3 adjacent-pair lower bound for `hkz3AdjConstN3` (`L ≥ 2`).
3. `LonelyRunner.Hkz3VoronoiN3.dpVor_pow_le_vor2dCert16N3` — single-block `2.92x..11.82x` tighter 2D-Voronoi + HKZ-3 bound for `L = 9..16`.
4. `LonelyRunner.Hkz3VoronoiN3.vor2d_single_block_bound_n3` — universal (`∀ L ≥ 1`) single-block bound against `vor2dBlockConstN3`.
5. `LonelyRunner.Hkz3VoronoiN3.prod_ge_of_dp_vor2d_n3` — universal (`∀ m > 0`) DP pooling soundness against `vor2dBlockConstN3`.
6. `LonelyRunner.Hkz3VoronoiN3.prod_ge_of_checkPoolVor2DNatN3` — pure-`ℕ` denominator-free verifier soundness (`1 ≤ m ≤ 16`) for `checkPoolVor2DNatN3` / `vor2dCert16N3`.
7. `LonelyRunner.Hkz3VoronoiN3.voronoi2_aniso_block_bound` — block-anisotropic 2D-Voronoi rounding bound in the `D_α`-deformed metric.

### Lean 4 Build & Axiom Verification

- **Build command**: `LEAN_NUM_THREADS=4 lake build LonelyRunner.Sieve.Hkz3VoronoiN3`
- **Result**: `Build completed successfully (18380 jobs).` — **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`**.
- **`#print axioms` output**:
  ```
  'LonelyRunner.Hkz3VoronoiN3.hkz3_tail_sum_ge_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.Hkz3VoronoiN3.hkz3_adj_sum_ge_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.Hkz3VoronoiN3.dpVor_pow_le_vor2dCert16N3' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.Hkz3VoronoiN3.vor2d_single_block_bound_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.Hkz3VoronoiN3.prod_ge_of_dp_vor2d_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.Hkz3VoronoiN3.prod_ge_of_checkPoolVor2DNatN3' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LonelyRunner.Hkz3VoronoiN3.voronoi2_aniso_block_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Strictly pure kernel**: `[propext, Classical.choice, Quot.sound]` only (`0` `sorryAx`, `0` `ofReduceBool`).
