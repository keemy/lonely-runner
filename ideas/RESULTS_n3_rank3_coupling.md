# Wave N3 Track #3: Rank-3 Submodular Flat Shift & Multi-Level Prefix Coupling

## 1. Executive Summary

Track #3 delivers **two** verified, pure-kernel analytic improvements to the Wave N2 R++ / HKZ-3 pipeline (`LonelyRunner/Sieve/QuarticN2Kernel.lean`), both backed by **10,000-trial adversarial Monte Carlo audits (0 violations)** and **complete pure-kernel Lean 4 proofs** in `LonelyRunner/Sieve/Rank3FlatShiftN3.lean` (`0` `sorry`, `0` `admit`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

| Sub-Track | Mechanism | `k = 18` (`r=5`) | `k = 19` (`r=5`) | `k = 20` (`r=5`) | `k = 21` (`r=5`) |
|---|---|---|---|---|---|
| **(3a)** `s = j - 2, λ = 0` (`d₁ = 3`) + `liftAniso3Hkz3ExactQ` | Eliminates `1 / W_F` blowup at `s = j - 2` (`W_F → 0`) via 3D anisotropic deformation `E₁(F, 0)` + exact 3-coordinate HKZ-3 lift | **`-3.38` to `-5.68` nats** (`-4.40` @ `[1.00,1.025]`) | **`-3.78` to `-7.63` nats** (`-4.92` @ `[1.00,1.025]`) | **`-4.33` to `-9.66` nats** (`-5.96` @ `[1.00,1.025]`) | **`-7.33` to `-11.93` nats** (`-7.63` @ `[1.00,1.025]`) |
| **(3b)** Multi-level prefix coupling (`j = 1 -> 2 -> 3 -> 4`) | Couples `q_m = ∑_{i < m} p_i` via `4 ‖P_{E₁}(∑_{i<m} c_i g_i)‖² ≤ q_m S_m` to lift early floors `F_2` (`+23%..+25%`), `F_3` (`+4%..+5.3%`), `F_4` (`+0.5%..+0.9%`) | **`-0.29` to `-1.73` nats** (`-0.29` @ `[1.00,1.025]`) | **`-0.80` to `-1.74` nats** (`-0.90` @ `[1.00,1.025]`) | **`-1.21` to `-1.95` nats** (`-1.76` @ `[1.00,1.025]`) | **`-1.97` to `-2.44` nats** (`-2.22` @ `[1.00,1.025]`) |
| **Combined `(3a) + (3b)`** | Full Stage-1 R++ / HKZ-3 pooling drop (`ΔB = -½ n Δ(log P_last)`) | **`-3.60` to `-7.40` nats** (`-4.65` @ `[1.00,1.025]`) | **`-4.58` to `-9.36` nats** (`-5.83` @ `[1.00,1.025]`) | **`-5.54` to `-11.40` nats** (`-7.30` @ `[1.00,1.025]`) | **`-8.36` to `-13.66` nats** (`-9.05` @ `[1.00,1.025]`) |

### Key Analytic Finding (Why `(3a)` Wins `-4.4` to `-11.9` Nats Immediately)
In Wave N2 (`QuarticN2Kernel.lean`), `s = j - 1` (`rk(F) = 2`) had BOTH `λ = 1` (`aniso1`, `d₁ = 1`) and `λ = 0` (`aniso2`, `d₁ = 2`), so small `W_F → 0` was completely eliminated. However, **`s = j - 2` (`rk(F) = 3`) only had `λ = 1` (`aniso2`, `d₁ = 2`)** — forcing a fallback to isotropic `λ = 0` whenever `W_F → 0` (which occurs for all `j ≥ 8`, where `s = j - 2 > 4` has no `tailGe` floor).
Adding **`checkRppN3Sjm2Aniso3SkipQ`** (`s = j - 2`, `λ = 0`, `dim E₁(F, 0) ≤ 3`, lifted via **`liftAniso3Hkz3ExactQ`**) removes this bottleneck with a single `W_F`-free cell, lifting `F_9..F_14` by `+3.3%..+10.5%` and delivering **`-4.4` to `-11.9` nats** across `k = 18..21`.

---

## 2. Exact `k = 18..21` Stage-1 Nat Waterfall

Benchmarked with `ideas/n3_rank3/probe_n3_rank3.rs` (exact 30-tangent quartic `speedWeightQuartic` / `rppWQuartic` and exact HKZ-3 PAV pooling matching `tools/n2synth/src/hw_rpp.rs`, dominant bottleneck rank `r = 5`, `m = n - 6`):

### `k = 18` (`n = 17, r = 5, m = 11`)
| `W`-region | `ΔB(+3a)` | `ΔB(+3b, j≤2)` | `ΔB(+3b, j≤3)` | `ΔB(+3b, j≤4)` | `ΔB(3a + 3b)` |
|---|---:|---:|---:|---:|---:|
| `[0.500, 0.540]` | `-4.818` | `-0.000` | `-0.000` | `-0.000` | **`-4.818`** |
| `[0.800, 0.840]` | `-3.378` | `-0.272` | `-0.272` | `-0.272` | **`-3.599`** |
| `[0.975, 1.000]` | `-4.313` | `-0.293` | `-0.293` | `-0.293` | **`-4.559`** |
| `[1.000, 1.025]` | `-4.402` | `-0.289` | `-0.289` | `-0.289` | **`-4.647`** |
| `[1.150, 1.280]` | `-5.118` | `-1.243` | `-1.243` | `-1.243` | **`-6.295`** |
| `[2.100, 2.550]` | `-5.679` | `-1.492` | `-1.725` | `-1.725` | **`-7.404`** |

### `k = 19` (`n = 18, r = 5, m = 12`)
| `W`-region | `ΔB(+3a)` | `ΔB(+3b, j≤2)` | `ΔB(+3b, j≤3)` | `ΔB(+3b, j≤4)` | `ΔB(3a + 3b)` |
|---|---:|---:|---:|---:|---:|
| `[0.500, 0.540]` | `-5.783` | `-0.035` | `-0.035` | `-0.035` | **`-5.819`** |
| `[0.800, 0.840]` | `-3.778` | `-0.798` | `-0.798` | `-0.798` | **`-4.575`** |
| `[0.975, 1.000]` | `-4.782` | `-0.892` | `-0.892` | `-0.892` | **`-5.673`** |
| `[1.000, 1.025]` | `-4.924` | `-0.903` | `-0.903` | `-0.903` | **`-5.826`** |
| `[1.150, 1.280]` | `-5.728` | `-1.004` | `-1.004` | `-1.004` | **`-6.732`** |
| `[2.100, 2.550]` | `-7.626` | `-1.485` | `-1.737` | `-1.737` | **`-9.363`** |

### `k = 20` (`n = 19, r = 5, m = 13`)
| `W`-region | `ΔB(+3a)` | `ΔB(+3b, j≤2)` | `ΔB(+3b, j≤3)` | `ΔB(+3b, j≤4)` | `ΔB(3a + 3b)` |
|---|---:|---:|---:|---:|---:|
| `[0.500, 0.540]` | `-6.333` | `-0.062` | `-0.062` | `-0.062` | **`-6.392`** |
| `[0.800, 0.840]` | `-4.327` | `-1.212` | `-1.212` | `-1.212` | **`-5.539`** |
| `[0.975, 1.000]` | `-5.774` | `-1.737` | `-1.737` | `-1.737` | **`-7.096`** |
| `[1.000, 1.025]` | `-5.963` | `-1.760` | `-1.760` | `-1.760` | **`-7.301`** |
| `[1.150, 1.280]` | `-7.174` | `-1.950` | `-1.950` | `-1.950` | **`-8.649`** |
| `[2.100, 2.550]` | `-9.661` | `-1.481` | `-1.738` | `-1.738` | **`-11.399`** |

### `k = 21` (`n = 20, r = 5, m = 14`)
| `W`-region | `ΔB(+3a)` | `ΔB(+3b, j≤2)` | `ΔB(+3b, j≤3)` | `ΔB(+3b, j≤4)` | `ΔB(3a + 3b)` |
|---|---:|---:|---:|---:|---:|
| `[0.500, 0.540]` | `-8.299` | `-0.094` | `-0.094` | `-0.094` | **`-8.363`** |
| `[0.800, 0.840]` | `-7.326` | `-1.970` | `-1.970` | `-1.970` | **`-8.522`** |
| `[0.975, 1.000]` | `-7.493` | `-2.191` | `-2.191` | `-2.191` | **`-8.889`** |
| `[1.000, 1.025]` | `-7.628` | `-2.219` | `-2.219` | `-2.219` | **`-9.051`** |
| `[1.150, 1.280]` | `-9.020` | `-2.346` | `-2.346` | `-2.346` | **`-10.578`** |
| `[2.100, 2.550]` | `-11.927` | `-2.436` | `-2.436` | `-2.436` | **`-13.662`** |

Per-level `F_j` lifts at `[1.000, 1.025]` for `k = 21`:
- Early prefix coupling (`3b`): `j=2` `+24.7%` (`0.00139 -> 0.00173`), `j=3` `+5.3%` (`0.00395 -> 0.00416`), `j=4` `+0.9%` (`0.00684 -> 0.00690`).
- 3D anisotropic `s = j - 2, λ = 0` (`3a`): `j=10` `+3.3%`, `j=11` `+4.2%`, `j=12` `+5.3%`, `j=13` `+8.6%`, `j=14` `+4.7%`.

---

## 3. Adversarial Monte Carlo Soundness Audits (60,000 Trials, 0 Violations)

Executed in compiled Rust (`ideas/n3_rank3/probe_n3_rank3.rs`):

| Audit | Theorem / Inequality Audited | Trials | Violations | Min Rel Slack |
|---|---|---:|---:|---:|
| Audit 1 | `hkz3_adj3_sum_ge`: `c_adj3(L) * (t_0 + t_1 + t_2) ≤ S_L` | 10,000 | **0** | `0.000000e0` |
| Audit 2 | `lift_aniso3_hkz3_exact`: `liftAniso3Hkz3ExactQ ≤ S_j` (`∑ p_i ≤ 3`) | 10,000 | **0** | `-1.60e-16` (f64 ulp) |
| Audit 3 | `babai_prefix_proj_bound`: `4 ‖P_{E₁}(∑_{i<m} c_i g_i)‖² ≤ q_m S_m` | 10,000 | **0** | `+5.522e-4` |
| Audit 4 | `lift_coupled_d1_hkz3`: general `j = 2..4`, `d₁ = 1` coupled lift | 10,000 | **0** | `≥ 0` |
| Audit 5 | `lift_j3_d2_hkz3_coupled`: `j = 3`, `d₁ = 2` coupled lift | 10,000 | **0** | `≥ 0` |
| Audit 6 | `non_superset_rank3_flat_card_submodular`: exact mod-`10⁹+7` subspaces | 10,000 (5,330 valid) | **0** | exact |

---

## 4. Pure-Kernel Lean 4 Module & Axiom Audit

Module: `LonelyRunner/Sieve/Rank3FlatShiftN3.lean`
- Build command: `LEAN_NUM_THREADS=4 lake build LonelyRunner.Sieve.Rank3FlatShiftN3`
- Result: **`Build completed successfully (18398 jobs).`** (`0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`).
- `#print axioms` output: every exported theorem depends **strictly** on `[propext, Classical.choice, Quot.sound]`:
  1. `LonelyRunner.Rank3FlatShiftN3.rank3_flat_sum_card_le_submodular`
  2. `LonelyRunner.Rank3FlatShiftN3.unique_rank3_flat_submodular`
  3. `LonelyRunner.Rank3FlatShiftN3.non_superset_rank3_flat_card_submodular`
  4. `LonelyRunner.Rank3FlatShiftN3.sum_mul_le_exists_top3_dim3`
  5. `LonelyRunner.Rank3FlatShiftN3.hkz3_adj3_sum_ge`
  6. `LonelyRunner.Rank3FlatShiftN3.lift_aniso3_hkz3_exact_sound`
  7. `LonelyRunner.Rank3FlatShiftN3.rpp_sjm2_aniso3_skip_sound`
  8. `LonelyRunner.Rank3FlatShiftN3.babai_prefix_proj_bound`
  9. `LonelyRunner.Rank3FlatShiftN3.lift_coupled_d1_hkz3_sound`
  10. `LonelyRunner.Rank3FlatShiftN3.lift_j3_d2_hkz3_coupled_sound`

---

## 5. Phase B `n2synth` Integration Guide

1. **Highest-ROI immediate wire (`-4.4` to `-11.9` nats):**
   - Add `RppN2WfCell.aniso3 (c : RppN2CellQ)` to `QuarticN2Kernel` / `n2synth` for `s = j - 2` (`λ = 0`), checked by `Rank3FlatShiftN3.checkRppN3Sjm2Aniso3SkipQ` and lifted by `Rank3FlatShiftN3.liftAniso3Hkz3ExactQ` (soundness: `rpp_sjm2_aniso3_skip_sound`).
   - Exact rational constants: `hkz3Adj3Const(3) = 1`, `hkz3Adj3Const(L) = 1 + (1/4) * (hkz3TailConst(L - 2) - 1)` (`L ≥ 4`).
2. **Second wire (`-0.9` to `-2.4` nats):**
   - Wire `QuarticN2Kernel.checkLiftJ2Hkz3CoupledQ` at `j = 2` (already in `QuarticN2Kernel.lean`!) and `Rank3FlatShiftN3.checkLiftCoupledD1Hkz3Q` / `checkLiftJ3D2CoupledQ` at `j = 3, 4` on the `s = j - 1` `aniso1` (`λ = 1`) and `aniso2` (`λ = 0`) cells.
3. **Optional future wire (for deeper `j - s ≥ 5` if needed after `s = j - 2, λ = 0`):**
   - `checkRppN3Sjm3Aniso3SkipQ` (`s = j - 3, λ = 1, d₁ = 3`) and `checkRppN3Rank3CellQ` (heavy rank-3 flat `H_*` with `non_superset_rank3_flat_card_submodular`).
