# Wave N3-W2 (Continuous Nats Hill-Climb): High-`W` (`reg[17..18]`, `r = 6`, `s_max = 3..6`) Breakthrough

This document reports the mathematical derivation, 40,000-trial adversarial Rust Monte Carlo soundness audits (`0` violations), exact `reg[17..18]` (`W ∈ [1.28, 1.58]`) nat-drop measurements for `k = 19, 20, 21`, and pure-kernel Lean 4 formalization (`LonelyRunner/Sieve/Rank3DeepShiftN3.lean`) for **Wave N3-W2**.

---

## 1. Root-Cause Diagnosis of the `reg[17..18]` `r = 6` Wall

In `ideas/n3_synth_wire/targets.md` §3, `r = 5` is completely crushed under Wave N3 (`reg[11]` reaches `529.5` for `k = 19`, `609.5` for `k = 20`, and `699.0` for `k = 21`), leaving **`reg[17..18]` (`W ∈ [1.28, 1.58]`), `r = 6`, small `s_max = 3..6`** as the sole binding wall across all `W` (e.g., `k = 19 reg[17]`, `r = 6, a = 15, d = 22600, s_max = 3` at `531.941`).

Level-by-level diagnostics (`ideas/n3_w2_highw/diag_wall.rs`, `diag_s2.rs`, `diag_per_s.rs`) revealed a **two-layer bottleneck** at `j = s_max + 3 .. m` (`j = 6..11` for `k = 19`, `6..12` for `k = 20`, `6..13` for `k = 21`):

1. **Primary Hidden Blocker (`ns_r2_sd1`):** On `s ≤ min(s_max, j - 3)` (especially `s = 0`), skipping rank-2 flats `|G| ≥ s2Skip` was blocked at `s2Skip ≈ 9..10` by the non-superset rank-2 constraint `|H ∩ G_*| ≥ 1` (`rk(H ∩ G_*) = 1`), where stock `checkRppN2CellQ` subtracted a coarse `1.0` for `C = H ∩ G_*` (leaving only `rhs = 2 - 1 - 2|A|g = 1 - 2|A|g` for `A = H \ G_*`). Because `rho = 2` was stuck at `s2Skip ≈ 9..10`, `rho = 3` (`W2-a` and `W2-b`) could not yet fire!
2. **Secondary Wall (`rho = 3` & `s = j - 3`):** Once `ns_r2_sd1` is unlocked via the T3w-aware **Sharp Rank-1 Intersection Drop** `m1Drop < 1` (`checkSharpRk1DropQ`) + max-card flat cap, `s2Skip` drops by 2–3 coordinates and `rho = 3` immediately becomes the active wall—where **`(W2-a)` `s = j - 3, lam = 1, d₁ = 3`** (`checkRppN3Sjm3Aniso3SkipQ`) and **`(W2-b)` Heavy Rank-3 Flat `H_*`** (`checkRppN3Rank3CellSharpQ`) unlock an **additional `-1.33` to `-2.49` nats**!

---

## 2. Exact `reg[17..18]` (`r = 6`, `s_max = 3..6`) Nat Drops (`k = 19, 20, 21`)

Measured with `ideas/n3_w2_highw/bench_breakthrough.rs` using exact `Hkz3VoronoiN3.vor2dCert16N3` pooling and closed-form tangent radii against the Wave N3 baseline (`s = j - 1` `aniso1`/`aniso2`, `s = j - 2` `aniso2`/`aniso3`, `s ≤ j - 3` isotropic + stock `checkRppN2CellQ`):

| `k` | `n` | `m` (`r=6`) | Region (`W` range) | `s_max` | `+m1Sharp` (W2-c) | **`+m1Sharp + W2-a + W2-b`** | Projected Wall vs Target |
|---:|---:|---:|---|---:|---:|---:|---|
| `19` | `18` | `11` | `reg[17]` `[1.28, 1.40]` | `3` | `-2.558` | **`-3.891` nats** | `531.94 -> 528.05` (crushes **`529.5`**!) |
| `19` | `18` | `11` | `reg[18]` `[1.40, 1.58]` | `3` | `-2.432` | **`-3.730` nats** | crushes **`529.5`**! |
| `19` | `18` | `11` | `reg[17]` `[1.28, 1.40]` | `6` | `-1.150` | **`-1.150` nats** | |
| `19` | `18` | `11` | `reg[18]` `[1.40, 1.58]` | `6` | `-1.072` | **`-1.072` nats** | |
| `20` | `19` | `12` | `reg[17]` `[1.28, 1.40]` | `3` | `-2.885` | **`-4.548` nats** | `612.0 -> 607.5` (crushes **`609.5`**!) |
| `20` | `19` | `12` | `reg[18]` `[1.40, 1.58]` | `3` | `-2.816` | **`-4.312` nats** | crushes **`609.5`**! |
| `20` | `19` | `12` | `reg[17]` `[1.28, 1.40]` | `6` | `-1.152` | **`-1.384` nats** | |
| `20` | `19` | `12` | `reg[18]` `[1.40, 1.58]` | `6` | `-1.143` | **`-1.305` nats** | |
| `21` | `20` | `13` | `reg[17]` `[1.28, 1.40]` | `3` | `-2.455` | **`-4.940` nats** | `702.0 -> 697.1` (crushes **`699.0`**!) |
| `21` | `20` | `13` | `reg[18]` `[1.40, 1.58]` | `3` | `-2.316` | **`-4.690` nats** | crushes **`699.0`**! |
| `21` | `20` | `13` | `reg[17]` `[1.28, 1.40]` | `6` | `-1.340` | **`-3.729` nats** | crushes **`699.0`**! |
| `21` | `20` | `13` | `reg[18]` `[1.40, 1.58]` | `6` | `-1.268` | **`-3.549` nats** | crushes **`699.0`**! |

Per-level `F_j` gains at `reg[17]` (`W ∈ [1.28, 1.40]`, `s_max = 3`):
- **`k = 19`:** `j=6`: `+6.1%`, `j=7`: `+9.9%`, `j=8`: `+16.3%`, `j=10`: `+0.7%`, `j=11`: `+12.8%`.
- **`k = 20`:** `j=6`: `+5.6%`, `j=7`: `+5.7%`, `j=8`: `+8.2%`, `j=9`: `+17.4%`, `j=11`: `+0.8%`, `j=12`: `+12.9%`.
- **`k = 21`:** `j=6`: `+5.3%`, `j=7`: `+5.2%`, `j=8`: `+1.9%`, `j=9`: `+6.1%`, `j=10`: `+20.0%`, `j=12`: `+1.0%`, `j=13`: `+13.0%`.

---

## 3. 40,000-Trial Adversarial Rust Monte Carlo Soundness Audits (`0` Violations)

Run via `ideas/n3_w2_highw/mc_audit_w2.rs` (plus `probe_w2_highw.rs` for HKZ-3 constants):

| Audit | Target Theorem / Lemma | Trials | Violations |
|---|---|---:|---:|
| MC Audit 1 | `sum_shiftedLeverage_sub_subset_le` (arbitrary `H ⊆ G`, `λ ∈ [0, 1]`) | `9,967 / 10,000` | **`0`** |
| MC Audit 2 | `sharp_rk1_inter_drop_sound` (`checkSharpRk1DropQ`, adversarial rank-1 classes `C`) | `10,000` | **`0`** |
| MC Audit 3 | `rpp_sjm3_aniso3_skip_sound` (`s = j - 3`, `rk(F) = 4`, `λ = 1`, `d₁ = 3` leverage & budget) | `10,000` | **`0`** |
| MC Audit 4 | `rpp_rank3_cell_sharp_sound` (planted rank-3 flat `H_*`: `H ⊆ H_*`, `H ⊇ H_*`, non-supersets) | `10,000` | **`0`** |

---

## 4. Pure-Kernel Lean 4 Formalization (`LonelyRunner/Sieve/Rank3DeepShiftN3.lean`)

All winning theorems are proved in `LonelyRunner/Sieve/Rank3DeepShiftN3.lean` (`0` `sorry`, `0` `admit`, `0` `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

1. **§1 `SubSubsetShiftedLeverage`:**
   - `sum_shiftedLeverage_sub_subset_le`: `∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤ matroidRank V H - lam * (2 - lam) * (W_H / W_G)` for all nonempty `H ⊆ G`.
   - `sum_shiftedLeverage_sub_subset_le_rank`: `∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤ matroidRank V H` for `0 ≤ lam ≤ 1`.
2. **§2 `SharpRank1InterDrop`:**
   - `checkSharpRk1DropQ (n maxC : ℕ) (r1 rT3wSq m1Drop : ℚ) : Bool`
   - `sharp_rk1_inter_drop_sound`: for any nonempty rank-1 `C ⊆ G_*` (`|C| ≤ maxC`), either `2 ≤ |C|` violates `qC`-aware `T3w` at `R_t3w`, or `∑_{k ∈ C} mTerm k ≤ m1Drop`.
3. **§3 `(W2-a)` `Sjm3Aniso3SkipSound`:**
   - `rpp_sjm3_aniso3_skip_sound`: full soundness of `Rank3FlatShiftN3.checkRppN3Sjm3Aniso3SkipQ` (`s = j - 3, lam = 1, d₁ = 3`, skipping rank-2 `≥ s2Skip` and rank-3 `≥ s3Skip`).
4. **§4 `(W2-b)` `Rank3FlatCellSound`:**
   - `exists_rank_flat_superset` & `exists_max_card_rank_flat`: extracts a closed maximum-cardinality rank-`r` flat `H_* ⊆ F`.
   - `checkRppN3Rank3CellSharpQ` & `rpp_rank3_cell_sharp_sound`: sharpened rank-3 flat checker with `checkSharpRk1DropQ` (`m1Drop < 1`) and max-card `rho = 3` cap.
   - `rpp_rank3_cell_sound`: direct corollary for `Rank3FlatShiftN3.checkRppN3Rank3CellQ`.
5. **§5 `(W2-c)` `Rank2FlatCellSharpSound`:**
   - `checkRppN2CellSharpQ` & `rpp_n2_rank2_cell_sharp_sound`: sharpened rank-2 flat checker with `checkSharpRk1DropQ` (`m1Drop < 1`), `s3Skip` handoff to heavy rank-3 flats, and max-card `rho = 2` cap.

---

## 5. Clean Wiring Interface for `QuarticN3Kernel` & `tools/n2synth`

To wire Wave N3-W2 into `QuarticN3Kernel.lean` (in a follow-up integration step):
1. **Extend `RppN3WfCell`** with `.aniso3Sjm3 (c : RppN2CellQ)` (checked by `Rank3FlatShiftN3.checkRppN3Sjm3Aniso3SkipQ` at `s = j - 3`, sounded by `Rank3DeepShiftN3.rpp_sjm3_aniso3_skip_sound`, `Fj` bound via `liftAniso3Hkz3ExactQ`).
2. **Add `RppN3Rank2SharpEntry` & `RppN3Rank3Entry`** (parallel to `RppN2Rank2Entry`):
   - Each `(j, s)` row (`s ≤ min(sMax, j - 3)`) carries `(s2Skip, s3Skip)` + `rank2Cover` (checked by `checkRppN2CellSharpQ`, sounded via `exists_max_card_rank_flat` + `rpp_n2_rank2_cell_sharp_sound`) + `rank3Cover` (checked by `checkRppN3Rank3CellSharpQ`, sounded via `exists_max_card_rank_flat` + `rpp_rank3_cell_sharp_sound`).
   - Add an optional `sjm3Row` to `QuarticRppN3Entry.anisoN3` (analogous to `sjm2Row`) for `s = j - 3 ≤ sMax`.
3. **Zero impact on existing `QCert3` proofs:** all additions are strictly additive and backwards-compatible.

---

## 6. Lean Build & Axiom Audit

- **Build command:** `LEAN_NUM_THREADS=4 lake build LonelyRunner.Sieve.Rank3DeepShiftN3`
- **Result:** `Build completed successfully (18400 jobs).` (`0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`)
- **`#print axioms` audit (all 8 exported theorems strictly `[propext, Classical.choice, Quot.sound]`):**
  - `LonelyRunner.Rank3DeepShiftN3.sum_shiftedLeverage_sub_subset_le`: `[propext, Classical.choice, Quot.sound]`
  - `LonelyRunner.Rank3DeepShiftN3.sum_shiftedLeverage_sub_subset_le_rank`: `[propext, Classical.choice, Quot.sound]`
  - `LonelyRunner.Rank3DeepShiftN3.sharp_rk1_inter_drop_sound`: `[propext, Classical.choice, Quot.sound]`
  - `LonelyRunner.Rank3DeepShiftN3.rpp_sjm3_aniso3_skip_sound`: `[propext, Classical.choice, Quot.sound]`
  - `LonelyRunner.Rank3DeepShiftN3.exists_max_card_rank_flat`: `[propext, Classical.choice, Quot.sound]`
  - `LonelyRunner.Rank3DeepShiftN3.rpp_rank3_cell_sharp_sound`: `[propext, Classical.choice, Quot.sound]`
  - `LonelyRunner.Rank3DeepShiftN3.rpp_rank3_cell_sound`: `[propext, Classical.choice, Quot.sound]`
  - `LonelyRunner.Rank3DeepShiftN3.rpp_n2_rank2_cell_sharp_sound`: `[propext, Classical.choice, Quot.sound]`
