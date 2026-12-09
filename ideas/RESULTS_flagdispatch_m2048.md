# `FlagDispatch` Dyadic `M = 2048` Upgrade & Unconditional `k = 14..21` `WCerts` Results

## 1. Summary

Upgraded `LonelyRunner.FlagDispatch` with a coarse-to-fine dyadic pure-`ℕ` rational-radius checker (`checkRatCapsNatDyadic` / `rppAllOKWRat_of_checkRatCapsNatDyadic`) backed by an additive bridge lemma `RppWSlice.lhsCoeff_mul_phiUpWQ_le_of_checkPhiBlockDyadic`, preserving the existing `checkRatCapsNat` for backwards compatibility with `TwelveWCerts`, `ThirteenWCerts`, and `MultiRankWTest`.

Key engineering improvements:
1. **`O(1)` fast-path + `O(log M)` dyadic subdivision (`withinRppWRatNatDyadic`):** checks the coarse `2 * k * min ρ j` bound first, then delegates to `RppWSlice.checkPhiBlockDyadic` (fuel `16`, supporting `M ≤ 65536`), cutting `M = 2048` `decide +kernel` runtime to ~1.3s user time (`~100×` faster than linear `rppRadWNat` scanning).
2. **Eliminated redundant `s`-loop interior checks (`checkRatCapAtJNatDyadic`):** since `Finset.Icc 2 (j - s + 1) ⊆ Finset.Icc 2 (j + 1)` for all `0 ≤ s < j`, interior `(ρ, k)` pairs are verified once for `ρ ∈ [2, j + 1]` instead of `j` times, plus each edge `(n - s, j - s + 1)` for `s < j`.
3. **Emitter upgrade (`scripts/emit_multirank_w_certs.py`):**
   - Defaults to `M = 2048` with `checkRatCapsNatDyadic` / `rppAllOKWRat_of_checkRatCapsNatDyadic`.
   - Fast floating-point cap bracketing (`rpp_rad_w_float`) followed by exact bit-for-bit dyadic integer verification (`check_rat_caps_nat`).
   - Sliding `w_cut` support in Stage C (`mixed_2iv`) of `build_bootstrap_ladder`.
   - Tightened `B_tgt` across all 17 `(k, Track)` certificates for `k = 14..21` to within `~0.5–1.5` nats of the exact `M = 2048` `∀ s < j` full-cap floor.

All Lean proofs use strictly standard axioms `[propext, Classical.choice, Quot.sound]`, `0` errors, `0` warnings, `0` `sorry`, and `0` `native_decide`.

---

## 2. Exact `M = 128` vs `M = 2048` Full-Cap Floors (`∀ s < j`, `SchurShapeWCerts*` Grid)

| `k` (`n`) | Track `P` (`M = 128`) | Track `P` (`M = 2048`) | `Δ P` | Track `G` (`M = 128`) | Track `G` (`M = 2048`) | `Δ G` |
|---:|---:|---:|---:|---:|---:|---:|
| `14` (`13`) | `276.207` | `275.916` | `-0.291` | `274.974` | `274.694` | `-0.280` |
| `15` (`14`) | `330.769` | `330.250` | `-0.519` | `329.188` | `328.784` | `-0.403` |
| `16` (`15`) | `390.102` | `389.695` | `-0.407` | `387.232` | `386.667` | `-0.565` |
| `17` (`16`) | `458.764` | `458.420` | `-0.344` | `455.484` | `455.431` | `-0.053` |
| `18` (`17`) | `535.807` | `535.319` | `-0.488` | `527.039` | `526.312` | `-0.726` |
| `19` (`18`) | `621.841` | `621.239` | `-0.602` | `612.142` | `611.442` | `-0.700` |
| `20` (`19`) | `713.270` | `712.584` | `-0.686` | `705.448` | `704.631` | `-0.817` |
| `21` (`20`) | `817.524` | `816.604` | `-0.920` | `806.924` | `806.083` | `-0.841` |

---

## 3. Before vs After Unconditional `WCerts` (`k = 14..21`, Zero `hcell₁`/`hcell₂`/`hcoloop`) vs `StagedCellsW*`

| `k` (`n`) | Track | Before (`M = 128`) `B_tgt` (`max_B`, iv, primes) | After (`M = 2048`) `B_tgt` (`max_B`, iv, primes) | `Δ B_tgt` | `StagedCellsW*` (`s=0`-only, `baseLcm`) | Remaining Gap (`max_B - StagedCellsW`) |
|---:|---|---:|---:|---:|---:|---:|
| `14` (`13`) | `P` | `283.76` (`282.465`, 2 iv, 49p `[131..421]`) | **`276.50`** (`276.445`, 10 iv, 49p `[131..421]`) | **`-7.26`** | `274.5307` | `+1.91` (`79%` closed) |
| `14` (`13`) | `G` | `277.71` (`277.220`, 4 iv, 48p `[131..419]`) | **`275.50`** (`275.155`, 9 iv, 48p `[131..419]`) | **`-2.21`** | `274.5307` | `+0.62` (`80%` closed) |
| `15` (`14`) | `P` | `339.50` (`338.915`, 2 iv, 56p `[191..547]`) | **`331.00`** (`330.950`, 10 iv, 56p `[191..547]`) | **`-8.50`** | `333.0436` | **`-2.09`** (beats `StagedCellsWLow`!) |
| `15` (`14`) | `G` | `333.20` (`333.125`, 3 iv, 55p `[191..541]`) | **`329.50`** (`329.425`, 9 iv, 55p `[191..541]`) | **`-3.70`** | `326.4737` | `+2.95` (`56%` closed) |
| `16` (`15`) | `P` | `396.24` (`395.720`, 3 iv, 65p `[191..593]`) | **`390.50`** (`390.340`, 10 iv, 65p `[191..593]`) | **`-5.74`** | `386.2614` | `+4.08` (`57%` closed) |
| `16` (`15`) | `G` | `395.06` (`394.225`, 2 iv, 65p `[181..587]`) | **`387.50`** (`387.460`, 8 iv, 65p `[181..587]`) | **`-7.56`** | `375.3093` | `+12.15` (`36%` closed) |
| `17` (`16`) | `P` | `472.16` (`471.400`, 1 iv, 87p `[19..547]`) | **`459.50`** (`459.370`, 9 iv, 87p `[19..547]`) | **`-12.66`** | `446.8025` | `+12.57` (`49%` closed) |
| `17` (`16`) | `G` | `460.00` (`458.650`, 1 iv, 85p `[19..509]`) | **`456.50`** (`456.105`, 2 iv, 85p `[19..509]`) | **`-3.50`** | `441.1670` | `+14.94` (`15%` closed) |
| `18` (`17`) | `P` | `555.08` (`552.435`, 1 iv, 100p `[19..617]`) | **`536.50`** (`536.385`, 10 iv, 100p `[19..617]`) | **`-18.58`** | `522.7510` | `+13.63` (`54%` closed) |
| `18` (`17`) | `G` | `534.51` (`532.840`, 3 iv, 97p `[19..593]`) | **`527.50`** (`527.445`, 8 iv, **96p `[19..587]`**, drops `593`) | **`-7.01`** | `512.3971` | `+15.05` (`26%` closed) |
| `19` (`18`) | `P` | `646.97` (`646.440`, 1 iv, 113p `[29..677]`) | **`622.50`** (`621.920`, 11 iv, 113p `[29..677]`) | **`-24.47`** | `607.7126` | `+14.21` (`63%` closed) |
| `19` (`18`) | `G (SetI)` | `619.11` (`618.965`, 3 iv, 109p `[23..659]`) | **`612.50`** (`612.400`, 10 iv, 109p `[23..659]`) | **`-6.61`** | `599.4480` | `+12.95` (`34%` closed) |
| `19` (`18`) | `G (SetII)` | `619.14` (`618.965`, 3 iv, 109p `[23..661]`) | **`612.50`** (`612.400`, 10 iv, 109p `[23..661]`) | **`-6.64`** | `592.8470` | `+19.55` (`25%` closed) |
| `20` (`19`) | `P` | `742.46` (`739.105`, 1 iv, 128p `[23..797]`) | **`714.00`** (`713.825`, 11 iv, 128p `[23..797]`) | **`-28.46`** | `706.0742` | `+7.75` (`77%` closed) |
| `20` (`19`) | `G` | `715.98` (`715.590`, 3 iv, 124p `[23..769]`) | **`706.00`** (`705.660`, 8 iv, 124p `[23..769]`) | **`-9.98`** | `680.9709` | `+24.69` (`29%` closed) |
| `21` (`20`) | `P` | `850.12` (`850.050`, 1 iv, 144p `[23..919]`) | **`818.00`** (`817.655`, 12 iv, 144p `[23..919]`) | **`-32.12`** | `815.2810` | `+2.37` (`93%` closed) |
| `21` (`20`) | `G` | `822.95` (`821.770`, 2 iv, 140p `[23..881]`) | **`808.00`** (`807.990`, 8 iv, 140p `[23..881]`) | **`-14.95`** | `780.7272` | `+27.26` (`34%` closed) |

### Structural Diagnosis of Remaining Gap & Prime Counts
- **Why `B_tgt` dropped by `-2.21` to `-32.12` nats while prime counts stayed fixed except `k = 18 G` (`97p → 96p`, dropping `593`):**
  - The unconditional `WIntervalChainRat` certificates are now within `~0.4–1.5` nats of the exact `M = 2048` `∀ s < j` full-cap floor across ALL `k = 14..21`.
  - Dropping top primes further is blocked by the low-rank PDD bootstrap cliff (`r = 3` for `n = 13, 14`, `r = 4` for Track `P` `n = 15..20`, `r = 5` for Track `G` `n = 18..20`), where `B_prior - ln(D · N_Q)` must stay below the cliff threshold for the first PDD step to fire.
  - The remaining gap to `StagedCellsW*` (`s = 0`-only) is strictly the `∀ s < j` vs `s = 0`-only cap difference (`k = 14 G`: only `+0.62` nats; `k = 15 P`: unconditional `M = 2048` beats `StagedCellsWLow` by `-2.09` nats; `k = 21 P`: only `+2.37` nats).

---

## 4. Verification

- Targeted `lake build` (`0` errors, `0` warnings):
  - `LonelyRunner.Sieve.RppWSlice`
  - `LonelyRunner.Sieve.FlagDispatch`
  - `LonelyRunner.Sieve.FourteenWCerts`, `FifteenWCerts`, `SixteenWCerts`, `SeventeenWCerts`, `EighteenWCerts`, `NineteenWCerts`, `TwentyWCerts`, `TwentyOneWCerts`
  - `LonelyRunner.FourteenRunnersW`, `FifteenRunnersW`, `SixteenRunnersW`
- `#print axioms` verified strictly `[propext, Classical.choice, Quot.sound]` on `FlagDispatch.rppAllOKWRat_of_checkRatCapsNatDyadic` and all pure-kernel `posInt_*_multirank_W_{P,G}_of_primeDivs` / `log_speedProd_lt_*_multirank_W` theorems.
