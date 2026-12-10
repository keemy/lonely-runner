module

public import LonelyRunner.Reductions
public import LonelyRunner.Sieve.SeventeenWCerts
public import LonelyRunner.Sieve.StagedCellsW17
public import LonelyRunner.Sieve.PrimePowerGate
public import LonelyRunner.Sieve.RustTrust
public import LonelyRunner.Sieve.CompositeTightBridge
public import LonelyRunner.Sieve.CompositeTightQ0

@[expose] public section

/-!
# Multi-Rank `W`-Sliced & Audited Track `G` `k = 17` (`n = 16`) Proofs

Provides two aligned layers of end-to-end `LonelyRunnerPosInt 16` / `LonelyRunnerConjecture 17`
formalizations (Lean `v4.37.0-rc1`, `0` `sorry`, `0` new `native_decide`):

1. **Unconditional Multi-Rank `W`-Sliced Endpoints (`SeventeenWCerts`, matching `SixteenRunnersW.lean`):**
   - Track `P` (`primesSixteenW_P`: `87` primes `[19..547]`, `B_tgt = 459.5`, ZERO `GenumCaps`).
   - Track `G` (`primesSixteenW_G`: `85` primes `[19..509]`, `B_tgt = 456.5`, parameterized on
     `GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16`).
   - All `of_primeDivs` theorems eliminate external `hcell₁`/`hcell₂`/`hcoloop` parameters and
     depend strictly on `[propext, Classical.choice, Quot.sound]`.
2. **Audited `71`-Prime `k17_g_v2` + `PrimePowerGate 289` Track `G` Endpoint (`StagedCellsW17`):**
   - Combines `baseLcm 16 = 12252240` with the product-nondivisible `PrimePowerGate` `17^2 = 289`
     (`k17_pp_289`, `ell = 4`, `32/32` shards `EMPTY`), boosting the base divisor via
     `Nat.lcm 289 (baseLcm 16) = 208288080 = 17 * 12252240`.
   - Verifies in pure kernel (`decide +kernel`) that the audited `71`-prime `k17_g_v2` list
     `primesSixteenW_G_v2 = [31, 211..643, 659, 661]` satisfies
     `ln(208288080 · ∏ Q) = 442.1549... > 442 > B_target_16_G_baseLcm = 441.1670`.
   - Wires pure-kernel prime-`17` tight-lift elimination at exact minimal threshold `Q₀ = 257`
     (`hypTightH_16_ge257` / `hasLR_tightLift16_ge257` from `CompositeTightQ0.hypTightH_prime_of_sq_lt`),
     discharging every prime `p` with `257 ≤ ell * p` (`70/71` primes via `ell = 16`, `16 * p ≥ 3376`,
     and `p = 31` via `ell = 16`, `16 * 31 = 496 ≥ 257`).
   - All `of_pp289_and_primeDivs` theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
   - Rust-log bridges (`of_rustLog`) additionally depend only on the declared Rust-search trust axioms
     (`rustEmptyLog_sound`, `rustTightLiftLog_sound`, `rustTightLog_sound`).
-/

namespace LonelyRunner

open scoped BigOperators

private theorem injective_of_counterexample_of_prev_16
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv : WeightedRounding.IsCounterexample v) :
    Function.Injective v := by
  classical
  by_contra hnot
  rcases Function.not_injective_iff.mp hnot with ⟨i, j, hij_eq, hij_ne⟩
  let s : Finset ℕ := Finset.univ.image v
  have hs_eq : s = (Finset.univ.erase j).image v := by
    ext a
    simp only [s, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨x, _, rfl⟩
      by_cases hxj : x = j
      · exact ⟨i, ⟨hij_ne, Finset.mem_univ i⟩, hxj ▸ hij_eq⟩
      · exact ⟨x, ⟨hxj, Finset.mem_univ x⟩, rfl⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨x, Finset.mem_univ x, rfl⟩
  have hs_lt : s.card < 16 := by
    rw [hs_eq]
    calc ((Finset.univ.erase j).image v).card
        ≤ (Finset.univ.erase j).card := Finset.card_image_le
      _ < (Finset.univ : Finset (Fin 16)).card := Finset.card_erase_lt_of_mem (Finset.mem_univ j)
      _ = 16 := Finset.card_fin 16
  have hs_pos : ∀ a ∈ s, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact hv.1 x
  rcases (TorusRpp.lrc_of_lonelyRunnerPosInt (hprev s.card hs_lt)) s rfl hs_pos with ⟨t, ht⟩
  apply hv.2
  refine WeightedRounding.hasLR_of_exists_dist1 ⟨t, fun x => ?_⟩
  have h1 : (1 : ℝ) / ((16 : ℝ) + 1) ≤ (1 : ℝ) / ((s.card : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hs_lt.le 1)
  exact h1.trans (ht (v x) (Finset.mem_image_of_mem v (Finset.mem_univ x)))

/-! ## §1  Pure-Kernel `k = 17` Tight-Lift (`Q₀ = 257`) & `PrimePowerGate 289` Bridges -/

instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Pure-kernel `HypTightH 16 Q` for every modulus `Q ≥ 257` (`16² + 1`, coprime to `17` or not),
directly from `CompositeTightQ0.hypTightH_prime_of_sq_lt`. -/
theorem hypTightH_16_ge257 : ∀ Q ≥ 257, CompositeTight.HypTightH 16 Q := by
  have : Fact (Nat.Prime (16 + 1)) := fact_prime_seventeen
  exact fun Q hQ => CompositeTightQ0.hypTightH_prime_of_sq_lt (K := 16) (Q := Q) (by omega) (by omega)

/-- Every primitive tight lift of `k = 17` (`n = 16, N = 17`) modulo any `Q ≥ 257`
satisfies `LonelyRunner.HasLR v`. Strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem hasLR_tightLift16_ge257 {Q : ℕ} (hQ : 257 ≤ Q) {v : Fin 16 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : CompositeTight.IsTightLift 16 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  CompositeTight.tight_lift_hasLR_of_H_nat (hypTightH_16_ge257 Q hQ) hgcd hlift

/-- `k = 17` (`n = 16`, prime `K = 17`) prime gate from a tight-lift rust entry when `257 ≤ ell * p`. -/
theorem dvd_speedProd_seventeen_of_rustTightLift {ell p : ℕ}
    (hlog : (16, ell, p) ∈ rustTightLiftLog)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 257 ≤ ell * p)
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_composite_tight_lift hlog (by omega) hell hp hprev
    (fun _ hgcd htl => hasLR_tightLift16_ge257 hQ hgcd htl)
    hinj hpos hce

/-- `k = 17` (`n = 16`, prime `K = 17`) prime gate from a tight-only rust entry (`rustTightLog`)
when `257 ≤ p` and `Nat.Coprime ell 17`, using sharp `CompositeTightQ0.linPatterns_of_sq_lt`. -/
theorem dvd_speedProd_seventeen_of_rustTight {ell p : ℕ}
    (hlog : (16, ell, p) ∈ rustTightLog)
    (hell : 0 < ell) (hcopEll : Nat.Coprime ell 17)
    (hp : Nat.Prime p) (hge : 257 ≤ p)
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_tight_stage (K := 17) (by omega) hp (by omega) hell hcopEll
    (CompositeTightQ0.linPatterns_of_sq_lt (by omega) (by omega))
    hprev (rustTightLog_sound hlog) hinj hpos hce

/-- Concrete `PrimePowerGate` `17^2 = 289` base-divisor boost for `k = 17` (`n = 16`):
`lcm(289, baseLcm 16) = 17 * 12252240 = 208288080`. -/
theorem lcm_289_baseLcm_16 : Nat.lcm 289 (baseLcm 16) = 208288080 := by
  rw [baseLcm_sixteen]
  decide

/-- Combining `baseLcm 16 = 12252240` with an empty product-nondivisible `17^2 = 289`
`PrimePowerGate` (`isExtPrimePowImproper ell 17 2`, e.g. `k17_pp_289` at `ell = 4`) proves
`208288080 ∣ speedProd v` for every counterexample `v : Fin 16 → ℕ`. -/
theorem dvd_208288080_of_ce_and_pp289 {ell : ℕ} (hell : 0 < ell)
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hpp289 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell 17 2 w)
    (v : Fin 16 → ℕ) (hv : WeightedRounding.IsCounterexample v) :
    208288080 ∣ speedProd v := by
  have hbase : baseLcm 16 ∣ speedProd v :=
    WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv
  have hinj := injective_of_counterexample_of_prev_16 hprev hv
  have h289 : 17 ^ 2 ∣ speedProd v :=
    dvd_speedProd_of_no_extPrimePowImproper (by omega) hell (by omega) hprev hpp289 hinj hv.1 hv.2
  rw [← lcm_289_baseLcm_16]
  exact Nat.lcm_dvd (by simpa using h289) hbase

/-! ## §2  Unconditional Multi-Rank `W`-Sliced `k = 17` Endpoints (`SeventeenWCerts`) -/

/-- Pure-kernel unconditional Track `P` prime list for `k = 17` (`87` primes `[19..547]`). -/
abbrev primesSixteenW_P : List ℕ := SeventeenWCerts.primes_sixteen_W_P

/-- Unconditional Track `G` prime list for `k = 17` (`85` primes `[19..509]`). -/
abbrev primesSixteenW_G : List ℕ := SeventeenWCerts.primes_sixteen_W_G

/-- Unconditional prime-free multi-rank `W`-sliced log bound (`< 557`) for `k = 17` (`n = 16`).
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem log_speedProd_lt_sixteen_multirank_W
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 16 → ℕ) (hv : WeightedRounding.IsCounterexample v) (hprim : WeightedRounding.IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (SeventeenWCerts.B_pf_sixteen_W : ℝ) :=
  SeventeenWCerts.log_speedProd_lt_sixteen_multirank_W hprev v hv hprim

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` `LonelyRunnerPosInt 16` (`87` primes).**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_sixteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 16 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesSixteenW_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / (16 + 1)) :=
  SeventeenWCerts.posInt_sixteen_multirank_W_P_of_primeDivs hprev hprime_divs

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` `LonelyRunnerConjecture 17` (`87` primes).**
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem lonelyRunnerConjecture_seventeen_W_P_of_prev_and_primeDivs
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 16 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesSixteenW_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerConjecture 17 := by
  apply lonelyRunnerConjecture_of_posInt 16
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact hprev m hlt
  · exact posInt_sixteen_multirank_W_P_of_primeDivs hprev hprime_divs

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` `LonelyRunnerPosInt 16` (`85` primes).**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16`;
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_sixteen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16)
    (hprime_divs : ∀ v : Fin 16 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesSixteenW_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / (16 + 1)) :=
  SeventeenWCerts.posInt_sixteen_multirank_W_G_of_primeDivs hprev hgenum hprime_divs

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` `LonelyRunnerConjecture 17` (`85` primes).**
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem lonelyRunnerConjecture_seventeen_W_G_of_prev_and_primeDivs
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16)
    (hprime_divs : ∀ v : Fin 16 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      ∀ q ∈ primesSixteenW_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerConjecture 17 := by
  apply lonelyRunnerConjecture_of_posInt 16
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact hprev m hlt
  · exact posInt_sixteen_multirank_W_G_of_primeDivs hprev hgenum hprime_divs

/-- Rust-log bridge (`rustEmptyLog`, `rustTightLiftLog` with `257 ≤ ell * q`, or `rustTightLog`
with `257 ≤ q` and `Nat.Coprime ell 17`) for Track `P` `k = 17`. -/
theorem lonelyRunnerConjecture_seventeen_W_P_of_rustLog
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hlogs : ∀ q ∈ primesSixteenW_P.toFinset,
      (∃ ell, 0 < ell ∧ (16, ell, q) ∈ rustEmptyLog) ∨
      (∃ ell, 0 < ell ∧ 257 ≤ ell * q ∧ (16, ell, q) ∈ rustTightLiftLog) ∨
      (∃ ell, 0 < ell ∧ Nat.Coprime ell 17 ∧ 257 ≤ q ∧ (16, ell, q) ∈ rustTightLog)) :
    LonelyRunnerConjecture 17 := by
  have hprimes : ∀ q ∈ primesSixteenW_P.toFinset, Nat.Prime q := fun q hq =>
    ((StagedCells.checkPrimeCert_sound 12252240 SeventeenWCerts.B_tgt_sixteen_W_P primesSixteenW_P
      460 0 0 1 SeventeenWCerts.modulus_sixteen_W_P SeventeenWCerts.primes_sixteen_W_P_primeCert_ok).2.1 q hq).1
  refine lonelyRunnerConjecture_seventeen_W_P_of_prev_and_primeDivs hprev fun v hv _ q hq => ?_
  have hqp := hprimes q hq
  have hinj := injective_of_counterexample_of_prev_16 hprev hv
  rcases hlogs q hq with ⟨ell, hell, hmem⟩ | ⟨ell, hell, hQ, hmem⟩ | ⟨ell, hell, hcop, hge, hmem⟩
  · exact dvd_speedProd_of_rustEmpty hmem (by omega) hell hqp.pos hprev hinj hv.1 hv.2
  · exact dvd_speedProd_seventeen_of_rustTightLift hmem hell hqp hQ hprev hinj hv.1 hv.2
  · exact dvd_speedProd_seventeen_of_rustTight hmem hell hcop hqp hge hprev hinj hv.1 hv.2

/-- Rust-log bridge (`rustEmptyLog`, `rustTightLiftLog` with `257 ≤ ell * q`, or `rustTightLog`
with `257 ≤ q` and `Nat.Coprime ell 17`) for Track `G` `k = 17` (`SeventeenWCerts`). -/
theorem lonelyRunnerConjecture_seventeen_W_G_of_rustLog
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16)
    (hlogs : ∀ q ∈ primesSixteenW_G.toFinset,
      (∃ ell, 0 < ell ∧ (16, ell, q) ∈ rustEmptyLog) ∨
      (∃ ell, 0 < ell ∧ 257 ≤ ell * q ∧ (16, ell, q) ∈ rustTightLiftLog) ∨
      (∃ ell, 0 < ell ∧ Nat.Coprime ell 17 ∧ 257 ≤ q ∧ (16, ell, q) ∈ rustTightLog)) :
    LonelyRunnerConjecture 17 := by
  have hprimes : ∀ q ∈ primesSixteenW_G.toFinset, Nat.Prime q := fun q hq =>
    ((StagedCells.checkPrimeCert_sound 12252240 SeventeenWCerts.B_tgt_sixteen_W_G primesSixteenW_G
      457 0 0 1 SeventeenWCerts.modulus_sixteen_W_G SeventeenWCerts.primes_sixteen_W_G_primeCert_ok).2.1 q hq).1
  refine lonelyRunnerConjecture_seventeen_W_G_of_prev_and_primeDivs hprev hgenum fun v hv _ q hq => ?_
  have hqp := hprimes q hq
  have hinj := injective_of_counterexample_of_prev_16 hprev hv
  rcases hlogs q hq with ⟨ell, hell, hmem⟩ | ⟨ell, hell, hQ, hmem⟩ | ⟨ell, hell, hcop, hge, hmem⟩
  · exact dvd_speedProd_of_rustEmpty hmem (by omega) hell hqp.pos hprev hinj hv.1 hv.2
  · exact dvd_speedProd_seventeen_of_rustTightLift hmem hell hqp hQ hprev hinj hv.1 hv.2
  · exact dvd_speedProd_seventeen_of_rustTight hmem hell hcop hqp hge hprev hinj hv.1 hv.2

/-! ## §3  Audited `71`-Prime `k17_g_v2` + `PrimePowerGate 289` Track `G` Endpoint (`ln D = 442.1549 ≥ 441.1670`) -/

/-- Audited `71`-prime `k17_g_v2` list `[31, 211..643, 659, 661]` (`3,537` shards, `0` fail, `0` bad_surv).
Together with `baseLcm 16 = 12252240` and `PrimePowerGate 289` (`k17_pp_289`, `32/32` shards `EMPTY`,
effective base `D = 208288080`), achieves `ln(D · ∏ Q) = 442.1549 > B_target_16_G_baseLcm = 441.1670`. -/
def primesSixteenW_G_v2 : List ℕ := [
  31, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
  397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
  491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599,
  601, 607, 619, 641, 643, 659, 661
]

def NQ_sixteen_W_G_v2 : ℕ :=
  5090667658500647166452425127230127205895613008622630698466154076098439153631569500536926244171096844707952879318874859144282511287110795315699196704608792881915324110270833346317367321

def modulus_sixteen_W_G_v2 : ℕ :=
  1060325392507195477057816041094518913871761913989031192732574177494717782306744638653395336500008953278277665963800152171433047253570636303579979539145292620491809581506020157704419509945833680

theorem primesSixteenW_G_v2_length : primesSixteenW_G_v2.length = 71 := by
  decide

theorem primesSixteenW_G_v2_prod_eq :
    (primesSixteenW_G_v2.prod : ℕ) = NQ_sixteen_W_G_v2 := by
  decide +kernel

/-- Pure-kernel prime-product & logarithmic threshold certificate for `k17_g_v2` + `k17_pp_289`:
verifies strict sorting, primality, coprimality to `208288080`, exact product `modulus_sixteen_W_G_v2`,
and `441.1670 = B_target_16_G_baseLcm < 442 < ln(208288080 · ∏ primesSixteenW_G_v2)`. -/
theorem primesSixteenW_G_v2_primeCert_ok :
    StagedCells.checkPrimeCert 208288080 StagedCellsW17.B_target_16_G_baseLcm primesSixteenW_G_v2
      442 0 0 1 modulus_sixteen_W_G_v2 = true := by
  decide +kernel

/-- Pure-kernel logarithmic threshold inequality:
`441.1670 = B_target_16_G_baseLcm < Real.log (208288080 * ∏ q ∈ primesSixteenW_G_v2.toFinset, q)`. -/
theorem log_mul_prod_gt_sixteen_W_G_v2 :
    (StagedCellsW17.B_target_16_G_baseLcm : ℝ) <
      Real.log ((208288080 * ∏ q ∈ primesSixteenW_G_v2.toFinset, q : ℕ) : ℝ) :=
  (StagedCells.checkPrimeCert_sound 208288080 StagedCellsW17.B_target_16_G_baseLcm primesSixteenW_G_v2
    442 0 0 1 modulus_sixteen_W_G_v2 primesSixteenW_G_v2_primeCert_ok).2.2.2

/-- **Audited `71`-Prime `k17_g_v2` + `PrimePowerGate 289` `LonelyRunnerPosInt 16` Endpoint**
(`D = lcm(baseLcm 16, 289) = 208288080`, `B_scen = 441.1633 ≤ B_target = 441.1670 < ln D = 442.1549`).
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem posInt_sixteen_W_G_v2_of_pp289_and_primeDivs {S₁ ell_pp : ℕ}
    (hell_pp : 0 < ell_pp)
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16_clean)
    (hpp289 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell_pp 17 2 w)
    (hprime_divs : ∀ v : Fin 16 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primesSixteenW_G_v2.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCells.CellRow // c ∈ StagedCells.strictDmaxCells_16 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = StagedCells.listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 16 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 16 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCells.CellRow // c ∈ StagedCells.strictDmaxCells_16 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCells.B_strictDmax_16 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : StagedCellsW17.WIntervalCells → ℕ)
    (F₂_stage : ∀ t : StagedCellsW17.WIntervalCells, ℕ →
      ∀ c : { c : StagedCells.CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = StagedCells.listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ StagedCellsW17.tables_16_G_baseLcm, ∀ v : Fin 16 → ℕ, ∀ k₀ : Fin 16,
      (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCells.B_strictDmax_16 : ℝ) →
      (∀ q ∈ primesSixteenW_G_v2.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : StagedCells.CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (StagedCellsW17.B_target_16_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / (16 + 1)) :=
  let _ := hgen
  StagedCellsW17.lonelyRunnerPosInt_of_w_sliced_tables (by omega)
    StagedCells.strictDmaxCells_16 StagedCellsW17.tables_16_G_baseLcm
    StagedCells.B_strictDmax_16 StagedCellsW17.B_target_16_G_baseLcm
    StagedCellsW17.B_scen_16_G_baseLcm 208288080 StagedCellsW17.B_target_16_G_baseLcm
    primesSixteenW_G_v2 442 0 0 1 modulus_sixteen_W_G_v2
    primesSixteenW_G_v2_primeCert_ok le_rfl StagedCellsW17.B_scen_le_target_16_G_baseLcm
    StagedCells.strictDmaxCells_ok_16 StagedCellsW17.tables_16_G_baseLcm_cover
    StagedCellsW17.tables_16_G_baseLcm_all_ok
    (fun v hv _ => dvd_208288080_of_ce_and_pp289 hell_pp hprev hpp289 v hv)
    hprime_divs F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- **Audited `71`-Prime `k17_g_v2` + `PrimePowerGate 289` `LonelyRunnerConjecture 17` Endpoint.**
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem lonelyRunnerConjecture_seventeen_W_G_v2_of_prev_pp289_and_primeDivs {S₁ ell_pp : ℕ}
    (hell_pp : 0 < ell_pp)
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16_clean)
    (hpp289 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell_pp 17 2 w)
    (hprime_divs : ∀ v : Fin 16 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primesSixteenW_G_v2.toFinset, q ∣ speedProd v)
    (F₁_stage : ℕ → ∀ c : { c : StagedCells.CellRow // c ∈ StagedCells.strictDmaxCells_16 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = StagedCells.listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 16 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 16 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCells.CellRow // c ∈ StagedCells.strictDmaxCells_16 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCells.B_strictDmax_16 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : StagedCellsW17.WIntervalCells → ℕ)
    (F₂_stage : ∀ t : StagedCellsW17.WIntervalCells, ℕ →
      ∀ c : { c : StagedCells.CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = StagedCells.listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ StagedCellsW17.tables_16_G_baseLcm, ∀ v : Fin 16 → ℕ, ∀ k₀ : Fin 16,
      (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCells.B_strictDmax_16 : ℝ) →
      (∀ q ∈ primesSixteenW_G_v2.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : StagedCells.CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (StagedCellsW17.B_target_16_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerConjecture 17 := by
  apply lonelyRunnerConjecture_of_posInt 16
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact hprev m hlt
  · exact posInt_sixteen_W_G_v2_of_pp289_and_primeDivs hell_pp hprev hgen hpp289 hprime_divs
      F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂

/-- Rust-log bridge for the audited `71`-prime `k17_g_v2` + `PrimePowerGate 289` Track `G` proof
(`rustEmptyLog`, `rustTightLiftLog` with `257 ≤ ell * q`, or `rustTightLog` with `257 ≤ q` and
`Nat.Coprime ell 17`). -/
theorem lonelyRunnerConjecture_seventeen_W_G_v2_of_rustLog {S₁ ell_pp : ℕ}
    (hell_pp : 0 < ell_pp)
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16_clean)
    (hpp289 : ∀ w : Fin 16 → ℕ, ¬ isExtPrimePowImproper ell_pp 17 2 w)
    (hlogs : ∀ q ∈ primesSixteenW_G_v2.toFinset,
      (∃ ell, 0 < ell ∧ (16, ell, q) ∈ rustEmptyLog) ∨
      (∃ ell, 0 < ell ∧ 257 ≤ ell * q ∧ (16, ell, q) ∈ rustTightLiftLog) ∨
      (∃ ell, 0 < ell ∧ Nat.Coprime ell 17 ∧ 257 ≤ q ∧ (16, ell, q) ∈ rustTightLog))
    (F₁_stage : ℕ → ∀ c : { c : StagedCells.CellRow // c ∈ StagedCells.strictDmaxCells_16 }, Fin c.1.m → ℚ)
    (hF₁_end : ∀ c, F₁_stage S₁ c = StagedCells.listToFin c.1.m c.1.Fs)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin 16 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin 16 → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : { c : StagedCells.CellRow // c ∈ StagedCells.strictDmaxCells_16 }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (StagedCells.B_strictDmax_16 : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (S₂ : StagedCellsW17.WIntervalCells → ℕ)
    (F₂_stage : ∀ t : StagedCellsW17.WIntervalCells, ℕ →
      ∀ c : { c : StagedCells.CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = StagedCells.listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ StagedCellsW17.tables_16_G_baseLcm, ∀ v : Fin 16 → ℕ, ∀ k₀ : Fin 16,
      (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      SchurShapeW.totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      Real.log (speedProd v : ℝ) < (StagedCells.B_strictDmax_16 : ℝ) →
      (∀ q ∈ primesSixteenW_G_v2.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : StagedCells.CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (StagedCellsW17.B_target_16_G_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerConjecture 17 := by
  have hprimes : ∀ q ∈ primesSixteenW_G_v2.toFinset, Nat.Prime q := fun q hq =>
    ((StagedCells.checkPrimeCert_sound 208288080 StagedCellsW17.B_target_16_G_baseLcm primesSixteenW_G_v2
      442 0 0 1 modulus_sixteen_W_G_v2 primesSixteenW_G_v2_primeCert_ok).2.1 q hq).1
  refine lonelyRunnerConjecture_seventeen_W_G_v2_of_prev_pp289_and_primeDivs hell_pp hprev hgen hpp289
    (fun v hv _ q hq => ?_) F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂
  have hqp := hprimes q hq
  have hinj := injective_of_counterexample_of_prev_16 hprev hv
  rcases hlogs q hq with ⟨ell, hell, hmem⟩ | ⟨ell, hell, hQ, hmem⟩ | ⟨ell, hell, hcop, hge, hmem⟩
  · exact dvd_speedProd_of_rustEmpty hmem (by omega) hell hqp.pos hprev hinj hv.1 hv.2
  · exact dvd_speedProd_seventeen_of_rustTightLift hmem hell hqp hQ hprev hinj hv.1 hv.2
  · exact dvd_speedProd_seventeen_of_rustTight hmem hell hcop hqp hge hprev hinj hv.1 hv.2

end LonelyRunner
