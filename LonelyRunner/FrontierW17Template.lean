module

public import LonelyRunner.Reductions
public import LonelyRunner.Sieve.QuarticFlagDispatchExt
public import LonelyRunner.Sieve.QuarticIgnitionBridge
public import LonelyRunner.Sieve.SpecConeSound
public import LonelyRunner.Sieve.PrimePowerGateHigh
public import LonelyRunner.Sieve.RustTrustV2
public import LonelyRunner.Sieve.CompositeTightQ0
public import LonelyRunner.Sieve.ConcreteQCertsK18
public import LonelyRunner.Sieve.ConcreteQCertsK20

@[expose] public section

/-!
# Standardized Drop-In Frontier Template for `k = 18..21` (`FrontierW17Template`)

Reusable, pure-kernel, zero-`hcell`, zero-`hcone` glue module targeting
`LonelyRunner.QuarticFlagDispatchExt`, `LonelyRunner.SpecConeSound`, `LonelyRunner.PrimePowerGateHigh`,
`LonelyRunner.RustTrustV2`, `LonelyRunner.CompositeTightQ0`, `LonelyRunner.CompositeTight`,
`LonelyRunner.CompositeTight.ConcreteQCertsK18`, and `LonelyRunner.CompositeTight.ConcreteQCertsK20`.

Once any `k ∈ {18, 19, 20, 21}` (`n ∈ {17, 18, 19, 20}`) fleet bundle finishes and its
`StagedCellsW17Sound{k}.lean` certificate is emitted, plugging it in to obtain both
`LonelyRunnerPosInt n (1 / (n + 1))` and `LonelyRunnerConjecture (n + 1)` with the exact same
standardized trust boundary as `k = 12..17` is a ~30-line file:

```lean
-- Example drop-in for k = 18 (n = 17):
def bundleCert_W17Sound_k18 : QuarticColoopBridge.W17QuarticPrimeCert := { ... }
def ppGates_k18 : List (ℕ × ℕ × ℕ) := [ ... ]        -- (ell, q, a) in rustPrimePowEmptyLogV2
def primeModes_k18 : List (ℕ × FrontierPrimeMode) := [ ... ]  -- (p, mode)

theorem bundleCert_W17Sound_k18_check : bundleCert_W17Sound_k18.check = true := by decide +kernel
theorem bundleCert_W17Sound_k18_B_le : B_target_17 ≤ bundleCert_W17Sound_k18.B_cert := by decide +kernel
theorem bundleCert_W17Sound_k18_pp_ok :
    checkFrontierPPList 17 bundleCert_W17Sound_k18.D ppGates_k18 = true := by decide +kernel
theorem bundleCert_W17Sound_k18_primes_ok :
    checkFrontierPrimes18 bundleCert_W17Sound_k18.primes primeModes_k18 = true := by decide +kernel

theorem lonelyRunnerPosInt_17_W17_of_prev
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 genCap17) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  FrontierW17Template.lonelyRunnerPosInt_17_W17_frontier_of_prev ...

theorem lonelyRunnerConjecture_18_W17_of_prev
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 17 genCap17) :
    LonelyRunnerConjecture 18 :=
  FrontierW17Template.lonelyRunnerConjecture_of_posInt_prev
    hprev (lonelyRunnerPosInt_17_W17_of_prev hprev hgen)
```

All pure-kernel glue lemmas (`§1`, `§2` base helpers, `§4` conjecture reduction) use strictly
standard Lean axioms `[propext, Classical.choice, Quot.sound]`; the `RustTrustV2` dispatchers
add only the specific audited `RustTrustV2` search axioms they invoke (`rustEmptyLogV2_sound`,
`rustTightLiftLogV2_sound`, `rustTightLogV2_sound`, `rustPrimePowEmptyLogV2_sound`).
-/

namespace LonelyRunner.FrontierW17Template

open scoped BigOperators
open LonelyRunner.WeightedRounding
open LonelyRunner.GenumCaps
open LonelyRunner.FlagDispatch
open LonelyRunner.QuarticColoopBridge
open LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.SpecConeSound

/-! ## §1  Pure-Kernel `oddHadamardCap` + `SpecConeSound` + `GenumCaps` Cap Combinators (`k = 18..21`) -/

/-- Odd-weight Hadamard determinant cap: every odd ternary relation supported on `a` coordinates
has squared Euclidean norm (= `L¹` weight) at most `maxOddLe a`, so any `r`-element greedy odd
basis supported on `a` coordinates has Gram determinant at most `(maxOddLe a) ^ r`. -/
def oddHadamardCap (r a : ℕ) : ℕ :=
  if r = 0 then 0 else (maxOddLe a) ^ r

/-- Pure-kernel soundness of `oddHadamardCap` for EVERY `n ≥ 2` with `0 < rieszDelta n`.
Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem oddHadamardCap_sound {n : ℕ} (hn : 2 ≤ n) (hδ_pos : 0 < rieszDelta n) :
    HasCapSound n oddHadamardCap := by
  intro v hv_pos _ hce r a h hh hsupp
  by_cases hr0 : r = 0
  · subst hr0
    exact False.elim (no_greedy_odd_rank_zero hn hδ_pos hv_pos hce hh)
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    set S := suppSub (Submodule.span ℚ (Set.range fun j : Fin r => vecQ (h j)))
    have hzero_out : ∀ (k : Fin r) (s : Fin n), s ∉ S → h k s = 0 := by
      intro k s hs; by_contra hne; apply hs
      simp only [S, suppSub, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨vecQ (h k), Submodule.subset_span ⟨k, rfl⟩, by simpa [vecQ] using hne⟩
    have ha_pos : 1 ≤ a := by
      have hodd0 := (Finset.mem_filter.mp (hh.1 ⟨0, hr1⟩)).2
      have hw_pos : 0 < l1Weight (h ⟨0, hr1⟩) := by
        by_contra h0; have : l1Weight (h ⟨0, hr1⟩) = 0 := by omega
        rw [this] at hodd0; exact Nat.not_odd_zero hodd0
      by_contra ha0
      have hS_emp : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall0 : h ⟨0, hr1⟩ = 0 := by
        funext s; exact hzero_out ⟨0, hr1⟩ s (by rw [hS_emp]; exact Finset.notMem_empty s)
      rw [hall0, l1Weight_zero] at hw_pos; omega
    have hmo_pos : 0 < maxOddLe a := by
      unfold maxOddLe
      split_ifs <;> omega
    simp only [oddHadamardCap, hr0, ↓reduceIte]
    refine ⟨pow_ne_zero r hmo_pos.ne', h, linearIndependent_real_of_rat hh.2.1,
      fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh.1 k)).1).2, rfl, ?_⟩
    have hhad := gramMat_det_le_prod_normSq (fun k : Fin r => vecR (h k))
    have hterm : ∀ k : Fin r, normSq (vecR (h k)) ≤ (maxOddLe a : ℝ) := fun k => by
      have hkO := Finset.mem_filter.mp (hh.1 k)
      have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp hkO.1).1
      rw [normSq_vecR_eq_l1Weight hbox]
      have hle_a : l1Weight (h k) ≤ a := by
        unfold l1Weight
        have hsum_S : ∑ s : Fin n, (h k s).natAbs = ∑ s ∈ S, (h k s).natAbs := by
          symm; refine Finset.sum_subset (Finset.subset_univ S) fun s _ hs => by simp [hzero_out k s hs]
        rw [hsum_S]
        calc ∑ s ∈ S, (h k s).natAbs ≤ ∑ _s ∈ S, 1 := Finset.sum_le_sum fun s _ => by
              rcases (mem_ternaryRels.mp hkO.1).1 s with hs | hs | hs <;> simp [hs]
          _ = S.card := by simp
          _ = a := hsupp
      have hodd : l1Weight (h k) % 2 = 1 := Nat.odd_iff.mp hkO.2
      have hle_odd : l1Weight (h k) ≤ maxOddLe a := by
        unfold maxOddLe; split_ifs <;> omega
      exact_mod_cast hle_odd
    have hprod_le : (∏ k : Fin r, normSq (vecR (h k))) ≤ (((maxOddLe a) ^ r : ℕ) : ℝ) := by
      calc ∏ k : Fin r, normSq (vecR (h k))
          ≤ ∏ _k : Fin r, (maxOddLe a : ℝ) :=
            prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hterm k)
        _ = (((maxOddLe a) ^ r : ℕ) : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    exact hhad.trans hprod_le

/-- Pure Track-P (`SpecConeV3` + `oddHadamardCap`) cap combinator for `n ∈ {17, 18, 19, 20}`. -/
def capW17FrontierPure (specCap : ℕ → ℕ → ℕ) (r a : ℕ) : ℕ :=
  min (specCap r a) (oddHadamardCap r a)

/-- Track-G (`GenumCaps` + `SpecConeV3` + `oddHadamardCap`) cap combinator. -/
def capW17Frontier (specCap : ℕ → ℕ → ℕ) (genCaps : List CellCapEntry) (r a : ℕ) : ℕ :=
  capFromList genCaps (capW17FrontierPure specCap) r a

theorem hasCapSound_capW17FrontierPure {n : ℕ} (hn : 2 ≤ n) (hδ_pos : 0 < rieszDelta n)
    {specCap : ℕ → ℕ → ℕ} (hspec : HasCapSound n specCap) :
    HasCapSound n (capW17FrontierPure specCap) :=
  hasCapSound_min hspec (oddHadamardCap_sound hn hδ_pos)

theorem hasCapSound_capW17Frontier {n : ℕ} (hn : 2 ≤ n) (hδ_pos : 0 < rieszDelta n)
    {specCap : ℕ → ℕ → ℕ} (hspec : HasCapSound n specCap)
    {genCaps : List CellCapEntry} (hgen : HasRelationCellCaps n genCaps) :
    HasCapSound n (capW17Frontier specCap genCaps) :=
  hasCapSound_of_hasRelationCellCaps hgen (hasCapSound_capW17FrontierPure hn hδ_pos hspec)

/-- Ready-to-use `k = 18` (`n = 17`) Track-P sound cap (`scCapConeV3_17Full ∧ oddHadamardCap`). -/
def capW17FrontierPure_17 : ℕ → ℕ → ℕ := capW17FrontierPure scCapConeV3_17Full

theorem hasCapSound_capW17FrontierPure_17 : HasCapSound 17 capW17FrontierPure_17 :=
  hasCapSound_capW17FrontierPure (by omega)
    (by have h := rieszDelta_seventeen_ge; push_cast at h; linarith)
    scCapConeV3_17Full_sound

/-- Ready-to-use `k = 18` (`n = 17`) Track-G sound cap (`genCaps` over `scCapConeV3_17Full ∧ oddHadamardCap`). -/
def capW17Frontier_17 (genCaps : List CellCapEntry) : ℕ → ℕ → ℕ :=
  capW17Frontier scCapConeV3_17Full genCaps

theorem hasCapSound_capW17Frontier_17 {genCaps : List CellCapEntry}
    (hgen : HasRelationCellCaps 17 genCaps) :
    HasCapSound 17 (capW17Frontier_17 genCaps) :=
  hasCapSound_of_hasRelationCellCaps hgen hasCapSound_capW17FrontierPure_17

/-- Ready-to-use `k = 19` (`n = 18`) Track-P sound cap (`scCapConeV3_18Full ∧ oddHadamardCap`). -/
def capW17FrontierPure_18 : ℕ → ℕ → ℕ := capW17FrontierPure scCapConeV3_18Full

theorem hasCapSound_capW17FrontierPure_18 : HasCapSound 18 capW17FrontierPure_18 :=
  hasCapSound_capW17FrontierPure (by omega)
    (by have h := rieszDelta_eighteen_ge; push_cast at h; linarith)
    scCapConeV3_18Full_sound

/-- Ready-to-use `k = 19` (`n = 18`) Track-G sound cap (`genCaps` over `scCapConeV3_18Full ∧ oddHadamardCap`). -/
def capW17Frontier_18 (genCaps : List CellCapEntry) : ℕ → ℕ → ℕ :=
  capW17Frontier scCapConeV3_18Full genCaps

theorem hasCapSound_capW17Frontier_18 {genCaps : List CellCapEntry}
    (hgen : HasRelationCellCaps 18 genCaps) :
    HasCapSound 18 (capW17Frontier_18 genCaps) :=
  hasCapSound_of_hasRelationCellCaps hgen hasCapSound_capW17FrontierPure_18

/-- Ready-to-use `k = 20` (`n = 19`) Track-P sound cap (`scCapConeV3_19Full ∧ oddHadamardCap`). -/
def capW17FrontierPure_19 : ℕ → ℕ → ℕ := capW17FrontierPure scCapConeV3_19Full

theorem hasCapSound_capW17FrontierPure_19 : HasCapSound 19 capW17FrontierPure_19 :=
  hasCapSound_capW17FrontierPure (by omega)
    (by
      have h : (((10431 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 19 := by
        refine rieszDelta_ge_of_hi (n := 19)
          (x_hi := 6283186 / 20000000) (d_lo := 10431 / 1000) (by omega)
          (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
        have hpi := Real.pi_lt_d6
        push_cast; linarith
      push_cast at h; linarith)
    scCapConeV3_19Full_sound

/-- Ready-to-use `k = 20` (`n = 19`) Track-G sound cap (`genCaps` over `scCapConeV3_19Full ∧ oddHadamardCap`). -/
def capW17Frontier_19 (genCaps : List CellCapEntry) : ℕ → ℕ → ℕ :=
  capW17Frontier scCapConeV3_19Full genCaps

theorem hasCapSound_capW17Frontier_19 {genCaps : List CellCapEntry}
    (hgen : HasRelationCellCaps 19 genCaps) :
    HasCapSound 19 (capW17Frontier_19 genCaps) :=
  hasCapSound_of_hasRelationCellCaps hgen hasCapSound_capW17FrontierPure_19

/-- Ready-to-use `k = 21` (`n = 20`) Track-P sound cap (`scCapConeV3_20Full ∧ oddHadamardCap`). -/
def capW17FrontierPure_20 : ℕ → ℕ → ℕ := capW17FrontierPure scCapConeV3_20Full

theorem hasCapSound_capW17FrontierPure_20 : HasCapSound 20 capW17FrontierPure_20 :=
  hasCapSound_capW17FrontierPure (by omega)
    (by
      have h : (((12008 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 20 := by
        refine rieszDelta_ge_of_hi (n := 20)
          (x_hi := 6283186 / 21000000) (d_lo := 12008 / 1000) (by omega)
          (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
        have hpi := Real.pi_lt_d6
        push_cast; linarith
      push_cast at h; linarith)
    scCapConeV3_20Full_sound

/-- Ready-to-use `k = 21` (`n = 20`) Track-G sound cap (`genCaps` over `scCapConeV3_20Full ∧ oddHadamardCap`). -/
def capW17Frontier_20 (genCaps : List CellCapEntry) : ℕ → ℕ → ℕ :=
  capW17Frontier scCapConeV3_20Full genCaps

theorem hasCapSound_capW17Frontier_20 {genCaps : List CellCapEntry}
    (hgen : HasRelationCellCaps 20 genCaps) :
    HasCapSound 20 (capW17Frontier_20 genCaps) :=
  hasCapSound_of_hasRelationCellCaps hgen hasCapSound_capW17FrontierPure_20

/-! ## §2  Generic Prime-Power Base-Divisor Booster (`PrimePowerGateHigh` + `RustTrustV2`) -/

/-- Pure-kernel check that a list of `(ell, q, a)` prime-power gates all belong to
`rustPrimePowEmptyLogV2` for dimension `n`, satisfy `0 < ell` and `0 < q`, and boost
`baseLcm n` via `foldl Nat.lcm` to exactly `D`. -/
def checkFrontierPPList (n D : ℕ) (pps : List (ℕ × ℕ × ℕ)) : Bool :=
  decide ((pps.map fun t => t.2.1 ^ t.2.2).foldl Nat.lcm (baseLcm n) = D) &&
  pps.all fun t =>
    decide (0 < t.1 ∧ 0 < t.2.1) && decide ((n, t.1, t.2.1, t.2.2) ∈ rustPrimePowEmptyLogV2)

/-- Soundness of `checkFrontierPPList`: proves `D ∣ speedProd v` for every counterexample `v`
using `baseLcm_dvd_speedProd_of_not_hasLR`, `foldl_lcm_dvd_of_dvd`, and
`RustTrustV2.dvd_speedProd_of_rustPrimePowEmptyV2`. -/
theorem dvd_D_of_checkFrontierPPList {n D : ℕ} {pps : List (ℕ × ℕ × ℕ)}
    (hn : 3 ≤ n) (hchk : checkFrontierPPList n D pps = true)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (_hprim : IsPrimitive v) :
    D ∣ speedProd v := by
  unfold checkFrontierPPList at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨hlcm, hall⟩
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hbase : baseLcm n ∣ speedProd v := baseLcm_dvd_speedProd_of_not_hasLR hv.2
  have hms : ∀ m ∈ pps.map (fun t => t.2.1 ^ t.2.2), m ∣ speedProd v := by
    intro m hm
    rcases List.mem_map.mp hm with ⟨⟨ell, q, a⟩, hmem, rfl⟩
    rcases hall (ell, q, a) hmem with ⟨⟨hell, hq⟩, hlog⟩
    exact dvd_speedProd_of_rustPrimePowEmptyV2 hlog hn hell hq hprev hinj hv.1 hv.2
  rw [← hlcm]
  exact foldl_lcm_dvd_of_dvd hbase hms

/-- Special case with no extra prime-power gates (`pps = []`): strictly pure-kernel
(`D = baseLcm n`), adding ZERO `RustTrustV2` prime-power axioms! -/
theorem dvd_D_of_eq_baseLcm {n D : ℕ} (hD : baseLcm n = D)
    (v : Fin n → ℕ) (hv : IsCounterexample v) (_hprim : IsPrimitive v) :
    D ∣ speedProd v :=
  hD ▸ baseLcm_dvd_speedProd_of_not_hasLR hv.2

/-! ## §3  Uniform Mixed-Mode Prime-Gate Dispatchers (`k = 18..21`, `RustTrustV2`) -/

/-- Per-prime discharge mode for frontier bundles (`k = 18..21`), supporting homogeneous
and mixed `EMPTY` / `TIGHT_LIFT` / `TIGHT` / concrete-`Q` bundles cleanly in one checker. -/
inductive FrontierPrimeMode where
  /-- Standard `EMPTY` prime gate `(n, ell, p) ∈ rustEmptyLogV2`. -/
  | empty (ell : ℕ)
  /-- Asymptotic `Q₀` `TIGHT_LIFT` prime gate `(n, ell, p) ∈ rustTightLiftLogV2`. -/
  | tightLiftQ0 (ell : ℕ)
  /-- `k = 18` concrete-`Q` `TIGHT_LIFT` gate (`Q₁ ∈ k18ConcreteModuli` and `Q₁ ∣ ell * p`). -/
  | tightLiftK18Concrete (ell Q₁ : ℕ)
  /-- `k = 18` Theorem 1B `BadAllS₀` non-coprime `Q = 1290` `TIGHT_LIFT` gate (`1290 ∣ ell * p`). -/
  | tightLiftK18BadAllS0_1290 (ell : ℕ)
  /-- `k = 20` concrete-`Q` `Q = 696` `TIGHT_LIFT` gate (`696 ∣ ell * p`). -/
  | tightLiftK20_696 (ell : ℕ)
  deriving DecidableEq, Repr

/-- `k = 19` (`n = 18`, prime `K = 19`) prime gate from `rustTightLiftLogV2` when `325 ≤ ell * p`,
using `CompositeTightQ0.hasLR_tightLift18_ge325` (valid even when `19 ∣ ell`). -/
theorem dvd_speedProd_nineteen_of_rustTightLiftV2 {ell p : ℕ}
    (hlog : (18, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : 325 ≤ ell * p)
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTightQ0.hasLR_tightLift18_ge325 hQ hgcd htl)
    hinj hpos hce

/-- `k = 18` (`n = 17`) prime gate from `rustTightLiftLogV2` via `ConcreteQCertsK18` concrete modulus
`Q₁ ∈ k18ConcreteModuli` dividing `ell * p`. -/
theorem dvd_speedProd_eighteen_of_rustTightLiftV2_concrete {ell p Q₁ : ℕ}
    (hlog : (17, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p)
    (hmem : Q₁ ∈ CompositeTight.k18ConcreteModuli) (hdvd : Q₁ ∣ ell * p)
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl => CompositeTight.hasLR_tightLift17_of_dvd_mem_concreteModuli hmem hdvd hgcd htl)
    hinj hpos hce

/-- `k = 18` (`n = 17`) prime gate from `rustTightLiftLogV2` via Theorem 1B `BadAllS₀` (`1290 ∣ ell * p`). -/
theorem dvd_speedProd_eighteen_of_rustTightLiftV2_1290 {ell p : ℕ}
    (hlog : (17, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hdvd : 1290 ∣ ell * p)
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl =>
      CompositeTight.hasLR_tightLift_of_dvd hdvd CompositeTight.hypTightH_17_1290_badAllS0 hgcd htl)
    hinj hpos hce

/-- `k = 20` (`n = 19`) prime gate from `rustTightLiftLogV2` via `ConcreteQCertsK20` (`696 ∣ ell * p`). -/
theorem dvd_speedProd_twenty_of_rustTightLiftV2_696 {ell p : ℕ}
    (hlog : (19, ell, p) ∈ rustTightLiftLogV2)
    (hell : 0 < ell) (hp : Nat.Prime p) (hdvd : 696 ∣ ell * p)
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 19 → ℕ} (hinj : Function.Injective v)
    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev
    (fun _ hgcd htl =>
      CompositeTight.hasLR_tightLift_of_dvd hdvd CompositeTight.hypTightH_19_696 hgcd htl)
    hinj hpos hce

/-- Decidable check for a single `k = 18` (`n = 17`) `(p, mode)` entry. -/
def checkFrontierPrimeMode18 (p : ℕ) : FrontierPrimeMode → Bool
  | .empty ell =>
      decide (0 < ell) && decide ((17, ell, p) ∈ rustEmptyLogV2)
  | .tightLiftQ0 ell =>
      decide (0 < ell ∧ 1621 ≤ ell * p) && decide ((17, ell, p) ∈ rustTightLiftLogV2)
  | .tightLiftK18Concrete ell Q₁ =>
      decide (0 < ell ∧ Q₁ ∣ ell * p) &&
      decide (Q₁ ∈ CompositeTight.k18ConcreteModuli) &&
      decide ((17, ell, p) ∈ rustTightLiftLogV2)
  | .tightLiftK18BadAllS0_1290 ell =>
      decide (0 < ell ∧ 1290 ∣ ell * p) && decide ((17, ell, p) ∈ rustTightLiftLogV2)
  | _ => false

/-- Decidable check that every prime `p ∈ primes` is discharged by `modes` for `k = 18`. -/
def checkFrontierPrimes18 (primes : List ℕ) (modes : List (ℕ × FrontierPrimeMode)) : Bool :=
  primes.all fun p => modes.any fun m => decide (m.1 = p) && checkFrontierPrimeMode18 p m.2

/-- Decidable check for a single `k = 19` (`n = 18`) `(p, mode)` entry. -/
def checkFrontierPrimeMode19 (p : ℕ) : FrontierPrimeMode → Bool
  | .empty ell =>
      decide (0 < ell) && decide ((18, ell, p) ∈ rustEmptyLogV2)
  | .tightLiftQ0 ell =>
      decide (0 < ell ∧ 325 ≤ ell * p) && decide ((18, ell, p) ∈ rustTightLiftLogV2)
  | _ => false

/-- Decidable check that every prime `p ∈ primes` is discharged by `modes` for `k = 19`. -/
def checkFrontierPrimes19 (primes : List ℕ) (modes : List (ℕ × FrontierPrimeMode)) : Bool :=
  primes.all fun p => modes.any fun m => decide (m.1 = p) && checkFrontierPrimeMode19 p m.2

/-- Decidable check for a single `k = 20` (`n = 19`) `(p, mode)` entry. -/
def checkFrontierPrimeMode20 (p : ℕ) : FrontierPrimeMode → Bool
  | .empty ell =>
      decide (0 < ell) && decide ((19, ell, p) ∈ rustEmptyLogV2)
  | .tightLiftQ0 ell =>
      decide (0 < ell ∧ 1901 ≤ ell * p) && decide ((19, ell, p) ∈ rustTightLiftLogV2)
  | .tightLiftK20_696 ell =>
      decide (0 < ell ∧ 696 ∣ ell * p) && decide ((19, ell, p) ∈ rustTightLiftLogV2)
  | _ => false

/-- Decidable check that every prime `p ∈ primes` is discharged by `modes` for `k = 20`. -/
def checkFrontierPrimes20 (primes : List ℕ) (modes : List (ℕ × FrontierPrimeMode)) : Bool :=
  primes.all fun p => modes.any fun m => decide (m.1 = p) && checkFrontierPrimeMode20 p m.2

/-- Decidable check for a single `k = 21` (`n = 20`) `(p, mode)` entry. -/
def checkFrontierPrimeMode21 (p : ℕ) : FrontierPrimeMode → Bool
  | .empty ell =>
      decide (0 < ell) && decide ((20, ell, p) ∈ rustEmptyLogV2)
  | .tightLiftQ0 ell =>
      decide (0 < ell ∧ 7141 ≤ ell * p) && decide ((20, ell, p) ∈ rustTightLiftLogV2)
  | _ => false

/-- Decidable check that every prime `p ∈ primes` is discharged by `modes` for `k = 21`. -/
def checkFrontierPrimes21 (primes : List ℕ) (modes : List (ℕ × FrontierPrimeMode)) : Bool :=
  primes.all fun p => modes.any fun m => decide (m.1 = p) && checkFrontierPrimeMode21 p m.2

/-- Soundness of `checkFrontierPrimes18` for any `pc : W17QuarticPrimeCert`. -/
theorem dvd_primes_of_checkFrontierPrimes18
    {pc : W17QuarticPrimeCert} (hprime : pc.check = true)
    {modes : List (ℕ × FrontierPrimeMode)}
    (hchk : checkFrontierPrimes18 pc.primes modes = true)
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (_hprim : IsPrimitive v)
    (q : ℕ) (hq : q ∈ pc.primes.toFinset) :
    q ∣ speedProd v := by
  have hpc := LinearMetricW.checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hq_prime : Nat.Prime q := (hpc.2.1 q hq).1
  have hq_mem : q ∈ pc.primes := List.mem_toFinset.mp hq
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  unfold checkFrontierPrimes18 at hchk
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk q hq_mem with ⟨⟨p', mode⟩, _, rfl, hm_ok⟩
  cases mode with
  | empty ell =>
    simp only [checkFrontierPrimeMode18, Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    exact dvd_speedProd_of_rustEmptyV2 hm_ok.2 (by omega) hm_ok.1 hq_prime.pos hprev hinj hv.1 hv.2
  | tightLiftQ0 ell =>
    simp only [checkFrontierPrimeMode18, Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    exact dvd_speedProd_eighteen_of_rustTightLiftV2 hm_ok.2 hm_ok.1.1 hq_prime hm_ok.1.2 hprev hinj hv.1 hv.2
  | tightLiftK18Concrete ell Q₁ =>
    simp only [checkFrontierPrimeMode18, Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    exact dvd_speedProd_eighteen_of_rustTightLiftV2_concrete hm_ok.2 hm_ok.1.1.1 hq_prime
      hm_ok.1.2 hm_ok.1.1.2 hprev hinj hv.1 hv.2
  | tightLiftK18BadAllS0_1290 ell =>
    simp only [checkFrontierPrimeMode18, Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    exact dvd_speedProd_eighteen_of_rustTightLiftV2_1290 hm_ok.2 hm_ok.1.1 hq_prime hm_ok.1.2 hprev hinj hv.1 hv.2
  | tightLiftK20_696 _ => simp [checkFrontierPrimeMode18] at hm_ok

/-- Soundness of `checkFrontierPrimes19` for any `pc : W17QuarticPrimeCert`. -/
theorem dvd_primes_of_checkFrontierPrimes19
    {pc : W17QuarticPrimeCert} (hprime : pc.check = true)
    {modes : List (ℕ × FrontierPrimeMode)}
    (hchk : checkFrontierPrimes19 pc.primes modes = true)
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (_hprim : IsPrimitive v)
    (q : ℕ) (hq : q ∈ pc.primes.toFinset) :
    q ∣ speedProd v := by
  have hpc := LinearMetricW.checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hq_prime : Nat.Prime q := (hpc.2.1 q hq).1
  have hq_mem : q ∈ pc.primes := List.mem_toFinset.mp hq
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  unfold checkFrontierPrimes19 at hchk
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk q hq_mem with ⟨⟨p', mode⟩, _, rfl, hm_ok⟩
  cases mode with
  | empty ell =>
    simp only [checkFrontierPrimeMode19, Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    exact dvd_speedProd_of_rustEmptyV2 hm_ok.2 (by omega) hm_ok.1 hq_prime.pos hprev hinj hv.1 hv.2
  | tightLiftQ0 ell =>
    simp only [checkFrontierPrimeMode19, Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    exact dvd_speedProd_nineteen_of_rustTightLiftV2 hm_ok.2 hm_ok.1.1 hq_prime hm_ok.1.2 hprev hinj hv.1 hv.2
  | tightLiftK18Concrete _ _ => simp [checkFrontierPrimeMode19] at hm_ok
  | tightLiftK18BadAllS0_1290 _ => simp [checkFrontierPrimeMode19] at hm_ok
  | tightLiftK20_696 _ => simp [checkFrontierPrimeMode19] at hm_ok

/-- Soundness of `checkFrontierPrimes20` for any `pc : W17QuarticPrimeCert`. -/
theorem dvd_primes_of_checkFrontierPrimes20
    {pc : W17QuarticPrimeCert} (hprime : pc.check = true)
    {modes : List (ℕ × FrontierPrimeMode)}
    (hchk : checkFrontierPrimes20 pc.primes modes = true)
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 19 → ℕ) (hv : IsCounterexample v) (_hprim : IsPrimitive v)
    (q : ℕ) (hq : q ∈ pc.primes.toFinset) :
    q ∣ speedProd v := by
  have hpc := LinearMetricW.checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hq_prime : Nat.Prime q := (hpc.2.1 q hq).1
  have hq_mem : q ∈ pc.primes := List.mem_toFinset.mp hq
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  unfold checkFrontierPrimes20 at hchk
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk q hq_mem with ⟨⟨p', mode⟩, _, rfl, hm_ok⟩
  cases mode with
  | empty ell =>
    simp only [checkFrontierPrimeMode20, Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    exact dvd_speedProd_of_rustEmptyV2 hm_ok.2 (by omega) hm_ok.1 hq_prime.pos hprev hinj hv.1 hv.2
  | tightLiftQ0 ell =>
    simp only [checkFrontierPrimeMode20, Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    exact dvd_speedProd_twenty_of_rustTightLiftV2 hm_ok.2 hm_ok.1.1 hq_prime hm_ok.1.2 hprev hinj hv.1 hv.2
  | tightLiftK20_696 ell =>
    simp only [checkFrontierPrimeMode20, Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    exact dvd_speedProd_twenty_of_rustTightLiftV2_696 hm_ok.2 hm_ok.1.1 hq_prime hm_ok.1.2 hprev hinj hv.1 hv.2
  | tightLiftK18Concrete _ _ => simp [checkFrontierPrimeMode20] at hm_ok
  | tightLiftK18BadAllS0_1290 _ => simp [checkFrontierPrimeMode20] at hm_ok

/-- Soundness of `checkFrontierPrimes21` for any `pc : W17QuarticPrimeCert`. -/
theorem dvd_primes_of_checkFrontierPrimes21
    {pc : W17QuarticPrimeCert} (hprime : pc.check = true)
    {modes : List (ℕ × FrontierPrimeMode)}
    (hchk : checkFrontierPrimes21 pc.primes modes = true)
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (_hprim : IsPrimitive v)
    (q : ℕ) (hq : q ∈ pc.primes.toFinset) :
    q ∣ speedProd v := by
  have hpc := LinearMetricW.checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hq_prime : Nat.Prime q := (hpc.2.1 q hq).1
  have hq_mem : q ∈ pc.primes := List.mem_toFinset.mp hq
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  unfold checkFrontierPrimes21 at hchk
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk q hq_mem with ⟨⟨p', mode⟩, _, rfl, hm_ok⟩
  cases mode with
  | empty ell =>
    simp only [checkFrontierPrimeMode21, Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    exact dvd_speedProd_of_rustEmptyV2 hm_ok.2 (by omega) hm_ok.1 hq_prime.pos hprev hinj hv.1 hv.2
  | tightLiftQ0 ell =>
    simp only [checkFrontierPrimeMode21, Bool.and_eq_true, decide_eq_true_eq] at hm_ok
    exact dvd_speedProd_twentyOne_of_rustTightLiftV2 hm_ok.2 hm_ok.1.1 hq_prime hm_ok.1.2 hprev hinj hv.1 hv.2
  | tightLiftK18Concrete _ _ => simp [checkFrontierPrimeMode21] at hm_ok
  | tightLiftK18BadAllS0_1290 _ => simp [checkFrontierPrimeMode21] at hm_ok
  | tightLiftK20_696 _ => simp [checkFrontierPrimeMode21] at hm_ok

/-! ## §4  Drop-In Standardized Frontier Runner Theorems (`k = 18..21`) -/

/-- Pure-kernel reduction from `∀ m < n, LonelyRunnerPosInt m (1 / (m + 1))` plus
`LonelyRunnerPosInt n (1 / (n + 1))` to the full real-speed `LonelyRunnerConjecture (n + 1)`. -/
theorem lonelyRunnerConjecture_of_posInt_prev {n : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hcur : LonelyRunnerPosInt n ((1 : ℝ) / (n + 1))) :
    LonelyRunnerConjecture (n + 1) :=
  lonelyRunnerConjecture_of_posInt n fun m hm => by
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact hprev m hlt
    · exact hcur

/-- **Drop-In `k = 18` (`n = 17`) Standardized Frontier Theorem (`LonelyRunnerPosInt 17`):**
ZERO `hcell`, ZERO `hcone`, parameterized cleanly by ANY `HasCapSound 17 cap` (e.g.
`hasCapSound_capW17FrontierPure_17` for Track `P` or `hasCapSound_capW17Frontier_17 hgen` for Track `G`). -/
theorem lonelyRunnerPosInt_17_W17_frontier_of_prev
    {r_hi : ℕ} (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ 15)
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 17 cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic 17 (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt 17 r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
    (hpp : checkFrontierPPList 17 pc.D pps = true)
    (hmodes : checkFrontierPrimes18 pc.primes modes = true) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_W17QuarticExt_primeCert_uncond (by omega) hr_hi1 hr_hi_le hprev cap hcap
    chains B_target B_scen pc facs hprime hfacs hB_cert hB_scen hcover hchains
    (dvd_D_of_checkFrontierPPList (by omega) hpp hprev)
    (dvd_primes_of_checkFrontierPrimes18 hprime hmodes hprev)

/-- **Drop-In `k = 18` (`n = 17`) Full Real-Speed Conjecture (`LonelyRunnerConjecture 18`).** -/
theorem lonelyRunnerConjecture_18_W17_frontier_of_prev
    {r_hi : ℕ} (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ 15)
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 17 cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic 17 (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt 17 r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
    (hpp : checkFrontierPPList 17 pc.D pps = true)
    (hmodes : checkFrontierPrimes18 pc.primes modes = true) :
    LonelyRunnerConjecture 18 :=
  lonelyRunnerConjecture_of_posInt_prev hprev
    (lonelyRunnerPosInt_17_W17_frontier_of_prev hr_hi1 hr_hi_le hprev cap hcap chains
      B_target B_scen pc facs pps modes hprime hfacs hB_cert hB_scen hcover hchains hpp hmodes)

/-- **Drop-In `k = 19` (`n = 18`) Standardized Frontier Theorem (`LonelyRunnerPosInt 18`).** -/
theorem lonelyRunnerPosInt_18_W17_frontier_of_prev
    {r_hi : ℕ} (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ 16)
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 18 cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic 18 (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt 18 r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
    (hpp : checkFrontierPPList 18 pc.D pps = true)
    (hmodes : checkFrontierPrimes19 pc.primes modes = true) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_W17QuarticExt_primeCert_uncond (by omega) hr_hi1 hr_hi_le hprev cap hcap
    chains B_target B_scen pc facs hprime hfacs hB_cert hB_scen hcover hchains
    (dvd_D_of_checkFrontierPPList (by omega) hpp hprev)
    (dvd_primes_of_checkFrontierPrimes19 hprime hmodes hprev)

/-- **Drop-In `k = 19` (`n = 18`) Full Real-Speed Conjecture (`LonelyRunnerConjecture 19`).** -/
theorem lonelyRunnerConjecture_19_W17_frontier_of_prev
    {r_hi : ℕ} (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ 16)
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 18 cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic 18 (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt 18 r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
    (hpp : checkFrontierPPList 18 pc.D pps = true)
    (hmodes : checkFrontierPrimes19 pc.primes modes = true) :
    LonelyRunnerConjecture 19 :=
  lonelyRunnerConjecture_of_posInt_prev hprev
    (lonelyRunnerPosInt_18_W17_frontier_of_prev hr_hi1 hr_hi_le hprev cap hcap chains
      B_target B_scen pc facs pps modes hprime hfacs hB_cert hB_scen hcover hchains hpp hmodes)

/-- **Drop-In `k = 20` (`n = 19`) Standardized Frontier Theorem (`LonelyRunnerPosInt 19`).** -/
theorem lonelyRunnerPosInt_19_W17_frontier_of_prev
    {r_hi : ℕ} (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ 17)
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 19 cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic 19 (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt 19 r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
    (hpp : checkFrontierPPList 19 pc.D pps = true)
    (hmodes : checkFrontierPrimes20 pc.primes modes = true) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  lonelyRunnerPosInt_W17QuarticExt_primeCert_uncond (by omega) hr_hi1 hr_hi_le hprev cap hcap
    chains B_target B_scen pc facs hprime hfacs hB_cert hB_scen hcover hchains
    (dvd_D_of_checkFrontierPPList (by omega) hpp hprev)
    (dvd_primes_of_checkFrontierPrimes20 hprime hmodes hprev)

/-- **Drop-In `k = 20` (`n = 19`) Full Real-Speed Conjecture (`LonelyRunnerConjecture 20`).** -/
theorem lonelyRunnerConjecture_20_W17_frontier_of_prev
    {r_hi : ℕ} (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ 17)
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 19 cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic 19 (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt 19 r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
    (hpp : checkFrontierPPList 19 pc.D pps = true)
    (hmodes : checkFrontierPrimes20 pc.primes modes = true) :
    LonelyRunnerConjecture 20 :=
  lonelyRunnerConjecture_of_posInt_prev hprev
    (lonelyRunnerPosInt_19_W17_frontier_of_prev hr_hi1 hr_hi_le hprev cap hcap chains
      B_target B_scen pc facs pps modes hprime hfacs hB_cert hB_scen hcover hchains hpp hmodes)

/-- **Drop-In `k = 21` (`n = 20`) Standardized Frontier Theorem (`LonelyRunnerPosInt 20`).** -/
theorem lonelyRunnerPosInt_20_W17_frontier_of_prev
    {r_hi : ℕ} (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ 18)
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 20 cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic 20 (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt 20 r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
    (hpp : checkFrontierPPList 20 pc.D pps = true)
    (hmodes : checkFrontierPrimes21 pc.primes modes = true) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  lonelyRunnerPosInt_W17QuarticExt_primeCert_uncond (by omega) hr_hi1 hr_hi_le hprev cap hcap
    chains B_target B_scen pc facs hprime hfacs hB_cert hB_scen hcover hchains
    (dvd_D_of_checkFrontierPPList (by omega) hpp hprev)
    (dvd_primes_of_checkFrontierPrimes21 hprime hmodes hprev)

/-- **Drop-In `k = 21` (`n = 20`) Full Real-Speed Conjecture (`LonelyRunnerConjecture 21`).** -/
theorem lonelyRunnerConjecture_21_W17_frontier_of_prev
    {r_hi : ℕ} (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ 18)
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 20 cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic 20 (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt 20 r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
    (hpp : checkFrontierPPList 20 pc.D pps = true)
    (hmodes : checkFrontierPrimes21 pc.primes modes = true) :
    LonelyRunnerConjecture 21 :=
  lonelyRunnerConjecture_of_posInt_prev hprev
    (lonelyRunnerPosInt_20_W17_frontier_of_prev hr_hi1 hr_hi_le hprev cap hcap chains
      B_target B_scen pc facs pps modes hprime hfacs hB_cert hB_scen hcover hchains hpp hmodes)

/-! ## §5  Drop-In `QuarticIgnitionBridge` Global-Ladder Frontier Theorems (`k = 18..21`) -/

/-- **Drop-In `k = 18` (`n = 17`) `QuarticIgnitionBridge` Multi-Round Global-Ladder Theorem.** -/
theorem lonelyRunnerPosInt_17_W17_ignition_of_prev
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 17 cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : GlobalIgnitionLadderValid 17 cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hpp : checkFrontierPPList 17 pc.D pps = true)
    (hmodes : checkFrontierPrimes18 pc.primes modes = true) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond (by omega) hprev cap hcap
    rounds B_target pc facs hprime hfacs hB_cert hladder
    (dvd_D_of_checkFrontierPPList (by omega) hpp hprev)
    (dvd_primes_of_checkFrontierPrimes18 hprime hmodes hprev)

theorem lonelyRunnerConjecture_18_W17_ignition_of_prev
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 17 cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : GlobalIgnitionLadderValid 17 cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hpp : checkFrontierPPList 17 pc.D pps = true)
    (hmodes : checkFrontierPrimes18 pc.primes modes = true) :
    LonelyRunnerConjecture 18 :=
  lonelyRunnerConjecture_of_posInt_prev hprev
    (lonelyRunnerPosInt_17_W17_ignition_of_prev hprev cap hcap rounds
      B_target pc facs pps modes hprime hfacs hB_cert hladder hpp hmodes)

/-- **Drop-In `k = 19` (`n = 18`) `QuarticIgnitionBridge` Multi-Round Global-Ladder Theorem.** -/
theorem lonelyRunnerPosInt_18_W17_ignition_of_prev
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 18 cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : GlobalIgnitionLadderValid 18 cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hpp : checkFrontierPPList 18 pc.D pps = true)
    (hmodes : checkFrontierPrimes19 pc.primes modes = true) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond (by omega) hprev cap hcap
    rounds B_target pc facs hprime hfacs hB_cert hladder
    (dvd_D_of_checkFrontierPPList (by omega) hpp hprev)
    (dvd_primes_of_checkFrontierPrimes19 hprime hmodes hprev)

theorem lonelyRunnerConjecture_19_W17_ignition_of_prev
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 18 cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : GlobalIgnitionLadderValid 18 cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hpp : checkFrontierPPList 18 pc.D pps = true)
    (hmodes : checkFrontierPrimes19 pc.primes modes = true) :
    LonelyRunnerConjecture 19 :=
  lonelyRunnerConjecture_of_posInt_prev hprev
    (lonelyRunnerPosInt_18_W17_ignition_of_prev hprev cap hcap rounds
      B_target pc facs pps modes hprime hfacs hB_cert hladder hpp hmodes)

/-- **Drop-In `k = 20` (`n = 19`) `QuarticIgnitionBridge` Multi-Round Global-Ladder Theorem.** -/
theorem lonelyRunnerPosInt_19_W17_ignition_of_prev
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 19 cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : GlobalIgnitionLadderValid 19 cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hpp : checkFrontierPPList 19 pc.D pps = true)
    (hmodes : checkFrontierPrimes20 pc.primes modes = true) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond (by omega) hprev cap hcap
    rounds B_target pc facs hprime hfacs hB_cert hladder
    (dvd_D_of_checkFrontierPPList (by omega) hpp hprev)
    (dvd_primes_of_checkFrontierPrimes20 hprime hmodes hprev)

theorem lonelyRunnerConjecture_20_W17_ignition_of_prev
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 19 cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : GlobalIgnitionLadderValid 19 cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hpp : checkFrontierPPList 19 pc.D pps = true)
    (hmodes : checkFrontierPrimes20 pc.primes modes = true) :
    LonelyRunnerConjecture 20 :=
  lonelyRunnerConjecture_of_posInt_prev hprev
    (lonelyRunnerPosInt_19_W17_ignition_of_prev hprev cap hcap rounds
      B_target pc facs pps modes hprime hfacs hB_cert hladder hpp hmodes)

/-- **Drop-In `k = 21` (`n = 20`) `QuarticIgnitionBridge` Multi-Round Global-Ladder Theorem.** -/
theorem lonelyRunnerPosInt_20_W17_ignition_of_prev
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 20 cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : GlobalIgnitionLadderValid 20 cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hpp : checkFrontierPPList 20 pc.D pps = true)
    (hmodes : checkFrontierPrimes21 pc.primes modes = true) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond (by omega) hprev cap hcap
    rounds B_target pc facs hprime hfacs hB_cert hladder
    (dvd_D_of_checkFrontierPPList (by omega) hpp hprev)
    (dvd_primes_of_checkFrontierPrimes21 hprime hmodes hprev)

theorem lonelyRunnerConjecture_21_W17_ignition_of_prev
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 20 cap)
    (rounds : List GlobalIgnitionRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (pps : List (ℕ × ℕ × ℕ)) (modes : List (ℕ × FrontierPrimeMode))
    (hprime : pc.check = true)
    (hfacs : PddWaste.checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : GlobalIgnitionLadderValid 20 cap (some (pc.primes.prod, facs)) B_target none rounds)
    (hpp : checkFrontierPPList 20 pc.D pps = true)
    (hmodes : checkFrontierPrimes21 pc.primes modes = true) :
    LonelyRunnerConjecture 21 :=
  lonelyRunnerConjecture_of_posInt_prev hprev
    (lonelyRunnerPosInt_20_W17_ignition_of_prev hprev cap hcap rounds
      B_target pc facs pps modes hprime hfacs hB_cert hladder hpp hmodes)

end LonelyRunner.FrontierW17Template
