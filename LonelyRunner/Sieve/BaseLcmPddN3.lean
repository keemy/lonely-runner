module

public import LonelyRunner.Sieve.BaseDiv
public import LonelyRunner.Sieve.QuarticN3DeepKernelW3

@[expose] public section

/-!
# `BaseLcm-PDD` Zero-Loss Theorem & Semantic PDD Kernel Bridge (`BaseLcmPddN3`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`,
zero `native_decide`, zero `unsafe`, zero `partial`) strictly additive formalization of the
**`BaseLcm-PDD` Zero-Loss Theorem** (`ideas/RESULTS_n3_w3_boost_pdd.md`):

1. **§1  `baseExpNat` & `baseLcm` Prime-Power Divisibility:**
   - Computable `baseExpNat n p = max { e | p^e ≤ n + 1 }` (for `p ≥ 2`).
   - Exact prime-adic characterization `(baseLcm n).factorization p = baseExpNat n p` for every
     prime `p`, and `D₀.factorization p ≤ baseExpNat n p` for every `D₀ ∣ baseLcm n`.
   - Kernel-verified `baseLcm` values for `n = 17..20` (`12252240` for `n = 17`, `232792560`
     for `n = 18..20`).
2. **§2  `BaseLcm-PDD` Zero-Loss Theorem (`pdd_dvd_prod_of_not_hasLR`,
   `pdd_dvd_speedProd_of_not_hasLR`, `prod_ge_baseLcmPdd`):**
   - For any counterexample `v : Fin n → ℕ` (`¬ HasLR v`), `BaseDiv.exists_dvd_of_not_hasLR`
     guarantees that every prime power `p ^ e ≤ n + 1` divides some single coordinate `v i*`.
   - Strengthens Silver Lemma 3.1's residual exponent beyond `(k - 1) * v_p(d)` from
     `pddExp D p k` to `pddExpBase D n p k = max (pddExp D p k) (min (D.factorization p) (baseExpNat n p))`.
   - Corollaries:
     - `baseLcm_mul_prod_dvd_speedProd_of_not_hasLR`: for ANY `D₀ ∣ baseLcm n` (zero PDD loss on
       `D_0`, and `+3.1781` nats free on `D_512` and all `--d-pp` profiles via `facs = []`).
     - `baseLcm_split_dvd_speedProd_of_not_hasLR`: for any coprime split `D₀ * D_extra` with
       `D₀ ∣ baseLcm n` and `Nat.Coprime D₀ D_extra`, absorbing `D₀` losslessly while keeping
       full `pddBonusProd D_extra k` on coprime prime powers.
3. **§3  Semantic PDD Contract (`PddContextValidSem`) & Stage-2 Bridges:**
   - `PddContextValidSem v pddCtx` weakens `PddContextValidIgnition` to pure semantic divisibility
     with ZERO changes to `checkPddLogCertQ` or any `QCert*` binary/Lean codec.
   - `pdd_log_gt_of_checkPddLogCertQ_sem`, all 7 `stage2_*_pdd_eta_closed_sem` lemmas, and
     unified `stage2_witness_fused_closed_sem` so `QuarticN3DeepKernel`, `QuarticN3DeepKernelW3`,
     and `QuarticN3DeepHkz3LiftKernel` plug into `BaseLcm-PDD` in one line.
4. **§4  `QuarticN3DeepKernel` & `QuarticN3DeepKernelW3` Top-Level Ladder Endpoints:**
   - `log_speedProd_lt_of_n3Deep_sharded_round_sem`, `log_speedProd_lt_of_n3Deep_sharded_ladder_sem`,
     `lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_baseLcmPdd`,
     `lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_noImproper_baseLcmPdd`, and `_split` variants.
   - Matching `QuarticN3DeepKernelW3` (`N3DeepW3ShardedLadderValid`) endpoints.
5. **§5  Fast `decide +kernel` Smoke Tests.**
-/

namespace LonelyRunner.BaseLcmPddN3

open scoped BigOperators Matrix RealInnerProductSpace
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.FlagGeometry LonelyRunner.TorusRpp LonelyRunner.FlagDispatch
open LonelyRunner.LemmaWPlus LonelyRunner.GenumCaps LonelyRunner.GenumCapsExtra
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.Voronoi2DPooling LonelyRunner.ColoopLambdaShift
open LonelyRunner.QuarticSharpCore LonelyRunner.QuarticFlagDispatch
open LonelyRunner.QuarticFlagDispatchExt LonelyRunner.QuarticColoopBridge
open LonelyRunner.QuarticIgnitionBridge LonelyRunner.QuarticN2Kernel
open LonelyRunner.QuarticStage0Boost LonelyRunner.Hkz3VoronoiN3
open LonelyRunner.Rank3FlatShiftN3 LonelyRunner.QuarticBoostN2Fusion
open LonelyRunner.QuarticN3Kernel LonelyRunner.Rank3DeepShiftN3
open LonelyRunner.QuarticN3DeepKernel LonelyRunner.Rank3DeepShiftN3W3
open LonelyRunner.QuarticN3DeepKernelW3

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-! ## §1  Computable `baseExpNat` & `baseLcm` Prime-Power Divisibility -/

section BaseExp

/-- Structural fuel loop counting how many further factors of `p` fit inside `n + 1` starting from `acc`. -/
def baseExpAux (n p acc fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    if acc * p ≤ n + 1 then 1 + baseExpAux n p (acc * p) fuel else 0

/-- Largest exponent `e : ℕ` with `p ^ e ≤ n + 1` (for `p ≥ 2`; `0` for `p < 2`). -/
def baseExpNat (n p : ℕ) : ℕ :=
  if p < 2 then 0 else baseExpAux n p 1 (n + 1)

private theorem baseExpAux_le (n p : ℕ) :
    ∀ (fuel acc : ℕ), acc ≤ n + 1 → acc * p ^ baseExpAux n p acc fuel ≤ n + 1
  | 0, acc, hacc => by simpa [baseExpAux] using hacc
  | fuel + 1, acc, hacc => by
    unfold baseExpAux
    split_ifs with hle
    · have ih := baseExpAux_le n p fuel (acc * p) hle
      have hpow : acc * p ^ (1 + baseExpAux n p (acc * p) fuel) =
          (acc * p) * p ^ baseExpAux n p (acc * p) fuel := by
        rw [Nat.add_comm, pow_succ']; ring
      rw [hpow]
      exact ih
    · simpa using hacc

private theorem lt_baseExpAux_succ (n p : ℕ) (hp : 2 ≤ p) :
    ∀ (fuel acc : ℕ), 1 ≤ acc → n + 1 < acc + fuel →
      n + 1 < acc * p ^ (baseExpAux n p acc fuel + 1)
  | 0, acc, _, hfuel => by
    have hlt : n + 1 < acc := by omega
    have hmul : acc ≤ acc * p := Nat.le_mul_of_pos_right acc (by omega)
    simpa [baseExpAux] using lt_of_lt_of_le hlt hmul
  | fuel + 1, acc, hacc, hfuel => by
    unfold baseExpAux
    split_ifs with hle
    · have hacc_p_ge : acc + 1 ≤ acc * p := by
        have h2 : acc * 2 ≤ acc * p := Nat.mul_le_mul_left acc hp
        omega
      have hacc_p_pos : 1 ≤ acc * p := by omega
      have hfuel' : n + 1 < acc * p + fuel := by omega
      have ih := lt_baseExpAux_succ n p hp fuel (acc * p) hacc_p_pos hfuel'
      have hpow : acc * p ^ (1 + baseExpAux n p (acc * p) fuel + 1) =
          (acc * p) * p ^ (baseExpAux n p (acc * p) fuel + 1) := by
        have hexp : 1 + baseExpAux n p (acc * p) fuel + 1 =
            (baseExpAux n p (acc * p) fuel + 1) + 1 := by omega
        rw [hexp, pow_succ', ← mul_assoc]
      rw [hpow]
      exact ih
    · push Not at hle
      simpa using hle

/-- For `p ≥ 2`, `p ^ baseExpNat n p ≤ n + 1`. -/
theorem pow_baseExpNat_le (n p : ℕ) (hp : 2 ≤ p) :
    p ^ baseExpNat n p ≤ n + 1 := by
  unfold baseExpNat
  have hnot : ¬ p < 2 := by omega
  simp only [hnot, ↓reduceIte]
  simpa using baseExpAux_le n p (n + 1) 1 (by omega)

/-- For `p ≥ 2`, `n + 1 < p ^ (baseExpNat n p + 1)`. -/
theorem lt_pow_succ_baseExpNat (n p : ℕ) (hp : 2 ≤ p) :
    n + 1 < p ^ (baseExpNat n p + 1) := by
  unfold baseExpNat
  have hnot : ¬ p < 2 := by omega
  simp only [hnot, ↓reduceIte]
  simpa using lt_baseExpAux_succ n p hp (n + 1) 1 (by omega) (by omega)

/-- Exact characterization `e ≤ baseExpNat n p ↔ p ^ e ≤ n + 1` for `p ≥ 2`. -/
theorem le_baseExpNat_iff (n p e : ℕ) (hp : 2 ≤ p) :
    e ≤ baseExpNat n p ↔ p ^ e ≤ n + 1 := by
  constructor
  · intro he
    exact (Nat.pow_le_pow_right (by omega) he).trans (pow_baseExpNat_le n p hp)
  · intro hpow
    by_contra hgt
    have hsucc : baseExpNat n p + 1 ≤ e := by omega
    have h1 := lt_pow_succ_baseExpNat n p hp
    have h2 := Nat.pow_le_pow_right (by omega : 0 < p) hsucc
    omega

private theorem finset_lcm_ne_zero : ∀ s : Finset ℕ, (∀ j ∈ s, j ≠ 0) → s.lcm id ≠ 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a t _ ih =>
    intro hmem
    rw [Finset.lcm_insert]
    exact Nat.lcm_ne_zero (hmem a (Finset.mem_insert_self a t))
      (ih fun j hj => hmem j (Finset.mem_insert_of_mem hj))

/-- `baseLcm n` is strictly positive for all `n`. -/
theorem baseLcm_pos (n : ℕ) : 0 < baseLcm n := by
  unfold baseLcm
  exact Nat.pos_of_ne_zero (finset_lcm_ne_zero _ fun j hj => by
    have := (Finset.mem_Icc.mp hj).1; omega)

private theorem finset_lcm_factorization_le_baseExpNat {n p : ℕ} (hp : p.Prime) :
    ∀ s : Finset ℕ, (∀ j ∈ s, 0 < j ∧ j ≤ n + 1) →
      (s.lcm id).factorization p ≤ baseExpNat n p := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a t ha ih =>
    intro hmem
    have ha_pos : 0 < a := (hmem a (Finset.mem_insert_self a t)).1
    have ha_le : a ≤ n + 1 := (hmem a (Finset.mem_insert_self a t)).2
    have ht_mem : ∀ j ∈ t, 0 < j ∧ j ≤ n + 1 :=
      fun j hj => hmem j (Finset.mem_insert_of_mem hj)
    have ht_ne : t.lcm id ≠ 0 :=
      finset_lcm_ne_zero t fun j hj => (ht_mem j hj).1.ne'
    rw [Finset.lcm_insert]
    change (Nat.lcm a (t.lcm id)).factorization p ≤ baseExpNat n p
    rw [Nat.factorization_lcm ha_pos.ne' ht_ne, Finsupp.sup_apply]
    refine max_le ?_ (ih ht_mem)
    rw [le_baseExpNat_iff n p _ hp.two_le]
    exact (Nat.le_of_dvd ha_pos (Nat.ordProj_dvd a p)).trans ha_le

/-- Exact `p`-adic valuation of `baseLcm n`: `(baseLcm n).factorization p = baseExpNat n p`
for every prime `p`. -/
theorem baseLcm_factorization_eq_baseExpNat (n p : ℕ) (hp : p.Prime) :
    (baseLcm n).factorization p = baseExpNat n p := by
  apply le_antisymm
  · exact finset_lcm_factorization_le_baseExpNat hp (Finset.Icc 2 (n + 1)) fun j hj => by
      have h := Finset.mem_Icc.mp hj
      exact ⟨by omega, h.2⟩
  · by_cases he0 : baseExpNat n p = 0
    · omega
    · have hpow_ge2 : 2 ≤ p ^ baseExpNat n p := by
        have h1 : p ≤ p ^ baseExpNat n p := by
          simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ baseExpNat n p)
        exact le_trans hp.two_le h1
      have hpow_le : p ^ baseExpNat n p ≤ n + 1 := pow_baseExpNat_le n p hp.two_le
      have hmem : p ^ baseExpNat n p ∈ Finset.Icc 2 (n + 1) :=
        Finset.mem_Icc.mpr ⟨hpow_ge2, hpow_le⟩
      have hdvd : p ^ baseExpNat n p ∣ baseLcm n := Finset.dvd_lcm hmem
      have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) (baseLcm_pos n).ne').mpr hdvd p
      simpa [Nat.factorization_pow, hp.factorization_self] using hfac

/-- Any divisor `D₀ ∣ baseLcm n` satisfies `D₀.factorization p ≤ baseExpNat n p` for every prime `p`. -/
theorem dvd_baseLcm_factorization_le {n D₀ p : ℕ} (hp : p.Prime) (hD₀ : D₀ ∣ baseLcm n) :
    D₀.factorization p ≤ baseExpNat n p := by
  have hD₀_pos : 0 < D₀ := Nat.pos_of_dvd_of_pos hD₀ (baseLcm_pos n)
  have hle := (Nat.factorization_le_iff_dvd hD₀_pos.ne' (baseLcm_pos n).ne').mpr hD₀ p
  rwa [baseLcm_factorization_eq_baseExpNat n p hp] at hle

theorem baseLcm_17_eq : baseLcm 17 = 12252240 := by decide +kernel
theorem baseLcm_18_eq : baseLcm 18 = 232792560 := by decide +kernel
theorem baseLcm_19_eq : baseLcm 19 = 232792560 := by decide +kernel
theorem baseLcm_20_eq : baseLcm 20 = 232792560 := by decide +kernel

end BaseExp

/-! ## §2  The `BaseLcm-PDD` Zero-Loss Theorem -/

section BaseLcmPddTheorem

/-- Strengthened `p`-adic residual exponent beyond `(k - 1) * ν_p(d)` for a counterexample `v : Fin n → ℕ`:
`max(pddExp D p k, min(ν_p(D), baseExpNat n p))`. -/
def pddExpBase (D n p k : ℕ) : ℕ :=
  max (pddExp D p k) (min (D.factorization p) (baseExpNat n p))

/-- Strengthened cofactor bonus product `∏_{p ∣ D} p ^ pddExpBase D n p k`. -/
def pddBonusProdBase (D n k : ℕ) : ℕ :=
  ∏ p ∈ D.primeFactors, p ^ pddExpBase D n p k

theorem pddBonusProdBase_pos (D n k : ℕ) : 0 < pddBonusProdBase D n k :=
  Finset.prod_pos fun _p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- Fast computable `BaseLcm-PDD` exponent from `(n, p, ν_p(D), k)`. -/
def pddExpNatBase (n p vp k : ℕ) : ℕ :=
  max (pddExpNat vp k) (min vp (baseExpNat n p))

/-- Fast computable `BaseLcm-PDD` bonus product from an explicit factorization list `facs`. -/
def pddBonusListBase (n : ℕ) (facs : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  facs.foldl (fun acc pv => acc * pv.1 ^ pddExpNatBase n pv.1 pv.2 k) 1

private theorem pddBonusListBase_foldl_mul (n : ℕ) (l : List (ℕ × ℕ)) (k acc : ℕ) :
    l.foldl (fun a pv => a * pv.1 ^ pddExpNatBase n pv.1 pv.2 k) acc =
      acc * pddBonusListBase n l k := by
  unfold pddBonusListBase
  suffices h : ∀ (xs : List (ℕ × ℕ)) (a b : ℕ),
      xs.foldl (fun x pv => x * pv.1 ^ pddExpNatBase n pv.1 pv.2 k) (a * b) =
        a * xs.foldl (fun x pv => x * pv.1 ^ pddExpNatBase n pv.1 pv.2 k) b by
    simpa [mul_one] using h l acc 1
  intro xs
  induction xs with
  | nil => intro a b; rfl
  | cons pv rest ih =>
    intro a b
    simp only [List.foldl_cons, mul_assoc]
    exact ih a (b * pv.1 ^ pddExpNatBase n pv.1 pv.2 k)

theorem pddBonusListBase_cons (n : ℕ) (pv : ℕ × ℕ) (rest : List (ℕ × ℕ)) (k : ℕ) :
    pddBonusListBase n (pv :: rest) k =
      pv.1 ^ pddExpNatBase n pv.1 pv.2 k * pddBonusListBase n rest k := by
  unfold pddBonusListBase
  simp only [List.foldl_cons, one_mul]
  exact pddBonusListBase_foldl_mul n rest k _

private theorem primeFactors_facsProd_aux (facs : List (ℕ × ℕ))
    (hprimes : ∀ pv ∈ facs, pv.1.Prime ∧ 0 < pv.2) :
    (facsProd facs).primeFactors = (facs.map Prod.fst).toFinset := by
  induction facs with
  | nil => simp [facsProd]
  | cons pv rest ih =>
    rcases pv with ⟨p, vp⟩
    have hpv := hprimes (p, vp) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1.Prime ∧ 0 < q.2 :=
      fun q hq => hprimes q (List.mem_cons_of_mem (p, vp) hq)
    have hpow_ne : p ^ vp ≠ 0 := pow_ne_zero _ hpv.1.ne_zero
    have hrest_pos : 0 < facsProd rest := facsProd_pos rest fun q hq => (hrest q hq).1.pos
    rw [facsProd_cons, Nat.primeFactors_mul hpow_ne hrest_pos.ne',
      Nat.primeFactors_pow p hpv.2.ne', hpv.1.primeFactors, ih hrest]
    ext q
    simp

private theorem pddBonusProdBase_facsProd (n : ℕ) (facs : List (ℕ × ℕ))
    (hnodup : (facs.map Prod.fst).Nodup)
    (hprimes : ∀ pv ∈ facs, pv.1.Prime ∧ 0 < pv.2) (k : ℕ) :
    pddBonusProdBase (facsProd facs) n k = pddBonusListBase n facs k := by
  induction facs with
  | nil => simp [facsProd, pddBonusProdBase, pddBonusListBase]
  | cons pv rest ih =>
    rcases pv with ⟨p, vp⟩
    have hpv := hprimes (p, vp) List.mem_cons_self
    have hrest_primes : ∀ q ∈ rest, q.1.Prime ∧ 0 < q.2 :=
      fun q hq => hprimes q (List.mem_cons_of_mem (p, vp) hq)
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_not_rest, hnodup_rest⟩
    have hpow_ne : p ^ vp ≠ 0 := pow_ne_zero _ hpv.1.ne_zero
    have hrest_pos : 0 < facsProd rest := facsProd_pos rest fun q hq => (hrest_primes q hq).1.pos
    have hp_not_mem_pf : p ∉ (facsProd rest).primeFactors := by
      rw [primeFactors_facsProd_aux rest hrest_primes, List.mem_toFinset]
      exact hp_not_rest
    have hp_not_dvd_rest : ¬ p ∣ facsProd rest := fun hdvd =>
      hp_not_mem_pf (Nat.mem_primeFactors.mpr ⟨hpv.1, hdvd, hrest_pos.ne'⟩)
    have hfac_p : (facsProd (⟨p, vp⟩ :: rest)).factorization p = vp := by
      rw [facsProd_cons, Nat.factorization_mul hpow_ne hrest_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hpv.1.factorization_self,
        mul_one, Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_rest, add_zero]
    have hfac_rest : ∀ q ∈ (facsProd rest).primeFactors,
        (facsProd (⟨p, vp⟩ :: rest)).factorization q = (facsProd rest).factorization q := by
      intro q hq
      have hq_ne : q ≠ p := fun hqp => hp_not_mem_pf (hqp ▸ hq)
      have hq_zero : p.factorization q = 0 := by rw [hpv.1.factorization]; simp [hq_ne]
      rw [facsProd_cons, Nat.factorization_mul hpow_ne hrest_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_zero, mul_zero, zero_add]
    have hpf_eq :
        (facsProd (⟨p, vp⟩ :: rest)).primeFactors = insert p (facsProd rest).primeFactors := by
      rw [facsProd_cons, Nat.primeFactors_mul hpow_ne hrest_pos.ne',
        Nat.primeFactors_pow p hpv.2.ne', hpv.1.primeFactors]
      ext q; simp
    unfold pddBonusProdBase at ih ⊢
    rw [hpf_eq, Finset.prod_insert hp_not_mem_pf]
    have hexp_p : pddExpBase (facsProd (⟨p, vp⟩ :: rest)) n p k = pddExpNatBase n p vp k := by
      unfold pddExpBase pddExpNatBase
      rw [← pddExpNat_eq_pddExp, hfac_p]
    have hprod_rest :
        ∏ q ∈ (facsProd rest).primeFactors,
            q ^ pddExpBase (facsProd (⟨p, vp⟩ :: rest)) n q k =
          ∏ q ∈ (facsProd rest).primeFactors, q ^ pddExpBase (facsProd rest) n q k := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hfq := hfac_rest q hq
      unfold pddExpBase
      rw [← pddExpNat_eq_pddExp, hfq, pddExpNat_eq_pddExp]
    rw [hexp_p, hprod_rest, ih hnodup_rest hrest_primes, pddBonusListBase_cons]

/-- Equivalence between `pddBonusProdBase D n k` and fast computable `pddBonusListBase n facs k`
when `checkDvdFacs D facs = true`. -/
theorem pddBonusProdBase_eq_of_facs {D n : ℕ} {facs : List (ℕ × ℕ)} (h : checkDvdFacs D facs = true)
    (k : ℕ) :
    pddBonusProdBase D n k = pddBonusListBase n facs k := by
  rcases checkDvdFacs_sound h with ⟨_, hnodup, hprimes, hprod⟩
  rw [← hprod]
  exact pddBonusProdBase_facsProd n facs hnodup hprimes k

private theorem factorization_prod_primes_local {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) (p : ℕ) :
    (∏ q ∈ Q, q).factorization p = if p ∈ Q then 1 else 0 := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hQ a (Finset.mem_insert_self a s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hs_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs_prime q hq).pos
    rw [Finset.prod_insert ha,
      Nat.factorization_mul ha_prime.ne_zero hs_pos.ne', Finsupp.add_apply, ih hs_prime]
    by_cases hpa : p = a
    · subst hpa; simp [ha, ha_prime.factorization_self]
    · have h0 : a.factorization p = 0 := by rw [ha_prime.factorization]; simp [hpa]
      simp [Finset.mem_insert, hpa, h0]

private theorem factorization_prod_prime_pows_local {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime)
    (f : ℕ → ℕ) (p : ℕ) :
    (∏ r ∈ S, r ^ f r).factorization p = if p ∈ S then f p else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ r ∈ s, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have ha_pow_ne : a ^ f a ≠ 0 := pow_ne_zero _ ha_prime.ne_zero
    have hs_pos : 0 < ∏ r ∈ s, r ^ f r :=
      Finset.prod_pos fun r hr => pow_pos (hs_prime r hr).pos _
    rw [Finset.prod_insert ha, Nat.factorization_mul ha_pow_ne hs_pos.ne',
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ih hs_prime]
    by_cases hpa : p = a
    · subst hpa; simp [ha, ha_prime.factorization_self]
    · have h0 : a.factorization p = 0 := by rw [ha_prime.factorization]; simp [hpa]
      simp [Finset.mem_insert, hpa, h0]

/-- **Coordinatewise Prime-Power Core Lemma (`baseExp_add_mul_le_factorization_prod`):**
If `¬ HasLR v`, `p` is prime, `e ≤ baseExpNat n p`, and `d ≥ 1` divides `v i` for every `i ∈ M`
(`1 ≤ M.card`), then `(M.card - 1) * d.factorization p + e ≤ (∏ i, v i).factorization p`. -/
theorem baseExp_add_mul_le_factorization_prod {n : ℕ} {v : Fin n → ℕ}
    (hv : ∀ i, 0 < v i) (hnot : ¬ HasLR v)
    {p e : ℕ} (hp : p.Prime) (he : e ≤ baseExpNat n p)
    {d : ℕ} (hd : 1 ≤ d) {M : Finset (Fin n)} (hM : ∀ i ∈ M, d ∣ v i) (_hk : 1 ≤ M.card) :
    (M.card - 1) * d.factorization p + e ≤ (∏ i, v i).factorization p := by
  classical
  have hprod_fac : (∏ i : Fin n, v i).factorization p = ∑ i : Fin n, (v i).factorization p := by
    suffices h : ∀ s : Finset (Fin n),
        (∏ i ∈ s, v i).factorization p = ∑ i ∈ s, (v i).factorization p from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have ht_pos : 0 < ∏ i ∈ t, v i := Finset.prod_pos fun i _ => hv i
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Nat.factorization_mul (hv a).ne' ht_pos.ne', Finsupp.add_apply, ih]
  have hd_le_v : ∀ i ∈ M, d.factorization p ≤ (v i).factorization p := fun i hi =>
    (Nat.factorization_le_iff_dvd (by omega) (hv i).ne').mpr (hM i hi) p
  rw [hprod_fac]
  by_cases he0 : e = 0
  · subst he0
    have hsum_M : M.card * d.factorization p ≤ ∑ i ∈ M, (v i).factorization p := by
      calc M.card * d.factorization p
          = ∑ _i ∈ M, d.factorization p := by simp
        _ ≤ ∑ i ∈ M, (v i).factorization p := Finset.sum_le_sum hd_le_v
    have hsum_univ : ∑ i ∈ M, (v i).factorization p ≤ ∑ i : Fin n, (v i).factorization p :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ M)
    have hkm1 : (M.card - 1) * d.factorization p ≤ M.card * d.factorization p :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  · have hpow_ge2 : 2 ≤ p ^ e := by
      have h1 : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ e)
      exact le_trans hp.two_le h1
    have hpow_le : p ^ e ≤ n + 1 := (le_baseExpNat_iff n p e hp.two_le).mp he
    obtain ⟨i₀, hi₀⟩ := exists_dvd_of_not_hasLR hnot hpow_ge2 hpow_le
    have he_le_v : e ≤ (v i₀).factorization p := by
      have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero e hp.ne_zero) (hv i₀).ne').mpr hi₀ p
      simpa [Nat.factorization_pow, hp.factorization_self] using hfac
    by_cases hiM : i₀ ∈ M
    · have hsum_M : (M.card - 1) * d.factorization p + e ≤ ∑ i ∈ M, (v i).factorization p := by
        rw [← Finset.add_sum_erase M (fun i => (v i).factorization p) hiM]
        have herase : (M.card - 1) * d.factorization p ≤ ∑ i ∈ M.erase i₀, (v i).factorization p := by
          calc (M.card - 1) * d.factorization p
              = (M.erase i₀).card * d.factorization p := by rw [Finset.card_erase_of_mem hiM]
            _ = ∑ _i ∈ M.erase i₀, d.factorization p := by simp
            _ ≤ ∑ i ∈ M.erase i₀, (v i).factorization p :=
                Finset.sum_le_sum fun i hi => hd_le_v i (Finset.mem_of_mem_erase hi)
        omega
      exact hsum_M.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ M))
    · have hsum_ins : (M.card - 1) * d.factorization p + e ≤
          ∑ i ∈ insert i₀ M, (v i).factorization p := by
        rw [Finset.sum_insert hiM]
        have hM_le : M.card * d.factorization p ≤ ∑ i ∈ M, (v i).factorization p := by
          calc M.card * d.factorization p
              = ∑ _i ∈ M, d.factorization p := by simp
            _ ≤ ∑ i ∈ M, (v i).factorization p := Finset.sum_le_sum hd_le_v
        have hkm1 : (M.card - 1) * d.factorization p ≤ M.card * d.factorization p :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        omega
      exact hsum_ins.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

/-- **`BaseLcm-PDD` Zero-Loss Theorem (product form, `pdd_dvd_prod_of_not_hasLR`):**
For any counterexample `v : Fin n → ℕ` (`¬ HasLR v`), `D ≥ 1`, prime set `Q` disjoint from `D`
with `D * (∏ q ∈ Q, q) ∣ ∏ i, v i`, and `d ≥ 1` dividing `v i` for all `i ∈ M` (`1 ≤ M.card`):
`d ^ (M.card - 1) * (∏ q ∈ Q, q) * pddBonusProdBase D n M.card ∣ ∏ i, v i`. -/
theorem pdd_dvd_prod_of_not_hasLR {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (hnot : ¬ HasLR v)
    (D : ℕ) (hD : 1 ≤ D) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D)
    (hdvd : D * (∏ q ∈ Q, q) ∣ ∏ i, v i)
    (d : ℕ) (hd : 1 ≤ d) (M : Finset (Fin n)) (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
    d ^ (M.card - 1) * (∏ q ∈ Q, q) * pddBonusProdBase D n M.card ∣ ∏ i, v i := by
  classical
  set Pv : ℕ := ∏ i, v i
  have hPv_pos : 0 < Pv := Finset.prod_pos fun i _ => hv i
  set NQ : ℕ := ∏ q ∈ Q, q
  have hNQ_pos : 0 < NQ := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  set PB : ℕ := pddBonusProdBase D n M.card
  have hPB_pos : 0 < PB := pddBonusProdBase_pos D n M.card
  have hd_pow_pos : 0 < d ^ (M.card - 1) := pow_pos (by omega) _
  set LHS : ℕ := d ^ (M.card - 1) * NQ * PB
  have hLHS_pos : 0 < LHS := Nat.mul_pos (Nat.mul_pos hd_pow_pos hNQ_pos) hPB_pos
  have hbase_pdd := pdd_dvd_prod v hv D hD Q hQ hdvd d hd M hM hk
  have hbase_pos : 0 < d ^ (M.card - 1) * NQ * pddBonusProd D M.card :=
    Nat.mul_pos (Nat.mul_pos hd_pow_pos hNQ_pos) (pddBonusProd_pos D M.card)
  have hfac_base : (d ^ (M.card - 1) * NQ * pddBonusProd D M.card).factorization ≤ Pv.factorization :=
    (Nat.factorization_le_iff_dvd hbase_pos.ne' hPv_pos.ne').mpr hbase_pdd
  refine (Nat.factorization_le_iff_dvd hLHS_pos.ne' hPv_pos.ne').mp ?_
  intro p
  by_cases hp : p.Prime
  · have hLHS_p :
        LHS.factorization p =
          (M.card - 1) * d.factorization p +
            (if p ∈ Q then 1 else 0) +
            (if p ∈ D.primeFactors then pddExpBase D n p M.card else 0) := by
      dsimp only [LHS]
      rw [Nat.factorization_mul (Nat.mul_pos hd_pow_pos hNQ_pos).ne' hPB_pos.ne',
        Finsupp.add_apply,
        Nat.factorization_mul hd_pow_pos.ne' hNQ_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      dsimp only [NQ, PB, pddBonusProdBase]
      rw [factorization_prod_primes_local (fun q hq => (hQ q hq).1),
        factorization_prod_prime_pows_local (fun r hr => Nat.prime_of_mem_primeFactors hr)]
    have hbase_p :
        (d ^ (M.card - 1) * NQ * pddBonusProd D M.card).factorization p =
          (M.card - 1) * d.factorization p +
            (if p ∈ Q then 1 else 0) +
            (if p ∈ D.primeFactors then pddExp D p M.card else 0) := by
      rw [Nat.factorization_mul (Nat.mul_pos hd_pow_pos hNQ_pos).ne' (pddBonusProd_pos D M.card).ne',
        Finsupp.add_apply,
        Nat.factorization_mul hd_pow_pos.ne' hNQ_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      dsimp only [NQ, pddBonusProd]
      rw [factorization_prod_primes_local (fun q hq => (hQ q hq).1),
        factorization_prod_prime_pows_local (fun r hr => Nat.prime_of_mem_primeFactors hr)]
    have hle_stock := hfac_base p
    rw [hbase_p] at hle_stock
    rw [hLHS_p]
    by_cases hpD : p ∈ D.primeFactors
    · have hp_dvd_D : p ∣ D := Nat.dvd_of_mem_primeFactors hpD
      have hp_not_Q : p ∉ Q := fun hpQ => (hQ p hpQ).2 hp_dvd_D
      simp only [hp_not_Q, ↓reduceIte, hpD, Nat.add_zero] at hle_stock ⊢
      unfold pddExpBase
      rcases max_choice (pddExp D p M.card) (min (D.factorization p) (baseExpNat n p)) with hm | hm
      · rw [hm]; exact hle_stock
      · rw [hm]
        exact baseExp_add_mul_le_factorization_prod hv hnot hp (min_le_right _ _) hd hM hk
    · simp only [hpD, ↓reduceIte, Nat.add_zero] at hle_stock ⊢
      exact hle_stock
  · rw [Nat.factorization_eq_zero_of_not_prime LHS hp]
    exact Nat.zero_le _

/-- `speedProd` divisibility form of the `BaseLcm-PDD` Zero-Loss Theorem. -/
theorem pdd_dvd_speedProd_of_not_hasLR {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    {D : ℕ} (hD : 1 ≤ D) {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
    {d : ℕ} (hd : 1 ≤ d) {M : Finset (Fin n)} (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
    d ^ (M.card - 1) * (∏ q ∈ Q, q) * pddBonusProdBase D n M.card ∣ speedProd v := by
  rw [Staged.speedProd_eq_prod] at hdvd ⊢
  exact pdd_dvd_prod_of_not_hasLR v hv.1 hv.2 D hD Q hQ hdvd d hd M hM hk

/-- Generic inequality form of the `BaseLcm-PDD` Zero-Loss Theorem (`prod_ge_baseLcmPdd`),
ready for one-line consumption by downstream kernels (including `QuarticN3DeepHkz3LiftKernel`). -/
theorem prod_ge_baseLcmPdd {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    {D : ℕ} (hD : 1 ≤ D) {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
    {d : ℕ} (hd : 1 ≤ d) {M : Finset (Fin n)} (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
    d ^ (M.card - 1) * (∏ q ∈ Q, q) * pddBonusProdBase D n M.card ≤ speedProd v :=
  Nat.le_of_dvd (Staged.speedProd_pos hv.1)
    (pdd_dvd_speedProd_of_not_hasLR hv hD hQ hdvd hd hM hk)

/-- **Coprime-Split `BaseLcm-PDD` Corollary (`baseLcm_split_dvd_speedProd_of_not_hasLR`):**
For any `D₀ ∣ baseLcm n`, any `D_extra ≥ 1` coprime to `D₀`, and any prime set `Q` disjoint from
`D₀ * D_extra` with `D_extra * (∏ q ∈ Q, q) ∣ speedProd v`:
`d ^ (M.card - 1) * ((∏ q ∈ Q, q) * D₀) * pddBonusProd D_extra M.card ∣ speedProd v`.
Note: `Nat.Coprime D₀ D_extra` is necessary (a shared prime `p` cannot be counted both inside
`D₀` and again inside `pddBonusProd D_extra`). For `D = D_512 = 32 * D_0` and all `--d-pp`
profiles whose prime powers divide primes of `baseLcm n`, take `D_extra = 1` (`facs_extra = []`),
which gives `baseLcm_mul_prod_dvd_speedProd_of_not_hasLR` (`+3.1781` nats free!). -/
theorem baseLcm_split_dvd_speedProd_of_not_hasLR {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    {D₀ D_extra : ℕ} (hD₀ : D₀ ∣ baseLcm n) (hD_extra : 1 ≤ D_extra) (hcop : Nat.Coprime D₀ D_extra)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D₀ * D_extra)
    (hdvd_extra : D_extra * (∏ q ∈ Q, q) ∣ speedProd v)
    {d : ℕ} (hd : 1 ≤ d) {M : Finset (Fin n)} (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
    d ^ (M.card - 1) * ((∏ q ∈ Q, q) * D₀) * pddBonusProd D_extra M.card ∣ speedProd v := by
  classical
  have hD₀_pos : 0 < D₀ := Nat.pos_of_dvd_of_pos hD₀ (baseLcm_pos n)
  have hD₀_dvd_sp : D₀ ∣ speedProd v := hD₀.trans (baseLcm_dvd_speedProd_of_not_hasLR hv.2)
  have hcop_Q : Nat.Coprime D₀ (∏ q ∈ Q, q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hq_not_D₀ : ¬ q ∣ D₀ := fun h => (hQ q hq).2 (h.trans (dvd_mul_right D₀ D_extra))
    exact ((hQ q hq).1.coprime_iff_not_dvd.mpr hq_not_D₀).symm
  have hcop_all : Nat.Coprime D₀ (D_extra * ∏ q ∈ Q, q) := hcop.mul_right hcop_Q
  have hdvd_full : (D₀ * D_extra) * (∏ q ∈ Q, q) ∣ speedProd v := by
    rw [mul_assoc]
    exact hcop_all.mul_dvd_of_dvd_of_dvd hD₀_dvd_sp hdvd_extra
  have hbase := pdd_dvd_speedProd_of_not_hasLR hv (Nat.mul_pos hD₀_pos hD_extra) hQ hdvd_full hd hM hk
  -- Show `D₀ * pddBonusProd D_extra M.card ∣ pddBonusProdBase (D₀ * D_extra) n M.card`
  have hbonus_dvd : D₀ * pddBonusProd D_extra M.card ∣ pddBonusProdBase (D₀ * D_extra) n M.card := by
    have hL_pos : 0 < D₀ * pddBonusProd D_extra M.card :=
      Nat.mul_pos hD₀_pos (pddBonusProd_pos D_extra M.card)
    have hR_pos : 0 < pddBonusProdBase (D₀ * D_extra) n M.card :=
      pddBonusProdBase_pos (D₀ * D_extra) n M.card
    refine (Nat.factorization_le_iff_dvd hL_pos.ne' hR_pos.ne').mp ?_
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul hD₀_pos.ne' (pddBonusProd_pos D_extra M.card).ne',
        Finsupp.add_apply]
      unfold pddBonusProd pddBonusProdBase
      rw [factorization_prod_prime_pows_local (fun r hr => Nat.prime_of_mem_primeFactors hr),
        factorization_prod_prime_pows_local (fun r hr => Nat.prime_of_mem_primeFactors hr)]
      have hfac_mul : (D₀ * D_extra).factorization p = D₀.factorization p + D_extra.factorization p := by
        rw [Nat.factorization_mul hD₀_pos.ne' (by omega : D_extra ≠ 0), Finsupp.add_apply]
      by_cases hp0 : p ∣ D₀
      · have hp_not_ex : ¬ p ∣ D_extra := fun hex => by
          have := Nat.dvd_gcd hp0 hex
          rw [hcop.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have hp_not_pf : p ∉ D_extra.primeFactors := fun h => hp_not_ex (Nat.dvd_of_mem_primeFactors h)
        have hp_mem_pf : p ∈ (D₀ * D_extra).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hp0.trans (dvd_mul_right D₀ D_extra),
            (Nat.mul_pos hD₀_pos hD_extra).ne'⟩
        simp only [hp_not_pf, ↓reduceIte, add_zero, hp_mem_pf]
        unfold pddExpBase
        refine le_trans ?_ (le_max_right _ _)
        refine le_min ?_ (dvd_baseLcm_factorization_le hp hD₀)
        rw [hfac_mul]; omega
      · have hfac0 : D₀.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp0
        rw [hfac0, zero_add]
        by_cases hp_ex : p ∈ D_extra.primeFactors
        · have hp_dvd_ex : p ∣ D_extra := Nat.dvd_of_mem_primeFactors hp_ex
          have hp_mem_pf : p ∈ (D₀ * D_extra).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_ex.trans (dvd_mul_left D_extra D₀),
              (Nat.mul_pos hD₀_pos hD_extra).ne'⟩
          simp only [hp_ex, ↓reduceIte, hp_mem_pf]
          unfold pddExpBase
          have hfac_eq : (D₀ * D_extra).factorization p = D_extra.factorization p := by
            rw [hfac_mul, hfac0, zero_add]
          have hpdd_eq : pddExp (D₀ * D_extra) p M.card = pddExp D_extra p M.card := by
            rw [← pddExpNat_eq_pddExp, ← pddExpNat_eq_pddExp, hfac_eq]
          rw [hpdd_eq]
          exact le_max_left _ _
        · simp only [hp_ex, ↓reduceIte]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  have hmul :
      d ^ (M.card - 1) * ((∏ q ∈ Q, q) * D₀) * pddBonusProd D_extra M.card ∣
        d ^ (M.card - 1) * (∏ q ∈ Q, q) * pddBonusProdBase (D₀ * D_extra) n M.card := by
    have heq :
        d ^ (M.card - 1) * ((∏ q ∈ Q, q) * D₀) * pddBonusProd D_extra M.card =
          (d ^ (M.card - 1) * ∏ q ∈ Q, q) * (D₀ * pddBonusProd D_extra M.card) := by ring
    rw [heq]
    exact mul_dvd_mul_left _ hbonus_dvd
  exact hmul.trans hbase

/-- **Zero-Loss `BaseLcm` Absorption Corollary (`baseLcm_mul_prod_dvd_speedProd_of_not_hasLR`):**
For ANY `D₀ ∣ baseLcm n` (in particular `D₀ = baseLcm n`) and any prime set `Q` disjoint from `D₀`
with `(∏ q ∈ Q, q) ∣ speedProd v`:
`d ^ (M.card - 1) * ((∏ q ∈ Q, q) * D₀) ∣ speedProd v`. -/
theorem baseLcm_mul_prod_dvd_speedProd_of_not_hasLR {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    {D₀ : ℕ} (hD₀ : D₀ ∣ baseLcm n)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D₀)
    (hQ_dvd : (∏ q ∈ Q, q) ∣ speedProd v)
    {d : ℕ} (hd : 1 ≤ d) {M : Finset (Fin n)} (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
    d ^ (M.card - 1) * ((∏ q ∈ Q, q) * D₀) ∣ speedProd v := by
  have h := baseLcm_split_dvd_speedProd_of_not_hasLR hv hD₀ (D_extra := 1) le_rfl
    (Nat.coprime_one_right D₀) (fun q hq => by simpa using hQ q hq) (by simpa using hQ_dvd) hd hM hk
  simpa [pddBonusProd] using h

end BaseLcmPddTheorem

/-! ## §3  Semantic PDD Bridge (`PddContextValidSem` & Unmodified `checkPddLogCertQ`) -/

section SemanticPddBridge

/-- Semantic PDD divisibility contract for unmodified `checkPddLogCertQ` / `QCert*` checkers.
Strictly weaker than `PddContextValidIgnition`, enabling zero-codec-change `BaseLcm-PDD`
(`some (pc.primes.prod * D₀, [])` or coprime `some (pc.primes.prod * D₀, facs_extra)`). -/
def PddContextValidSem {n : ℕ} (v : Fin n → ℕ) : Option (ℕ × List (ℕ × ℕ)) → Prop
  | none => True
  | some (N_Q, facs) =>
    ∀ (d : ℕ), 1 ≤ d → ∀ (M : Finset (Fin n)), (∀ i ∈ M, d ∣ v i) → 1 ≤ M.card →
      d ^ (M.card - 1) * N_Q * pddBonusList facs M.card ∣ speedProd v

/-- Stock compatibility: every `PddContextValidIgnition` witness immediately satisfies
`PddContextValidSem`. -/
theorem pddContextValidSem_of_ignition {n : ℕ} {v : Fin n → ℕ} (hv : ∀ i, 0 < v i)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx) :
    PddContextValidSem v pddCtx := by
  cases pddCtx with
  | none => trivial
  | some ctx =>
    rcases ctx with ⟨N_Q, facs⟩
    obtain ⟨D, Q, hQ, hNQ, hfacs, hdvd⟩ := hpdd
    intro d hd M hM hk
    have hD1 : 1 ≤ D := (checkDvdFacs_sound hfacs).1
    have h := pdd_dvd_speedProd v hv D hD1 Q hQ hdvd d hd M hM hk
    rwa [hNQ, pddBonusProd_eq_of_facs hfacs M.card] at h

/-- Inequality form of `PddContextValidSem`. -/
theorem prod_ge_of_pddContextValidSem {n : ℕ} {v : Fin n → ℕ} (hv : ∀ i, 0 < v i)
    {N_Q : ℕ} {facs : List (ℕ × ℕ)} (hpdd : PddContextValidSem v (some (N_Q, facs)))
    {d : ℕ} (hd : 1 ≤ d) {M : Finset (Fin n)} (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
    d ^ (M.card - 1) * N_Q * pddBonusList facs M.card ≤ speedProd v :=
  Nat.le_of_dvd (Staged.speedProd_pos hv) (hpdd d hd M hM hk)

/-- `BaseLcm-PDD` zero-loss `PddContextValidSem` constructor: `some (N_Q * D₀, [])` for any
`D₀ ∣ baseLcm n` and prime set `Q` disjoint from `D₀`. -/
theorem pddContextValidSem_baseLcm {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    {D₀ N_Q : ℕ} (hD₀ : D₀ ∣ baseLcm n)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D₀)
    (hNQ : ∏ q ∈ Q, q = N_Q) (hQ_dvd : (∏ q ∈ Q, q) ∣ speedProd v) :
    PddContextValidSem v (some (N_Q * D₀, [])) := by
  intro d hd M hM hk
  have h := baseLcm_mul_prod_dvd_speedProd_of_not_hasLR hv hD₀ hQ hQ_dvd hd hM hk
  simpa [pddBonusList, hNQ] using h

/-- Coprime-split `BaseLcm-PDD` `PddContextValidSem` constructor: `some (N_Q * D₀, facs_extra)`
for `D₀ ∣ baseLcm n`, `Nat.Coprime D₀ D_extra`, and `checkDvdFacs D_extra facs_extra = true`. -/
theorem pddContextValidSem_baseLcm_split {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    {D₀ D_extra N_Q : ℕ} (hD₀ : D₀ ∣ baseLcm n) (hcop : Nat.Coprime D₀ D_extra)
    {facs_extra : List (ℕ × ℕ)} (hfacs : checkDvdFacs D_extra facs_extra = true)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D₀ * D_extra)
    (hNQ : ∏ q ∈ Q, q = N_Q) (hdvd : D_extra * (∏ q ∈ Q, q) ∣ speedProd v) :
    PddContextValidSem v (some (N_Q * D₀, facs_extra)) := by
  intro d hd M hM hk
  have hDe1 : 1 ≤ D_extra := (checkDvdFacs_sound hfacs).1
  have h := baseLcm_split_dvd_speedProd_of_not_hasLR hv hD₀ hDe1 hcop hQ hdvd hd hM hk
  rwa [hNQ, pddBonusProd_eq_of_facs hfacs M.card] at h

/-- One-line `W17QuarticPrimeCert` bridge to `PddContextValidSem v (some (pc.primes.prod * D₀, []))`:
works for `D = D_0` (`pc.D = baseLcm n`), `D = D_512 = 32 * baseLcm n`, and ALL `--d-pp` profiles
with `D₀ ∣ baseLcm n` and `D₀ ∣ pc.D`! -/
theorem pddContextValidSem_of_primeCert_baseLcm {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    {pc : W17QuarticPrimeCert} (hprime : pc.check = true)
    {D₀ : ℕ} (hD₀_base : D₀ ∣ baseLcm n) (hD₀_pc : D₀ ∣ pc.D)
    (hq : ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    PddContextValidSem v (some (pc.primes.prod * D₀, [])) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hQ_D₀ : ∀ q ∈ pc.primes.toFinset, q.Prime ∧ ¬ q ∣ D₀ := fun q hq_mem =>
    ⟨(hpc.2.1 q hq_mem).1, fun h => (hpc.2.1 q hq_mem).2 (h.trans hD₀_pc)⟩
  have hQ_dvd : (∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v := by
    have h1 := TorusRpp.mul_prod_dvd_of_dvd_coprime
      (D := 1) (P := pc.primes.toFinset)
      (fun q hq_mem => ⟨(hpc.2.1 q hq_mem).1, (hpc.2.1 q hq_mem).1.not_dvd_one⟩)
      (one_dvd _) hq
    simpa using h1
  exact pddContextValidSem_baseLcm hv hD₀_base hQ_D₀ hNQ hQ_dvd

/-- One-line `W17QuarticPrimeCert` coprime-split bridge to
`PddContextValidSem v (some (pc.primes.prod * D₀, facs_extra))`. -/
theorem pddContextValidSem_of_primeCert_baseLcm_split {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    {pc : W17QuarticPrimeCert} (hprime : pc.check = true)
    {D₀ D_extra : ℕ} {facs_extra : List (ℕ × ℕ)}
    (hD₀_base : D₀ ∣ baseLcm n) (hD_pc : D₀ * D_extra ∣ pc.D)
    (hcop : Nat.Coprime D₀ D_extra) (hfacs : checkDvdFacs D_extra facs_extra = true)
    (hD_extra : D_extra ∣ speedProd v)
    (hq : ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    PddContextValidSem v (some (pc.primes.prod * D₀, facs_extra)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hQ_both : ∀ q ∈ pc.primes.toFinset, q.Prime ∧ ¬ q ∣ D₀ * D_extra := fun q hq_mem =>
    ⟨(hpc.2.1 q hq_mem).1, fun h => (hpc.2.1 q hq_mem).2 (h.trans hD_pc)⟩
  have hQ_ex : ∀ q ∈ pc.primes.toFinset, q.Prime ∧ ¬ q ∣ D_extra := fun q hq_mem =>
    ⟨(hpc.2.1 q hq_mem).1, fun h => (hQ_both q hq_mem).2 (h.trans (dvd_mul_left D_extra D₀))⟩
  have hdvd : D_extra * (∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hQ_ex hD_extra hq
  exact pddContextValidSem_baseLcm_split hv hD₀_base hcop hfacs hQ_both hNQ hdvd

/-- Semantic soundness of unmodified `checkPddLogCertQ`: requires only `PddContextValidSem`! -/
theorem pdd_log_gt_of_checkPddLogCertQ_sem {n k N_Q gVal m_c k_c c_c d_c : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (facs : List (ℕ × ℕ))
    (hpdd : PddContextValidSem v (some (N_Q, facs)))
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {bThresh : ℚ} (hd_ge : gVal ≤ C.gcd v)
    (hchk : checkPddLogCertQ k N_Q facs gVal bThresh m_c k_c c_c d_c = true) :
    (bThresh : ℝ) < Real.log (speedProd v : ℝ) := by
  unfold checkPddLogCertQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hk2, hg1, hdc_pos, hpddN_pos⟩, hB_le⟩, hpow_lt⟩
  have hlog_pddN : (bThresh : ℝ) < Real.log ((gVal ^ (k - 1) * N_Q * pddBonusList facs k : ℕ) : ℝ) := by
    have h1 := log_rat_gt_of_cert_sub_lin m_c k_c c_c d_c
      (gVal ^ (k - 1) * N_Q * pddBonusList facs k) 1 bThresh hdc_pos hpddN_pos one_pos
      hB_le (by simpa using hpow_lt)
    simpa using h1
  have hle_sp : gVal ^ (k - 1) * N_Q * pddBonusList facs k ≤ speedProd v := by
    have hsem := prod_ge_of_pddContextValidSem hv hpdd (by omega : 1 ≤ C.gcd v)
      (fun i hi => Finset.gcd_dvd hi) (by omega : 1 ≤ C.card)
    rw [hk_eq] at hsem
    have hpow_le : gVal ^ (k - 1) ≤ (C.gcd v) ^ (k - 1) := Nat.pow_le_pow_left hd_ge (k - 1)
    have hmul_le : gVal ^ (k - 1) * N_Q * pddBonusList facs k ≤
        (C.gcd v) ^ (k - 1) * N_Q * pddBonusList facs k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_le)
    exact hmul_le.trans hsem
  have hlog_le : Real.log ((gVal ^ (k - 1) * N_Q * pddBonusList facs k : ℕ) : ℝ) ≤
      Real.log (speedProd v : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hpddN_pos) (Nat.cast_le.mpr hle_sp)
  linarith

/-- Semantic soundness of `checkStage2RhoT3wPddRowEtaQ`. -/
theorem stage2_rhoT3w_pdd_eta_closed_sem {n k j M N_Q : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (facs : List (ℕ × ℕ)) (hpdd : PddContextValidSem v (some (N_Q, facs)))
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_hi Fj etaSq B0 : ℚ} {R : ℝ} {row : Stage2RhoT3wPddRow}
    (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hnot_qC : ∀ qC : ℝ, (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ qC) →
      ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hchk : checkStage2RhoT3wPddRowEtaQ n k j M N_Q facs W_hi Fj etaSq B0 row = true) :
    False := by
  unfold checkStage2RhoT3wPddRowEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hrho_ok⟩
  by_cases hge : row.Gp ≤ C.gcd v
  · have hlt := pdd_log_gt_of_checkPddLogCertQ_sem v hv facs hpdd C hk_eq hge hpdd_ok
    linarith
  · exact stage2_rhoT3w_eta_closed hv k₀ hmax C hk_eq hR0 hR_sq hW_hi (by omega)
      hshare hnot_qC hrho_ok

/-- Semantic soundness of `checkStage2LagrangePddRowEtaQ`. -/
theorem stage2_lagrange_pdd_eta_closed_sem {n k r m j M N_Q : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (facs : List (ℕ × ℕ)) (hpdd : PddContextValidSem v (some (N_Q, facs)))
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_lo W_hi Fj etaSq B0 B_lower : ℚ} {D_cell : ℝ} {row : Stage2LagrangePddRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangePddRowEtaQ n k r j M N_Q facs W_lo W_hi Fj etaSq B0 B_lower row = true) :
    False := by
  unfold checkStage2LagrangePddRowEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hk2, hGp2, hdc_pos, hpddN_pos, hth_nn, hlag_pos, hlam_pos⟩, hB0_le⟩, hpow_lt⟩,
    hsplits⟩, hcert⟩
  by_cases hge : row.Gp ≤ C.gcd v
  · have hcert_pdd : checkPddLogCertQ k N_Q facs row.Gp B0 row.m_c row.k_c row.c_c row.d_c = true := by
      unfold checkPddLogCertQ
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hk2, by omega, hdc_pos, hpddN_pos⟩, hB0_le⟩, hpow_lt⟩
    have hlt := pdd_log_gt_of_checkPddLogCertQ_sem v hv facs hpdd C hk_eq hge hcert_pdd
    linarith
  · have hrow_chk : checkStage2LagrangeDmaxRowEtaQ n k r j M (row.Gp - 1) W_lo W_hi Fj etaSq B_lower
        ⟨row.lagBound, row.isSharp, row.splitCerts, row.lamHi, row.uCert⟩ = true := by
      unfold checkStage2LagrangeDmaxRowEtaQ
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hth_nn, hlag_pos, hlam_pos⟩, hsplits⟩, hcert⟩
    exact stage2_lagrange_dmax_eta_closed hn hmr v hv k₀ hmax z hdet bStar horth hgs
      h hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi (by omega) hshare hlam_le hlog_lb hrow_chk

/-- Semantic soundness of `checkStage2WComplPddRowEtaQ`. -/
theorem stage2_wCompl_pdd_eta_closed_sem {n k j M N_Q : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (facs : List (ℕ × ℕ)) (hpdd : PddContextValidSem v (some (N_Q, facs)))
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_lo W_hi Fj etaSq B0 : ℚ} {row : Stage2RhoT3wPddRow}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hchk : checkStage2WComplPddRowEtaQ n k j M N_Q facs W_lo W_hi Fj etaSq B0 row = true) :
    False := by
  unfold checkStage2WComplPddRowEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hwcompl_ok⟩
  by_cases hge : row.Gp ≤ C.gcd v
  · have hlt := pdd_log_gt_of_checkPddLogCertQ_sem v hv facs hpdd C hk_eq hge hpdd_ok
    linarith
  · exact stage2_wCompl_eta_closed hv k₀ hmax C hk_eq hW_lo (by omega) hshare hwcompl_ok

/-- Semantic soundness of `checkStage2TailGePddRowEtaQ`. -/
theorem stage2_tailGe_pdd_eta_closed_sem {n k j M N_Q s_t : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (facs : List (ℕ × ℕ)) (hpdd : PddContextValidSem v (some (N_Q, facs)))
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_hi W_cut Fj etaSq B0 : ℚ} {row : Stage2RhoT3wPddRow}
    (htail : tailGe n s_t (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ (W_cut : ℝ))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hB0 : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hchk : checkStage2TailGePddRowEtaQ n k j M N_Q facs s_t W_hi W_cut Fj etaSq B0 row = true) :
    False := by
  unfold checkStage2TailGePddRowEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hdmax_ok⟩
  by_cases hd_ge : row.Gp ≤ C.gcd v
  · have hlog_gt := pdd_log_gt_of_checkPddLogCertQ_sem v hv facs hpdd C hk_eq hd_ge hpdd_ok
    linarith
  · exact stage2_tailGe_dmax_eta_closed hv k₀ hmax C hk_eq htail hW_hi (by omega) hshare hdmax_ok

/-- Semantic soundness of `checkStage2LagrangeTailLePddEtaQ`. -/
theorem stage2_lagrange_tailLe_pdd_eta_closed_sem {n k r m j M N_Q : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (facs : List (ℕ × ℕ)) (hpdd : PddContextValidSem v (some (N_Q, facs)))
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {D_cell : ℝ} {row : Stage2LagrangeTailLePddRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (htail : tailLe n row.cert.s_t (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ (row.cert.W_cut : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hB0 : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangeTailLePddEtaQ n k r j M N_Q facs W_lo W_hi Fj etaSq B0 B_tgt row = true) :
    False := by
  unfold checkStage2LagrangeTailLePddEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hdmax_ok⟩
  by_cases hd_ge : row.Gp ≤ C.gcd v
  · have hlog_gt := pdd_log_gt_of_checkPddLogCertQ_sem v hv facs hpdd C hk_eq hd_ge hpdd_ok
    linarith
  · exact stage2_lagrange_tailLe_dmax_eta_closed hn hmr v hv k₀ hmax z hdet bStar horth hgs
      h hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi htail (by omega) hshare hlam_le
      hlog_lb hdmax_ok

/-- Semantic soundness of `checkStage2BranchCoupledPddEtaQ`. -/
theorem stage2_branch_coupled_pdd_eta_closed_sem {n k r m j M N_Q : ℕ} {allowEdmonds : Bool}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (facs : List (ℕ × ℕ)) (hpdd : PddContextValidSem v (some (N_Q, facs)))
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {R : ℝ} {row : Stage2BranchCoupledPddRow}
    (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_a : ∀ lagB cert lamHi uCert, row.core.branchA = .lagMemC lagB cert lamHi uCert →
      D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨i.1, by omega⟩)) ≤ (lamHi : ℝ))
    (hlam_b : ∀ lagB cert lamHi uCert, row.core.lagNotC = some (lagB, cert, lamHi, uCert) →
      D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨i.1, by omega⟩)) ≤ (lamHi : ℝ))
    (hB0 : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1))
    (hchk : checkStage2BranchCoupledPddEtaQ n k r j M N_Q facs allowEdmonds W_lo W_hi Fj etaSq B0 B_tgt row = true) :
    False := by
  unfold checkStage2BranchCoupledPddEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hcore_ok⟩
  by_cases hd_ge : row.Gp ≤ C.gcd v
  · have hlog_gt := pdd_log_gt_of_checkPddLogCertQ_sem v hv facs hpdd C hk_eq hd_ge hpdd_ok
    linarith
  · exact stage2_branch_coupled_dmax_eta_closed hn hmr v hv k₀ hmax z hdet bStar horth hgs h hh_li
      hh_v hh_z C hk_eq hD_nn hdetH_le hR0 hR_sq hW_lo hW_hi (by omega) hshare hlam_a hlam_b
      hlog_lb hnot_pt hnot_ed hcore_ok

/-- Semantic soundness of `checkStage2LagrangeTailLeCoupledPddEtaQ`. -/
theorem stage2_lagrange_tailLe_coupled_pdd_eta_closed_sem {n k r m j M N_Q : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (facs : List (ℕ × ℕ)) (hpdd : PddContextValidSem v (some (N_Q, facs)))
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {row : Stage2LagrangeTailLePddRow}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (htail : tailLe n row.cert.s_t (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ (row.cert.W_cut : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hB0 : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangeTailLeCoupledPddEtaQ n k r j M N_Q facs W_lo W_hi Fj etaSq B0 B_tgt row = true) :
    False := by
  unfold checkStage2LagrangeTailLeCoupledPddEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hdmax_ok⟩
  by_cases hd_ge : row.Gp ≤ C.gcd v
  · have hlog_gt := pdd_log_gt_of_checkPddLogCertQ_sem v hv facs hpdd C hk_eq hd_ge hpdd_ok
    linarith
  · exact stage2_lagrange_tailLe_coupled_dmax_eta_closed hn hmr v hv k₀ hmax z hdet bStar horth hgs
      h hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi htail (by omega) hshare hlam_le
      hlog_lb hdmax_ok

private theorem gcd_le_subsetDmaxN3_sem {n : ℕ} (hn11 : 11 ≤ n) (hn20 : n ≤ 20)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ∀ e : ℕ, e < (subsetDmaxTableN2 n).length →
      ∀ C : Finset (Fin n), C.card = n - e →
      ∀ d : ℕ, (∀ i ∈ C, d ∣ v i) → d ≤ (subsetDmaxTableN2 n).getD e 1 := by
  by_cases h17 : n = 17
  · subst h17; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_17_ok
  by_cases h18 : n = 18
  · subst h18; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_18_ok
  by_cases h19 : n = 19
  · subst h19; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_19_ok
  by_cases h20 : n = 20
  · subst h20; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_20_ok
  have htab : subsetDmaxTableN2 n = subsetDmaxTable n := by
    unfold subsetDmaxTableN2; split <;> first | omega | rfl
  rw [htab]; exact gcd_le_subsetDmax_n hn11 hn20 hprev hv hprim hce

private theorem lamHi_le_of_prod_lb_sem {m dCell pPrevNat : ℕ} {lamHi : ℚ}
    {D_cell prodT : ℝ}
    (_hD_nn : 0 ≤ D_cell) (hD_le : D_cell ≤ (dCell : ℝ))
    (hp_pos : 0 < pPrevNat) (hprod_pos : 0 < prodT)
    (hprod_lb : (pPrevNat : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ prodT)
    (hlamQ : (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ lamHi * (pPrevNat : ℚ)) :
    D_cell / prodT ≤ (lamHi : ℝ) := by
  have hS_pos : (0 : ℝ) < (hkz3Scale : ℝ) ^ m := pow_pos (by norm_num [hkz3Scale]) m
  have hp_posR : (0 : ℝ) < (pPrevNat : ℝ) := Nat.cast_pos.mpr hp_pos
  have hlamR : (dCell : ℝ) * (hkz3Scale : ℝ) ^ m ≤ (lamHi : ℝ) * (pPrevNat : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hlamQ; push_cast at h; exact h
  rw [div_le_iff₀ hprod_pos]
  have h1 : D_cell ≤ (lamHi : ℝ) * ((pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m) := by
    have h2 : (dCell : ℝ) ≤ (lamHi : ℝ) * (pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m :=
      (le_div_iff₀ hS_pos).mpr hlamR
    linarith [show (lamHi : ℝ) * ((pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m) =
      (lamHi : ℝ) * (pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m by ring]
  have hlam_nn : (0 : ℝ) ≤ (lamHi : ℝ) := by
    have h0 : (0 : ℝ) ≤ (lamHi : ℝ) * (pPrevNat : ℝ) := le_trans (by positivity) hlamR
    exact nonneg_of_mul_nonneg_left h0 hp_posR
  exact h1.trans (mul_le_mul_of_nonneg_left hprod_lb hlam_nn)

set_option maxHeartbeats 800000 in
/-- **Unified Semantic Stage-2 Fused-Witness Dispatcher (`stage2_witness_fused_closed_sem`):**
Closes ALL 16 `QuarticStage2WitnessFused` constructors directly under `PddContextValidSem`.
Designed so `QuarticN3DeepKernel`, `QuarticN3DeepKernelW3`, and `QuarticN3DeepHkz3LiftKernel`
all reuse this single soundness theorem in one line. -/
theorem stage2_witness_fused_closed_sem {n r m j dCell sMax pPrevNat : ℕ}
    (mode : QuarticPoolMode)
    (hn : 3 ≤ n) (hmr : m + r = n - 1) (_hj1 : 1 ≤ j) (_hjm : j ≤ m)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hb_pos : ∀ i : Fin (n - 1),
      0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell) (hD_le : D_cell ≤ (dCell : ℝ))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hprod_lb : (pPrevNat : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
      ∏ l : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨l.1, by omega⟩))
    (Vj : Submodule ℝ (Fin n → ℝ)) (hVj_dim : Module.finrank ℝ Vj = j + 1)
    (hcol_Vj : (coloopSet Vj).card ≤ sMax)
    (C : Finset (Fin n)) (hC2 : 2 ≤ C.card) (hC_rk : matroidRank Vj C = 1)
    {W_lo W_hi Fj B0 B_lb : ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hB0_log : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hBlb : (B_lb : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (hge : TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidSem v pddCtx)
    (hshare_fn : ∀ (M_th2 : ℕ), 0 < M_th2 →
      classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤
        ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M_th2 j W_hi Fj (mode.etaSq j) : ℝ))
    {R_eff : ℝ} (hReff0 : 0 ≤ R_eff)
    (hC_not_qC : ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
      ¬ (Real.sqrt qC * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    {isIgn : Bool} {effFj : ℚ}
    (hReff_sq : R_eff ^ 2 ≤ (effFj : ℝ) / 4)
    (hC_boost : isIgn = true →
      R_eff ^ 2 ≤ (Fj : ℝ) / 4 ∧
      (∀ qEff : ℝ,
        (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
          (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
        ¬ (Real.sqrt qEff * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
      (∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R_eff * Real.sqrt qSumEff ≤ 1)))
    {w : QuarticStage2WitnessFused}
    (hrhoOk : (match w with
      | .n2 (.ign (.rhoT3wDmax _)) | .n2 (.ign (.rhoT3wPdd _ _)) => decide (effFj ≤ Fj)
      | _ => true) = true)
    (hboostOk : (!witnessRequiresUncondBoost w || isIgn) = true)
    (hchk : w.check mode n C.card r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lb
      tailLeCtx geList pddCtx = true) :
    False := by
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hC_le_n : C.card ≤ n := (Finset.card_le_univ C).trans_eq (Fintype.card_fin n)
  have hprod_pos : 0 < ∏ l : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨l.1, by omega⟩) :=
    Finset.prod_pos fun l _ => hb_pos ⟨l.1, by omega⟩
  cases w with
  | n2 w2 =>
    cases w2 with
    | ign w0 =>
      cases w0 with
      | dmax M_th2 row =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_dmax⟩
        have hlam_le := lamHi_le_of_prod_lb_sem hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
        have hd_le := gcd_le_subsetDmaxN3_sem hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
        exact stage2_lagrange_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
          bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
          hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_dmax
      | pdd M_th2 row =>
        cases hpdd_eq : pddCtx with
        | none =>
          simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
            QuarticStage2WitnessIgnition.check, hpdd_eq] at hchk
        | some ctx =>
          rcases ctx with ⟨N_Q, facs⟩
          rw [hpdd_eq] at hpdd
          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
            QuarticStage2WitnessIgnition.check, hpdd_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
          rcases hchk with ⟨⟨hMth_pos, hp_pos, hlamQ⟩, hrow_pdd⟩
          have hlam_le := lamHi_le_of_prod_lb_sem hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
          exact stage2_lagrange_pdd_eta_closed_sem (by omega) hmr v hv.1 k₀ hmax
            facs hpdd z hdet bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
            (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_pdd
      | rhoT3wDmax M_th2 =>
        simp only [decide_eq_true_eq] at hrhoOk
        have hReff_sq_Fj : R_eff ^ 2 ≤ (Fj : ℝ) / 4 :=
          hReff_sq.trans (by have := Rat.cast_le (K := ℝ).mpr hrhoOk; linarith)
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨hn11, hn20, he_lt⟩, hrho_ok⟩
        have hMth_pos : 0 < M_th2 := by
          unfold checkStage2RhoT3wEtaQ at hrho_ok; exact (decide_eq_true_eq.mp hrho_ok).2.2.2.2.1
        have hd_le := gcd_le_subsetDmaxN3_sem hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
        exact stage2_rhoT3w_eta_closed hv.1 k₀ hmax C rfl hReff0 hReff_sq_Fj hW_hi hd_le
          (hshare_fn M_th2 hMth_pos) hC_not_qC hrho_ok
      | rhoT3wPdd M_th2 row =>
        simp only [decide_eq_true_eq] at hrhoOk
        have hReff_sq_Fj : R_eff ^ 2 ≤ (Fj : ℝ) / 4 :=
          hReff_sq.trans (by have := Rat.cast_le (K := ℝ).mpr hrhoOk; linarith)
        cases hpdd_eq : pddCtx with
        | none =>
          simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
            QuarticStage2WitnessIgnition.check, hpdd_eq] at hchk
        | some ctx =>
          rcases ctx with ⟨N_Q, facs⟩
          rw [hpdd_eq] at hpdd
          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
            QuarticStage2WitnessIgnition.check, hpdd_eq] at hchk
          have hMth_pos : 0 < M_th2 := by
            unfold checkStage2RhoT3wPddRowEtaQ checkStage2RhoT3wEtaQ at hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.2.2.2.2.2.1
          exact stage2_rhoT3w_pdd_eta_closed_sem v hv.1 k₀ hmax facs hpdd C rfl hReff0 hReff_sq_Fj
            hW_hi (hshare_fn M_th2 hMth_pos) hC_not_qC hB0_log hchk
      | pddLadder M_th2 row =>
        cases hpdd_eq : pddCtx with
        | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq] at hchk
        | some ctx =>
          rcases ctx with ⟨N_Q, facs⟩
          rw [hpdd_eq] at hpdd
          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq,
            Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨hMth_pos, hp_pos⟩, hlam_allQ⟩, ⟨_, _⟩⟩, htop_ok⟩, hbuckets⟩
          have hlam_all : ∀ b ∈ row.buckets,
              D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
                (bStar ⟨i.1, by omega⟩)) ≤ (b.lamHi : ℝ) :=
            fun b hb => lamHi_le_of_prod_lb_sem hD_nn hD_le hp_pos hprod_pos hprod_lb (hlam_allQ b hb)
          by_cases hge_g : row.gTop ≤ C.gcd v
          · cases htp : row.topPdd with
            | none =>
              rw [htp] at htop_ok
              rcases decide_eq_true_eq.mp htop_ok with ⟨hn11, hn20, _, _, he_lt, hgTop_eq⟩
              have hdle := gcd_le_subsetDmaxN3_sem hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
              omega
            | some tc =>
              rcases tc with ⟨mT, kT, cT, dT⟩
              rw [htp] at htop_ok
              have hlt_p := pdd_log_gt_of_checkPddLogCertQ_sem v hv.1 facs hpdd C rfl hge_g htop_ok
              linarith
          · have hd_pos : 1 ≤ C.gcd v := by
              rcases hC_ne with ⟨i₀, hi₀⟩
              exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hi₀) (hv.1 i₀)
            rcases exists_bucket_of_checkPddLadderBucketsEtaQ hd_pos (by omega) hbuckets with
              ⟨b, hb_mem, hdlo_le, hdhi_ge, hpdd_ok, hdrow_ok⟩
            have hb_lb : (b.bLower : ℝ) ≤ Real.log (speedProd v : ℝ) := by
              by_cases h1 : b.dLo ≤ 1
              · simp only [h1, ↓reduceIte] at hpdd_ok
                exact (Rat.cast_le (K := ℝ).mpr hpdd_ok).trans hBlb
              · simp only [h1, ↓reduceIte] at hpdd_ok
                exact (pdd_log_gt_of_checkPddLogCertQ_sem v hv.1 facs hpdd C rfl hdlo_le hpdd_ok).le
            let drow : Stage2LagrangeDmaxRow := ⟨b.lagBound, b.isSharp, b.splitCerts, b.lamHi, b.uCert⟩
            exact stage2_lagrange_dmax_eta_closed (row := drow) (by omega) hmr v hv.1 k₀ hmax z hdet
              bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi hdhi_ge
              (hshare_fn M_th2 hMth_pos) (hlam_all b hb_mem) hb_lb hdrow_ok
      | wComplDmax M_th2 =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨hn11, hn20, he_lt⟩, hwc_ok⟩
        have hMth_pos : 0 < M_th2 := by
          unfold checkStage2WComplEtaQ at hwc_ok; exact (decide_eq_true_eq.mp hwc_ok).2.2.2.2.1
        have hd_le := gcd_le_subsetDmaxN3_sem hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
        exact stage2_wCompl_eta_closed hv.1 k₀ hmax C rfl hW_lo hd_le
          (hshare_fn M_th2 hMth_pos) hwc_ok
      | wComplPdd M_th2 row =>
        cases hpdd_eq : pddCtx with
        | none =>
          simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
            QuarticStage2WitnessIgnition.check, hpdd_eq] at hchk
        | some ctx =>
          rcases ctx with ⟨N_Q, facs⟩
          rw [hpdd_eq] at hpdd
          simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
            QuarticStage2WitnessIgnition.check, hpdd_eq] at hchk
          have hMth_pos : 0 < M_th2 := by
            unfold checkStage2WComplPddRowEtaQ checkStage2WComplEtaQ at hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.2.2.2.2.2.1
          exact stage2_wCompl_pdd_eta_closed_sem v hv.1 k₀ hmax facs hpdd C rfl hW_lo
            (hshare_fn M_th2 hMth_pos) hB0_log hchk
      | coloopComplement =>
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
          QuarticStage2WitnessIgnition.check, decide_eq_true_eq] at hchk
        rcases hchk with ⟨hC_eq, hsj⟩
        have hge_c := coloopSet_card_ge_of_rank_one_max_card (by omega) Vj hVj_dim C hC_eq hC_rk
        omega
    | tailGeDmax M_th2 s_t W_cut =>
      simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
        Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hn11, hn20, he_lt, hmem_ge⟩, hcut_ok⟩
      have hMth_pos : 0 < M_th2 := by
        unfold checkStage2TailGeDmaxEtaQ at hcut_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut_ok; exact hcut_ok.1.1
      have hd_le := gcd_le_subsetDmaxN3_sem hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
        (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
      exact stage2_tailGe_dmax_eta_closed hv.1 k₀ hmax C rfl (hge _ hmem_ge).2.2.2 hW_hi
        hd_le (hshare_fn M_th2 hMth_pos) hcut_ok
    | tailGePdd M_th2 s_t W_cut row =>
      cases hpdd_eq : pddCtx with
      | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq] at hchk
      | some ctx =>
        rcases ctx with ⟨N_Q, facs⟩
        rw [hpdd_eq] at hpdd
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq,
          Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨hmem_ge, hcut_ok⟩
        have hMth_pos : 0 < M_th2 := by
          unfold checkStage2TailGePddRowEtaQ checkStage2TailGeDmaxEtaQ at hcut_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut_ok; exact hcut_ok.2.1.1
        exact stage2_tailGe_pdd_eta_closed_sem v hv.1 k₀ hmax facs hpdd C rfl (hge _ hmem_ge).2.2.2
          hW_hi (hshare_fn M_th2 hMth_pos) hB0_log hcut_ok
    | tailLeLagrangeDmax M_th2 row =>
      simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check,
        Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨htle_eq, hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_ok⟩
      have hlam_le := lamHi_le_of_prod_lb_sem hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
      rw [htle_eq] at htailLe
      have hd_le := gcd_le_subsetDmaxN3_sem hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
        (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
      exact stage2_lagrange_tailLe_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
        bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi htailLe
        hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_ok
    | tailLeLagrangePdd M_th2 row =>
      cases hpdd_eq : pddCtx with
      | none => simp [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq] at hchk
      | some ctx =>
        rcases ctx with ⟨N_Q, facs⟩
        rw [hpdd_eq] at hpdd
        simp only [QuarticStage2WitnessFused.check, QuarticStage2WitnessN2.check, hpdd_eq,
          Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨htle_eq, hMth_pos, hp_pos, hlamQ⟩, hrow_ok⟩
        have hlam_le := lamHi_le_of_prod_lb_sem hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
        rw [htle_eq] at htailLe
        exact stage2_lagrange_tailLe_pdd_eta_closed_sem (by omega) hmr v hv.1 k₀ hmax
          facs hpdd z hdet bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
          htailLe (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_ok
  | t3wBoostUncond cuts =>
    have hign : isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
    obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
    unfold QuarticStage2WitnessFused.check at hchk
    exact t3wBoost_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi hnot_pt (fun _ => hnot_ed) hchk
  | t3wBoostSharp cutsA cutsB =>
    have hign : isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
    obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
    unfold QuarticStage2WitnessFused.check at hchk
    exact t3wBoostSharp_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi hnot_pt (fun _ => hnot_ed) hchk
  | rhoT3wBoostSharpDmax M_th2 cutsA cutsB =>
    have hign : isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
    obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
    unfold QuarticStage2WitnessFused.check at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hn11, hn20, he_lt⟩, hrho_ok⟩
    have hM_pos : 0 < M_th2 := by
      unfold checkRhoT3wBoostSharpEtaQ at hrho_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrho_ok; exact hrho_ok.1.1.2.2.2.2.1
    have hd_le := gcd_le_subsetDmaxN3_sem hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
      (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
    exact rhoT3wBoostSharp_eta_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi hd_le
      (hshare_fn M_th2 hM_pos) hnot_pt (fun _ => hnot_ed) hrho_ok
  | rhoT3wBoostSharpPdd M_th2 cutsA cutsB row =>
    have hign : isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
    obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
    unfold QuarticStage2WitnessFused.check at hchk
    cases hpdd_eq : pddCtx with
    | none => simp [hpdd_eq] at hchk
    | some ctx =>
      rcases ctx with ⟨N_Q, facs⟩
      rw [hpdd_eq] at hpdd
      simp only [hpdd_eq] at hchk
      unfold checkRhoT3wBoostSharpPddRowEtaQ at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hGp2, hpdd_cert⟩, hrho_ok⟩
      have hM_pos : 0 < M_th2 := by
        unfold checkRhoT3wBoostSharpEtaQ at hrho_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrho_ok; exact hrho_ok.1.1.2.2.2.2.1
      by_cases hge_g : row.Gp ≤ C.gcd v
      · have hlt_p := pdd_log_gt_of_checkPddLogCertQ_sem v hv.1 facs hpdd C rfl hge_g hpdd_cert
        linarith
      · exact rhoT3wBoostSharp_eta_closed hv.1 k₀ hmax rfl hReff0 hReff_Fj hW_hi (by omega)
          (hshare_fn M_th2 hM_pos) hnot_pt (fun _ => hnot_ed) hrho_ok
  | branchCoupledDmax M_th2 row =>
    have hign : isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
    obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
    unfold QuarticStage2WitnessFused.check at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hM_pos, hn11, hn20, _, _, he_lt, hp_pos⟩, hlam_both⟩, hbr_ok⟩
    unfold Stage2BranchCoupledRow.checkLamHi at hlam_both
    simp only [Bool.and_eq_true] at hlam_both
    have hlam_a : ∀ lagB cert lamHi uCert, row.branchA = .lagMemC lagB cert lamHi uCert →
        D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1, by omega⟩)) ≤ (lamHi : ℝ) := by
      intro lagB cert lamHi uCert heq
      have hq := hlam_both.1; rw [heq] at hq
      exact lamHi_le_of_prod_lb_sem hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
    have hlam_b : ∀ lagB cert lamHi uCert, row.lagNotC = some (lagB, cert, lamHi, uCert) →
        D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar ⟨i.1, by omega⟩)) ≤ (lamHi : ℝ) := by
      intro lagB cert lamHi uCert heq
      have hq := hlam_both.2; rw [heq] at hq
      exact lamHi_le_of_prod_lb_sem hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
    have hd_le := gcd_le_subsetDmaxN3_sem hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
      (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
    exact stage2_branch_coupled_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
      bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hReff0 hReff_Fj hW_lo hW_hi
      hd_le (hshare_fn M_th2 hM_pos) hlam_a hlam_b hBlb hnot_pt (fun _ => hnot_ed) hbr_ok
  | branchCoupledPdd M_th2 row =>
    have hign : isIgn = true := by simpa [witnessRequiresUncondBoost] using hboostOk
    obtain ⟨hReff_Fj, hnot_pt, hnot_ed⟩ := hC_boost hign
    unfold QuarticStage2WitnessFused.check at hchk
    cases hpdd_eq : pddCtx with
    | none => simp [hpdd_eq] at hchk
    | some ctx =>
      rcases ctx with ⟨N_Q, facs⟩
      rw [hpdd_eq] at hpdd
      simp only [hpdd_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hM_pos, hp_pos⟩, hlam_both⟩, hbr_ok⟩
      unfold Stage2BranchCoupledRow.checkLamHi at hlam_both
      simp only [Bool.and_eq_true] at hlam_both
      have hlam_a : ∀ lagB cert lamHi uCert, row.core.branchA = .lagMemC lagB cert lamHi uCert →
          D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (bStar ⟨i.1, by omega⟩)) ≤ (lamHi : ℝ) := by
        intro lagB cert lamHi uCert heq
        have hq := hlam_both.1; rw [heq] at hq
        exact lamHi_le_of_prod_lb_sem hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
      have hlam_b : ∀ lagB cert lamHi uCert, row.core.lagNotC = some (lagB, cert, lamHi, uCert) →
          D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (bStar ⟨i.1, by omega⟩)) ≤ (lamHi : ℝ) := by
        intro lagB cert lamHi uCert heq
        have hq := hlam_both.2; rw [heq] at hq
        exact lamHi_le_of_prod_lb_sem hD_nn hD_le hp_pos hprod_pos hprod_lb (decide_eq_true_eq.mp hq)
      exact stage2_branch_coupled_pdd_eta_closed_sem (by omega) hmr v hv.1 k₀ hmax
        facs hpdd z hdet bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hReff0 hReff_Fj
        hW_lo hW_hi (hshare_fn M_th2 hM_pos) hlam_a hlam_b hB0_log hBlb hnot_pt (fun _ => hnot_ed) hbr_ok
  | tailLeLagrangeCoupledDmax M_th2 row =>
    simp only [QuarticStage2WitnessFused.check, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨htle_eq, hMth_pos, hn11, hn20, _, _, he_lt, hp_pos, hlamQ⟩, hrow_ok⟩
    have hlam_le := lamHi_le_of_prod_lb_sem hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
    rw [htle_eq] at htailLe
    have hd_le := gcd_le_subsetDmaxN3_sem hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
      (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
    exact stage2_lagrange_tailLe_coupled_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
      bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi htailLe
      hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_ok
  | tailLeLagrangeCoupledPdd M_th2 row =>
    cases hpdd_eq : pddCtx with
    | none => simp [QuarticStage2WitnessFused.check, hpdd_eq] at hchk
    | some ctx =>
      rcases ctx with ⟨N_Q, facs⟩
      rw [hpdd_eq] at hpdd
      simp only [QuarticStage2WitnessFused.check, hpdd_eq,
        Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨htle_eq, hMth_pos, hp_pos, hlamQ⟩, hrow_ok⟩
      have hlam_le := lamHi_le_of_prod_lb_sem hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
      rw [htle_eq] at htailLe
      exact stage2_lagrange_tailLe_coupled_pdd_eta_closed_sem (by omega) hmr v hv.1 k₀ hmax
        facs hpdd z hdet bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
        htailLe (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_ok

end SemanticPddBridge

/-! ## §4  `QuarticN3DeepKernel` & `QuarticN3DeepKernelW3` Semantic `BaseLcm-PDD` Endpoints -/

section N3DeepBaseLcmEndpoints

private theorem hgs_restrict_sem {n j m : ℕ} (hjm : j ≤ m)
    (q : Fin n → ℝ) (vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hgs : ∀ k : Fin (n - 1),
      wProjOff q vR (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q vR (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (hm_le : m ≤ n - 1) (k : Fin j) :
    wProjOff q vR (fun s => (z ⟨k.1, by omega⟩ s : ℝ)) - bStar ⟨k.1, by omega⟩ ∈
      Submodule.span ℝ ((fun i : Fin j => wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) '' {i : Fin j | i < k}) := by
  have hk := hgs ⟨k.1, by omega⟩
  refine Submodule.span_mono ?_ hk
  rintro x ⟨i, hi, rfl⟩
  have hik : i.1 < k.1 := hi
  exact ⟨⟨i.1, by omega⟩, Fin.lt_def.mpr hik, rfl⟩

private theorem sum_Iic_eq_sum_prefix_sem {m : ℕ} (tSeq : Fin m → ℝ) (jIdx : Fin m) :
    ∑ i ∈ Finset.Iic jIdx, tSeq i = ∑ i : Fin (jIdx.1 + 1), tSeq ⟨i.1, by omega⟩ := by
  refine Finset.sum_bij (fun i _ => ⟨i.1, by have := Finset.mem_Iic.mp (by assumption : i ∈ Finset.Iic jIdx); omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b _; refine ⟨⟨b.1, by omega⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp; omega)), Fin.ext rfl⟩

private theorem hgauss_restrict_sem {n m j : ℕ} (hjm : j ≤ m)
    (q : Fin n → ℝ) (vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)) (hm : m ≤ n - 1)
    (hgauss : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      ∃ (r_i : ℤ) (μ : ℝ),
        wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (r_i : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
          Submodule.span ℝ ((fun l : Fin m => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin m | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar ⟨i.1, by omega⟩) ≤
          wNormSq q (bStar ⟨i.1 + 1, by omega⟩) + μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩)) :
    ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (r_i : ℤ) (μ : ℝ),
        wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (r_i : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
          Submodule.span ℝ ((fun l : Fin j => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar ⟨i.1, by omega⟩) ≤
          wNormSq q (bStar ⟨i.1 + 1, by omega⟩) + μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩) := by
  intro i hi
  obtain ⟨r_i, μ, hmem, hμ, hgl⟩ := hgauss ⟨i.1, lt_of_lt_of_le i.isLt hjm⟩ (by dsimp; omega)
  refine ⟨r_i, μ, ?_, hμ, hgl⟩
  have heq : (fun l : Fin m => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin m | l < ⟨i.1, lt_of_lt_of_le i.isLt hjm⟩} =
      (fun l : Fin j => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i} := by
    ext x; constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l.1, lt_trans hl i.isLt⟩, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l.1, lt_of_lt_of_le l.isLt hjm⟩, hl, rfl⟩
  rwa [heq] at hmem

set_option maxHeartbeats 1200000 in
private theorem cell_chain_contradiction_n3Deep_sem {n r m : ℕ}
    (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (h : Fin r → Fin n → ℤ)
    (hh_li : LinearIndependent ℝ (fun c : Fin r => fun i : Fin n => (h c i : ℝ)))
    (hh_v : ∀ c : Fin r, ∑ i : Fin n, h c i * (v i : ℤ) = 0)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi : ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (hge : TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidSem v pddCtx)
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppN3DeepEntry}
    (hhw_all : hwTable.all (QuarticHWEntryIgnition.check n W_lo W_hi tailLeCtx) = true)
    (hrpp_all : rppTable.all (QuarticRppN3DeepEntry.check n W_lo W_hi geList) = true)
    {c : QuarticCellChainN3Cert}
    (hr_eq : c.r = r)
    (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
      (∀ (c₀ : Fin r) (l : Fin m), ∑ i : Fin n, h c₀ i * z ⟨l.1, by omega⟩ i = 0) →
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
        (coloopSet Vj).card ≤ c.sMax)
    (hcell_ok : checkQuarticCellChainN3Deep n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList pddCtx hwTable rppTable c = true) :
    False := by
  have hm_eq : n - 1 - c.r = m := by omega
  unfold checkQuarticCellChainN3Deep at hcell_ok
  rw [hm_eq] at hcell_ok
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hcell_ok
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcell_ok
    rcases hcell_ok with ⟨⟨⟨⟨_, _, hm0, _, hwr, hinit_r, hinit_m, hX_posQ, hXH_ge⟩, hinit_ok⟩, hinit_Fs⟩, hrounds_ok⟩
    have hhw_mem : hw ∈ hwTable := List.mem_of_getElem? hhw_get
    have hhw_ok : hw.check n W_lo W_hi tailLeCtx = true := (List.all_eq_true.mp hhw_all) hw hhw_mem
    let q : Fin n → ℝ := fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))
    have hq_pos : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos _
    obtain ⟨z, bStar, hdet, hh_z, hb_pos, horth, hgs, hgauss, ht_kz, ht_hkz3⟩ :=
      exists_hkz3_gauss_flag_weighted_ortho_dual (by omega) hmr v hv.1 hprim q hq_pos h
    let tSeq : Fin m → ℝ := fun l => wNormSq q (bStar ⟨l.1, by omega⟩)
    let tBound : Fin m → ℝ := fun jIdx =>
      match c.mode with
      | .vor2D => dpVorPrefix tSeq jIdx
      | .hkz3 => ∑ l ∈ Finset.Iic jIdx, tSeq l
    have hX_pos : (0 : ℝ) < (c.initStage.row.X : ℝ) := Rat.cast_pos.mpr hX_posQ
    have hH_pos : (0 : ℝ) < (hw.H_val : ℝ) := by
      unfold QuarticHWEntryIgnition.check at hhw_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw_ok; exact_mod_cast hhw_ok.1.2.2
    have hX_le : (4 * (n : ℝ) ^ 2 / (hw.H_val : ℝ)) * D_cell ≤ (c.initStage.row.X : ℝ) := by
      have h1 : 4 * (n : ℝ) ^ 2 * D_cell ≤ 4 * (n : ℝ) ^ 2 * (c.dCell : ℝ) :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
      have h2 : 4 * (n : ℝ) ^ 2 * (c.dCell : ℝ) ≤ (c.initStage.row.X : ℝ) * (hw.H_val : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hXH_ge; push_cast at h'; exact h'
      rw [div_mul_eq_mul_div, div_le_iff₀ hH_pos]; linarith
    have hrow_log_lt : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.r = r → row.m = m → row.X = c.initStage.row.X →
        checkCellRowN3 c.mode n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        Real.log (speedProd v : ℝ) < (B_st : ℝ) := by
      intro row B_st hrr hrm hrX hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        have hsec := hw.sectionBoundHoldsVor2D (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => dpVorPrefix tSeq i) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hwr.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsVor2D v row.r row.m row.X (fun i => dpVorPrefix tSeq ⟨i.1, by omega⟩) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ dpVorPrefix tSeq ⟨j.1, by omega⟩ :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowVor2DN3 (by omega) v hsec_c hsat_c hrok
      | hkz3 =>
        have hsec := hw.sectionBoundHoldsHkz3 (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => ∑ l ∈ Finset.Iic i, tSeq l) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hwr.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsHkz3 v row.r row.m row.X (fun i => ∑ l ∈ Finset.Iic ⟨i.1, by omega⟩, tSeq l) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ ∑ l ∈ Finset.Iic ⟨j.1, by omega⟩, tSeq l :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowHkz3 (by omega) v hsec_c hsat_c hrok
    have hrow_prod_lb : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.m = m → checkCellRowN3 c.mode n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l := by
      intro row B_st hrm hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowVor2DN3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
      | hkz3 =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowHkz3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
    have hinit_sat : ∀ jIdx : Fin m, (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
      intro jIdx
      have hleR : (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ (20 / 27 : ℝ) * ((Staged.flagFdelta n (jIdx.1 + 1) 0 : ℚ) : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr (hinit_Fs jIdx.1 jIdx.2); push_cast at h'; exact h'
      cases hmode : c.mode with
      | vor2D =>
        have hlt := flagFdelta_zero_div_Cpw_lt_dpVor_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_sem (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar hgs (by omega))
          (hgauss_restrict_sem (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hdp_eq : tBound jIdx = dpVor (fun i : Fin (jIdx.1 + 1) => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
          simpa [tBound, hmode, tSeq] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := jIdx.1 + 1) (by omega) (by omega) tSeq
        rw [hdp_eq]; exact hleR.trans hlt.le
      | hkz3 =>
        have hlt := flagFdelta_zero_div_Cpw_lt_sum_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_sem (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar hgs (by omega))
          (hgauss_restrict_sem (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hsum_eq : tBound jIdx = ∑ i : Fin (jIdx.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
          simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
        rw [hsum_eq]; exact hleR.trans hlt.le
    have hwalk_round : ∀ (steps : List QuarticStageStepN3) (curr : QuarticStageRow)
        (bPriorCur B_end B_lb : ℚ),
        B_end ≤ B_lb →
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        (B_lb : ℝ) ≤ Real.log (speedProd v : ℝ) →
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        checkCellRowN3 c.mode n curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        checkQuarticStageStepsN3Deep c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          bPriorCur B_end B_lb tailLeCtx geList pddCtx rppTable curr steps = true →
        False := by
      intro steps
      induction steps with
      | nil =>
        intro curr bPriorCur B_end B_lb hBend _ hBlb hcr hcm hcX hcok hcsat hsteps
        unfold checkQuarticStageStepsN3Deep at hsteps
        have hle : curr.B_stage ≤ B_end := decide_eq_true_eq.mp hsteps
        have hlt := hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcok hcsat
        have h1 : (curr.B_stage : ℝ) ≤ (B_end : ℝ) := Rat.cast_le.mpr hle
        have h2 : (B_end : ℝ) ≤ (B_lb : ℝ) := Rat.cast_le.mpr hBend
        linarith
      | cons step rest ih =>
        intro curr bPriorCur B_end B_lb hBend hbPrior hBlb hcr hcm hcX hcok hcurr_sat hsteps
        unfold checkQuarticStageStepsN3Deep at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkQuarticStageStepN3Deep at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hall_j⟩
        have hB_curr_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcok hcurr_sat
        have hB0_log : Real.log (speedProd v : ℝ) < ((min bPriorCur curr.B_stage : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbPrior hB_curr_log
        have hprod_lb : ((curr.row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
            ∏ l : Fin m, tSeq l := hrow_prod_lb curr.row curr.B_stage hcm hcok hcurr_sat
        have hnext_sat : ∀ jIdx : Fin m, (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
          intro jIdx
          have hj_branch := hall_j jIdx.1 jIdx.isLt
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hj_branch
          rcases hj_branch with hle | hadv_branch
          · exact (Rat.cast_le.mpr hle).trans (hcurr_sat jIdx)
          · by_contra hlt_tb; push Not at hlt_tb
            cases hfind_adv : step.advances.find? (fun a => a.jIdx == jIdx.1) with
            | none => simp [hfind_adv] at hadv_branch
            | some adv =>
              simp only [hfind_adv, Bool.and_eq_true, decide_eq_true_eq] at hadv_branch
              rcases hadv_branch with ⟨hadv_j, hadv_ok⟩
              unfold checkQuarticLevelAdvanceN3Deep at hadv_ok
              cases hrpp_get : rppTable[adv.rppIdx]? with
              | none => simp [hrpp_get] at hadv_ok
              | some rpp =>
                simp only [hrpp_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hadv_ok
                rcases hadv_ok with ⟨⟨⟨⟨hrpp_j_eq, hsMax_le⟩, hmodeOk⟩, hFj_ok⟩, hs2_all⟩
                have hrpp_mem : rpp ∈ rppTable := List.mem_of_getElem? hrpp_get
                have hrpp_ok : rpp.check n W_lo W_hi geList = true := (List.all_eq_true.mp hrpp_all) rpp hrpp_mem
                set j : ℕ := jIdx.1 + 1
                have hj1 : 1 ≤ j := Nat.succ_pos _
                have hjm : j ≤ m := jIdx.isLt
                have hjn2 : j ≤ n - 2 := by omega
                have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
                let B_int : Fin (j + 1) → Fin n → ℤ := fun l s =>
                  if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
                let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
                  (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
                have hcol_Vj : (coloopSet Vj).card ≤ c.sMax := hcol_le z hh_z hdet j hj1 hjm
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax := fun _ => hcol_Vj.trans hsMax_le
                have hrpp_j_eq : rpp.j = j := by omega
                have htb_nn : 0 ≤ tBound jIdx := by
                  cases hmode : c.mode with
                  | vor2D =>
                    have h2 : tBound jIdx = dpVor (fun i : Fin j => tSeq ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    rw [h2]; exact dpVorAux_nonneg _ (fun i => hb_pos ⟨i.1, by omega⟩) j le_rfl
                  | hkz3 => simp only [tBound, hmode]; exact Finset.sum_nonneg fun l _ => (hb_pos ⟨l.1, by omega⟩).le
                let R : ℝ := Real.sqrt (tBound jIdx) / 2
                have hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
                have hR_sq_tb : R ^ 2 = (1 / 4 : ℝ) * tBound jIdx := by dsimp only [R]; rw [div_pow, Real.sq_sqrt htb_nn]; ring
                have hR_sq_Fj : R ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 := by rw [hR_sq_tb]; linarith [hlt_tb.le]
                have hround : ∀ θ ∈ Vj, ∃ z_sum : Fin n → ℤ,
                    (θ - fun s => (z_sum s : ℝ)) ∈ Vj ∧
                    wNormSq q (wProjOff q (fun s => (v s : ℝ)) (θ - fun s => (z_sum s : ℝ))) ≤ R ^ 2 := by
                  intro θ hθ
                  cases hmode : c.mode with
                  | vor2D =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_voronoi2d_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                      (hgauss_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar (by omega) hgauss) hθ
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hdp_eq]; exact hnorm⟩
                  | hkz3 =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega)) hθ
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hsum_eq]; exact hnorm⟩
                have hC_exists : ∃ C : Finset (Fin n),
                    Disjoint (coloopSet Vj) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank Vj C = 1 ∧
                    ∃ R_eff : ℝ, 0 ≤ R_eff ∧ R_eff ^ 2 ≤ (rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4 ∧
                    (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                      ¬ (Real.sqrt qC * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                    (rpp.isIgn = true →
                      R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ∧
                      (∀ qEff : ℝ,
                        (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
                          (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
                        ¬ (Real.sqrt qEff * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                      (∀ qSumEff : ℝ,
                        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
                          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
                        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R_eff * Real.sqrt qSumEff ≤ 1))) := by
                  cases hrpp_c : rpp with
                  | n3 e3 =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    cases he3 : e3 with
                    | ign e0 =>
                      rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                      simp only [QuarticRppN3DeepEntry.checkFjBound, QuarticRppN3Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                      have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                      have hRR : R ≤ (e0.r_rad : ℝ) := by
                        have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                          have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                        nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                      obtain ⟨C, h1, h2, h3, _, h5, hnot_pt, hnot_ed⟩ :=
                        rpp_entry_closure_boost_uncond e0 hj1 hjn2 hprev hv k₀ hmax B_int Vj
                          hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                          (tailGeListHead_valid hge) hround hrpp_ok
                      have hnot_qC : ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                          ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
                        intro qC hqC
                        refine hnot_pt qC (fun i hi => ?_)
                        have h1m1 : 1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤ 1 := by
                          have hnn : 0 ≤ classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C := by
                            unfold classWeightShareQuartic
                            exact div_nonneg (Finset.sum_nonneg fun s _ => rppWQuartic_nonneg _)
                              (Finset.sum_nonneg fun s _ => rppWQuartic_nonneg _)
                          linarith
                        nlinarith [hqC i hi, speedWeightQuartic_pos ((v i : ℝ) / (v k₀ : ℝ))]
                      exact ⟨C, h1, h2, h3, h5, R, hR0,
                        by simpa [QuarticRppN3DeepEntry.effT3wFj, QuarticRppN3Entry.effT3wFj] using hR_sq_Fj,
                        hnot_qC, fun _ => ⟨hR_sq_Fj, hnot_pt, hnot_ed⟩⟩
                    | n2 e2 =>
                      rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                      cases he2 : e2 with
                      | ign e0 =>
                        rw [he2] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                        simp only [QuarticRppN3DeepEntry.checkFjBound, QuarticRppN3Entry.checkFjBound,
                          QuarticRppN2Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                        have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                        have hRR : R ≤ (e0.r_rad : ℝ) := by
                          have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                            have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                          nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e0.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax B_int Vj
                          hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                          (tailGeListHead_valid hge) hround hrpp_ok
                        exact ⟨C, h1, h2, h3, h4, R, hR0,
                          by simpa [QuarticRppN3DeepEntry.effT3wFj, QuarticRppN3Entry.effT3wFj, QuarticRppN2Entry.effT3wFj] using hR_sq_Fj,
                          hnot, fun h => by simp [QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                      | aniso _ _ _ _ _ _ =>
                        rw [he2] at hmodeOk
                        have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                        have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                        have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [← hsum_eq]; exact hlt_tb
                        have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                            (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                          have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq ⟨k, by omega⟩
                          rwa [hsum_k] at hsat_k
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                          (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                          hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                          (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                          (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                          (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                        have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [he2] at hFj_ok
                          unfold QuarticRppN3DeepEntry.checkFjBound QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1
                        refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                          Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot,
                          fun h => by simp [QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                        rw [he2]; dsimp only [QuarticRppN3DeepEntry.effT3wFj, QuarticRppN3Entry.effT3wFj, QuarticRppN2Entry.effT3wFj]
                        exact (Real.sq_sqrt (div_nonneg hFj_nn (by norm_num))).le
                      | anisoFull _ _ _ _ _ _ _ _ _ =>
                        rw [he2] at hmodeOk
                        have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                        have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                        have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [← hsum_eq]; exact hlt_tb
                        have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                            (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                          have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq ⟨k, by omega⟩
                          rwa [hsum_k] at hsat_k
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                          (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                          hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                          (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                          (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                          (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                        have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [he2] at hFj_ok
                          unfold QuarticRppN3DeepEntry.checkFjBound QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                        have heff_nn : (0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                          have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                            rw [he2]; simp [QuarticRppN2Entry.effT3wFj]
                          linarith
                        refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                          Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot,
                          fun h => by simp [QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                        rw [he2]; exact (Real.sq_sqrt (by rw [← he2]; linarith)).le
                    | anisoN3 j0 sMax0 r0 rt0 s0s0 s0r0 rows0 s20 s10 =>
                      rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                      have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                      simp only [QuarticRppN3DeepEntry.j, QuarticRppN3Entry.j] at hrpp_j_eq
                      subst hrpp_j_eq
                      have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                      have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        rw [← hsum_eq]; exact hlt_tb
                      have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                          (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                        have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq ⟨k, by omega⟩
                        rwa [hsum_k] at hsat_k
                      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3_closure_qC hj1 hjn2 hprev hv k₀ hmax
                        (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                        hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                        (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                        (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                        (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                      have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        unfold QuarticRppN3DeepEntry.checkFjBound QuarticRppN3Entry.checkFjBound at hFj_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                      have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                        have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                          Rat.cast_le.mpr (le_max_left _ _)
                        linarith
                      refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                        Real.sqrt_nonneg _, ?_, hnot,
                        fun h => by simp [QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                      simp only [QuarticRppN3DeepEntry.effT3wFj, QuarticRppN3Entry.effT3wFj]
                      exact (Real.sq_sqrt (by linarith)).le
                  | anisoN3Deep j0 sMax0 r0 rt0 s0s2 s0r2 s0s3 s0r3 s0r3f rows0 s30 s20 s10 =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                    simp only [QuarticRppN3DeepEntry.j] at hrpp_j_eq
                    subst hrpp_j_eq
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                    have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      rw [← hsum_eq]; exact hlt_tb
                    have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                        (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                      have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq ⟨k, by omega⟩
                      rwa [hsum_k] at hsat_k
                    obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3Deep_closure_qC hj1 hjn2 hprev hv k₀ hmax
                      (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                      hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                    have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      unfold QuarticRppN3DeepEntry.checkFjBound at hFj_ok
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1.1.1
                    have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                      have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                        Rat.cast_le.mpr (le_max_left _ _)
                      linarith
                    refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                      Real.sqrt_nonneg _, ?_, hnot, fun h => by simp [QuarticRppN3DeepEntry.isIgn] at h⟩
                    simp only [QuarticRppN3DeepEntry.effT3wFj]
                    exact (Real.sq_sqrt (by linarith)).le
                rcases hC_exists with ⟨C, _, hC2, hC_le, hC_rk, R_eff, hReff0, hReff_sq, hC_not_qC, hC_boost⟩
                have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
                have hC_le_kMax : C.card ≤ (if c.sMax < j then n - j - 1 else n - j) := by
                  split_ifs with hsj
                  · exact card_lt_sub_of_rank_one_of_coloop_le (by omega) hsj Vj hVj_props.2.1 hcol_Vj C hC_le hC_rk
                  · exact hC_le
                have hshare_fn : ∀ (M_th2 : ℕ), 0 < M_th2 →
                    classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤
                      ((C.gcd v : ℕ) : ℝ) ^ 2 *
                        (th2QuarticW M_th2 j W_hi (step.next.row.Fs.getD jIdx.1 0) (c.mode.etaSq j) : ℝ) := by
                  intro M_th2 hMth
                  cases hmode : c.mode with
                  | vor2D =>
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    have hdp_le_Fj : dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hdp_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W_of_dpVor hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar (fun l => hb_pos ⟨l.1, by omega⟩) horth hgs
                        C hC_ne hC_rk hW_hi hdp_le_Fj
                  | hkz3 =>
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                    have hsum_le_Fj : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hsum_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar horth hgs C hC_ne hC_rk hW_hi hsum_le_Fj
                have hj_eq_adv : adv.jIdx + 1 = j := by omega
                have hk_off : C.card - 2 < (if c.sMax < adv.jIdx + 1 then n - (adv.jIdx + 1) - 1 else n - (adv.jIdx + 1)) - 1 := by
                  rw [hj_eq_adv]; omega
                have hk_branch := hs2_all (C.card - 2) hk_off
                have hk_eq_add : C.card - 2 + 2 = C.card := by omega
                rw [hk_eq_add] at hk_branch
                simp only [Bool.or_eq_true] at hk_branch
                rcases hk_branch with ht3w_ok | hs2_branch
                · refine hC_not_qC 2 (fun i _ => speedWeightQuartic_le_qMax
                    ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)))
                    (t3w_fj_closed_of_check hReff0 hReff_sq ht3w_ok)
                · cases hw_find : adv.s2Certs.find? (fun p => p.1 == C.card) with
                  | none => simp [hw_find] at hs2_branch
                  | some pw =>
                    simp only [hw_find, Bool.and_eq_true] at hs2_branch
                    rcases hs2_branch with ⟨⟨hboostOk, hrhoOk⟩, hs2_branch⟩
                    rw [hr_eq, hj_eq_adv] at hs2_branch
                    exact stage2_witness_fused_closed_sem c.mode hn hmr hj1 hjm hprev hv hprim k₀ hmax
                      z hdet bStar hb_pos horth hgs h hh_li hh_v hh_z hD_nn hD_le hdetH_le
                      hprod_lb Vj hVj_props.2.1 hcol_Vj C hC2 hC_rk hW_lo hW_hi hB0_log hBlb
                      htailLe hge hpdd hshare_fn hReff0 hC_not_qC hReff_sq hC_boost
                      hrhoOk hboostOk hs2_branch
        exact ih step.next bPriorCur B_end B_lb hBend hbPrior hBlb
          (hnext_r.trans hr_eq) hnext_m hnext_X hnext_ok hnext_sat hrest_ok
    have hinit_log : Real.log (speedProd v : ℝ) < (c.initStage.B_stage : ℝ) :=
      hrow_log_lt c.initStage.row c.initStage.B_stage (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat
    have hbPrior0_log : Real.log (speedProd v : ℝ) < ((effBPrior bPrior c.initStage.B_stage : ℚ) : ℝ) := by
      cases bPrior with
      | none => exact hinit_log
      | some bp => simp only [effBPrior, Rat.cast_min]; exact lt_min hprior_glob hinit_log
    have hwalk_rounds : ∀ (rounds : List QuarticLadderRoundN3) (bPriorCur : ℚ),
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        checkQuarticLadderRoundsN3Deep c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          B_scen B_lower tailLeCtx geList pddCtx rppTable c.initStage c.steps bPriorCur rounds = true →
        False := by
      intro rounds
      induction rounds with
      | nil =>
        intro bPriorCur hbCur hok
        exact hwalk_round c.steps c.initStage bPriorCur B_scen B_lower hB_scen hbCur hlog_lb
          (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hok
      | cons rd rest ih =>
        intro bPriorCur hbCur hok
        unfold checkQuarticLadderRoundsN3Deep at hok
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hrd_ok, hrest_ok⟩
        have hlt_mid : Real.log (speedProd v : ℝ) < (rd.B_mid : ℝ) := by
          by_contra hge_mid; push Not at hge_mid
          exact hwalk_round rd.steps c.initStage bPriorCur rd.B_mid rd.B_mid le_rfl hbCur hge_mid
            (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hrd_ok
        have hmin_lt : Real.log (speedProd v : ℝ) < ((min bPriorCur rd.B_mid : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbCur hlt_mid
        exact ih (min bPriorCur rd.B_mid) hmin_lt hrest_ok
    exact hwalk_rounds c.rounds (effBPrior bPrior c.initStage.B_stage) hbPrior0_log hrounds_ok

private theorem interval_contradiction_n3Deep_sem {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (hge : TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidSem v pddCtx)
    {iv : WIntervalChainN3Deep}
    (hW_lo : (iv.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (iv.hi : ℝ))
    (hiv_ok : checkWIntervalChainN3Deep n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx iv = true) :
    False := by
  unfold checkWIntervalChainN3Deep at hiv_ok
  simp only [Bool.and_eq_true] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨⟨hhw_all, hrpp_all⟩, hcov_ok⟩, hcells_all⟩, hover_ok⟩
  unfold checkCapCoverN3Deep at hcov_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcov_ok
  rcases hcov_ok with ⟨⟨⟨hcap0, _, _⟩, hcov_active⟩, hover_r, hover_d, hover_s⟩
  rcases exists_dual_basis_of_hasCapSound_or_overflow hn hr_hi1 hr_hi_le cap hcap hcap0 hprev hv with
    ⟨r, a, b, h_raw, hr1, hr_le, hRa, ha_le, hcap_ne, hb_li, hb_v, hb_span, hsupp_a, hdet_le⟩ |
    ⟨h_over, hover_li, hover_v, hover_det⟩
  · have hcov_ra := hcov_active (r - 1) (by omega) (a - (r + 1)) (by omega)
    have hr_sub : r - 1 + 1 = r := by omega
    rw [hr_sub] at hcov_ra
    have ha_sub' : r + 1 + (a - (r + 1)) = a := by omega
    rw [ha_sub'] at hcov_ra
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov_ra
    rcases hcov_ra with h0 | ⟨c, hc_mem, hc_r, hc_d, hc_s⟩
    · exact (hcap_ne h0).elim
    · have hc_ok := (List.all_eq_true.mp hcells_all) c hc_mem
      have hmr : (n - 1 - r) + r = n - 1 := by omega
      have hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
          (∀ (c₀ : Fin r) (l : Fin (n - 1 - r)), ∑ i : Fin n, b c₀ i * z ⟨l.1, by omega⟩ i = 0) →
          |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
          ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r),
            let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
              (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
            (coloopSet Vj).card ≤ c.sMax := by
        intro z hb_z _ j _hj1 hjm Vj
        have hb_orth_V : ∀ (c₀ : Fin r), ∀ w ∈ Vj, ∑ k : Fin n, (b c₀ k : ℝ) * w k = 0 := by
          intro c₀ w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ (rfl | ⟨l, rfl⟩)
            · have hvZ : ∑ k : Fin n, (b c₀ k : ℝ) * (v k : ℝ) = 0 := by exact_mod_cast hb_v c₀
              exact hvZ
            · have hzZ : ∑ k : Fin n, (b c₀ k : ℝ) * (z ⟨l.1, by omega⟩ k : ℝ) = 0 := by
                exact_mod_cast hb_z c₀ ⟨l.1, by omega⟩
              exact hzZ
          · simp
          · intro x y _ _ hx hy; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [hx, hy, add_zero]
          · intro s x _ hx; simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; rw [hx, mul_zero]
        exact (coloopSet_card_le_of_dual_supp Vj b h_raw hb_orth_V hb_span hsupp_a).trans hc_s
      exact cell_chain_contradiction_n3Deep_sem hn hr1 hmr hprev hv hprim k₀ hmax b hb_li hb_v
        (Nat.cast_nonneg (cap r a)) hdet_le hW_lo hW_hi hB_scen hprior_glob hlog_lb
        htailLe hge hpdd hhw_all hrpp_all hc_r (Nat.cast_le.mpr hc_d) hcol_le hc_ok
  · have hmr : (n - 1 - r_hi) + r_hi = n - 1 := by omega
    have hcol_over : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
        (∀ (c₀ : Fin r_hi) (l : Fin (n - 1 - r_hi)), ∑ i : Fin n, h_over c₀ i * z ⟨l.1, by omega⟩ i = 0) →
        |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
        ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r_hi),
          let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
            (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
          (coloopSet Vj).card ≤ iv.overflowCell.sMax := by
      intro z _ hdet j _hj1 hjm Vj
      have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
      have hle_j := coloopSet_card_le_of_pos_mem (by omega) Vj hVj_props.2.1 hv.1 hVj_props.2.2
      omega
    exact cell_chain_contradiction_n3Deep_sem hn hr_hi1 hmr hprev hv hprim k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe n) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hprior_glob hlog_lb
      htailLe hge hpdd hhw_all hrpp_all hover_r (Nat.cast_le.mpr hover_d) hcol_over hover_ok

private theorem tailLayers_contradiction_n3Deep_sem {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidSem v pddCtx)
    {regLo regHi : ℚ}
    (hW_lo : (regLo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (regHi : ℝ)) :
    ∀ (layers : List WTailLayerN3Deep) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ)),
      tailLeBoundValid n tailLeCtx →
      TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx →
      TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList →
      checkWTailLayersN3Deep n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx geList layers = true →
      False
  | [], _, _, _, _, _, hchk => by simp [checkWTailLayersN3Deep] at hchk
  | layer :: rest, tailLeCtx, geList, hsn_opt, htailLe, hge, hchk => by
    let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
      ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) (Nat.cast_pos.mpr (hv.1 k₀)),
       (div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)⟩
    have heff_hi : ∀ ctx, tailLeBoundValid n ctx → TailLeValid u k₀ ctx →
        totalWQuartic u ≤ ((effRegHi regHi ctx : ℚ) : ℝ) := fun ctx hsn htl => by
      cases ctx with
      | none => exact hW_hi
      | some sw =>
        rcases sw with ⟨s, wc⟩
        simp only [effRegHi, Rat.cast_min, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        exact le_min hW_hi (totalWQuartic_le_of_tailLe hu k₀ hsn htl)
    unfold checkWTailLayersN3Deep at hchk
    by_cases hs0 : layer.s_cut = 0
    · simp only [hs0, ite_true, Bool.and_eq_true, List.all_eq_true] at hchk
      rcases hchk with ⟨hcov, hall⟩
      rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
      rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
      exact interval_contradiction_n3Deep_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
        hB_scen hprior_glob hlog_lb htailLe hge hpdd hI_lo hI_hi (hall iv hiv_mem)
    · simp only [hs0, ite_false] at hchk
      cases hcl : layer.closeTailLe with
      | true =>
        simp only [hcl, ite_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨_, hsn_c, hw0, hw_half⟩, hcov⟩, hall⟩, hrest⟩
        rcases tailGe_or_tailLe n layer.s_cut u k₀ (layer.w_cut : ℝ) with hge_c | hle_c
        · have hw_halfR : (layer.w_cut : ℝ) ≤ 1 / 2 := by
            have h := Rat.cast_le (K := ℝ).mpr hw_half; push_cast at h; exact h
          have hge_next : TailGeListValid u k₀ ((layer.s_cut, layer.w_cut) :: geList) := by
            intro p hp
            rcases List.mem_cons.mp hp with hp | hp
            · rw [hp]; exact ⟨hsn_c, by exact_mod_cast hw0, hw_halfR, hge_c⟩
            · exact hge p hp
          exact tailLayers_contradiction_n3Deep_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest tailLeCtx _ hsn_opt htailLe hge_next hrest
        · rcases exists_mem_of_checkWSubCoverQ hcov hW_lo
              (heff_hi (some (layer.s_cut, layer.w_cut)) hsn_c hle_c) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n3Deep_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb (tailLeCtx := some (layer.s_cut, layer.w_cut)) hle_c hge hpdd hI_lo hI_hi (hall iv hiv_mem)
      | false =>
        simp only [hcl, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨_, hsn_c, hw0, hw_half⟩, hcov⟩, hall⟩, hrest⟩
        rcases tailGe_or_tailLe n layer.s_cut u k₀ (layer.w_cut : ℝ) with hge_c | hle_c
        · have hw_halfR : (layer.w_cut : ℝ) ≤ 1 / 2 := by
            have h := Rat.cast_le (K := ℝ).mpr hw_half; push_cast at h; exact h
          have hge_next : TailGeListValid u k₀ ((layer.s_cut, layer.w_cut) :: geList) := by
            intro p hp
            rcases List.mem_cons.mp hp with hp | hp
            · rw [hp]; exact ⟨hsn_c, by exact_mod_cast hw0, hw_halfR, hge_c⟩
            · exact hge p hp
          rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n3Deep_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb htailLe hge_next hpdd hI_lo hI_hi (hall iv hiv_mem)
        · exact tailLayers_contradiction_n3Deep_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest (some (layer.s_cut, layer.w_cut)) geList
            hsn_c hle_c hge hrest

/-- Semantic-PDD Wave N3-W2 sharded round soundness (`log_speedProd_lt_of_n3Deep_sharded_round_sem`). -/
theorem log_speedProd_lt_of_n3Deep_sharded_round_sem {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rd : N3DeepShardedRound) (bPrior : Option ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hvalid : N3DeepShardedRoundValid n cap pddCtx bPrior rd)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidSem v pddCtx)
    (hprior : bPriorValid v bPrior) :
    Real.log (speedProd v : ℝ) < (rd.B_round : ℝ) := by
  rcases hvalid with ⟨hr1, hrle, hB_scen, hcover, hshards⟩
  by_contra hge; push Not at hge
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax : ∀ i : Fin n, v i ≤ v k₀ := fun i => hk₀_max i (Finset.mem_univ i)
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos, (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWQuartic_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverQuartic hcover hW_bounds.1 (by linarith [hW_bounds.2]) with ⟨I, hI_map, hW_lo, hW_hi⟩
  rcases List.mem_map.mp hI_map with ⟨reg, hreg_mem, rfl⟩
  rcases List.mem_flatMap.mp hreg_mem with ⟨sh, hsh_mem, hreg_sh⟩
  have hsh_ok := hshards sh hsh_mem
  unfold N3DeepShard.check at hsh_ok
  have hreg_ok := (List.all_eq_true.mp hsh_ok) reg hreg_sh
  exact tailLayers_contradiction_n3Deep_sem hn hr1 hrle hprev cap hcap hv hprim k₀ hmax
    hB_scen hprior hge hpdd hW_lo hW_hi reg.layers none [] trivial trivial
    (fun _ h => by cases h) hreg_ok

/-- Semantic-PDD Wave N3-W2 multi-round sharded ladder soundness. -/
theorem log_speedProd_lt_of_n3Deep_sharded_ladder_sem {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (B_final : ℚ)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidSem v pddCtx) :
    ∀ (rounds : List N3DeepShardedRound) (bPrior : Option ℚ),
      bPriorValid v bPrior →
      N3DeepShardedLadderValid n cap pddCtx B_final bPrior rounds →
      Real.log (speedProd v : ℝ) < (B_final : ℝ)
  | [], none, _, hval => False.elim hval
  | [], some bp, hprior, hval => lt_of_lt_of_le hprior (Rat.cast_le.mpr hval)
  | rd :: rest, bPrior, hprior, hval => by
    cases bPrior <;> (
      unfold N3DeepShardedLadderValid at hval
      rcases hval with ⟨hvalid, hrest⟩
      have hnext := log_speedProd_lt_of_n3Deep_sharded_round_sem hn hprev cap hcap rd _ pddCtx hvalid hv hprim hpdd hprior
      exact log_speedProd_lt_of_n3Deep_sharded_ladder_sem hn hprev cap hcap pddCtx B_final hv hprim hpdd rest (some rd.B_round) hnext hrest)

/-- Generic semantic-PDD top-level endpoint for `N3DeepShardedLadderValid`. -/
theorem lonelyRunnerPosInt_of_n3Deep_ladder_sem {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepShardedRound)
    (B_target : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hladder : N3DeepShardedLadderValid n cap pddCtx B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) ∧ PddContextValidSem v pddCtx) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨hlog_ge, hpdd_ok⟩ := hlog_lb v hv hprim
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  have hlt := log_speedProd_lt_of_n3Deep_sharded_ladder_sem hn hprev cap hcap pddCtx B_target
    hv hprim_gcd hpdd_ok rounds none trivial hladder
  linarith

/-- **Flagship `BaseLcm-PDD` Zero-Loss Top-Level Endpoint (`lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_baseLcmPdd`):**
Uses unmodified `N3DeepShardedLadderValid` with `pddCtx = some (pc.primes.prod * D₀, [])` for any
`D₀ ∣ baseLcm n` with `D₀ ∣ pc.D` (giving `0.0000` PDD loss on `D_0`, and `+3.1781` nats free on
`D_512` and all `--d-pp` profiles, with ZERO codec changes and ZERO new axioms!). -/
theorem lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_baseLcmPdd {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ : ℕ)
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD₀_pc : D₀ ∣ pc.D)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepShardedLadderValid n cap (some (pc.primes.prod * D₀, [])) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_of_n3Deep_ladder_sem hn hprev cap hcap rounds B_target
    (some (pc.primes.prod * D₀, [])) hladder (fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  exact ⟨by linarith, pddContextValidSem_of_primeCert_baseLcm hv hprime hD₀_base hD₀_pc (hq v hv hprim)⟩

/-- **Flagship `BaseLcm-PDD` Zero-Loss Top-Level Endpoint (automatic `noImproper` discharge):**
Mirrors `QuarticN3DeepKernel.lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_noImproper` with
`pddCtx = some (pc.primes.prod * D₀, [])`. -/
theorem lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_noImproper_baseLcmPdd {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ : ℕ)
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD₀_pc : D₀ ∣ pc.D)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepShardedLadderValid n cap (some (pc.primes.prod * D₀, [])) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin n → ℕ, ¬ isImproper (n + 1) q w) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hprev_nm1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
    have h1 := hprev (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    rwa [hcast] at h1
  refine lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_baseLcmPdd hn hprev cap hcap rounds B_target
    pc D₀ hprime hD₀_base hD₀_pc hB_cert hladder hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

/-- Coprime-split variant of `lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_baseLcmPdd`,
passing `some (pc.primes.prod * D₀, facs_extra)` when `D₀ ∣ baseLcm n`, `D₀ * D_extra ∣ pc.D`,
and `Nat.Coprime D₀ D_extra`. -/
theorem lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_baseLcmPdd_split {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ D_extra : ℕ) (facs_extra : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD_pc : D₀ * D_extra ∣ pc.D)
    (hcop : Nat.Coprime D₀ D_extra)
    (hfacs : checkDvdFacs D_extra facs_extra = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepShardedLadderValid n cap (some (pc.primes.prod * D₀, facs_extra)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_of_n3Deep_ladder_sem hn hprev cap hcap rounds B_target
    (some (pc.primes.prod * D₀, facs_extra)) hladder (fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  have hDe_dvd : D_extra ∣ speedProd v :=
    ((dvd_mul_left D_extra D₀).trans hD_pc).trans (hD v hv hprim)
  exact ⟨by linarith,
    pddContextValidSem_of_primeCert_baseLcm_split hv hprime hD₀_base hD_pc hcop hfacs hDe_dvd (hq v hv hprim)⟩

/-- Coprime-split `noImproper` variant of `lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_baseLcmPdd_split`. -/
theorem lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_noImproper_baseLcmPdd_split {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ D_extra : ℕ) (facs_extra : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD_pc : D₀ * D_extra ∣ pc.D)
    (hcop : Nat.Coprime D₀ D_extra)
    (hfacs : checkDvdFacs D_extra facs_extra = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepShardedLadderValid n cap (some (pc.primes.prod * D₀, facs_extra)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin n → ℕ, ¬ isImproper (n + 1) q w) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hprev_nm1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
    have h1 := hprev (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    rwa [hcast] at h1
  refine lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_baseLcmPdd_split hn hprev cap hcap rounds
    B_target pc D₀ D_extra facs_extra hprime hD₀_base hD_pc hcop hfacs hB_cert hladder hD
    (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

/-! ### §4.2  Matching `QuarticN3DeepKernelW3` (`N3DeepW3ShardedLadderValid`) Endpoints -/

set_option maxHeartbeats 1200000 in
private theorem cell_chain_contradiction_n3DeepW3_sem {n r m : ℕ}
    (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (hprev : ∀ k < n, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (h : Fin r → Fin n → ℤ)
    (hh_li : LinearIndependent ℝ (fun c : Fin r => fun i : Fin n => (h c i : ℝ)))
    (hh_v : ∀ c : Fin r, ∑ i : Fin n, h c i * (v i : ℤ) = 0)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi : ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (hge : TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidSem v pddCtx)
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppN3DeepW3Entry}
    (hhw_all : hwTable.all (QuarticHWEntryIgnition.check n W_lo W_hi tailLeCtx) = true)
    (hrpp_all : rppTable.all (QuarticRppN3DeepW3Entry.check n W_lo W_hi geList) = true)
    {c : QuarticCellChainN3Cert}
    (hr_eq : c.r = r)
    (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
      (∀ (c₀ : Fin r) (l : Fin m), ∑ i : Fin n, h c₀ i * z ⟨l.1, by omega⟩ i = 0) →
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
        (coloopSet Vj).card ≤ c.sMax)
    (hcell_ok : checkQuarticCellChainN3DeepW3 n W_lo W_hi bPrior B_scen B_lower tailLeCtx geList pddCtx hwTable rppTable c = true) :
    False := by
  have hm_eq : n - 1 - c.r = m := by omega
  unfold checkQuarticCellChainN3DeepW3 at hcell_ok
  rw [hm_eq] at hcell_ok
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hcell_ok
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcell_ok
    rcases hcell_ok with ⟨⟨⟨⟨_, _, hm0, _, hwr, hinit_r, hinit_m, hX_posQ, hXH_ge⟩, hinit_ok⟩, hinit_Fs⟩, hrounds_ok⟩
    have hhw_mem : hw ∈ hwTable := List.mem_of_getElem? hhw_get
    have hhw_ok : hw.check n W_lo W_hi tailLeCtx = true := (List.all_eq_true.mp hhw_all) hw hhw_mem
    let q : Fin n → ℝ := fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))
    have hq_pos : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos _
    obtain ⟨z, bStar, hdet, hh_z, hb_pos, horth, hgs, hgauss, ht_kz, ht_hkz3⟩ :=
      exists_hkz3_gauss_flag_weighted_ortho_dual (by omega) hmr v hv.1 hprim q hq_pos h
    let tSeq : Fin m → ℝ := fun l => wNormSq q (bStar ⟨l.1, by omega⟩)
    let tBound : Fin m → ℝ := fun jIdx =>
      match c.mode with
      | .vor2D => dpVorPrefix tSeq jIdx
      | .hkz3 => ∑ l ∈ Finset.Iic jIdx, tSeq l
    have hX_pos : (0 : ℝ) < (c.initStage.row.X : ℝ) := Rat.cast_pos.mpr hX_posQ
    have hH_pos : (0 : ℝ) < (hw.H_val : ℝ) := by
      unfold QuarticHWEntryIgnition.check at hhw_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw_ok; exact_mod_cast hhw_ok.1.2.2
    have hX_le : (4 * (n : ℝ) ^ 2 / (hw.H_val : ℝ)) * D_cell ≤ (c.initStage.row.X : ℝ) := by
      have h1 : 4 * (n : ℝ) ^ 2 * D_cell ≤ 4 * (n : ℝ) ^ 2 * (c.dCell : ℝ) :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
      have h2 : 4 * (n : ℝ) ^ 2 * (c.dCell : ℝ) ≤ (c.initStage.row.X : ℝ) * (hw.H_val : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hXH_ge; push_cast at h'; exact h'
      rw [div_mul_eq_mul_div, div_le_iff₀ hH_pos]; linarith
    have hrow_log_lt : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.r = r → row.m = m → row.X = c.initStage.row.X →
        checkCellRowN3 c.mode n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        Real.log (speedProd v : ℝ) < (B_st : ℝ) := by
      intro row B_st hrr hrm hrX hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        have hsec := hw.sectionBoundHoldsVor2D (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => dpVorPrefix tSeq i) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hwr.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsVor2D v row.r row.m row.X (fun i => dpVorPrefix tSeq ⟨i.1, by omega⟩) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ dpVorPrefix tSeq ⟨j.1, by omega⟩ :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowVor2DN3 (by omega) v hsec_c hsat_c hrok
      | hkz3 =>
        have hsec := hw.sectionBoundHoldsHkz3 (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => ∑ l ∈ Finset.Iic i, tSeq l) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hwr.trans hr_eq) hW_lo hW_hi htailLe hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsHkz3 v row.r row.m row.X (fun i => ∑ l ∈ Finset.Iic ⟨i.1, by omega⟩, tSeq l) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ ∑ l ∈ Finset.Iic ⟨j.1, by omega⟩, tSeq l :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowHkz3 (by omega) v hsec_c hsat_c hrok
    have hrow_prod_lb : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.m = m → checkCellRowN3 c.mode n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l := by
      intro row B_st hrm hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowVor2DN3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
      | hkz3 =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowHkz3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
    have hinit_sat : ∀ jIdx : Fin m, (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
      intro jIdx
      have hleR : (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ (20 / 27 : ℝ) * ((Staged.flagFdelta n (jIdx.1 + 1) 0 : ℚ) : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr (hinit_Fs jIdx.1 jIdx.2); push_cast at h'; exact h'
      cases hmode : c.mode with
      | vor2D =>
        have hlt := flagFdelta_zero_div_Cpw_lt_dpVor_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_sem (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar hgs (by omega))
          (hgauss_restrict_sem (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hdp_eq : tBound jIdx = dpVor (fun i : Fin (jIdx.1 + 1) => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
          simpa [tBound, hmode, tSeq] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := jIdx.1 + 1) (by omega) (by omega) tSeq
        rw [hdp_eq]; exact hleR.trans hlt.le
      | hkz3 =>
        have hlt := flagFdelta_zero_div_Cpw_lt_sum_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_sem (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar hgs (by omega))
          (hgauss_restrict_sem (by omega : jIdx.1 + 1 ≤ m) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hsum_eq : tBound jIdx = ∑ i : Fin (jIdx.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
          simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
        rw [hsum_eq]; exact hleR.trans hlt.le
    have hwalk_round : ∀ (steps : List QuarticStageStepN3) (curr : QuarticStageRow)
        (bPriorCur B_end B_lb : ℚ),
        B_end ≤ B_lb →
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        (B_lb : ℝ) ≤ Real.log (speedProd v : ℝ) →
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        checkCellRowN3 c.mode n curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        checkQuarticStageStepsN3DeepW3 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          bPriorCur B_end B_lb tailLeCtx geList pddCtx rppTable curr steps = true →
        False := by
      intro steps
      induction steps with
      | nil =>
        intro curr bPriorCur B_end B_lb hBend _ hBlb hcr hcm hcX hcok hcsat hsteps
        unfold checkQuarticStageStepsN3DeepW3 at hsteps
        have hle : curr.B_stage ≤ B_end := decide_eq_true_eq.mp hsteps
        have hlt := hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcok hcsat
        have h1 : (curr.B_stage : ℝ) ≤ (B_end : ℝ) := Rat.cast_le.mpr hle
        have h2 : (B_end : ℝ) ≤ (B_lb : ℝ) := Rat.cast_le.mpr hBend
        linarith
      | cons step rest ih =>
        intro curr bPriorCur B_end B_lb hBend hbPrior hBlb hcr hcm hcX hcok hcurr_sat hsteps
        unfold checkQuarticStageStepsN3DeepW3 at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkQuarticStageStepN3DeepW3 at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hall_j⟩
        have hB_curr_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcok hcurr_sat
        have hB0_log : Real.log (speedProd v : ℝ) < ((min bPriorCur curr.B_stage : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbPrior hB_curr_log
        have hprod_lb : ((curr.row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
            ∏ l : Fin m, tSeq l := hrow_prod_lb curr.row curr.B_stage hcm hcok hcurr_sat
        have hnext_sat : ∀ jIdx : Fin m, (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
          intro jIdx
          have hj_branch := hall_j jIdx.1 jIdx.isLt
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hj_branch
          rcases hj_branch with hle | hadv_branch
          · exact (Rat.cast_le.mpr hle).trans (hcurr_sat jIdx)
          · by_contra hlt_tb; push Not at hlt_tb
            cases hfind_adv : step.advances.find? (fun a => a.jIdx == jIdx.1) with
            | none => simp [hfind_adv] at hadv_branch
            | some adv =>
              simp only [hfind_adv, Bool.and_eq_true, decide_eq_true_eq] at hadv_branch
              rcases hadv_branch with ⟨hadv_j, hadv_ok⟩
              unfold checkQuarticLevelAdvanceN3DeepW3 at hadv_ok
              cases hrpp_get : rppTable[adv.rppIdx]? with
              | none => simp [hrpp_get] at hadv_ok
              | some rpp =>
                simp only [hrpp_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hadv_ok
                rcases hadv_ok with ⟨⟨⟨⟨hrpp_j_eq, hsMax_le⟩, hmodeOk⟩, hFj_ok⟩, hs2_all⟩
                have hrpp_mem : rpp ∈ rppTable := List.mem_of_getElem? hrpp_get
                have hrpp_ok : rpp.check n W_lo W_hi geList = true := (List.all_eq_true.mp hrpp_all) rpp hrpp_mem
                set j : ℕ := jIdx.1 + 1
                have hj1 : 1 ≤ j := Nat.succ_pos _
                have hjm : j ≤ m := jIdx.isLt
                have hjn2 : j ≤ n - 2 := by omega
                have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
                let B_int : Fin (j + 1) → Fin n → ℤ := fun l s =>
                  if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
                let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
                  (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
                have hcol_Vj : (coloopSet Vj).card ≤ c.sMax := hcol_le z hh_z hdet j hj1 hjm
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax := fun _ => hcol_Vj.trans hsMax_le
                have hrpp_j_eq : rpp.j = j := by omega
                have htb_nn : 0 ≤ tBound jIdx := by
                  cases hmode : c.mode with
                  | vor2D =>
                    have h2 : tBound jIdx = dpVor (fun i : Fin j => tSeq ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    rw [h2]; exact dpVorAux_nonneg _ (fun i => hb_pos ⟨i.1, by omega⟩) j le_rfl
                  | hkz3 => simp only [tBound, hmode]; exact Finset.sum_nonneg fun l _ => (hb_pos ⟨l.1, by omega⟩).le
                let R : ℝ := Real.sqrt (tBound jIdx) / 2
                have hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
                have hR_sq_tb : R ^ 2 = (1 / 4 : ℝ) * tBound jIdx := by dsimp only [R]; rw [div_pow, Real.sq_sqrt htb_nn]; ring
                have hR_sq_Fj : R ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 := by rw [hR_sq_tb]; linarith [hlt_tb.le]
                have hround : ∀ θ ∈ Vj, ∃ z_sum : Fin n → ℤ,
                    (θ - fun s => (z_sum s : ℝ)) ∈ Vj ∧
                    wNormSq q (wProjOff q (fun s => (v s : ℝ)) (θ - fun s => (z_sum s : ℝ))) ≤ R ^ 2 := by
                  intro θ hθ
                  cases hmode : c.mode with
                  | vor2D =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_voronoi2d_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                      (hgauss_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar (by omega) hgauss) hθ
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hdp_eq]; exact hnorm⟩
                  | hkz3 =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega)) hθ
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hsum_eq]; exact hnorm⟩
                have hC_exists : ∃ C : Finset (Fin n),
                    Disjoint (coloopSet Vj) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank Vj C = 1 ∧
                    ∃ R_eff : ℝ, 0 ≤ R_eff ∧ R_eff ^ 2 ≤ (rpp.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4 ∧
                    (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                      ¬ (Real.sqrt qC * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                    (rpp.isIgn = true →
                      R_eff ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ∧
                      (∀ qEff : ℝ,
                        (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
                          (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
                        ¬ (Real.sqrt qEff * R_eff ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
                      (∀ qSumEff : ℝ,
                        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
                          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
                        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R_eff * Real.sqrt qSumEff ≤ 1))) := by
                  cases hrpp_c : rpp with
                  | deep ed =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    cases hed : ed with
                    | n3 e3 =>
                      rw [hed] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                      cases he3 : e3 with
                      | ign e0 =>
                        rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                        simp only [QuarticRppN3DeepW3Entry.checkFjBound, QuarticRppN3DeepEntry.checkFjBound,
                          QuarticRppN3Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                        have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                        have hRR : R ≤ (e0.r_rad : ℝ) := by
                          have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                            have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                          nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                        obtain ⟨C, h1, h2, h3, _, h5, hnot_pt, hnot_ed⟩ :=
                          rpp_entry_closure_boost_uncond e0 hj1 hjn2 hprev hv k₀ hmax B_int Vj
                            hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                            (tailGeListHead_valid hge) hround hrpp_ok
                        have hnot_qC : ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                            ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
                          intro qC hqC
                          refine hnot_pt qC (fun i hi => ?_)
                          have h1m1 : 1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤ 1 := by
                            have hnn : 0 ≤ classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C := by
                              unfold classWeightShareQuartic
                              exact div_nonneg (Finset.sum_nonneg fun s _ => rppWQuartic_nonneg _)
                                (Finset.sum_nonneg fun s _ => rppWQuartic_nonneg _)
                            linarith
                          nlinarith [hqC i hi, speedWeightQuartic_pos ((v i : ℝ) / (v k₀ : ℝ))]
                        exact ⟨C, h1, h2, h3, h5, R, hR0,
                          by simpa [QuarticRppN3DeepW3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj, QuarticRppN3Entry.effT3wFj] using hR_sq_Fj,
                          hnot_qC, fun _ => ⟨hR_sq_Fj, hnot_pt, hnot_ed⟩⟩
                      | n2 e2 =>
                        rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                        cases he2 : e2 with
                        | ign e0 =>
                          rw [he2] at hrpp_ok hFj_ok hrpp_j_eq hS_le
                          simp only [QuarticRppN3DeepW3Entry.checkFjBound, QuarticRppN3DeepEntry.checkFjBound,
                            QuarticRppN3Entry.checkFjBound, QuarticRppN2Entry.checkFjBound, decide_eq_true_eq] at hFj_ok
                          have hr0_nn : (0 : ℝ) ≤ (e0.r_rad : ℝ) := by exact_mod_cast e0.r_rad_nonneg hrpp_ok
                          have hRR : R ≤ (e0.r_rad : ℝ) := by
                            have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (e0.r_rad : ℝ) ^ 2 := by
                              have h := Rat.cast_le (K := ℝ).mpr hFj_ok.2; push_cast at h; linarith
                            nlinarith [sq_nonneg (R - (e0.r_rad : ℝ)), hR_sq_Fj]
                          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e0.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax B_int Vj
                            hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                            (tailGeListHead_valid hge) hround hrpp_ok
                          exact ⟨C, h1, h2, h3, h4, R, hR0,
                            by simpa [QuarticRppN3DeepW3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj,
                              QuarticRppN3Entry.effT3wFj, QuarticRppN2Entry.effT3wFj] using hR_sq_Fj,
                            hnot, fun h => by simp [QuarticRppN3DeepW3Entry.isIgn, QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                        | aniso _ _ _ _ _ _ =>
                          rw [he2] at hmodeOk
                          have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                          have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                          have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [← hsum_eq]; exact hlt_tb
                          have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                              (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                            have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                              simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq ⟨k, by omega⟩
                            rwa [hsum_k] at hsat_k
                          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                            (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                            hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                            (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                            (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                            (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                          have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [he2] at hFj_ok
                            unfold QuarticRppN3DeepW3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound
                              QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1
                          refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                            Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot,
                            fun h => by simp [QuarticRppN3DeepW3Entry.isIgn, QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                          rw [he2]; dsimp only [QuarticRppN3DeepW3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj,
                            QuarticRppN3Entry.effT3wFj, QuarticRppN2Entry.effT3wFj]
                          exact (Real.sq_sqrt (div_nonneg hFj_nn (by norm_num))).le
                        | anisoFull _ _ _ _ _ _ _ _ _ =>
                          rw [he2] at hmodeOk
                          have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                          have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                          have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [← hsum_eq]; exact hlt_tb
                          have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                              (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                            have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                              simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq ⟨k, by omega⟩
                            rwa [hsum_k] at hsat_k
                          obtain ⟨C, h1, h2, h3, h4, hnot⟩ := e2.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax
                            (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                            hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                            (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                            (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                            (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                            hrpp_j_eq hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                          have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                            rw [he2] at hFj_ok
                            unfold QuarticRppN3DeepW3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound
                              QuarticRppN3Entry.checkFjBound QuarticRppN2Entry.checkFjBound at hFj_ok
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                          have heff_nn : (0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                            have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ (e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) := by
                              rw [he2]; simp [QuarticRppN2Entry.effT3wFj]
                            linarith
                          refine ⟨C, h1, h2, h3, h4, Real.sqrt ((e2.effT3wFj (step.next.row.Fs.getD jIdx.1 0) : ℝ) / 4),
                            Real.sqrt_nonneg _, ?_, by simpa [he2] using hnot,
                            fun h => by simp [QuarticRppN3DeepW3Entry.isIgn, QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                          rw [he2]; exact (Real.sq_sqrt (by rw [← he2]; linarith)).le
                      | anisoN3 j0 sMax0 r0 rt0 s0s0 s0r0 rows0 s20 s10 =>
                        rw [he3] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                        have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                        simp only [QuarticRppN3DeepW3Entry.j, QuarticRppN3DeepEntry.j, QuarticRppN3Entry.j] at hrpp_j_eq
                        subst hrpp_j_eq
                        have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                        have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          rw [← hsum_eq]; exact hlt_tb
                        have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                            (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                          have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                            simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq ⟨k, by omega⟩
                          rwa [hsum_k] at hsat_k
                        obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3_closure_qC hj1 hjn2 hprev hv k₀ hmax
                          (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                          hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                          (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                          (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                          (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                          hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                        have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                          unfold QuarticRppN3DeepW3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound
                            QuarticRppN3Entry.checkFjBound at hFj_ok
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1
                        have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                          have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                            Rat.cast_le.mpr (le_max_left _ _)
                          linarith
                        refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                          Real.sqrt_nonneg _, ?_, hnot,
                          fun h => by simp [QuarticRppN3DeepW3Entry.isIgn, QuarticRppN3DeepEntry.isIgn, QuarticRppN3Entry.isIgn] at h⟩
                        simp only [QuarticRppN3DeepW3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj, QuarticRppN3Entry.effT3wFj]
                        exact (Real.sq_sqrt (by linarith)).le
                    | anisoN3Deep j0 sMax0 r0 rt0 s0s2 s0r2 s0s3 s0r3 s0r3f rows0 s30 s20 s10 =>
                      rw [hed] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                      have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                      simp only [QuarticRppN3DeepW3Entry.j, QuarticRppN3DeepEntry.j] at hrpp_j_eq
                      subst hrpp_j_eq
                      have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                      have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        rw [← hsum_eq]; exact hlt_tb
                      have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                          (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                        have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq ⟨k, by omega⟩
                        rwa [hsum_k] at hsat_k
                      obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3Deep_closure_qC hj1 hjn2 hprev hv k₀ hmax
                        (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                        hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                        (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                        (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                        (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                        hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                      have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                        unfold QuarticRppN3DeepW3Entry.checkFjBound QuarticRppN3DeepEntry.checkFjBound at hFj_ok
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1.1.1
                      have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                        have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                          Rat.cast_le.mpr (le_max_left _ _)
                        linarith
                      refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                        Real.sqrt_nonneg _, ?_, hnot,
                        fun h => by simp [QuarticRppN3DeepW3Entry.isIgn, QuarticRppN3DeepEntry.isIgn] at h⟩
                      simp only [QuarticRppN3DeepW3Entry.effT3wFj, QuarticRppN3DeepEntry.effT3wFj]
                      exact (Real.sq_sqrt (by linarith)).le
                  | anisoN3DeepW3 j0 sMax0 r0 rt0 s0s2 s0r2 s0s3 s0r3 s0r3f rows0 s30 s20 s10 =>
                    rw [hrpp_c] at hrpp_ok hFj_ok hrpp_j_eq hS_le hmodeOk
                    have hmode_hkz : c.mode = .hkz3 := by simpa using hmodeOk
                    simp only [QuarticRppN3DeepW3Entry.j] at hrpp_j_eq
                    subst hrpp_j_eq
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                    have hS_lt_j : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) < (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      rw [← hsum_eq]; exact hlt_tb
                    have hprevF_ok : ∀ (k : ℕ) (hk : k + 1 < j),
                        (curr.row.Fs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      intro k hk; have hsat_k := hcurr_sat ⟨k, by omega⟩
                      have hsum_k : tBound ⟨k, by omega⟩ = ∑ i : Fin (k + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
                        simpa [tBound, hmode_hkz, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq ⟨k, by omega⟩
                      rwa [hsum_k] at hsat_k
                    obtain ⟨C, h1, h2, h3, h4, hnot⟩ := rpp_anisoN3DeepW3_closure_qC hj1 hjn2 hprev hv k₀ hmax
                      (fun i : Fin j => z ⟨i.1, by omega⟩) B_int Vj hVj_props.1 le_rfl hVj_props.2.1
                      hVj_props.2.2 (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_sem hjm q (fun s => (v s : ℝ)) z bStar hgs (by omega))
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_kz ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      (fun i hi => by have hij : i.1 < j := i.isLt; exact ht_hkz3 ⟨i.1, lt_of_lt_of_le hij hjm⟩ (by dsimp; omega))
                      hS_le hR0 hR_sq_Fj hW_lo hW_hi hge hprevF_ok hS_lt_j hround hrpp_ok hFj_ok
                    have hFj_nn : (0 : ℝ) ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      unfold QuarticRppN3DeepW3Entry.checkFjBound at hFj_ok
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hFj_ok; exact_mod_cast hFj_ok.1.1.1.1.1.1.1
                    have heff_nn : (0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) := by
                      have : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ ((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) :=
                        Rat.cast_le.mpr (le_max_left _ _)
                      linarith
                    refine ⟨C, h1, h2, h3, h4, Real.sqrt (((max (step.next.row.Fs.getD jIdx.1 0) (4 * rt0) : ℚ) : ℝ) / 4),
                      Real.sqrt_nonneg _, ?_, hnot, fun h => by simp [QuarticRppN3DeepW3Entry.isIgn] at h⟩
                    simp only [QuarticRppN3DeepW3Entry.effT3wFj]
                    exact (Real.sq_sqrt (by linarith)).le
                rcases hC_exists with ⟨C, _, hC2, hC_le, hC_rk, R_eff, hReff0, hReff_sq, hC_not_qC, hC_boost⟩
                have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
                have hC_le_kMax : C.card ≤ (if c.sMax < j then n - j - 1 else n - j) := by
                  split_ifs with hsj
                  · exact card_lt_sub_of_rank_one_of_coloop_le (by omega) hsj Vj hVj_props.2.1 hcol_Vj C hC_le hC_rk
                  · exact hC_le
                have hshare_fn : ∀ (M_th2 : ℕ), 0 < M_th2 →
                    classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤
                      ((C.gcd v : ℕ) : ℝ) ^ 2 *
                        (th2QuarticW M_th2 j W_hi (step.next.row.Fs.getD jIdx.1 0) (c.mode.etaSq j) : ℝ) := by
                  intro M_th2 hMth
                  cases hmode : c.mode with
                  | vor2D =>
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    have hdp_le_Fj : dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hdp_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W_of_dpVor hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar (fun l => hb_pos ⟨l.1, by omega⟩) horth hgs
                        C hC_ne hC_rk hW_hi hdp_le_Fj
                  | hkz3 =>
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix_sem tSeq jIdx
                    have hsum_le_Fj : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hsum_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar horth hgs C hC_ne hC_rk hW_hi hsum_le_Fj
                have hj_eq_adv : adv.jIdx + 1 = j := by omega
                have hk_off : C.card - 2 < (if c.sMax < adv.jIdx + 1 then n - (adv.jIdx + 1) - 1 else n - (adv.jIdx + 1)) - 1 := by
                  rw [hj_eq_adv]; omega
                have hk_branch := hs2_all (C.card - 2) hk_off
                have hk_eq_add : C.card - 2 + 2 = C.card := by omega
                rw [hk_eq_add] at hk_branch
                simp only [Bool.or_eq_true] at hk_branch
                rcases hk_branch with ht3w_ok | hs2_branch
                · refine hC_not_qC 2 (fun i _ => speedWeightQuartic_le_qMax
                    ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)))
                    (t3w_fj_closed_of_check hReff0 hReff_sq ht3w_ok)
                · cases hw_find : adv.s2Certs.find? (fun p => p.1 == C.card) with
                  | none => simp [hw_find] at hs2_branch
                  | some pw =>
                    simp only [hw_find, Bool.and_eq_true] at hs2_branch
                    rcases hs2_branch with ⟨⟨hboostOk, hrhoOk⟩, hs2_branch⟩
                    rw [hr_eq, hj_eq_adv] at hs2_branch
                    exact stage2_witness_fused_closed_sem c.mode hn hmr hj1 hjm hprev hv hprim k₀ hmax
                      z hdet bStar hb_pos horth hgs h hh_li hh_v hh_z hD_nn hD_le hdetH_le
                      hprod_lb Vj hVj_props.2.1 hcol_Vj C hC2 hC_rk hW_lo hW_hi hB0_log hBlb
                      htailLe hge hpdd hshare_fn hReff0 hC_not_qC hReff_sq hC_boost
                      hrhoOk hboostOk hs2_branch
        exact ih step.next bPriorCur B_end B_lb hBend hbPrior hBlb
          (hnext_r.trans hr_eq) hnext_m hnext_X hnext_ok hnext_sat hrest_ok
    have hinit_log : Real.log (speedProd v : ℝ) < (c.initStage.B_stage : ℝ) :=
      hrow_log_lt c.initStage.row c.initStage.B_stage (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat
    have hbPrior0_log : Real.log (speedProd v : ℝ) < ((effBPrior bPrior c.initStage.B_stage : ℚ) : ℝ) := by
      cases bPrior with
      | none => exact hinit_log
      | some bp => simp only [effBPrior, Rat.cast_min]; exact lt_min hprior_glob hinit_log
    have hwalk_rounds : ∀ (rounds : List QuarticLadderRoundN3) (bPriorCur : ℚ),
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        checkQuarticLadderRoundsN3DeepW3 c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          B_scen B_lower tailLeCtx geList pddCtx rppTable c.initStage c.steps bPriorCur rounds = true →
        False := by
      intro rounds
      induction rounds with
      | nil =>
        intro bPriorCur hbCur hok
        exact hwalk_round c.steps c.initStage bPriorCur B_scen B_lower hB_scen hbCur hlog_lb
          (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hok
      | cons rd rest ih =>
        intro bPriorCur hbCur hok
        unfold checkQuarticLadderRoundsN3DeepW3 at hok
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hrd_ok, hrest_ok⟩
        have hlt_mid : Real.log (speedProd v : ℝ) < (rd.B_mid : ℝ) := by
          by_contra hge_mid; push Not at hge_mid
          exact hwalk_round rd.steps c.initStage bPriorCur rd.B_mid rd.B_mid le_rfl hbCur hge_mid
            (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hrd_ok
        have hmin_lt : Real.log (speedProd v : ℝ) < ((min bPriorCur rd.B_mid : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbCur hlt_mid
        exact ih (min bPriorCur rd.B_mid) hmin_lt hrest_ok
    exact hwalk_rounds c.rounds (effBPrior bPrior c.initStage.B_stage) hbPrior0_log hrounds_ok

private theorem interval_contradiction_n3DeepW3_sem {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}
    (htailLe : TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx)
    (hge : TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList)
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidSem v pddCtx)
    {iv : WIntervalChainN3DeepW3}
    (hW_lo : (iv.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (iv.hi : ℝ))
    (hiv_ok : checkWIntervalChainN3DeepW3 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx iv = true) :
    False := by
  unfold checkWIntervalChainN3DeepW3 at hiv_ok
  simp only [Bool.and_eq_true] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨⟨hhw_all, hrpp_all⟩, hcov_ok⟩, hcells_all⟩, hover_ok⟩
  unfold checkCapCoverN3DeepW3 at hcov_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcov_ok
  rcases hcov_ok with ⟨⟨⟨hcap0, _, _⟩, hcov_active⟩, hover_r, hover_d, hover_s⟩
  rcases exists_dual_basis_of_hasCapSound_or_overflow hn hr_hi1 hr_hi_le cap hcap hcap0 hprev hv with
    ⟨r, a, b, h_raw, hr1, hr_le, hRa, ha_le, hcap_ne, hb_li, hb_v, hb_span, hsupp_a, hdet_le⟩ |
    ⟨h_over, hover_li, hover_v, hover_det⟩
  · have hcov_ra := hcov_active (r - 1) (by omega) (a - (r + 1)) (by omega)
    have hr_sub : r - 1 + 1 = r := by omega
    rw [hr_sub] at hcov_ra
    have ha_sub' : r + 1 + (a - (r + 1)) = a := by omega
    rw [ha_sub'] at hcov_ra
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov_ra
    rcases hcov_ra with h0 | ⟨c, hc_mem, hc_r, hc_d, hc_s⟩
    · exact (hcap_ne h0).elim
    · have hc_ok := (List.all_eq_true.mp hcells_all) c hc_mem
      have hmr : (n - 1 - r) + r = n - 1 := by omega
      have hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
          (∀ (c₀ : Fin r) (l : Fin (n - 1 - r)), ∑ i : Fin n, b c₀ i * z ⟨l.1, by omega⟩ i = 0) →
          |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
          ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r),
            let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
              (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
            (coloopSet Vj).card ≤ c.sMax := by
        intro z hb_z _ j _hj1 hjm Vj
        have hb_orth_V : ∀ (c₀ : Fin r), ∀ w ∈ Vj, ∑ k : Fin n, (b c₀ k : ℝ) * w k = 0 := by
          intro c₀ w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ (rfl | ⟨l, rfl⟩)
            · have hvZ : ∑ k : Fin n, (b c₀ k : ℝ) * (v k : ℝ) = 0 := by exact_mod_cast hb_v c₀
              exact hvZ
            · have hzZ : ∑ k : Fin n, (b c₀ k : ℝ) * (z ⟨l.1, by omega⟩ k : ℝ) = 0 := by
                exact_mod_cast hb_z c₀ ⟨l.1, by omega⟩
              exact hzZ
          · simp
          · intro x y _ _ hx hy; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [hx, hy, add_zero]
          · intro s x _ hx; simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; rw [hx, mul_zero]
        exact (coloopSet_card_le_of_dual_supp Vj b h_raw hb_orth_V hb_span hsupp_a).trans hc_s
      exact cell_chain_contradiction_n3DeepW3_sem hn hr1 hmr hprev hv hprim k₀ hmax b hb_li hb_v
        (Nat.cast_nonneg (cap r a)) hdet_le hW_lo hW_hi hB_scen hprior_glob hlog_lb
        htailLe hge hpdd hhw_all hrpp_all hc_r (Nat.cast_le.mpr hc_d) hcol_le hc_ok
  · have hmr : (n - 1 - r_hi) + r_hi = n - 1 := by omega
    have hcol_over : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
        (∀ (c₀ : Fin r_hi) (l : Fin (n - 1 - r_hi)), ∑ i : Fin n, h_over c₀ i * z ⟨l.1, by omega⟩ i = 0) →
        |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
        ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r_hi),
          let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
            (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
          (coloopSet Vj).card ≤ iv.overflowCell.sMax := by
      intro z _ hdet j _hj1 hjm Vj
      have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
      have hle_j := coloopSet_card_le_of_pos_mem (by omega) Vj hVj_props.2.1 hv.1 hVj_props.2.2
      omega
    exact cell_chain_contradiction_n3DeepW3_sem hn hr_hi1 hmr hprev hv hprim k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe n) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hprior_glob hlog_lb
      htailLe hge hpdd hhw_all hrpp_all hover_r (Nat.cast_le.mpr hover_d) hcol_over hover_ok

private theorem tailLayers_contradiction_n3DeepW3_sem {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : match bPrior with | none => True | some bp => Real.log (speedProd v : ℝ) < (bp : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidSem v pddCtx)
    {regLo regHi : ℚ}
    (hW_lo : (regLo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (regHi : ℝ)) :
    ∀ (layers : List WTailLayerN3DeepW3) (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ)),
      tailLeBoundValid n tailLeCtx →
      TailLeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailLeCtx →
      TailGeListValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ geList →
      checkWTailLayersN3DeepW3 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx geList layers = true →
      False
  | [], _, _, _, _, _, hchk => by simp [checkWTailLayersN3DeepW3] at hchk
  | layer :: rest, tailLeCtx, geList, hsn_opt, htailLe, hge, hchk => by
    let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
      ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) (Nat.cast_pos.mpr (hv.1 k₀)),
       (div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)⟩
    have heff_hi : ∀ ctx, tailLeBoundValid n ctx → TailLeValid u k₀ ctx →
        totalWQuartic u ≤ ((effRegHi regHi ctx : ℚ) : ℝ) := fun ctx hsn htl => by
      cases ctx with
      | none => exact hW_hi
      | some sw =>
        rcases sw with ⟨s, wc⟩
        simp only [effRegHi, Rat.cast_min, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        exact le_min hW_hi (totalWQuartic_le_of_tailLe hu k₀ hsn htl)
    unfold checkWTailLayersN3DeepW3 at hchk
    by_cases hs0 : layer.s_cut = 0
    · simp only [hs0, ite_true, Bool.and_eq_true, List.all_eq_true] at hchk
      rcases hchk with ⟨hcov, hall⟩
      rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
      rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
      exact interval_contradiction_n3DeepW3_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
        hB_scen hprior_glob hlog_lb htailLe hge hpdd hI_lo hI_hi (hall iv hiv_mem)
    · simp only [hs0, ite_false] at hchk
      cases hcl : layer.closeTailLe with
      | true =>
        simp only [hcl, ite_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨_, hsn_c, hw0, hw_half⟩, hcov⟩, hall⟩, hrest⟩
        rcases tailGe_or_tailLe n layer.s_cut u k₀ (layer.w_cut : ℝ) with hge_c | hle_c
        · have hw_halfR : (layer.w_cut : ℝ) ≤ 1 / 2 := by
            have h := Rat.cast_le (K := ℝ).mpr hw_half; push_cast at h; exact h
          have hge_next : TailGeListValid u k₀ ((layer.s_cut, layer.w_cut) :: geList) := by
            intro p hp
            rcases List.mem_cons.mp hp with hp | hp
            · rw [hp]; exact ⟨hsn_c, by exact_mod_cast hw0, hw_halfR, hge_c⟩
            · exact hge p hp
          exact tailLayers_contradiction_n3DeepW3_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest tailLeCtx _ hsn_opt htailLe hge_next hrest
        · rcases exists_mem_of_checkWSubCoverQ hcov hW_lo
              (heff_hi (some (layer.s_cut, layer.w_cut)) hsn_c hle_c) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n3DeepW3_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb (tailLeCtx := some (layer.s_cut, layer.w_cut)) hle_c hge hpdd hI_lo hI_hi (hall iv hiv_mem)
      | false =>
        simp only [hcl, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨_, hsn_c, hw0, hw_half⟩, hcov⟩, hall⟩, hrest⟩
        rcases tailGe_or_tailLe n layer.s_cut u k₀ (layer.w_cut : ℝ) with hge_c | hle_c
        · have hw_halfR : (layer.w_cut : ℝ) ≤ 1 / 2 := by
            have h := Rat.cast_le (K := ℝ).mpr hw_half; push_cast at h; exact h
          have hge_next : TailGeListValid u k₀ ((layer.s_cut, layer.w_cut) :: geList) := by
            intro p hp
            rcases List.mem_cons.mp hp with hp | hp
            · rw [hp]; exact ⟨hsn_c, by exact_mod_cast hw0, hw_halfR, hge_c⟩
            · exact hge p hp
          rcases exists_mem_of_checkWSubCoverQ hcov hW_lo (heff_hi tailLeCtx hsn_opt htailLe) with ⟨I, hI_map, hI_lo, hI_hi⟩
          rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
          exact interval_contradiction_n3DeepW3_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb htailLe hge_next hpdd hI_lo hI_hi (hall iv hiv_mem)
        · exact tailLayers_contradiction_n3DeepW3_sem hn hr_hi1 hr_hi_le hprev cap hcap hv hprim k₀ hmax
            hB_scen hprior_glob hlog_lb hpdd hW_lo hW_hi rest (some (layer.s_cut, layer.w_cut)) geList
            hsn_c hle_c hge hrest

/-- Semantic-PDD Wave N3-W3 sharded round soundness (`log_speedProd_lt_of_n3DeepW3_sharded_round_sem`). -/
theorem log_speedProd_lt_of_n3DeepW3_sharded_round_sem {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rd : N3DeepW3ShardedRound) (bPrior : Option ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hvalid : N3DeepW3ShardedRoundValid n cap pddCtx bPrior rd)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidSem v pddCtx)
    (hprior : bPriorValid v bPrior) :
    Real.log (speedProd v : ℝ) < (rd.B_round : ℝ) := by
  rcases hvalid with ⟨hr1, hrle, hB_scen, hcover, hshards⟩
  by_contra hge; push Not at hge
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax : ∀ i : Fin n, v i ≤ v k₀ := fun i => hk₀_max i (Finset.mem_univ i)
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos, (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWQuartic_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverQuartic hcover hW_bounds.1 (by linarith [hW_bounds.2]) with ⟨I, hI_map, hW_lo, hW_hi⟩
  rcases List.mem_map.mp hI_map with ⟨reg, hreg_mem, rfl⟩
  rcases List.mem_flatMap.mp hreg_mem with ⟨sh, hsh_mem, hreg_sh⟩
  have hsh_ok := hshards sh hsh_mem
  unfold N3DeepW3Shard.check at hsh_ok
  have hreg_ok := (List.all_eq_true.mp hsh_ok) reg hreg_sh
  exact tailLayers_contradiction_n3DeepW3_sem hn hr1 hrle hprev cap hcap hv hprim k₀ hmax
    hB_scen hprior hge hpdd hW_lo hW_hi reg.layers none [] trivial trivial
    (fun _ h => by cases h) hreg_ok

/-- Semantic-PDD Wave N3-W3 multi-round sharded ladder soundness. -/
theorem log_speedProd_lt_of_n3DeepW3_sharded_ladder_sem {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (B_final : ℚ)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidSem v pddCtx) :
    ∀ (rounds : List N3DeepW3ShardedRound) (bPrior : Option ℚ),
      bPriorValid v bPrior →
      N3DeepW3ShardedLadderValid n cap pddCtx B_final bPrior rounds →
      Real.log (speedProd v : ℝ) < (B_final : ℝ)
  | [], none, _, hval => False.elim hval
  | [], some bp, hprior, hval => lt_of_lt_of_le hprior (Rat.cast_le.mpr hval)
  | rd :: rest, bPrior, hprior, hval => by
    cases bPrior <;> (
      unfold N3DeepW3ShardedLadderValid at hval
      rcases hval with ⟨hvalid, hrest⟩
      have hnext := log_speedProd_lt_of_n3DeepW3_sharded_round_sem hn hprev cap hcap rd _ pddCtx hvalid hv hprim hpdd hprior
      exact log_speedProd_lt_of_n3DeepW3_sharded_ladder_sem hn hprev cap hcap pddCtx B_final hv hprim hpdd rest (some rd.B_round) hnext hrest)

/-- Generic semantic-PDD top-level endpoint for `N3DeepW3ShardedLadderValid`. -/
theorem lonelyRunnerPosInt_of_n3DeepW3_ladder_sem {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepW3ShardedRound)
    (B_target : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hladder : N3DeepW3ShardedLadderValid n cap pddCtx B_target none rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) ∧ PddContextValidSem v pddCtx) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨hlog_ge, hpdd_ok⟩ := hlog_lb v hv hprim
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  have hlt := log_speedProd_lt_of_n3DeepW3_sharded_ladder_sem hn hprev cap hcap pddCtx B_target
    hv hprim_gcd hpdd_ok rounds none trivial hladder
  linarith

/-- Wave N3-W3 `BaseLcm-PDD` zero-loss top-level endpoint (`pddCtx = some (pc.primes.prod * D₀, [])`). -/
theorem lonelyRunnerPosInt_of_n3DeepW3_ladder_primeCert_baseLcmPdd {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepW3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ : ℕ)
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD₀_pc : D₀ ∣ pc.D)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepW3ShardedLadderValid n cap (some (pc.primes.prod * D₀, [])) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_of_n3DeepW3_ladder_sem hn hprev cap hcap rounds B_target
    (some (pc.primes.prod * D₀, [])) hladder (fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  exact ⟨by linarith, pddContextValidSem_of_primeCert_baseLcm hv hprime hD₀_base hD₀_pc (hq v hv hprim)⟩

/-- Wave N3-W3 `BaseLcm-PDD` zero-loss top-level endpoint with automatic `noImproper` discharge. -/
theorem lonelyRunnerPosInt_of_n3DeepW3_ladder_primeCert_noImproper_baseLcmPdd {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepW3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ : ℕ)
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD₀_pc : D₀ ∣ pc.D)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepW3ShardedLadderValid n cap (some (pc.primes.prod * D₀, [])) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin n → ℕ, ¬ isImproper (n + 1) q w) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hprev_nm1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
    have h1 := hprev (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    rwa [hcast] at h1
  refine lonelyRunnerPosInt_of_n3DeepW3_ladder_primeCert_baseLcmPdd hn hprev cap hcap rounds B_target
    pc D₀ hprime hD₀_base hD₀_pc hB_cert hladder hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

/-- Wave N3-W3 coprime-split `BaseLcm-PDD` top-level endpoint. -/
theorem lonelyRunnerPosInt_of_n3DeepW3_ladder_primeCert_baseLcmPdd_split {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepW3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ D_extra : ℕ) (facs_extra : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD_pc : D₀ * D_extra ∣ pc.D)
    (hcop : Nat.Coprime D₀ D_extra)
    (hfacs : checkDvdFacs D_extra facs_extra = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepW3ShardedLadderValid n cap (some (pc.primes.prod * D₀, facs_extra)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_of_n3DeepW3_ladder_sem hn hprev cap hcap rounds B_target
    (some (pc.primes.prod * D₀, facs_extra)) hladder (fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  have hDe_dvd : D_extra ∣ speedProd v :=
    ((dvd_mul_left D_extra D₀).trans hD_pc).trans (hD v hv hprim)
  exact ⟨by linarith,
    pddContextValidSem_of_primeCert_baseLcm_split hv hprime hD₀_base hD_pc hcop hfacs hDe_dvd (hq v hv hprim)⟩

/-- Wave N3-W3 coprime-split `BaseLcm-PDD` `noImproper` top-level endpoint. -/
theorem lonelyRunnerPosInt_of_n3DeepW3_ladder_primeCert_noImproper_baseLcmPdd_split {n : ℕ}
    (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rounds : List N3DeepW3ShardedRound)
    (B_target : ℚ) (pc : W17QuarticPrimeCert) (D₀ D_extra : ℕ) (facs_extra : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hD₀_base : D₀ ∣ baseLcm n)
    (hD_pc : D₀ * D_extra ∣ pc.D)
    (hcop : Nat.Coprime D₀ D_extra)
    (hfacs : checkDvdFacs D_extra facs_extra = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hladder : N3DeepW3ShardedLadderValid n cap (some (pc.primes.prod * D₀, facs_extra)) B_target none rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin n → ℕ, ¬ isImproper (n + 1) q w) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hprev_nm1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
    have h1 := hprev (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    rwa [hcast] at h1
  refine lonelyRunnerPosInt_of_n3DeepW3_ladder_primeCert_baseLcmPdd_split hn hprev cap hcap rounds
    B_target pc D₀ D_extra facs_extra hprime hD₀_base hD_pc hcop hfacs hB_cert hladder hD
    (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

end N3DeepBaseLcmEndpoints

/-! ## §5  Fast `decide +kernel` Smoke Tests -/

section SmokeTestsBaseLcmPdd

def facsBase20 : List (ℕ × ℕ) :=
  [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]

def facsD512_19 : List (ℕ × ℕ) :=
  [(2, 9), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]

/-- Kernel smoke test: exact zero PDD loss on `D_0 = baseLcm 20 = 232792560`, `+3.1781` nats (`24×`)
gain on `D_512` at `k = 9`, exact `2^5` bonus on `D_512` at `k = 2`, and direct `checkPddLogCertQ`
acceptance of `some (N_Q * D_0, [])`. -/
theorem smoke_baseLcmPdd_exact :
    baseExpNat 20 2 = 4 ∧
    baseExpNat 20 3 = 2 ∧
    baseExpNat 20 5 = 1 ∧
    checkDvdFacs 232792560 facsBase20 = true ∧
    checkDvdFacs 7449361920 facsD512_19 = true ∧
    pddBonusListBase 20 facsBase20 9 = 232792560 ∧
    pddBonusListBase 19 facsD512_19 9 = 232792560 ∧
    pddBonusListBase 19 facsD512_19 2 = 465585120 ∧
    pddBonusList facsD512_19 9 = 9699690 ∧
    232792560 = 24 * 9699690 ∧
    checkPddLogCertQ 9 232792560 [] 10 37 38 1 1 1 = true := by
  decide +kernel

end SmokeTestsBaseLcmPdd

end LonelyRunner.BaseLcmPddN3
