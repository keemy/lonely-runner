module

public import FastGenum
public import LonelyRunner.Sieve.FastGenumLeaf
public import LonelyRunner.Sieve.GenumCaps
public import LonelyRunner.Sieve.GenumCapsLow
public import LonelyRunner.Sieve.RelationCapsCore

@[expose] public section

/-!
# Soundness Proofs for `FastGenum` (`FastGenumSound`)

Proves 100% soundness of the precompiled exact-integer enumerator (`FastGenum.checkProfile`,
`FastGenum.checkProfileTaskRange`) and hybrid SC-first profile filtering (`RelationCaps.checkSeqProfileSC`,
`RelationCaps.checkProfileSCFast`), bridging them directly to `LonelyRunner.GenumCaps.HasRelationCellCaps`.

All theorems in this file use strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
and zero `native_decide`.
-/

namespace LonelyRunner.FastGenumSound

open scoped BigOperators Matrix
open LonelyRunner LonelyRunner.FastGenum LonelyRunner.FastGenumCore LonelyRunner.GenumCaps
open LonelyRunner.RelationCaps

/-! ## §6A. `CellCapGoal`, Hadamard Bound, and Single-Profile / Cell SC Soundness -/

/-- Exact cell-cap conclusion required for a single `(r, a, maxg)` cell in `HasRelationCellCaps`. -/
def CellCapGoal {n r : ℕ} (v : Fin n → ℕ) (h : Fin r → Fin n → ℤ) (maxg : ℕ) : Prop :=
  maxg ≠ 0 ∧
  ∃ b : Fin r → Fin n → ℤ,
    LinearIndependent ℝ (fun k => vecR (b k)) ∧
    (∀ k : Fin r, ∑ i : Fin n, b k i * (v i : ℤ) = 0) ∧
    Submodule.span ℝ (Set.range fun k => vecR (b k)) =
      Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
    (gramMat (fun k => vecR (b k))).det ≤ (maxg : ℝ)

private lemma uint64_shl_one_toInt64_toInt_s {s : ℕ} (hs : s ≤ 20) :
    (((1 : UInt64) <<< UInt64.ofNat s).toInt64).toInt = (2 ^ s : ℤ) := by
  interval_cases s <;> decide

private lemma array_getElem!_set!_of_ne {α : Type} [Inhabited α] (arr : Array α) (i j : ℕ) (v : α) (hne : i ≠ j) :
    (arr.set! i v)[j]! = arr[j]! := by
  by_cases hj : j < arr.size
  · rw [Array.set!_eq_setIfInBounds, getElem!_pos _ j (by simp [hj]), Array.getElem_setIfInBounds (hj := hj)]
    simp only [hne, ↓reduceIte, ← getElem!_pos arr j hj]
  · rw [getElem!_neg _ j (by simp; omega), getElem!_neg arr j (by omega)]

private lemma array_getElem!_set!_self {α : Type} [Inhabited α] (arr : Array α) (i : ℕ) (v : α) (hi : i < arr.size) :
    (arr.set! i v)[i]! = v := by
  simp [Array.set!_eq_setIfInBounds, hi]

private lemma generateRows_spec_of_eq {ell u w kNew a : ℕ} {arr : Array BitRow}
    (heq : arr = generateRows ell u w kNew)
    (ha20 : a ≤ 20) (huk : u + kNew ≤ a) (hk : kNew ≤ w) (hko : w - kNew ≤ u) :
    (∀ br ∈ arr.toList, ValidBitRow a br ∧ br.wt.toNat = w) ∧
    (∀ (i j : ℕ) (hij : i < j) (hj : j < arr.size),
      (arr[i]'(Nat.lt_trans hij hj)).gt (arr[j]'hj) = true) ∧
    (∀ br : BitRow, ValidBitRow a br → br.wt.toNat = w →
      (∀ c, u ≤ c → c < u + kNew → br.vec c = 1) →
      (∀ c, u + kNew ≤ c → br.vec c = 0) →
      (ell = 1 → ∃ p m, p + m = w - kNew ∧ m ≤ p ∧ p + m ≤ u ∧
        (∀ c < p, br.vec c = 1) ∧
        (∀ c, p ≤ c → c < p + m → br.vec c = -1) ∧
        (∀ c, p + m ≤ c → c < u → br.vec c = 0)) →
      (ell ≠ 1 → w - kNew > 0 → ∃ c < u, (∀ j < c, br.vec j = 0) ∧ br.vec c = 1) →
      br ∈ arr.toList) := by
  subst heq
  exact generateRows_spec ha20 huk hk hko

/-- Every column `c : Fin a` of a `CanonicalDFSBasis` is supported by at least one row `C.brows k`. -/
lemma CanonicalDFSBasis.full_supp {n r a : ℕ} {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ}
    (C : CanonicalDFSBasis (a := a) v h) (c : Fin a) :
    ∃ k : Fin r, (C.brows k).vec c.1 ≠ 0 := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m ≤ r, c.1 < C.uSeq ⟨m, Nat.lt_succ_of_le hm⟩ :=
    ⟨r, le_rfl, by rw [C.hur]; exact c.2⟩
  let m0 := Nat.find hex
  have hm0_spec : ∃ hm : m0 ≤ r, c.1 < C.uSeq ⟨m0, Nat.lt_succ_of_le hm⟩ := Nat.find_spec hex
  obtain ⟨hm0_le, hc_lt⟩ := hm0_spec
  have hm0_pos : 0 < m0 := by
    by_contra h0
    have hz : m0 = 0 := by omega
    have h0' : (⟨m0, Nat.lt_succ_of_le hm0_le⟩ : Fin (r + 1)) = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hz
    rw [h0', C.hu0] at hc_lt; exact Nat.not_lt_zero _ hc_lt
  have hprev_ge : C.uSeq ⟨m0 - 1, by omega⟩ ≤ c.1 := by
    by_contra hlt
    exact Nat.find_min hex (show m0 - 1 < m0 by omega) ⟨by omega, by omega⟩
  refine ⟨⟨m0 - 1, by omega⟩, ?_⟩
  have h1 := C.hrow_new ⟨m0 - 1, by omega⟩ c.1 hprev_ge (by
    have hEq : (⟨(m0 - 1) + 1, by omega⟩ : Fin (r + 1)) = ⟨m0, Nat.lt_succ_of_le hm0_le⟩ := Fin.ext (by dsimp; omega)
    rw [hEq]; exact hc_lt)
  omega

/-- Every `C.uSeq` step is monotone and `C.kNews` sum to `a - uSeq ell`. -/
lemma CanonicalDFSBasis.uSeq_mono {n r a : ℕ} {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ}
    (C : CanonicalDFSBasis (a := a) v h) {i j : Fin (r + 1)} (hij : i ≤ j) :
    C.uSeq i ≤ C.uSeq j := by
  have hstep : ∀ d (i0 : ℕ) (h0 : i0 + d ≤ r),
      C.uSeq ⟨i0, by omega⟩ ≤ C.uSeq ⟨i0 + d, by omega⟩ := by
    intro d; induction d with
    | zero => intro _ _; exact le_rfl
    | succ d ih =>
      intro i0 h0
      have h1 := ih i0 (by omega)
      have h2 := C.hu_step ⟨i0 + d, by omega⟩
      have heq : (⟨(i0 + d) + 1, by omega⟩ : Fin (r + 1)) = ⟨i0 + (d + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← heq, h2]; exact Nat.le_trans h1 (Nat.le_add_right _ _)
  have hd : i.1 + (j.1 - i.1) = j.1 := by have := Fin.le_def.mp hij; omega
  have h := hstep (j.1 - i.1) i.1 (by have := j.2; omega)
  have hi_eq : (⟨i.1, by have := i.2; omega⟩ : Fin (r + 1)) = i := Fin.ext rfl
  have hj_eq : (⟨i.1 + (j.1 - i.1), by have := j.2; omega⟩ : Fin (r + 1)) = j := Fin.ext hd
  rwa [hi_eq, hj_eq] at h

/-- Upper bound `C.uSeq ⟨ell, _⟩ ≤ ∑_{i < ell} l1Weight (h i)`. -/
lemma CanonicalDFSBasis.uSeq_le_sum_wt {n r a : ℕ} {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ}
    (C : CanonicalDFSBasis (a := a) v h) (ell : ℕ) (hell : ell ≤ r) :
    C.uSeq ⟨ell, by omega⟩ ≤ ∑ i : Fin ell, l1Weight (h ⟨i.1, by omega⟩) := by
  induction ell with
  | zero => rw [C.hu0]; simp
  | succ ell ih =>
    rw [C.hu_step ⟨ell, by omega⟩, Fin.sum_univ_castSucc]
    have h1 := ih (by omega)
    have h2 := (C.hk_le ⟨ell, by omega⟩).1
    exact Nat.add_le_add h1 h2

/-- Remaining `kNews` bound: `a - C.uSeq ⟨ell, _⟩ ≤ C.kNews ⟨ell, _⟩ + ∑_{i > ell} l1Weight (h i)`. -/
lemma CanonicalDFSBasis.rem_u_le_sum_wt {n r a : ℕ} {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ}
    (C : CanonicalDFSBasis (a := a) v h) (ell : ℕ) (hell : ell < r) :
    a - C.uSeq ⟨ell, by omega⟩ ≤ C.kNews ⟨ell, hell⟩ +
      ∑ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩) := by
  have htail : ∀ d (hd : ell + 1 + d ≤ r),
      C.uSeq ⟨ell + 1 + d, by omega⟩ - C.uSeq ⟨ell + 1, by omega⟩ ≤
        ∑ i : Fin d, l1Weight (h ⟨ell + 1 + i.1, by omega⟩) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := C.hu_step ⟨ell + 1 + d, by omega⟩
      have h3 := (C.hk_le ⟨ell + 1 + d, by omega⟩).1
      have h4 := C.uSeq_mono (i := ⟨ell + 1, by omega⟩) (j := ⟨ell + 1 + d, by omega⟩) (Fin.mk_le_mk.mpr (by omega))
      have heq : (⟨ell + 1 + (d + 1), by omega⟩ : Fin (r + 1)) = ⟨(ell + 1 + d) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, h2, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last] at h3 ⊢
      have h3' : C.kNews ⟨ell + 1 + d, by omega⟩ ≤ l1Weight (h ⟨ell + 1 + d, by omega⟩) := h3
      omega
  have hfull := htail (r - (ell + 1)) (by omega)
  have heq_r : (⟨ell + 1 + (r - (ell + 1)), by omega⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; omega)
  rw [heq_r, C.hur] at hfull
  have hstep := C.hu_step ⟨ell, hell⟩
  dsimp only at hstep
  rw [hstep] at hfull; omega

/-- If `C.uSeq ⟨ell, _⟩ = a`, then `C.uSeq ⟨t, _⟩ = a` and `C.kNews ⟨t, _⟩ = 0` for all `ell ≤ t < r`. -/
lemma CanonicalDFSBasis.kNews_eq_zero_of_uSeq_eq_a {n r a : ℕ} {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ}
    (C : CanonicalDFSBasis (a := a) v h) {ell : ℕ} (hell : ell ≤ r) (hu : C.uSeq ⟨ell, by omega⟩ = a)
    {t : ℕ} (ht1 : ell ≤ t) (ht2 : t < r) :
    C.uSeq ⟨t, by omega⟩ = a ∧ C.kNews ⟨t, ht2⟩ = 0 := by
  have h1 := C.uSeq_mono (i := ⟨ell, by omega⟩) (j := ⟨t, by omega⟩) (Fin.mk_le_mk.mpr ht1)
  have h2 := C.uSeq_mono (i := ⟨t, by omega⟩) (j := ⟨r, Nat.lt_succ_self r⟩) (Fin.mk_le_mk.mpr (by omega))
  have h3 := C.uSeq_mono (i := ⟨t + 1, by omega⟩) (j := ⟨r, Nat.lt_succ_self r⟩) (Fin.mk_le_mk.mpr (by omega))
  rw [hu] at h1; rw [C.hur] at h2 h3
  have ht_eq : C.uSeq ⟨t, by omega⟩ = a := by omega
  have hstep := C.hu_step ⟨t, ht2⟩
  rw [hstep, ht_eq] at h3; exact ⟨ht_eq, by omega⟩

/-- Lift an unsigned `Fin a → ℤ` basis `bU` for `hU k c := C.sg c * (C.brows k).vec c.1`
back to a `CellCapGoal` witness for `v, h`. -/
lemma CanonicalDFSBasis.cellCapGoal_of_unsigned_basis {n r a maxg : ℕ}
    {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {bU : Fin r → Fin a → ℤ}
    (hbU_li : LinearIndependent ℝ (fun k => vecR (bU k)))
    (hbU_span : Submodule.span ℝ (Set.range fun k => vecR (bU k)) =
      Submodule.span ℝ (Set.range fun k : Fin r => vecR (fun c : Fin a => C.sg c * (C.brows k).vec c.1)))
    (hbU_det : (gramMat (fun k => vecR (bU k))).det ≤ (maxg : ℝ)) :
    CellCapGoal v h maxg := by
  let bS : Fin r → Fin a → ℤ := fun k c => C.sg c * bU k c
  have hsg_sq : ∀ c : Fin a, (C.sg c : ℝ) * (C.sg c : ℝ) = 1 := fun c => by
    rcases C.hsg c with hs | hs <;> simp [hs]
  have hsg_sqZ : ∀ c : Fin a, C.sg c * C.sg c = 1 := fun c => by
    rcases C.hsg c with hs | hs <;> simp [hs]
  have hgram_eq : gramMat (fun k => vecR (bS k)) = gramMat (fun k => vecR (bU k)) := by
    ext i j; simp only [gramMat, Matrix.of_apply, dotVec, vecR]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [bS, Int.cast_mul]
    calc (C.sg c : ℝ) * (bU i c : ℝ) * ((C.sg c : ℝ) * (bU j c : ℝ))
        = ((C.sg c : ℝ) * (C.sg c : ℝ)) * ((bU i c : ℝ) * (bU j c : ℝ)) := by ring
      _ = (bU i c : ℝ) * (bU j c : ℝ) := by rw [hsg_sq c, one_mul]
  have hbS_li : LinearIndependent ℝ (fun k => vecR (bS k)) := by
    rw [Fintype.linearIndependent_iff] at hbU_li ⊢
    intro f hf
    apply hbU_li f
    funext c
    have hc := congrFun hf c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecR, bS, Int.cast_mul] at hc ⊢
    have hmul : (C.sg c : ℝ) * ∑ i : Fin r, f i * (bU i c : ℝ) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin r, (C.sg c : ℝ) * (f i * (bU i c : ℝ))
          = ∑ i : Fin r, f i * ((C.sg c : ℝ) * (bU i c : ℝ)) := Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := hc
    rcases mul_eq_zero.mp hmul with hs | h0
    · exfalso; rcases C.hsg c with h1 | h1 <;> rw [h1] at hs <;> norm_num at hs
    · exact h0
  have hbS_span : Submodule.span ℝ (Set.range fun k => vecR (bS k)) =
      Submodule.span ℝ (Set.range fun k => vecR ((C.brows k).vecFin a)) := by
    let φ : (Fin a → ℝ) →ₗ[ℝ] (Fin a → ℝ) :=
      { toFun := fun x c => (C.sg c : ℝ) * x c
        map_add' := fun x y => by funext c; simp [mul_add]
        map_smul' := fun r x => by funext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hL : Submodule.span ℝ (Set.range fun k => vecR (bS k)) =
        Submodule.map φ (Submodule.span ℝ (Set.range fun k => vecR (bU k))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2; funext k; funext c; simp [φ, vecR, bS]
    have hR : Submodule.span ℝ (Set.range fun k => vecR ((C.brows k).vecFin a)) =
        Submodule.map φ (Submodule.span ℝ (Set.range fun k => vecR (fun c : Fin a => C.sg c * (C.brows k).vec c.1))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2; funext k; funext c
      simp only [Function.comp_apply, φ, LinearMap.coe_mk, AddHom.coe_mk, vecR, BitRow.vecFin, Int.cast_mul]
      rw [← mul_assoc, hsg_sq c, one_mul]
    rw [hL, hR, hbU_span]
  obtain ⟨b, hb_li, hb_orth, hb_span, hb_det⟩ := C.liftBasisBack hbS_li hbS_span
  have hdet_pos : 0 < (gramMat (fun k => vecR (b k))).det := prefixDet_pos hb_li r le_rfl
  have hdet_le : (gramMat (fun k => vecR (b k))).det ≤ (maxg : ℝ) := by
    rw [hb_det, hgram_eq]; exact hbU_det
  have hmaxg_ne0 : maxg ≠ 0 := by
    intro h0; rw [h0] at hdet_le; norm_num at hdet_le; linarith
  exact ⟨hmaxg_ne0, b, hb_li, hb_orth, hb_span, hdet_le⟩

/-- **Hadamard Elimination (`cellCapGoal_of_hadamard`):**
If `∏ k, l1Weight (h k) ≤ maxg`, then `C.brows` directly witnesses `CellCapGoal v h maxg`. -/
theorem cellCapGoal_of_hadamard {n r a maxg : ℕ}
    {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    (hhad : ∏ k : Fin r, l1Weight (h k) ≤ maxg) :
    CellCapGoal v h maxg := by
  obtain ⟨b, hb_li, hb_orth, hb_span, hb_det⟩ := C.liftBasisBack C.hliR rfl
  have hdet_le : (gramMat (fun k => vecR (b k))).det ≤ (maxg : ℝ) := by
    rw [hb_det]
    have h1 := gramMat_det_le_prod_normSq (fun k : Fin r => vecR ((C.brows k).vecFin a))
    have hnorm : ∀ k : Fin r, normSq (vecR ((C.brows k).vecFin a)) = (l1Weight (h k) : ℝ) := fun k => by
      rw [← (C.hvalid k).2, (C.hvalid k).1.wt_eq_sum_natAbs]
      unfold normSq dotVec vecR; push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [BitRow.vecFin]
      rcases (C.hvalid k).1.vec_ternary c.1 with hv | hv | hv <;> simp [hv]
    simp only [hnorm] at h1
    exact le_trans h1 (by exact_mod_cast hhad)
  have hdet_pos : 0 < (gramMat (fun k => vecR (b k))).det := prefixDet_pos hb_li r le_rfl
  have hmaxg_ne0 : maxg ≠ 0 := by
    intro h0; rw [h0] at hdet_le; norm_num at hdet_le; linarith
  exact ⟨hmaxg_ne0, b, hb_li, hb_orth, hb_span, hdet_le⟩

/-- **Pure-SC Cell Elimination (`cellCapGoal_of_checkProfileSCFast`):**
Discharges an entire cell `(r, a, maxg)` directly when `RelationCaps.checkProfileSCFast` returns `true`. -/
theorem cellCapGoal_of_checkProfileSCFast {n r a maxg dNum dDen : ℕ}
    (hr1 : 1 ≤ r) (hra : r < a) (hdNum : 0 < dNum) (hdDen : 0 < dDen)
    (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    (hchk : RelationCaps.checkProfileSCFast r a maxg dNum dDen = true)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h) :
    CellCapGoal v h maxg := by
  let vS : Fin a → ℕ := fun c => v (C.S c)
  let hU : Fin r → Fin a → ℤ := fun k c => C.sg c * (C.brows k).vec c.1
  have hvS_pos : ∀ c : Fin a, 0 < vS c := fun c => hv_pos (C.S c)
  have hvS_inj : Function.Injective vS := hv_inj.comp C.S.injective
  have hhU_wt : ∀ k : Fin r, l1Weight (hU k) = l1Weight (h k) := fun k => by
    rw [← (C.hvalid k).2, (C.hvalid k).1.wt_eq_sum_natAbs]
    unfold l1Weight; refine Finset.sum_congr rfl fun c _ => ?_
    rcases C.hsg c with hs | hs <;> simp [hU, hs]
  have hhU_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (hU k1) ≤ l1Weight (hU k2) := fun k1 k2 hle => by
    rw [hhU_wt k1, hhU_wt k2]; exact C.hmono k1 k2 hle
  have hhU_full : ∀ c : Fin a, ∃ k : Fin r, hU k c ≠ 0 := fun c => by
    obtain ⟨k, hk⟩ := C.full_supp c
    refine ⟨k, ?_⟩
    rcases C.hsg c with hs | hs <;> simp [hU, hs, hk]
  obtain ⟨bU, hbU_li, _, hbU_span, hbU_det⟩ :=
    RelationCaps.rankR_profile_det_le_of_check hr1 (by omega) hdNum hdDen
      (RelationCaps.checkProfileSC_of_fast hchk) hδ hvS_pos hvS_inj C.hriesz_vS
      C.hgreedy_unsign.1 C.hgreedy_unsign.2.1 hhU_mono C.hgreedy_unsign.2.2.1
      C.hgreedy_unsign.2.2.2 hhU_full
  exact C.cellCapGoal_of_unsigned_basis hbU_li hbU_span hbU_det

/-- Equivalence of `FastGenum.hyperplaneOddWtCap` and `RelationCaps.hyperplaneOddWtCap` on odd `w ≤ a ≤ 20`. -/
private lemma fg_hyperplaneOddWtCap_eq_rc {a codim w : ℕ} (ha : a ≤ 20) (hw : w ≤ a) (hw_odd : Odd w) :
    FastGenum.hyperplaneOddWtCap a codim w = RelationCaps.hyperplaneOddWtCap a codim w := by
  unfold FastGenum.hyperplaneOddWtCap RelationCaps.hyperplaneOddWtCap
  have hodd_f : (decide (w > a) || w % 2 == 0) = false := by
    obtain ⟨m, hm⟩ := hw_odd; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
  simp only [hodd_f, Bool.false_eq_true, ↓reduceIte]
  have hb0 : FastGenum.chooseNat a w = Nat.choose a w := chooseNat_eq_choose a ha w (by omega)
  have hmax : FastGenum.maxWtCodim1 a w = RelationCaps.maxWtCodim1 a w := by
    unfold FastGenum.maxWtCodim1 RelationCaps.maxWtCodim1
    by_cases h0 : (a ≤ 1 || w > a) = true
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hsub : ¬(a ≤ 1) := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h0; exact h0.1
      have hmap : ((List.range (a - 1)).map fun i => RelationCaps.codim1Sum a w (i + 1)).foldl max 0 =
          (List.range (a - 1)).foldl (fun best i => max best (RelationCaps.codim1Sum a w (i + 1))) 0 := by
        rw [List.foldl_map]
      rw [hmap]
      have h1 := forIn_range_foldl 0 (a - 1) (0 : ℕ) (fun i best => if FastGenum.codim1Sum a w (i + 1) > best then FastGenum.codim1Sum a w (i + 1) else best)
      simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1
      have hdo : (Id.run do
          let mut best := 0
          for i in [0 : a - 1] do
            let s := FastGenum.codim1Sum a w (i + 1)
            if s > best then best := s
          return best) =
        (List.range (a - 1)).foldl (fun best i => max best (RelationCaps.codim1Sum a w (i + 1))) 0 := by
        calc (Id.run do
              let mut best := 0
              for i in [0 : a - 1] do
                let s := FastGenum.codim1Sum a w (i + 1)
                if s > best then best := s
              return best)
            = (List.range (a - 1)).foldl
                (fun best i => if FastGenum.codim1Sum a w (i + 1) > best then FastGenum.codim1Sum a w (i + 1) else best) 0 := by
                rw [← h1]; apply congrArg (fun g => Id.run (forIn [0 : a - 1] (0 : ℕ) g))
                funext i best; dsimp only; split_ifs <;> rfl
          _ = (List.range (a - 1)).foldl (fun best i => max best (RelationCaps.codim1Sum a w (i + 1))) 0 := by
                have hgen : ∀ (m : ℕ) (hm : m ≤ a - 1),
                    (List.range m).foldl
                      (fun best i => if FastGenum.codim1Sum a w (i + 1) > best then FastGenum.codim1Sum a w (i + 1) else best) 0 =
                    (List.range m).foldl (fun best i => max best (RelationCaps.codim1Sum a w (i + 1))) 0 := by
                  intro m; induction m with
                  | zero => intro _; rfl
                  | succ m ih =>
                    intro hm
                    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
                      List.foldl_nil, List.foldl_nil, ih (by omega)]
                    have hcs : FastGenum.codim1Sum a w (m + 1) = RelationCaps.codim1Sum a w (m + 1) := by
                      rw [codim1Sum_eq ha (by omega) (by omega)]
                      unfold RelationCaps.codim1Sum
                      have hsum_map : ∀ (l : List ℕ) (f : ℕ → ℕ), (l.map f).sum =
                          ∑ j ∈ Finset.range l.length, f (l[j]!) := by
                        intro l f; induction l with
                        | nil => simp
                        | cons x xs ihl =>
                          rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
                          simp [ihl, add_comm]
                      rw [hsum_map]
                      simp only [List.length_range]
                      refine Finset.sum_congr rfl fun j hj => ?_
                      have hjlt : j < min (m + 1) w / 2 + 1 := Finset.mem_range.mp hj
                      rw [List.getElem!_eq_getElem?_getD, List.getElem?_range hjlt]; rfl
                    rw [hcs]; split_ifs <;> omega
                exact hgen (a - 1) le_rfl
      simpa [Id.run] using hdo
  rw [hb0, hmax]
  unfold RelationCaps.hyperplaneCapFromB01
  have hshl : ∀ k : ℕ, (1 : ℕ) <<< k = 2 ^ k := fun k => by simp [Nat.shiftLeft_eq]
  simp only [hshl]

private lemma filter_le_length_iff_mono_fg {r : ℕ} (sFn : Fin r → ℕ)
    (hs_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → sFn k1 ≤ sFn k2) (w : ℕ) :
    let jw := ((List.ofFn sFn).filter (· ≤ w)).length
    jw ≤ r ∧ ∀ k : Fin r, k.1 < jw ↔ sFn k ≤ w := by
  classical
  let s := List.ofFn sFn
  set jw := (s.filter (· ≤ w)).length
  have hjw_le : jw ≤ r := by
    simpa [s, List.length_ofFn] using List.length_filter_le (fun x => decide (x ≤ w)) s
  have hlen_eq : jw = (Finset.univ.filter fun k : Fin r => sFn k ≤ w).card := by
    have hs_eq : s = (List.finRange r).map sFn := by
      apply List.ext_getElem (by simp [s]); intro i _ _; simp [s]
    dsimp only [jw]
    rw [hs_eq, List.filter_map, List.length_map]
    change ((List.finRange r).filter fun k => decide (sFn k ≤ w)).length = _
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
    congr 1; ext k; simp
  refine ⟨hjw_le, fun k => ?_⟩
  let A := Finset.univ.filter fun m : Fin r => sFn m ≤ w
  have hA_down : ∀ m1 m2 : Fin r, m1 ≤ m2 → m2 ∈ A → m1 ∈ A := fun m1 m2 hle hm2 => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hm2 ⊢
    exact le_trans (hs_mono m1 m2 hle) hm2
  constructor
  · intro hk_lt; by_contra hk_gt
    have hsub : A ⊆ Finset.univ.filter (fun m : Fin r => m.1 < k.1) := fun m hm => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hm_ge
      exact hk_gt (by simpa [A] using hA_down k m (Fin.mk_le_mk.mpr (by omega)) hm)
    have hcard : jw ≤ (Finset.univ.filter (fun m : Fin r => m.1 < k.1)).card := by
      rw [hlen_eq]; exact Finset.card_le_card hsub
    have hck : (Finset.univ.filter (fun m : Fin r => m.1 < k.1)).card = k.1 := by
      refine Finset.card_bij (fun m _ => m.1) (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
        (fun _ _ _ _ h => Fin.ext h) (fun i hi => ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
      |>.trans (Finset.card_range _)
    omega
  · intro hsk
    have hsub : Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1) ⊆ A := fun m hm =>
      hA_down m k (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hm).2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk⟩)
    have hcard : (Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1)).card ≤ jw := by
      rw [hlen_eq]; exact Finset.card_le_card hsub
    have hck : (Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1)).card = k.1 + 1 := by
      refine (Finset.card_bij (t := Finset.range (k.1 + 1)) (fun m _ => m.1)
        (fun m hm => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hm).2; omega))
        (fun _ _ _ _ h => Fin.ext h) (fun i hi => ⟨⟨i, by have hi' := Finset.mem_range.mp hi; have := k.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)⟩, rfl⟩)).trans (Finset.card_range _)
    omega

set_option maxHeartbeats 1200000 in
/-- Cached subspace odd-weight cap using precomputed `cap2` (`d = 2`) and `cap3` (`d = 3`) tables. -/
def subspaceCapWithCache (a codim w : ℕ) (cap2 cap3 : Array ℕ) : ℕ :=
  let h := FastGenum.hyperplaneOddWtCap a codim w
  if w > a || w % 2 == 0 then 0
  else if codim >= 3 && a <= 10 && a >= 4 then
    min h (min cap2[w]! cap3[w]!)
  else if codim >= 2 && a <= 20 && a >= 3 then
    min h cap2[w]!
  else h

/-- Precompute `(cap2, cap3)` tables for a fixed support size `a`. -/
def buildCap23 (a : ℕ) : Array ℕ × Array ℕ :=
  let cap2 := Array.ofFn fun (i : Fin (a + 1)) =>
    if a <= 20 && a >= 3 && i.1 % 2 == 1 then FastGenum.maxWtCodimD 2 a i.1 else 0
  let cap3 := Array.ofFn fun (i : Fin (a + 1)) =>
    if a <= 10 && a >= 4 && i.1 % 2 == 1 then FastGenum.maxWtCodimD 3 a i.1 else 0
  (cap2, cap3)

private lemma subspaceCapWithCache_eq {a codim u : ℕ} (hua : u ≤ a) (hu_odd : Odd u) :
    subspaceCapWithCache a codim u (buildCap23 a).1 (buildCap23 a).2 =
      FastGenum.subspaceOddWtCap a codim u := by
  unfold subspaceCapWithCache FastGenum.subspaceOddWtCap buildCap23
  have hodd : u % 2 = 1 := Nat.odd_iff.mp hu_odd
  have hcond : (u > a || u % 2 == 0) = false := by
    have h1 : decide (u > a) = false := decide_eq_false (by omega)
    have h2 : (u % 2 == 0) = false := beq_false_of_ne (by omega)
    simp [h1, h2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h3 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    rw [getElem!_pos _ u (by simp; omega), Array.getElem_ofFn,
        getElem!_pos _ u (by simp; omega), Array.getElem_ofFn]
    have hc2 : (a <= 20 && a >= 3 && u % 2 == 1) = true := by simp [hodd]; omega
    have hc3 : (a <= 10 && a >= 4 && u % 2 == 1) = true := by simp [hodd]; omega
    simp [hc2, hc3]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    rw [getElem!_pos _ u (by simp; omega), Array.getElem_ofFn]
    have hc2 : (a <= 20 && a >= 3 && u % 2 == 1) = true := by simp [hodd]; omega
    simp [hc2]
  · rfl

/-- Exact cumulative `K` capacity (`M_K(w)`) using `FastGenum.subspaceOddWtCap` (codim 1/2/3). -/
def cumKBound23 (a : ℕ) (cap2 cap3 : Array ℕ) (s : List ℕ) (w : ℕ) : ℕ :=
  let jw := (s.filter (· ≤ w)).length
  if jw == 0 then 0
  else
    let ws := (List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)
    let supAcc := ws.foldl (fun acc u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * subspaceCapWithCache a (a - ju) u cap2 cap3)) 0
    min (2 ^ jw) supAcc

/-- Single-profile SC check strengthened with exact codimension-2 and codimension-3 odd-weight caps. -/
def checkSeqProfileSC23 (a T dNum dDen : ℕ) (cap2 cap3 : Array ℕ) (s : List ℕ) : Bool :=
  let p := s.foldl (· * ·) 1
  if p ≤ T then true
  else
    let nOdd := if a % 2 == 1 then a else a - 1
    let rhs := dNum * 2 ^ nOdd
    if r6AbelSum nOdd dNum dDen (cumKBound23 a cap2 cap3 s) ≤ rhs then true
    else if 4 * T < p then checkSeqRR_20 a T dNum dDen s
    else
      let r := s.length
      let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
      let Md1 : ℕ → ℕ := fun w =>
        let jw := (s.filter (· ≤ w)).length
        let cu := cumKBound23 a cap2 cap3 s w
        if jw == 0 then 0
        else
          let L := Ls.getD jw 0
          if L == 0 then cu
          else min cu (r6CountOddAux (s.take jw) L (1000 * w) w T p false)
      decide (r6AbelSum nOdd dNum dDen Md1 ≤ rhs) || checkSeqRR_20 a T dNum dDen s

set_option maxHeartbeats 800000 in
/-- **Single-Profile SC Soundness (`cellCapGoal_of_checkSeqProfileSC`):**
For ANY `CanonicalDFSBasis (a := a) v h` with `a ≤ 20`, if the exact weight profile
`s = List.ofFn (fun k => l1Weight (h k))` passes `checkSeqProfileSC23 a maxg dNum dDen cap2 cap3 s = true`,
then `CellCapGoal v h maxg` holds! -/
theorem cellCapGoal_of_checkSeqProfileSC {n r a maxg dNum dDen : ℕ}
    (hr1 : 1 ≤ r) (hra : r < a) (ha20 : a ≤ 20) (hdNum : 0 < dNum) (hdDen : 0 < dDen)
    (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    (hchk_seq : checkSeqProfileSC23 a maxg dNum dDen (buildCap23 a).1 (buildCap23 a).2
      (List.ofFn fun k : Fin r => l1Weight (h k)) = true) :
    CellCapGoal v h maxg := by
  classical
  let vS : Fin a → ℕ := fun c => v (C.S c)
  let hU : Fin r → Fin a → ℤ := fun k c => C.sg c * (C.brows k).vec c.1
  have hvS_pos : ∀ c : Fin a, 0 < vS c := fun c => hv_pos (C.S c)
  have hvS_inj : Function.Injective vS := hv_inj.comp C.S.injective
  have hhU_O := C.hgreedy_unsign.1
  have hhU_li := C.hgreedy_unsign.2.1
  have hhU_span := C.hgreedy_unsign.2.2.1
  have hhU_greedy := C.hgreedy_unsign.2.2.2
  have hhU_wt : ∀ k : Fin r, l1Weight (hU k) = l1Weight (h k) := fun k => by
    rw [← (C.hvalid k).2, (C.hvalid k).1.wt_eq_sum_natAbs]
    unfold l1Weight; refine Finset.sum_congr rfl fun c _ => ?_
    rcases C.hsg c with hs | hs <;> simp [hU, hs]
  have hhU_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (hU k1) ≤ l1Weight (hU k2) := fun k1 k2 hle => by
    rw [hhU_wt k1, hhU_wt k2]; exact C.hmono k1 k2 hle
  have hhU_orth : ∀ k : Fin r, ∑ c : Fin a, hU k c * (vS c : ℤ) = 0 :=
    fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hhU_O k)).1).2
  let sFn : Fin r → ℕ := fun k => l1Weight (hU k)
  have hsFn_eq : sFn = fun k => l1Weight (h k) := funext hhU_wt
  let s : List ℕ := List.ofFn sFn
  have hs_eq : s = List.ofFn (fun k : Fin r => l1Weight (h k)) := by simp [s, hsFn_eq]
  rw [← hs_eq] at hchk_seq
  let p : ℕ := ∏ k : Fin r, sFn k
  let O := (ternaryRels vS).filter (fun z => Odd (l1Weight z))
  let nOdd : ℕ := if a % 2 == 1 then a else a - 1
  have hO_wt : ∀ x ∈ O, Odd (l1Weight x) ∧ 3 ≤ l1Weight x ∧ l1Weight x ≤ nOdd := fun x hx => by
    have hx_ter := (Finset.mem_filter.mp hx).1
    have hx_odd := (Finset.mem_filter.mp hx).2
    have hne : x ≠ 0 := by rintro rfl; rw [l1Weight_zero] at hx_odd; exact Nat.not_odd_zero hx_odd
    have hge3 : 3 ≤ l1Weight x := l1Weight_ge_three_of_ne_zero hvS_inj hvS_pos hx_ter hne
    have hle_a : l1Weight x ≤ a := l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp hx_ter).1)
    have hle_nOdd : l1Weight x ≤ nOdd := by
      dsimp only [nOdd]
      by_cases ha : a % 2 = 1
      · simp [ha]; exact hle_a
      · obtain ⟨m, hm⟩ := hx_odd; simp [ha]; omega
    exact ⟨hx_odd, hge3, hle_nOdd⟩
  have h3a : 3 ≤ a := by
    have := (C.hwt_ge3 ⟨0, hr1⟩); omega
  have hnOdd_odd : Odd nOdd := by
    dsimp only [nOdd]; by_cases ha : a % 2 = 1
    · simp only [ha, beq_self_eq_true, ↓reduceIte]; exact ⟨a / 2, by omega⟩
    · simp only [ha, beq_iff_eq, ↓reduceIte]; exact ⟨(a - 2) / 2, by omega⟩
  have hnOdd_ge3 : 3 ≤ nOdd := by dsimp only [nOdd]; by_cases ha : a % 2 = 1 <;> simp [ha] <;> omega
  by_cases hpT : p ≤ maxg
  · exact cellCapGoal_of_hadamard C (by simpa [p, hsFn_eq] using hpT)
  -- Saturated basis `b` of `hU` with index `d`.
  obtain ⟨bU, d, hd1, hbU_liQ, hbU_orth, _, hbU_spanR, _, hdet_eq, hprim⟩ :=
    exists_saturated_basis_with_index (by omega : r ≤ a) hhU_li hhU_orth
  have hbU_liR : LinearIndependent ℝ (fun k => vecR (bU k)) := linearIndependent_real_of_rat hbU_liQ
  by_cases hdet_b : (gramMat (fun k => vecR (bU k))).det ≤ (maxg : ℝ)
  · exact C.cellCapGoal_of_unsigned_basis hbU_liR hbU_spanR hdet_b
  by_cases hex_full : ∃ g : Fin r → Fin a → ℤ,
      (∀ k, g k ∈ ternaryRels vS) ∧
      LinearIndependent ℝ (fun k => vecR (g k)) ∧
      Submodule.span ℝ (Set.range fun k => vecR (g k)) =
        Submodule.span ℝ (Set.range fun k => vecR (hU k)) ∧
      (gramMat (fun k => vecR (g k))).det ≤ (maxg : ℝ)
  · obtain ⟨g, _, hg_liR, hg_spanR, hg_det⟩ := hex_full
    exact C.cellCapGoal_of_unsigned_basis hg_liR hg_spanR hg_det
  have hno_det_full : ∀ g : Fin r → Fin a → ℤ,
      (∀ k, g k ∈ ternaryRels vS) →
      LinearIndependent ℝ (fun k => vecR (g k)) →
      Submodule.span ℝ (Set.range fun k => vecR (g k)) =
        Submodule.span ℝ (Set.range fun k => vecR (hU k)) →
      (maxg : ℝ) < (gramMat (fun k => vecR (g k))).det := fun g hg1 hg2 hg3 => by
    by_contra hle; exact hex_full ⟨g, hg1, hg2, hg3, not_lt.mp hle⟩
  exfalso
  have hdet_b_gt : (maxg : ℝ) < (gramMat (fun k => vecR (bU k))).det := lt_of_not_ge hdet_b
  have hδ0 : 0 ≤ rieszDelta n := le_trans (by positivity) hδ
  obtain ⟨K, hK_sub, hK_uniq, hK_impl⟩ := universal_support_dedup_riesz_le hvS_pos hvS_inj hδ0
  have hK_uniq' : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y := fun x hx y hy hsp => by
    rcases hK_uniq x hx y hy hsp with rfl | hne
    · exact Or.inl rfl
    · right; rw [hne, neg_neg]
  have hK_gt : rieszDelta n < ∑ x ∈ K, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    by_contra hle; exact absurd (hK_impl (not_lt.mp hle)) (not_le.mpr C.hriesz_vS)
  have hprefix_span : ∀ u (x : Fin a → ℤ), x ∈ O → l1Weight x ≤ u →
      ∀ (ju : ℕ) (hju_eq : ju = ((List.ofFn sFn).filter (· ≤ u)).length) (hju_le : ju ≤ r),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin ju =>
          vecQ (hU ⟨k.1, Nat.lt_of_lt_of_le k.2 hju_le⟩)) := by
    intro u x hxO hxu ju hju_eq hju_le
    obtain ⟨_, hju_iff⟩ := filter_le_length_iff_mono_fg sFn hhU_mono u
    by_cases hju_r : ju = r
    · have hsp := hhU_span x hxO
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp ⊢
      obtain ⟨c, hc⟩ := hsp
      refine ⟨fun k => c ⟨k.1, by omega⟩, ?_⟩
      rw [← hc]
      refine Finset.sum_bij (fun k _ => (⟨k.1, Nat.lt_of_lt_of_le k.2 hju_le⟩ : Fin r))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · have hju_lt : ju < r := by omega
      by_contra hnmem
      have hgre := hhU_greedy ⟨ju, hju_lt⟩ x hxO (by intro hmem; apply hnmem; simpa using hmem)
      have hgt : u < sFn ⟨ju, hju_lt⟩ := by
        by_contra hle
        have hlt := (hju_iff ⟨ju, hju_lt⟩).mpr (by omega)
        dsimp only at hlt; rw [← hju_eq] at hlt; omega
      change sFn ⟨ju, hju_lt⟩ ≤ l1Weight x at hgre; omega
  -- `cumKBound23` soundness via `odd_ternary_in_span_card_le_two_pow` and `card_supps_le_fg_subspaceOddWtCap`!
  have hcap_cum : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd →
      (K.filter fun x => l1Weight x ≤ w).card ≤ cumKBound23 a (buildCap23 a).1 (buildCap23 a).2 s w := fun w _ _ hwn => by
    have hK_empty_of_zero : ∀ u, (s.filter (· ≤ u)).length = 0 →
        (K.filter fun x => l1Weight x ≤ u) = ∅ := fun u hu0 => by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hxO := hK_sub (Finset.mem_filter.mp hx).1
      have hsp := hprefix_span u x hxO (Finset.mem_filter.mp hx).2 0 hu0.symm (Nat.zero_le r)
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp
      obtain ⟨c, hc⟩ := hsp
      have hx0 : x = 0 := funext fun i => Int.cast_eq_zero.mp (by have := congrFun hc i; simp at this; exact this.symm)
      have hge3 := (hO_wt x hxO).2.1; rw [hx0, l1Weight_zero] at hge3; omega
    unfold cumKBound23
    set jw := (s.filter (· ≤ w)).length with hjw_eq
    have hjw_le : jw ≤ r := (filter_le_length_iff_mono_fg sFn hhU_mono w).1
    dsimp only
    by_cases hj0 : jw = 0
    · change (K.filter fun x => l1Weight x ≤ w).card ≤ if jw == 0 then 0 else _
      simp only [hj0, beq_self_eq_true, ↓reduceIte]
      rw [hK_empty_of_zero w hj0, Finset.card_empty]
    change (K.filter fun x => l1Weight x ≤ w).card ≤ if jw == 0 then 0 else _
    simp only [hj0, beq_iff_eq, ↓reduceIte]
    have hjw_pos : 1 ≤ jw := Nat.pos_of_ne_zero hj0
    let Kw := K.filter fun x => l1Weight x ≤ w
    have hle_2pow : Kw.card ≤ 2 ^ jw := by
      let hjf : Fin jw → Fin a → ℤ := fun k => hU ⟨k.1, by have := k.2; omega⟩
      have hjf_li : LinearIndependent ℚ (fun k => vecQ (hjf k)) :=
        hhU_li.comp (fun k : Fin jw => (⟨k.1, by have := k.2; omega⟩ : Fin r))
          (fun _ _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      exact odd_ternary_in_span_card_le_two_pow hjw_pos hjf_li (fun k => hhU_orth ⟨k.1, by have := k.2; omega⟩) Kw
        (fun x hx => let hxO := hK_sub (Finset.mem_filter.mp hx).1; ⟨(Finset.mem_filter.mp hxO).1, (Finset.mem_filter.mp hxO).2⟩)
        (fun x hx => hprefix_span w x (hK_sub (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2 jw hjw_eq hjw_le)
        (fun x hx y hy => hK_uniq' x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
    let ws := (List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)
    have hfold_add : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
        l.foldl (fun acc u => acc + f u) init = init + (l.map f).sum := by
      intro l f; induction l with
      | nil => intro init; simp
      | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
    let layerFn : ℕ → ℕ := fun u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then 0 else min (2 ^ ju) (2 * subspaceCapWithCache a (a - ju) u (buildCap23 a).1 (buildCap23 a).2)
    have hfold_eq : ws.foldl (fun acc u =>
        let ju := (s.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * subspaceCapWithCache a (a - ju) u (buildCap23 a).1 (buildCap23 a).2)) 0 =
        (ws.map layerFn).sum := by
      have heq_f : (fun acc u =>
          let ju := (s.filter (· ≤ u)).length
          if ju == 0 then acc else acc + min (2 ^ ju) (2 * subspaceCapWithCache a (a - ju) u (buildCap23 a).1 (buildCap23 a).2)) =
          (fun acc u => acc + layerFn u) := by
        funext acc u; dsimp only [layerFn]; split_ifs <;> omega
      rw [heq_f, hfold_add, zero_add]
    have hlayer_bd : ∀ i ∈ Finset.range ((w - 1) / 2),
        (K.filter fun x => l1Weight x = 2 * i + 3).card ≤ layerFn (2 * i + 3) := by
      intro i hi
      let u := 2 * i + 3
      have hua : u ≤ a := by
        have := Finset.mem_range.mp hi; dsimp only [nOdd] at hwn; split_ifs at hwn <;> omega
      let Ku := K.filter fun x => l1Weight x = u
      set ju := (s.filter (· ≤ u)).length with hju_eq
      change Ku.card ≤ if ju == 0 then 0 else min (2 ^ ju) (2 * subspaceCapWithCache a (a - ju) u (buildCap23 a).1 (buildCap23 a).2)
      by_cases hju0 : ju = 0
      · simp only [hju0, beq_self_eq_true, ↓reduceIte]
        have hsub : Ku ⊆ K.filter (fun x => l1Weight x ≤ u) := fun x hx =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, le_of_eq (Finset.mem_filter.mp hx).2⟩
        rw [hK_empty_of_zero u hju0] at hsub; rw [Finset.subset_empty.mp hsub, Finset.card_empty]
      simp only [hju0, beq_iff_eq, ↓reduceIte]
      have hju_pos : 1 ≤ ju := Nat.pos_of_ne_zero hju0
      have hju_le : ju ≤ r := (filter_le_length_iff_mono_fg sFn hhU_mono u).1
      let hjf : Fin ju → Fin a → ℤ := fun k => hU ⟨k.1, by have := k.2; omega⟩
      have hjf_li : LinearIndependent ℚ (fun k => vecQ (hjf k)) :=
        hhU_li.comp (fun k : Fin ju => (⟨k.1, by have := k.2; omega⟩ : Fin r))
          (fun _ _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      refine le_min ?_ ?_
      · exact odd_ternary_in_span_card_le_two_pow hju_pos hjf_li (fun k => hhU_orth ⟨k.1, by have := k.2; omega⟩) Ku
          (fun x hx => let hxO := hK_sub (Finset.mem_filter.mp hx).1; ⟨(Finset.mem_filter.mp hxO).1, (Finset.mem_filter.mp hxO).2⟩)
          (fun x hx => hprefix_span u x (hK_sub (Finset.mem_filter.mp hx).1) (le_of_eq (Finset.mem_filter.mp hx).2) ju hju_eq hju_le)
          (fun x hx y hy => hK_uniq' x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
      · let supps := Ku.image supp
        have hpart : Ku.card = ∑ S ∈ supps, (Ku.filter fun x => supp x = S).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; constructor
            · intro hx; exact Finset.mem_biUnion.mpr ⟨supp x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
            · intro hx; obtain ⟨_, _, hx_fil⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hx_fil).1
          · intro S1 _ S2 _ hne; exact Finset.disjoint_left.mpr fun x h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hfib : ∀ S ∈ supps, (Ku.filter fun x => supp x = S).card ≤ 2 := fun S hS => by
          obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hS
          have hsub : (Ku.filter fun x => supp x = supp x0) ⊆ ({x0, -x0} : Finset (Fin a → ℤ)) := by
            intro y hy
            have hyK := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
            have hy_supp := (Finset.mem_filter.mp hy).2
            have hsv : suppVec y = suppVec (x0 : Fin a → ℤ) := by
              funext idx
              have hy_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hyK)).1).1 idx
              have hx_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx0).1)).1).1 idx
              have heq_mem : idx ∈ supp y ↔ idx ∈ supp x0 := by rw [hy_supp]
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at heq_mem
              rcases hy_ter with h1 | h1 | h1 <;> rcases hx_ter with h2 | h2 | h2 <;> simp_all [suppVec]
            rcases hK_uniq' y hyK x0 (Finset.mem_filter.mp hx0).1 hsv with rfl | rfl <;> simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        have hsupps_le : supps.card ≤ subspaceCapWithCache a (a - ju) u (buildCap23 a).1 (buildCap23 a).2 := by
          rw [subspaceCapWithCache_eq hua ⟨i + 1, by dsimp [u]; omega⟩]
          obtain ⟨bSat, _, _, _, _, _, _, hbSat, _, _⟩ :=
            exists_saturated_basis_with_index (by omega : ju ≤ a) hjf_li (fun k => hhU_orth ⟨k.1, by have := k.2; omega⟩)
          refine card_supps_le_fg_subspaceOddWtCap ha20 hju_pos (by omega) ⟨i + 1, by dsimp [u]; omega⟩ hua
            hjf_li (fun k => hhU_orth ⟨k.1, by have := k.2; omega⟩) supps
            (fun S hS => by
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
              rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx).1)).1).1)]
              exact (Finset.mem_filter.mp hx).2)
            ⟨bSat, hbSat, fun S hS w0 hw0 => by
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
              have hx_span := hprefix_span u x (hK_sub (Finset.mem_filter.mp hx).1) (le_of_eq (Finset.mem_filter.mp hx).2) ju hju_eq hju_le
              obtain ⟨c, hc⟩ := hbSat x hx_span
              have hx_tern := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx).1)).1).1
              have hsum1 : ∑ idx ∈ supp x, w0 idx = ∑ idx : Fin a, w0 idx * (x idx : ZMod 2) := by
                unfold supp; rw [Finset.sum_filter]
                have hm1 : (-1 : ZMod 2) = 1 := by decide
                refine Finset.sum_congr rfl fun idx _ => by rcases hx_tern idx with h' | h' | h' <;> simp [h', hm1]
              rw [hsum1]
              have hxi : ∀ idx : Fin a, (x idx : ZMod 2) = ∑ k : Fin ju, (c k : ZMod 2) * (bSat k idx : ZMod 2) := fun idx => by
                have := congrFun hc idx; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
                rw [this]; push_cast; rfl
              calc ∑ idx : Fin a, w0 idx * (x idx : ZMod 2)
                  = ∑ idx : Fin a, ∑ k : Fin ju, (c k : ZMod 2) * (w0 idx * (bSat k idx : ZMod 2)) :=
                    Finset.sum_congr rfl fun idx _ => by rw [hxi idx, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
                _ = ∑ k : Fin ju, (c k : ZMod 2) * (∑ idx : Fin a, w0 idx * (bSat k idx : ZMod 2)) := by
                    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
                _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hw0 k, mul_zero]⟩
        calc Ku.card = ∑ S ∈ supps, (Ku.filter fun x => supp x = S).card := hpart
          _ ≤ ∑ _S ∈ supps, 2 := Finset.sum_le_sum hfib
          _ = 2 * supps.card := by simp [mul_comm]
          _ ≤ 2 * subspaceCapWithCache a (a - ju) u (buildCap23 a).1 (buildCap23 a).2 := Nat.mul_le_mul_left 2 hsupps_le
    have hKw_sub : Kw ⊆ (Finset.range ((w - 1) / 2)).biUnion fun i => K.filter fun x => l1Weight x = 2 * i + 3 := by
      intro x hx
      have hxO := hK_sub (Finset.mem_filter.mp hx).1
      have hge3 := (hO_wt x hxO).2.1
      have hxw := (Finset.mem_filter.mp hx).2
      obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hxO).2
      exact Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by omega⟩⟩
    have hsum_map : (ws.map layerFn).sum = ∑ i ∈ Finset.range ((w - 1) / 2), layerFn (2 * i + 3) := by
      dsimp only [ws]; rw [List.map_map]
      induction ((w - 1) / 2) with
      | zero => simp
      | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp [Function.comp_def]
    change Kw.card ≤ min (2 ^ jw) (((List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)).foldl (fun acc u =>
      if (s.filter (· ≤ u)).length = 0 then acc
      else acc + min (2 ^ (s.filter (· ≤ u)).length) (2 * subspaceCapWithCache a (a - (s.filter (· ≤ u)).length) u (buildCap23 a).1 (buildCap23 a).2)) 0)
    have hfold_eq' : ((List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)).foldl (fun acc u =>
        if (s.filter (· ≤ u)).length = 0 then acc
        else acc + min (2 ^ (s.filter (· ≤ u)).length) (2 * subspaceCapWithCache a (a - (s.filter (· ≤ u)).length) u (buildCap23 a).1 (buildCap23 a).2)) 0 =
        (ws.map layerFn).sum := by
      rw [← hfold_eq]; congr 1; funext acc u; simp [beq_iff_eq]
    rw [hfold_eq']
    refine le_min hle_2pow ?_
    rw [hsum_map]
    calc Kw.card ≤ ((Finset.range ((w - 1) / 2)).biUnion fun i => K.filter fun x => l1Weight x = 2 * i + 3).card := Finset.card_le_card hKw_sub
      _ ≤ ∑ i ∈ Finset.range ((w - 1) / 2), (K.filter fun x => l1Weight x = 2 * i + 3).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range ((w - 1) / 2), layerFn (2 * i + 3) := Finset.sum_le_sum hlayer_bd
  -- Unpack `checkSeqProfileSC23`!
  unfold checkSeqProfileSC23 at hchk_seq
  have hfold_p : s.foldl (· * ·) 1 = p := by
    have hmul : ∀ (l : List ℕ) (acc : ℕ), l.foldl (· * ·) acc = acc * l.prod := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons x xs ih => intro acc; rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]
    rw [hmul, one_mul]; simpa [s, p] using List.prod_ofFn
  rw [hfold_p] at hchk_seq
  have hp_not_le : ¬ p ≤ maxg := hpT
  simp only [hp_not_le, ↓reduceIte] at hchk_seq
  change (if r6AbelSum nOdd dNum dDen (cumKBound23 a (buildCap23 a).1 (buildCap23 a).2 s) ≤ dNum * 2 ^ nOdd then true
    else if 4 * maxg < p then checkSeqRR_20 a maxg dNum dDen s
    else _) = true at hchk_seq
  by_cases hcum : r6AbelSum nOdd dNum dDen (cumKBound23 a (buildCap23 a).1 (buildCap23 a).2 s) ≤ dNum * 2 ^ nOdd
  · have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
      (fun x hx => hO_wt x (hK_sub hx)) (cumKBound23 a (buildCap23 a).1 (buildCap23 a).2 s) hcap_cum hcum
    linarith
  simp only [hcum, ↓reduceIte] at hchk_seq
  by_cases hrr : checkSeqRR_20 a maxg dNum dDen s = true
  · have hle := checkSeqRR_20_sound hr1 (by omega : r ≤ a) hdDen hδ0 hδ
      hvS_pos hvS_inj hhU_O hhU_li hhU_mono hhU_span hhU_greedy hno_det_full hrr
    linarith [C.hriesz_vS]
  by_cases h4T : 4 * maxg < p
  · simp [h4T, hrr] at hchk_seq
  simp only [h4T, ↓reduceIte, hrr, Bool.or_false, decide_eq_true_eq] at hchk_seq
  have hp_le_4T : p ≤ 4 * maxg := by omega
  have hhad_hU : (gramMat (fun k => vecR (hU k))).det ≤ (p : ℝ) := by
    have h1 := gramMat_det_le_prod_normSq (fun k => vecR (hU k))
    have hnorm : ∀ k : Fin r, normSq (vecR (hU k)) = (sFn k : ℝ) := fun k => by
      unfold normSq dotVec vecR sFn l1Weight; push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      have hter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hhU_O k)).1).1 c
      change hU k c = -1 ∨ hU k c = 0 ∨ hU k c = 1 at hter
      rcases hter with h' | h' | h' <;> rw [h'] <;> norm_num
    simp only [hnorm] at h1; simpa [p] using h1
  have hd_eq1 : d = 1 := by
    have hp_pos : 0 < p := Finset.prod_pos fun k _ => by have := (hO_wt (hU k) (hhU_O k)).2.1; dsimp only [sFn]; omega
    have hT_pos : 0 < maxg := by omega
    have hT_posR : (0 : ℝ) < (maxg : ℝ) := Nat.cast_pos.mpr hT_pos
    have hsq : ((d : ℝ) ^ 2) * (maxg : ℝ) < (4 : ℝ) * (maxg : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hdet_b_gt (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)
      have h2 : (gramMat (fun k => vecR (hU k))).det ≤ (4 : ℝ) * (maxg : ℝ) :=
        le_trans hhad_hU (by exact_mod_cast hp_le_4T)
      linarith [hdet_eq]
    have hsq_nat : d * d < 4 := by
      have h1 : (d : ℝ) ^ 2 < 4 := by nlinarith
      exact_mod_cast (show ((d * d : ℕ) : ℝ) < ((4 : ℕ) : ℝ) by push_cast; linarith)
    nlinarith
  have hdetH_gt_T : (maxg : ℝ) < (gramMat (fun k => vecR (hU k))).det := by
    rw [hdet_eq, hd_eq1]; simpa using hdet_b_gt
  set Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p maxg)
  let Md1 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound23 a (buildCap23 a).1 (buildCap23 a).2 s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else min cu (r6CountOddAux (s.take jw) L (1000 * w) w maxg p false)
  have hcap_d1 : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd →
      (K.filter fun x => l1Weight x ≤ w).card ≤ Md1 w := fun w hw_odd hw3 hw_le => by
    have hcu := hcap_cum w hw_odd hw3 hw_le
    dsimp only [Md1]
    set jw := ((List.ofFn sFn).filter (· ≤ w)).length with hjw_def
    have hjw_le : jw ≤ r := (filter_le_length_iff_mono_fg sFn hhU_mono w).1
    have hjw_s : (s.filter (· ≤ w)).length = jw := rfl
    change (K.filter fun x => l1Weight x ≤ w).card ≤
      if (s.filter (· ≤ w)).length == 0 then 0 else
      let L := Ls.getD (s.filter (· ≤ w)).length 0
      if L == 0 then cumKBound23 a (buildCap23 a).1 (buildCap23 a).2 s w
      else min (cumKBound23 a (buildCap23 a).1 (buildCap23 a).2 s w) (r6CountOddAux (s.take (s.filter (· ≤ w)).length) L (1000 * w) w maxg p false)
    rw [hjw_s]
    by_cases hj0 : jw = 0
    · simp only [hj0, beq_self_eq_true, ↓reduceIte]
      have h0 : cumKBound23 a (buildCap23 a).1 (buildCap23 a).2 s w = 0 := by unfold cumKBound23; rw [hjw_s]; simp [hj0]
      omega
    simp only [hj0, beq_iff_eq, ↓reduceIte]
    have hgetL_eq : Ls.getD jw 0 = r6EigL jw p maxg := by
      dsimp only [Ls]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; simp [hj0]
    set L := Ls.getD jw 0
    by_cases hL0 : L = 0
    · simp only [hL0, ↓reduceIte]; exact hcu
    simp only [hL0, ↓reduceIte]
    refine le_min hcu ?_
    have hL_pos : 0 < L := Nat.pos_of_ne_zero hL0
    have hL_ok : r6EigOk jw p maxg L = true := by rw [hgetL_eq]; exact r6EigL_ok (by omega) p maxg
    let hjf : Fin jw → Fin a → ℤ := fun k => hU ⟨k.1, by have := k.2; omega⟩
    let s' : Fin jw → ℕ := fun k => sFn ⟨k.1, by have := k.2; omega⟩
    have htake_eq : s.take jw = List.ofFn s' := by
      apply List.ext_getElem (by simp [s, s', hjw_le]); intro i _ _; simp [s, s']
    rw [htake_eq]
    have hdet_pre : (maxg : ℝ) < (gramMat (fun k => vecR (hjf k))).det *
        ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ) := by
      have hfisch := gramMat_det_le_prefix_mul_suffix hjw_le (fun k => vecR (hU k))
      have hnorm : ∀ k : Fin r, normSq (vecR (hU k)) = (sFn k : ℝ) := fun k => by
        unfold normSq dotVec vecR sFn l1Weight; push_cast
        refine Finset.sum_congr rfl fun c _ => ?_
        have hter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hhU_O k)).1).1 c
        change hU k c = -1 ∨ hU k c = 0 ∨ hU k c = 1 at hter
        rcases hter with h' | h' | h' <;> rw [h'] <;> norm_num
      simp only [hnorm] at hfisch; exact lt_of_lt_of_le hdetH_gt_T hfisch
    have hprod_split : (∏ k : Fin jw, (s' k : ℝ)) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) = (p : ℝ) := by
      have hpre_eq : (∏ k : Fin jw, (s' k : ℝ)) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin r => ¬ (jw ≤ k.1)), (sFn k : ℝ) := by
        refine Finset.prod_bij (fun k _ => (⟨k.1, by omega⟩ : Fin r))
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun k hk => ⟨⟨k.1, by have := (Finset.mem_filter.mp hk).2; omega⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hpre_eq, mul_comm, Finset.prod_filter_mul_prod_filter_not]; dsimp only [p]; push_cast; rfl
    have hs'_pos : ∀ k : Fin jw, 0 < s' k := fun k => by have := (hO_wt (hU ⟨k.1, by omega⟩) (hhU_O ⟨k.1, by omega⟩)).2.1; dsimp only [s', sFn]; omega
    have hprod_pre_pos : (0 : ℝ) < ∏ k : Fin jw, (s' k : ℝ) := Finset.prod_pos fun k _ => Nat.cast_pos.mpr (hs'_pos k)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      dsimp only [p]; exact_mod_cast Finset.prod_pos fun k _ => by have := (hO_wt (hU k) (hhU_O k)).2.1; dsimp only [sFn]; omega
    have hratio : (maxg : ℝ) / (p : ℝ) ≤ (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hprod_pre_pos]
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hdet_pre) (le_of_lt hprod_pre_pos)
      calc (maxg : ℝ) * ∏ k : Fin jw, (s' k : ℝ) = (∏ k : Fin jw, (s' k : ℝ)) * (maxg : ℝ) := mul_comm _ _
        _ ≤ (∏ k : Fin jw, (s' k : ℝ)) * ((gramMat (fun k => vecR (hjf k))).det *
              ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) := h1
        _ = (gramMat (fun k => vecR (hjf k))).det * (p : ℝ) := by rw [← hprod_split]; ring
    unfold r6EigOk at hL_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hL_ok
    have hℓ_pos : (0 : ℝ) < (L : ℝ) / 1000 := by positivity
    have hℓ_le1 : (L : ℝ) / 1000 ≤ 1 := by
      have hL_le : (L : ℝ) ≤ 1000 := by exact_mod_cast hL_ok.1
      linarith
    have hη : jw = 1 ∨ ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) ≤
        (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
      by_cases hj1 : jw = 1
      · exact Or.inl hj1
      right
      have hineq := hL_ok.2.resolve_left hj1
      have hj2 : 2 ≤ jw := by omega
      have hineqR : ((L : ℝ) * ((1000 * jw - L : ℕ) : ℝ) ^ (jw - 1)) * (p : ℝ) ≤
          (maxg : ℝ) * (1000 : ℝ) ^ jw * ((jw - 1 : ℕ) : ℝ) ^ (jw - 1) := by exact_mod_cast hineq
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hineqR; push_cast at hineqR
      have hj1_pos : (0 : ℝ) < (jw : ℝ) - 1 := by
        have h2j : (2 : ℝ) ≤ (jw : ℝ) := by exact_mod_cast hj2
        linarith
      have hden_pos : (0 : ℝ) < (1000 : ℝ) ^ jw * ((jw : ℝ) - 1) ^ (jw - 1) := by positivity
      have hle_Tp : ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) ≤ (maxg : ℝ) / (p : ℝ) := by
        have h1000 : (1000 : ℝ) ^ jw = 1000 * (1000 : ℝ) ^ (jw - 1) := by
          conv_lhs => rw [show jw = (jw - 1) + 1 by omega, pow_succ, mul_comm]
        have hdiv : ((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1) = (1000 * (jw : ℝ) - (L : ℝ)) / (1000 * ((jw : ℝ) - 1)) := by
          field_simp [ne_of_gt hj1_pos]
        have hrew : ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) =
            ((L : ℝ) * (1000 * (jw : ℝ) - (L : ℝ)) ^ (jw - 1)) / ((1000 : ℝ) ^ jw * ((jw : ℝ) - 1) ^ (jw - 1)) := by
          rw [hdiv, div_pow, mul_pow, h1000]; ring
        rw [hrew, div_le_div_iff₀ hden_pos hp_pos]; linarith
      exact le_trans hle_Tp hratio
    let Kw := K.filter fun x => l1Weight x ≤ w
    have hcoef_ex : ∀ x ∈ Kw, ∃ c : Fin jw → ℤ, x = ∑ k : Fin jw, c k • hjf k := fun x hx => by
      have hxO := hK_sub (Finset.mem_filter.mp hx).1
      obtain ⟨cr, hcr⟩ := hprim hd_eq1 x (hhU_span x hxO)
      have hsp := hprefix_span w x hxO (Finset.mem_filter.mp hx).2 jw hjw_def hjw_le
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp
      obtain ⟨cq, hcq⟩ := hsp
      have hcr_zero : ∀ k : Fin r, jw ≤ k.1 → cr k = 0 := fun k hk => by
        let diff : Fin r → ℚ := fun a => (cr a : ℚ) - if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0
        have hcomb : ∑ a : Fin r, diff a • vecQ (hU a) = 0 := by
          have hL : ∑ a : Fin r, (cr a : ℚ) • vecQ (hU a) = vecQ x := by
            funext i; rw [hcr]; simp [vecQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun k _ => by norm_cast
          have hR : ∑ a : Fin r, (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (hU a) = vecQ x := by
            rw [← hcq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin r => a.1 < jw)]
            have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ a.1 < jw),
                (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (hU a) = 0 :=
              Finset.sum_eq_zero fun a ha => by simp [(Finset.mem_filter.mp ha).2]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun a ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin jw))
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
              (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun a ha => by simp [(Finset.mem_filter.mp ha).2])
          rw [show ∑ a : Fin r, diff a • vecQ (hU a) =
              (∑ a : Fin r, (cr a : ℚ) • vecQ (hU a)) - (∑ a : Fin r, (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (hU a)) by
                simp only [diff, sub_smul, Finset.sum_sub_distrib], hL, hR, sub_self]
        have hd0 := Fintype.linearIndependent_iff.mp hhU_li diff hcomb k
        simp only [diff, show ¬ k.1 < jw by omega, ↓reduceDIte, sub_zero] at hd0
        exact Int.cast_eq_zero.mp hd0
      refine ⟨fun k => cr ⟨k.1, by omega⟩, ?_⟩
      rw [hcr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin r => a.1 < jw)]
      have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ a.1 < jw), cr a • hU a = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hcr_zero a (by have := (Finset.mem_filter.mp ha).2; omega), zero_smul]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun a ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin jw))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) (fun _ _ => rfl)
    let Cset : Finset (Fin jw → ℤ) := Kw.attach.image fun x => (hcoef_ex x.1 x.2).choose
    have hcard_eq : Kw.card = Cset.card := by
      rw [Finset.card_image_of_injOn (fun x _ y _ heq => Subtype.ext (by rw [(hcoef_ex x.1 x.2).choose_spec, (hcoef_ex y.1 y.2).choose_spec, heq])),
        Finset.card_attach]
    rw [hcard_eq]
    refine r6CountOddAux_ge_card jw s' hs'_pos L (1000 * w) w maxg p hL_pos false Cset fun c hc => ?_
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hc
    let c := (hcoef_ex x hx).choose
    have hx_eq : x = ∑ k : Fin jw, c k • hjf k := (hcoef_ex x hx).choose_spec
    have hxO := hK_sub (Finset.mem_filter.mp hx).1
    have hwx : l1Weight x ≤ w := (Finset.mem_filter.mp hx).2
    have hpar : (∑ k : Fin jw, (c k).natAbs) % 2 = 1 := by
      have hsum_mod : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = 1 := by
        have hx_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        have hm : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = ((l1Weight x : ℕ) : ZMod 2) := by
          unfold l1Weight; push_cast; refine Finset.sum_congr rfl fun i _ => by rcases hx_ter i with h' | h' | h' <;> simp [h']
        rw [hm]; obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp hxO).2
        rw [hm']; push_cast; have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul, zero_add]
      have hsum_eq : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) := by
        have hZ : (∑ i : Fin a, x i : ℤ) = ∑ k : Fin jw, c k * (∑ i : Fin a, hjf k i) := by
          conv_lhs => rw [hx_eq]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        rw [hZ]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_
        have hodd_k : ((∑ i : Fin a, hjf k i : ℤ) : ZMod 2) = 1 := by
          have hk_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hhU_O ⟨k.1, by omega⟩)).1).1
          have hm : ((∑ i : Fin a, hjf k i : ℤ) : ZMod 2) = ((l1Weight (hjf k) : ℕ) : ZMod 2) := by
            unfold l1Weight; push_cast; refine Finset.sum_congr rfl fun i _ => ?_
            have hti : hjf k i = -1 ∨ hjf k i = 0 ∨ hjf k i = 1 := hk_ter i
            rcases hti with h' | h' | h' <;> rw [h'] <;> decide
          rw [hm]; obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp (hhU_O ⟨k.1, by omega⟩)).2
          rw [hm']; push_cast; have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]
        rw [← Int.cast_sum, hodd_k, mul_one]
        rcases Int.natAbs_eq (c k) with h' | h'
        · conv_lhs => rw [h']
          rw [Int.cast_natCast]
        · conv_lhs => rw [h']
          rw [Int.cast_neg, Int.cast_natCast]
          have hneg : ∀ z : ZMod 2, -z = z := by decide
          exact hneg _
      have hsum_mod' : ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) = 1 := hsum_eq ▸ hsum_mod
      have hdiv : ¬ (2 ∣ ∑ k : Fin jw, (c k).natAbs) := fun h2 => by
        have h0 : ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr h2
        rw [h0] at hsum_mod'; exact zero_ne_one hsum_mod'
      omega
    have hnorm_x : normSq (vecR x) = (l1Weight x : ℝ) := by
      unfold normSq dotVec vecR l1Weight; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1 i with h' | h' | h' <;> rw [h'] <;> norm_num
    have hnorm_hU : ∀ k : Fin r, normSq (vecR (hU k)) = (sFn k : ℝ) := fun k => by
      unfold normSq dotVec vecR sFn l1Weight; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hti : hU k i = -1 ∨ hU k i = 0 ∨ hU k i = 1 := (mem_ternaryRels.mp (Finset.mem_filter.mp (hhU_O k)).1).1 i
      rcases hti with h' | h' | h' <;> rw [h'] <;> norm_num
    have hs'_posR : ∀ k : Fin jw, (0 : ℝ) < (s' k : ℝ) := fun k => Nat.cast_pos.mpr (hs'_pos k)
    have hquad : L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) ≤ 1000 * w := by
      have hnorm_hjf : ∀ k : Fin jw, normSq (vecR (hjf k)) = (s' k : ℝ) := fun k => hnorm_hU ⟨k.1, by omega⟩
      have hwq := weighted_sq_le_of_det_ratio (by omega : 1 ≤ jw)
        (fun k => vecR (hjf k)) (fun k => (s' k : ℝ)) hs'_posR hnorm_hjf hℓ_pos hℓ_le1 hη (fun k => (c k : ℝ))
      have hcomb_eq : (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k)) = vecR x := by
        funext i; rw [hx_eq]; simp [vecR, Finset.sum_apply]
      rw [hcomb_eq, hnorm_x] at hwq
      have hsq_eq : ∑ k : Fin jw, (s' k : ℝ) * (c k : ℝ) ^ 2 = ((∑ k : Fin jw, s' k * (c k).natAbs ^ 2 : ℕ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have hsq : ((c k).natAbs : ℝ) ^ 2 = (c k : ℝ) ^ 2 := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        exact hsq.symm
      rw [hsq_eq] at hwq
      have hwxR : (l1Weight x : ℝ) ≤ (w : ℝ) := by exact_mod_cast hwx
      have h1000 : ((L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) : ℕ) : ℝ) ≤ ((1000 * w : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact_mod_cast h1000
    have hcoord : ∀ i : Fin jw, (c i).natAbs ^ 2 * maxg * s' i ≤ w * p := fun i => by
      let cr : Fin r → ℝ := fun k => if hk : k.1 < jw then (c ⟨k.1, hk⟩ : ℝ) else 0
      have hcr := coeff_sq_le_of_gram_det (fun k => vecR (hU k)) cr ⟨i.1, by omega⟩
      have hcombr : (∑ k : Fin r, cr k • vecR (hU k)) = vecR x := by
        funext t; rw [hx_eq]
        simp only [vecR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < jw)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < jw), cr k * (hU k t : ℝ) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [cr, (Finset.mem_filter.mp hk).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin jw))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
          (fun k hk => by simp [cr, (Finset.mem_filter.mp hk).2, hjf])
      rw [hcombr, hnorm_x] at hcr
      have hci : cr ⟨i.1, by omega⟩ = (c i : ℝ) := by simp [cr, i.2]
      rw [hci] at hcr
      simp only [hnorm_hU] at hcr
      have hprod_erase : (s' i : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ) = (p : ℝ) := by
        dsimp only [s', p]; push_cast
        exact Finset.mul_prod_erase Finset.univ (fun k => (sFn k : ℝ)) (Finset.mem_univ _)
      have hmul := mul_le_mul_of_nonneg_left hcr (le_of_lt (hs'_posR i))
      have hR : ((c i).natAbs ^ 2 * maxg * s' i : ℝ) ≤ (w : ℝ) * (p : ℝ) := by
        have hcsq : ((c i).natAbs ^ 2 : ℝ) = (c i : ℝ) ^ 2 := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        have hwxR : (l1Weight x : ℝ) ≤ (w : ℝ) := by exact_mod_cast hwx
        have h1 : (s' i : ℝ) * ((c i : ℝ) ^ 2 * (maxg : ℝ)) ≤ (s' i : ℝ) * ((c i : ℝ) ^ 2 * (gramMat (fun k => vecR (hU k))).det) := by
          gcongr
        have h2 : (s' i : ℝ) * ((l1Weight x : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ)) ≤ (w : ℝ) * (p : ℝ) := by
          calc (s' i : ℝ) * ((l1Weight x : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ))
              = (l1Weight x : ℝ) * ((s' i : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ)) := by ring
            _ = (l1Weight x : ℝ) * (p : ℝ) := by rw [hprod_erase]
            _ ≤ (w : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hwxR (le_of_lt hp_pos)
        rw [hcsq]; linarith
      exact_mod_cast hR
    exact ⟨hpar, hquad, hcoord⟩
  have hchk_seq' : r6AbelSum nOdd dNum dDen Md1 ≤ dNum * 2 ^ nOdd := by
    have hlen_s : s.length = r := List.length_ofFn
    simpa only [nOdd, s, Ls, hlen_s] using hchk_seq
  have hle_d1 := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
    (fun x hx => hO_wt x (hK_sub hx)) Md1 hcap_d1 hchk_seq'
  linarith

/-- Recursive SC-or-allowlist checker: verifies EVERY non-trivial odd profile `s` of length `r`
with `sum s ≥ a`, `prod s > T`, no two full-weight rows (when `a` odd) EITHER passes
`checkSeqProfileSC23 a T dNum dDen cap2 cap3 s = true` OR appears in `allowed`! -/
def checkAllNonSCInListAux (r a T dNum dDen : ℕ) (cap2 cap3 : Array ℕ) (allowed : List (List ℕ)) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
    else checkSeqProfileSC23 a T dNum dDen cap2 cap3 acc || allowed.contains acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else
      let cnt := (maxW - 1) / 2
      (List.range cnt).all fun i =>
        let w := maxW - 2 * i
        checkAllNonSCInListAux r a T dNum dDen cap2 cap3 allowed rem w (sumSf + w) (prodSf * w) (w :: acc)

def checkAllNonSCInList (r a T dNum dDen : ℕ) (allowed : List (List ℕ)) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  let (cap2, cap3) := buildCap23 a
  checkAllNonSCInListAux r a T dNum dDen cap2 cap3 allowed r nOdd 0 1 []

private lemma checkAllNonSCInListAux_spec (r a T dNum dDen : ℕ) (cap2 cap3 : Array ℕ) (allowed : List (List ℕ)) :
    ∀ (rem maxW sumSf prodSf : ℕ) (acc : List ℕ),
      Odd maxW →
      checkAllNonSCInListAux r a T dNum dDen cap2 cap3 allowed rem maxW sumSf prodSf acc = true →
      ∀ (pre : List ℕ),
        pre.length = rem →
        (∀ w ∈ pre, Odd w ∧ 3 ≤ w ∧ w ≤ maxW) →
        pre.Pairwise (· ≤ ·) →
        (pre ++ acc).length = r →
        sumSf = acc.sum →
        prodSf = acc.prod →
        a ≤ (pre ++ acc).sum →
        T < (pre ++ acc).prod →
        ¬ (a % 2 == 1 && 2 ≤ r && (pre ++ acc).getD (r - 2) 0 == a) →
        checkSeqProfileSC23 a T dNum dDen cap2 cap3 (pre ++ acc) = true ∨ (pre ++ acc) ∈ allowed := by
  intro rem
  induction rem with
  | zero =>
    intro maxW sumSf prodSf acc _ hchk pre hlen _ _ _ hsum hprod ha hT hno2
    cases pre with
    | nil =>
      simp only [List.nil_append] at ha hT hno2 ⊢
      unfold checkAllNonSCInListAux at hchk
      have hskip : (sumSf < a || prodSf ≤ T) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have hno2' : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = false :=
        Bool.eq_false_iff.mpr hno2
      simp only [hskip, hno2', Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact hchk
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro maxW sumSf prodSf acc hmax_odd hchk pre hlen hpre_w hpre_pw hs_len hsum hprod ha hT hno2
    have hpre_ne : pre ≠ [] := by intro h; simp [h] at hlen
    have hpre_prod_le : pre.prod ≤ maxW ^ (rem + 1) := by
      have aux : ∀ (l : List ℕ), (∀ w ∈ l, w ≤ maxW) → l.prod ≤ maxW ^ l.length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ihs =>
          intro hall; rw [List.prod_cons, List.length_cons, pow_succ']
          exact Nat.mul_le_mul (hall x (by simp)) (ihs fun w hw => hall w (by simp [hw]))
      simpa [hlen] using aux pre fun w hw => (hpre_w w hw).2.2
    have hpre_sum_le : pre.sum ≤ (rem + 1) * maxW := by
      have aux : ∀ (l : List ℕ), (∀ w ∈ l, w ≤ maxW) → l.sum ≤ l.length * maxW := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ihs =>
          intro hall; rw [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
          have h1 := hall x (by simp); have h2 := ihs fun w hw => hall w (by simp [hw]); omega
      simpa [hlen] using aux pre fun w hw => (hpre_w w hw).2.2
    have hprod_gt : ¬ (prodSf * maxW ^ (rem + 1) ≤ T) := by
      rw [List.prod_append, ← hprod, mul_comm] at hT
      have := Nat.mul_le_mul_left prodSf hpre_prod_le; omega
    have hsum_ge : ¬ (sumSf + (rem + 1) * maxW < a) := by
      rw [List.sum_append, ← hsum] at ha; omega
    unfold checkAllNonSCInListAux at hchk
    have hskip : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨hprod_gt, hsum_ge⟩
    simp only [hskip, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk
    let pre' := pre.dropLast
    let w_last := pre.getLast hpre_ne
    have hpre_split : pre = pre' ++ [w_last] := (List.dropLast_append_getLast hpre_ne).symm
    have hw_mem : w_last ∈ pre := List.getLast_mem hpre_ne
    obtain ⟨hw_odd, hw_ge3, hw_le⟩ := hpre_w w_last hw_mem
    have hi_lt : (maxW - w_last) / 2 < (maxW - 1) / 2 := by
      obtain ⟨k1, hk1⟩ := hmax_odd; obtain ⟨k2, hk2⟩ := hw_odd; omega
    have hw_eq : maxW - 2 * ((maxW - w_last) / 2) = w_last := by
      obtain ⟨k1, hk1⟩ := hmax_odd; obtain ⟨k2, hk2⟩ := hw_odd; omega
    have hchk_rec := hchk ((maxW - w_last) / 2) (List.mem_range.mpr hi_lt)
    rw [hw_eq] at hchk_rec
    have hpre'_len : pre'.length = rem := by simp [pre', hlen]
    have hpre'_pw : pre'.Pairwise (· ≤ ·) := by
      rw [hpre_split] at hpre_pw; exact (List.pairwise_append.mp hpre_pw).1
    have hpre'_le_last : ∀ u ∈ pre', u ≤ w_last := by
      rw [hpre_split] at hpre_pw; intro u hu; exact (List.pairwise_append.mp hpre_pw).2.2 u hu w_last (by simp)
    have hpre'_w : ∀ u ∈ pre', Odd u ∧ 3 ≤ u ∧ u ≤ w_last := fun u hu => by
      have hu' := hpre_w u (by rw [hpre_split]; simp [hu])
      exact ⟨hu'.1, hu'.2.1, hpre'_le_last u hu⟩
    have hrec := ih w_last (sumSf + w_last) (prodSf * w_last) (w_last :: acc) hw_odd hchk_rec pre'
      hpre'_len hpre'_w hpre'_pw (by rw [hpre_split] at hs_len; simpa [List.append_assoc] using hs_len)
      (by rw [List.sum_cons, hsum, add_comm]) (by rw [List.prod_cons, hprod, mul_comm])
      (by rw [hpre_split] at ha; simpa [List.append_assoc] using ha)
      (by rw [hpre_split] at hT; simpa [List.append_assoc] using hT)
      (by rw [hpre_split] at hno2; simpa [List.append_assoc] using hno2)
    rw [hpre_split]; simpa [List.append_assoc] using hrec

/-- **Exact Specification of `checkAllNonSCInList`:**
For any `CanonicalDFSBasis (a := a) v h` with `a ≤ 20`, if `checkAllNonSCInList r a maxg dNum dDen allowed = true`,
then EITHER `CellCapGoal v h maxg` ALREADY holds (via Hadamard or `checkSeqProfileSC`),
OR the exact weight profile `List.ofFn (fun k => l1Weight (h k))` belongs to `allowed`! -/
theorem checkAllNonSCInList_spec {n r a maxg dNum dDen : ℕ}
    (hr1 : 1 ≤ r) (hra : r < a) (ha20 : a ≤ 20) (hdNum : 0 < dNum) (hdDen : 0 < dDen)
    (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    {allowed : List (List ℕ)}
    (hchk : checkAllNonSCInList r a maxg dNum dDen allowed = true)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h) :
    CellCapGoal v h maxg ∨ (List.ofFn fun k : Fin r => l1Weight (h k)) ∈ allowed := by
  let sFn : Fin r → ℕ := fun k => l1Weight (h k)
  let s : List ℕ := List.ofFn sFn
  let p : ℕ := ∏ k : Fin r, sFn k
  by_cases hpT : p ≤ maxg
  · exact Or.inl (cellCapGoal_of_hadamard C hpT)
  have hT_lt_p : maxg < s.prod := by simpa [s, p, List.prod_ofFn] using (show maxg < p by omega)
  have ha_le_sum : a ≤ s.sum := by
    have h1 := C.uSeq_le_sum_wt r le_rfl
    rw [C.hur] at h1
    simpa [s, sFn, List.sum_ofFn] using h1
  let nOdd : ℕ := if a % 2 == 1 then a else a - 1
  have h3a : 3 ≤ a := by have := (C.hwt_ge3 ⟨0, hr1⟩); omega
  have hnOdd_odd : Odd nOdd := by
    dsimp only [nOdd]; by_cases ha : a % 2 = 1
    · simp only [ha, beq_self_eq_true, ↓reduceIte]; exact ⟨a / 2, by omega⟩
    · simp only [ha, beq_iff_eq, ↓reduceIte]; exact ⟨(a - 2) / 2, by omega⟩
  have hs_w : ∀ w ∈ s, Odd w ∧ 3 ≤ w ∧ w ≤ nOdd := fun w hw => by
    rw [List.mem_ofFn] at hw; obtain ⟨k, rfl⟩ := hw
    obtain ⟨h3, ha, ho⟩ := C.hwt_ge3 k
    refine ⟨ho, h3, ?_⟩
    dsimp only [nOdd]; by_cases hmod : a % 2 = 1
    · simp [hmod]; exact ha
    · obtain ⟨m, hm⟩ := ho; simp [hmod]; dsimp only [sFn] at ha hm ⊢; omega
  have hs_pw : s.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [s, List.length_ofFn] at hi hj; simp only [s, List.getElem_ofFn]
    exact C.hmono ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hno_two_full : ¬ (a % 2 == 1 && 2 ≤ r && s.getD (r - 2) 0 == a) := by
    intro hbad
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad
    obtain ⟨⟨ha_odd, hr2⟩, hs_r2⟩ := hbad
    have hr2_lt : r - 2 < r := by omega
    have hr1_lt : r - 1 < r := by omega
    have h_r2_eq : sFn ⟨r - 2, hr2_lt⟩ = a := by
      simpa [s, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr2_lt] using hs_r2
    have h_r1_eq : sFn ⟨r - 1, hr1_lt⟩ = a := by
      have hge := C.hmono ⟨r - 2, hr2_lt⟩ ⟨r - 1, hr1_lt⟩ (Fin.mk_le_mk.mpr (by omega))
      have hle : sFn ⟨r - 1, hr1_lt⟩ ≤ a := (C.hwt_ge3 ⟨r - 1, hr1_lt⟩).2.1
      change sFn ⟨r - 2, hr2_lt⟩ ≤ sFn ⟨r - 1, hr1_lt⟩ at hge; omega
    let vS : Fin a → ℕ := fun c => v (C.S c)
    let hU : Fin r → Fin a → ℤ := fun k c => C.sg c * (C.brows k).vec c.1
    have hhU_wt : ∀ k : Fin r, l1Weight (hU k) = sFn k := fun k => by
      dsimp only [sFn]
      rw [← (C.hvalid k).2, (C.hvalid k).1.wt_eq_sum_natAbs]
      unfold l1Weight; refine Finset.sum_congr rfl fun c _ => ?_
      rcases C.hsg c with hs | hs <;> simp [hU, hs]
    have hfull_supp : ∀ {z : Fin a → ℤ}, z ∈ ternaryRels vS → l1Weight z = a → suppVec z = fun _ => (1 : ZMod 2) := by
      intro z hz hwa
      have hcard : (supp z).card = a := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hz).1)]; exact hwa
      have hsub : supp z = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
      funext i
      have hi_mem : i ∈ supp z := by rw [hsub]; exact Finset.mem_univ i
      have hne : z i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
      rcases (mem_ternaryRels.mp hz).1 i with h' | h' | h'
      · simp [suppVec, h']
      · exact absurd h' hne
      · simp [suppVec, h']
    have hsupp_eq : suppVec (hU ⟨r - 2, hr2_lt⟩) = suppVec (hU ⟨r - 1, hr1_lt⟩) := by
      rw [hfull_supp (Finset.mem_filter.mp (C.hgreedy_unsign.1 ⟨r - 2, hr2_lt⟩)).1 (by rw [hhU_wt, h_r2_eq]),
          hfull_supp (Finset.mem_filter.mp (C.hgreedy_unsign.1 ⟨r - 1, hr1_lt⟩)).1 (by rw [hhU_wt, h_r1_eq])]
    let Ssub : Submodule ℚ (Fin a → ℚ) :=
      Submodule.span ℚ (Set.range fun k : Fin (r - 1) => vecQ (hU ⟨k.1, by omega⟩))
    have hz1_mem : vecQ (hU ⟨r - 2, hr2_lt⟩) ∈ Ssub := Submodule.subset_span ⟨⟨r - 2, by omega⟩, rfl⟩
    have hz2_nmem : vecQ (hU ⟨r - 1, hr1_lt⟩) ∉ Ssub := by
      intro hmem; rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
      let diff : Fin r → ℚ := fun k => (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) - if k.1 = r - 1 then 1 else 0
      have hcomb : ∑ k : Fin r, diff k • vecQ (hU k) = 0 := by
        have hL : ∑ k : Fin r, (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (hU k) = vecQ (hU ⟨r - 1, hr1_lt⟩) := by
          rw [← hc, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < r - 1)]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < r - 1),
              (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (hU k) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (r - 1)))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
        have hR : ∑ k : Fin r, (if k.1 = r - 1 then (1 : ℚ) else 0) • vecQ (hU k) = vecQ (hU ⟨r - 1, hr1_lt⟩) := by
          rw [Finset.sum_eq_single ⟨r - 1, hr1_lt⟩]
          · simp
          · intro k _ hne; simp [show k.1 ≠ r - 1 from fun heq => hne (Fin.ext heq)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [show ∑ k : Fin r, diff k • vecQ (hU k) =
            (∑ k : Fin r, (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (hU k)) -
            (∑ k : Fin r, (if k.1 = r - 1 then (1 : ℚ) else 0) • vecQ (hU k)) by
              simp only [diff, sub_smul, Finset.sum_sub_distrib], hL, hR, sub_self]
      have hd0 := Fintype.linearIndependent_iff.mp C.hgreedy_unsign.2.1 diff hcomb ⟨r - 1, hr1_lt⟩
      simp [diff] at hd0
    obtain ⟨x, hx_rel, hx_odd, hx_wt, hx_nmem⟩ := RankFourBounds.greedy_no_two_full_odd_rows
      (fun c => hv_pos (C.S c)) (hv_inj.comp C.S.injective) Ssub
      (Finset.mem_filter.mp (C.hgreedy_unsign.1 ⟨r - 2, hr2_lt⟩)).1
      (Finset.mem_filter.mp (C.hgreedy_unsign.1 ⟨r - 1, hr1_lt⟩)).1
      (Finset.mem_filter.mp (C.hgreedy_unsign.1 ⟨r - 2, hr2_lt⟩)).2 hsupp_eq hz1_mem hz2_nmem
    have hgre := C.hgreedy_unsign.2.2.2 ⟨r - 1, hr1_lt⟩ x (Finset.mem_filter.mpr ⟨hx_rel, hx_odd⟩) hx_nmem
    rw [hhU_wt] at hgre hx_wt; rw [h_r1_eq] at hgre; rw [h_r2_eq] at hx_wt; omega
  unfold checkAllNonSCInList at hchk
  rcases checkAllNonSCInListAux_spec r a maxg dNum dDen (buildCap23 a).1 (buildCap23 a).2 allowed r nOdd 0 1 [] hnOdd_odd hchk s
      (by simp [s]) hs_w hs_pw (by simp [s]) rfl rfl (by simpa using ha_le_sum) (by simpa using hT_lt_p)
      (by simpa using hno_two_full) with hsc | hmem
  · exact Or.inl (cellCapGoal_of_checkSeqProfileSC hr1 hra ha20 hdNum hdDen hδ hv_pos hv_inj C (by simpa using hsc))
  · exact Or.inr (by simpa using hmem)

/-! ## §6B. `SharedInv`, `DfsInv`, `AvailInv` & Pair / Block / Hadamard Necessity Helpers -/

/-- Shared read-only invariants of `sh : ProfileShared` matching `C : CanonicalDFSBasis` and
verified SOS orbit certificates `entries`. -/
structure SharedInv {n r a : ℕ} (maxg : ℕ) {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ}
    (C : CanonicalDFSBasis (a := a) v h) (sh : ProfileShared)
    (entries : Array (OrbitMatchKey × String)) (dNum dDen : ℕ) : Prop where
  hn : 2 ≤ n
  hr1 : 1 ≤ r
  hr7 : r ≤ 7
  hra : r < a
  ha20 : a ≤ 20
  hmaxg_le : maxg + 1 ≤ 1000000000
  hdNum_le : dNum ≤ 20000
  hdDen_pos : 0 < dDen
  hdDen_le : dDen ≤ 10000
  hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n
  hsh_n : sh.n = n
  hsh_r : sh.r = r
  hsh_a : sh.a = a
  hsh_gMin : sh.gMin = maxg + 1
  hsh_gMinI64 : sh.gMinI64.toInt = (maxg + 1 : ℤ)
  hsh_dNum : sh.dNum.toInt = (dNum : ℤ)
  hsh_dDen : sh.dDen.toInt = (dDen : ℤ)
  hsh_prof_sz : sh.profile.size = r
  hsh_prof : ∀ i (hi : i < r), sh.profile[i]! = l1Weight (h ⟨i, hi⟩)
  hsh_remProds : ∀ ell (hell : ell < r),
    sh.remProds[ell]! = ∏ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩)
  hsh_eqStart_le : sh.eqStart < r
  hsh_eqStart : ∀ i (hi : i < r), sh.eqStart ≤ i → l1Weight (h ⟨i, hi⟩) = l1Weight (h ⟨r - 1, by omega⟩)
  hsh_cands : sh.cands = CandTable.build sh.profile a
  hsh_fInt : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → (sh.fInt[u]!).toInt = (fIntVal a dNum dDen u : ℤ)
  hsh_binomA : ∀ u ≤ a, u ≥ 3 → u % 2 = 1 → sh.binomA[u]! = FastGenum.subspaceOddWtCap a (a - r) u
  hsh_rieszRhs : sh.rieszRhs.toInt = ((dNum * 2 ^ a : ℕ) : ℤ)
  hsh_certs : sh.certs = entries.map Prod.fst
  hcerts_ok : checkEncodedSOSCerts n r a entries = true

/-- Level-`ell` DFS state invariant (`1 ≤ ell ≤ r`). -/
structure DfsInv {n r a : ℕ} {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ}
    (ell dNum dDen : ℕ) (C : CanonicalDFSBasis (a := a) v h) (st : DfsState) : Prop where
  hell1 : 1 ≤ ell
  hellr : ell ≤ r
  hbrows_sz : st.brows.size = r
  hbrows_eq : ∀ k : Fin ell, st.brows[k.1]! = C.brows ⟨k.1, by omega⟩
  hkNews_sz : st.kNews.size = r
  hkNews_eq : ∀ k : Fin ell, st.kNews[k.1]! = C.kNews ⟨k.1, by omega⟩
  huCurr_eq : st.uCurr = C.uSeq ⟨ell, by omega⟩
  hdPrev_sz : st.dPrev.size = r + 1
  huRows_sz : st.uRows.size = r * a
  hbareiss : BareissInv ell a (fun k : Fin ell => (C.brows ⟨k.1, by omega⟩).vecFin a) st.dPrev st.uRows
  hblocks : ell < r → BlocksValid a st.uCurr ell (fun k => if hk : k < r then C.brows ⟨k, hk⟩ else default) st.blocks
  hf2 : F2Inv ell dNum dDen C st.f2

/-- Candidate-pool invariant for `searchEqTail` at level `ell` (`2 ≤ ell < r`, `u = a`, equal-weight tail). -/
structure AvailInv {n r a : ℕ} {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ}
    (ell : ℕ) (C : CanonicalDFSBasis (a := a) v h) (avail : Array AvailCand) : Prop where
  hell2 : 2 ≤ ell
  hellr : ell < r
  hu_eq : C.uSeq ⟨ell, by omega⟩ = a
  heq_tail : ∀ j (hj : j < r), ell ≤ j → l1Weight (h ⟨j, hj⟩) = l1Weight (h ⟨ell, hellr⟩)
  hvalid : ∀ i (hi : i < avail.size), ValidBitRow a (avail[i]'hi).br
  hdesc : ∀ i j, (hij : i < j) → (hj : j < avail.size) →
    (avail[i]'(by omega)).br.gt (avail[j]'hj).br = true
  hrVal_spec : ∀ i (hi : i < avail.size),
    ((avail[i]'hi).rVal.toInt : ℝ) =
      prefixDet (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) ell le_rfl *
        normSq (orthProj (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
          (vecR ((avail[i]'hi).br.vecFin a))) ∧
    0 ≤ (avail[i]'hi).rVal.toInt
  hmem : ∀ t (ht : t < r), ell ≤ t →
    ∃ i, ∃ hi : i < avail.size, (avail[i]'hi).br = C.brows ⟨t, ht⟩

/-- Block symmetry filter is ALWAYS satisfied by the canonical next row `C.brows ⟨ell, hell⟩` when `2 ≤ ell`. -/
lemma blocksOk_necessary {n r a ell : ℕ} {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ}
    (C : CanonicalDFSBasis (a := a) v h) {blocks : Array UInt32}
    (hell2 : 2 ≤ ell) (hellr : ell < r)
    (hblocks : BlocksValid a (C.uSeq ⟨ell, by omega⟩) ell
      (fun k => if hk : k < r then C.brows ⟨k, hk⟩ else default) blocks) :
    blocksOk blocks (C.brows ⟨ell, hellr⟩) = true := by
  rw [blocksOk_iff]
  intro i hi
  have hm_mem : blocks[i]! ∈ blocks.toList := by
    rw [getElem!_pos blocks i hi]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  obtain ⟨hm_hi, hm_eq⟩ := hblocks blocks[i]! hm_mem
  have hm_hi32 : ∀ c ≥ 32, bitAt32 blocks[i]! c = false := fun c hc => bitAt32_ge32 _ hc
  rw [BitRow.sortedDescOnMask_iff (C.hvalid ⟨ell, hellr⟩).1 (fun c hc => hm_hi c (by
    have := C.uSeq_mono (i := ⟨ell, by omega⟩) (j := ⟨r, Nat.lt_succ_self r⟩) (Fin.mk_le_mk.mpr (by omega))
    rw [C.hur] at this; omega))]
  intro c1 c2 hc12 hb1 hb2
  have hc2_lt : c2 < C.uSeq ⟨ell, by omega⟩ := by
    by_contra hge
    have := hm_hi c2 (by omega); rw [this] at hb2; cases hb2
  exact C.hrow_blocks ⟨ell, hellr⟩ hell2 c1 c2 hc12 hc2_lt fun j hj => by
    have := hm_eq c1 c2 hb1 hb2 j.1 hj
    simpa [show j.1 < r by omega] using this

/-- Unified necessity lemma for `pairOk` and `pairOkOddMin`:
for ANY row `C.brows ⟨t, ht⟩` (`ell ≤ t < r`) and ANY nonzero valid `BitRow` `p` lying in
`span_ℚ(C.brows 0..ell-1)`, BOTH `pairOk` (when `l1Weight (h t) = l1Weight (h ell)` or `t = ell`)
AND `pairOkOddMin` with `wMin = l1Weight (h ⟨ell, _⟩)` MUST return `true`! -/
lemma pairOk_and_oddMin_of_span {n r a ell t : ℕ}
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    (ht1 : ell ≤ t) (ht2 : t < r)
    (heq_wt : l1Weight (h ⟨t, ht2⟩) = l1Weight (h ⟨ell, by omega⟩))
    {p : BitRow} (hp_valid : ValidBitRow a p)
    (hp_span : vecQ (p.vecFin a) ∈ Submodule.span ℚ (Set.range fun j : Fin ell => vecQ ((C.brows ⟨j.1, by omega⟩).vecFin a))) :
    (C.brows ⟨t, ht2⟩).pairOk p = true ∧
    (C.brows ⟨t, ht2⟩).pairOkOddMin p (UInt32.ofNat (l1Weight (h ⟨ell, by omega⟩))) = true := by
  let br := C.brows ⟨t, ht2⟩
  have hbr_v := (C.hvalid ⟨t, ht2⟩).1
  have hbr_wt : br.wt.toNat = l1Weight (h ⟨ell, by omega⟩) := by
    rw [(C.hvalid ⟨t, ht2⟩).2, heq_wt]
  have hodd : Odd (l1Weight (h ⟨ell, by omega⟩)) := (C.hwt_ge3 ⟨ell, by omega⟩).2.2
  have hbr_nspan : vecQ (br.vecFin a) ∉ Submodule.span ℚ (Set.range fun j : Fin ell => vecQ ((C.brows ⟨j.1, by omega⟩).vecFin a)) := by
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    let diff : Fin r → ℚ := fun k => (if hk : k.1 < ell then c ⟨k.1, hk⟩ else 0) - if k.1 = t then 1 else 0
    have hcomb : ∑ k : Fin r, diff k • vecQ ((C.brows k).vecFin a) = 0 := by
      have hL : ∑ k : Fin r, (if hk : k.1 < ell then c ⟨k.1, hk⟩ else 0) • vecQ ((C.brows k).vecFin a) = vecQ (br.vecFin a) := by
        rw [← hc, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < ell)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < ell),
            (if hk : k.1 < ell then c ⟨k.1, hk⟩ else 0) • vecQ ((C.brows k).vecFin a) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin ell))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
          (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
      have hR : ∑ k : Fin r, (if k.1 = t then (1 : ℚ) else 0) • vecQ ((C.brows k).vecFin a) = vecQ (br.vecFin a) := by
        rw [Finset.sum_eq_single ⟨t, ht2⟩]
        · simp [br]
        · intro k _ hne; simp [show k.1 ≠ t from fun h => hne (Fin.ext h)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [show ∑ k : Fin r, diff k • vecQ ((C.brows k).vecFin a) =
          (∑ k : Fin r, (if hk : k.1 < ell then c ⟨k.1, hk⟩ else 0) • vecQ ((C.brows k).vecFin a)) -
          (∑ k : Fin r, (if k.1 = t then (1 : ℚ) else 0) • vecQ ((C.brows k).vecFin a)) by
            simp only [diff, sub_smul, Finset.sum_sub_distrib], hL, hR, sub_self]
    have hd0 := Fintype.linearIndependent_iff.mp C.hliQ diff hcomb ⟨t, ht2⟩
    simp [diff, show ¬ t < ell by omega] at hd0
  have hne_pos : br.vecFin a ≠ p.vecFin a := fun heq => hbr_nspan (by rw [heq]; exact hp_span)
  have hne_neg : br.vecFin a ≠ -p.vecFin a := fun heq => hbr_nspan (by
    have hq : vecQ (br.vecFin a) = -vecQ (p.vecFin a) := by
      funext c; have := congrFun heq c; simp [vecQ, this]
    rw [hq]; exact Submodule.neg_mem _ hp_span)
  -- Helper: any ternary `x` with `d * x = br + s * p` (`d ∈ {1, 2}`, `s ∈ {1, -1}`) yields `zU ∈ ternaryRels vS`, `zU ∉ span(hU 0..ell-1)`!
  let vS : Fin a → ℕ := fun c => v (C.S c)
  let hU : Fin r → Fin a → ℤ := fun k c => C.sg c * (C.brows k).vec c.1
  have hp_orth : ∑ c : Fin a, p.vec c.1 * (C.sg c * (vS c : ℤ)) = 0 := by
    rw [Submodule.mem_span_range_iff_exists_fun] at hp_span
    obtain ⟨c, hc⟩ := hp_span
    have hQ : (∑ i : Fin a, (p.vec i.1 : ℚ) * ((C.sg i * (vS i : ℤ) : ℤ) : ℚ)) = 0 := by
      calc ∑ i : Fin a, (p.vec i.1 : ℚ) * ((C.sg i * (vS i : ℤ) : ℤ) : ℚ)
          = ∑ i : Fin a, (∑ j : Fin ell, c j * ((C.brows ⟨j.1, by omega⟩).vec i.1 : ℚ)) * ((C.sg i * (vS i : ℤ) : ℤ) : ℚ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi := congrFun hc i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, BitRow.vecFin] at hi
            rw [← hi]
        _ = ∑ j : Fin ell, c j * ∑ i : Fin a, ((C.brows ⟨j.1, by omega⟩).vec i.1 : ℚ) * ((C.sg i * (vS i : ℤ) : ℤ) : ℚ) := by
            rw [Finset.sum_congr rfl fun i _ => Finset.sum_mul .., Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := Finset.sum_eq_zero fun j _ => by
            have ho : (∑ i : Fin a, ((C.brows ⟨j.1, by omega⟩).vec i.1 : ℚ) * ((C.sg i * (vS i : ℤ) : ℤ) : ℚ)) = 0 := by
              exact_mod_cast C.horth ⟨j.1, by omega⟩
            rw [ho, mul_zero]
    exact_mod_cast hQ
  have hcheck_comb : ∀ (x : Fin a → ℤ) (d s : ℤ), (d = 1 ∨ d = 2) → (s = 1 ∨ s = -1) →
      (∀ c : Fin a, x c = 1 ∨ x c = -1 ∨ x c = 0) →
      (∀ c : Fin a, d * x c = br.vec c.1 + s * p.vec c.1) →
      2 < l1Weight x ∧ (Odd (l1Weight x) → l1Weight (h ⟨ell, by omega⟩) ≤ l1Weight x) := by
    intro x d s hd hs hx_tern hcomb
    let zU : Fin a → ℤ := fun c => C.sg c * x c
    have hzU_wt : l1Weight zU = l1Weight x := by
      unfold l1Weight; refine Finset.sum_congr rfl fun c _ => ?_
      rcases C.hsg c with hsg | hsg <;> simp [zU, hsg]
    have hzU_mem : zU ∈ ternaryRels vS := by
      rw [mem_ternaryRels]
      refine ⟨fun c => by rcases C.hsg c with hsg | hsg <;> rcases hx_tern c with h' | h' | h' <;> simp [zU, hsg, h'], ?_⟩
      have hmul : d * ∑ c : Fin a, zU c * (vS c : ℤ) = 0 := by
        rw [Finset.mul_sum]
        calc ∑ c : Fin a, d * (zU c * (vS c : ℤ))
            = ∑ c : Fin a, (br.vec c.1 + s * p.vec c.1) * (C.sg c * (vS c : ℤ)) :=
              Finset.sum_congr rfl fun c _ => by dsimp only [zU]; rw [← hcomb c]; ring
          _ = (∑ c : Fin a, br.vec c.1 * (C.sg c * (vS c : ℤ))) +
              s * (∑ c : Fin a, p.vec c.1 * (C.sg c * (vS c : ℤ))) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
          _ = 0 := by rw [C.horth ⟨t, ht2⟩, hp_orth, mul_zero, add_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (by omega)
    have hzU_nspan : vecQ zU ∉ Submodule.span ℚ (Set.range fun j : Fin ell => vecQ (hU ⟨j.1, by omega⟩)) := by
      intro hmem
      apply hbr_nspan
      have hx_span : vecQ x ∈ Submodule.span ℚ (Set.range fun j : Fin ell => vecQ ((C.brows ⟨j.1, by omega⟩).vecFin a)) := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
        obtain ⟨β, hβ⟩ := hmem
        refine ⟨β, ?_⟩
        funext c
        have hc := congrFun hβ c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, hU, zU, BitRow.vecFin] at hc ⊢
        push_cast at hc
        have hmul : (C.sg c : ℚ) * ∑ j : Fin ell, β j * ((C.brows ⟨j.1, by omega⟩).vec c.1 : ℚ) = (C.sg c : ℚ) * (x c : ℚ) := by
          rw [Finset.mul_sum]
          calc ∑ j : Fin ell, (C.sg c : ℚ) * (β j * ((C.brows ⟨j.1, by omega⟩).vec c.1 : ℚ))
              = ∑ j : Fin ell, β j * ((C.sg c : ℚ) * ((C.brows ⟨j.1, by omega⟩).vec c.1 : ℚ)) := Finset.sum_congr rfl fun _ _ => by ring
            _ = (C.sg c : ℚ) * (x c : ℚ) := hc
        exact (mul_left_cancel₀ (by rcases C.hsg c with hsg | hsg <;> rw [hsg] <;> norm_num) hmul)
      have hbr_eq : vecQ (br.vecFin a) = (d : ℚ) • vecQ x - (s : ℚ) • vecQ (p.vecFin a) := by
        funext c; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecQ, BitRow.vecFin]
        have := congrArg (fun z : ℤ => (z : ℚ)) (hcomb c); push_cast at this; linarith
      rw [hbr_eq]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hx_span) (Submodule.smul_mem _ _ hp_span)
    have hzU_ne : zU ≠ 0 := fun h0 => hzU_nspan (by rw [show vecQ zU = 0 by funext c; simp [vecQ, h0]]; exact Submodule.zero_mem _)
    have hge3 : 3 ≤ l1Weight x := by
      rw [← hzU_wt]; exact l1Weight_ge_three_of_ne_zero (hv_inj.comp C.S.injective) (fun c => hv_pos (C.S c)) hzU_mem hzU_ne
    refine ⟨by omega, fun hodd_x => ?_⟩
    have hgre := C.hgreedy_unsign.2.2.2 ⟨ell, by omega⟩ zU (Finset.mem_filter.mpr ⟨hzU_mem, by rw [hzU_wt]; exact hodd_x⟩) hzU_nspan
    have hwt_ell : l1Weight (hU ⟨ell, by omega⟩) = l1Weight (h ⟨ell, by omega⟩) := by
      rw [← (C.hvalid ⟨ell, by omega⟩).2, (C.hvalid ⟨ell, by omega⟩).1.wt_eq_sum_natAbs]
      unfold l1Weight; refine Finset.sum_congr rfl fun c _ => ?_
      rcases C.hsg c with hs | hs <;> simp [hU, hs]
    rw [hzU_wt, hwt_ell] at hgre; exact hgre
  constructor
  · exact BitRow.pairOk_necessary hbr_v hp_valid (by rw [hbr_wt]; exact hodd) hne_pos hne_neg
      (fun x hx ⟨s, hs, hcs⟩ => (hcheck_comb x 1 s (Or.inl rfl) hs hx (fun c => by rw [one_mul]; exact hcs c)).1)
      (fun x hx hox _ h2 => by
        rw [hbr_wt]
        rcases h2 with h2p | h2m
        · exact (hcheck_comb x 2 1 (Or.inr rfl) (Or.inl rfl) hx (fun c => by simpa using h2p c)).2 hox
        · exact (hcheck_comb x 2 (-1) (Or.inr rfl) (Or.inr rfl) hx (fun c => by
            have := h2m c; dsimp only [br]; linarith)).2 hox)
  · exact BitRow.pairOkOddMin_necessary hbr_v hp_valid hbr_wt hodd hne_pos hne_neg
      (fun x hx ⟨s, hs, hcs⟩ => hcheck_comb x 1 s (Or.inl rfl) hs hx (fun c => by rw [one_mul]; exact hcs c))
      (fun x hx hox _ h2 => by
        rcases h2 with h2p | h2m
        · exact (hcheck_comb x 2 1 (Or.inr rfl) (Or.inl rfl) hx (fun c => by simpa using h2p c)).2 hox
        · exact (hcheck_comb x 2 (-1) (Or.inr rfl) (Or.inr rfl) hx (fun c => by
            have := h2m c; dsimp only [br]; linarith)).2 hox)

/-- Swapping row `t` (`ell ≤ t < r`) into position `ell` gives `det(G(C.brows)) ≤ (computeR (C.brows t) ell ...).toInt * remProd`
whenever `l1Weight (h t) = l1Weight (h ell)` (or in particular `t = ell`)! -/
lemma gramMat_det_le_computeR_mul_remProd {n r a ell t : ℕ}
    {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {dPrev uRows : Array Int64}
    (ht1 : ell ≤ t) (ht2 : t < r)
    (hb : BareissInv ell a (fun k : Fin ell => (C.brows ⟨k.1, by omega⟩).vecFin a) dPrev uRows)
    (heq_wt : l1Weight (h ⟨t, ht2⟩) = l1Weight (h ⟨ell, by omega⟩)) :
    let rv := computeR (C.brows ⟨t, ht2⟩) ell a dPrev uRows
    (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det ≤
      (rv.toInt : ℝ) * ((∏ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩) : ℕ) : ℝ) ∧
    rv.toInt ≤ GRAM_LIM.toInt * (l1Weight (h ⟨t, ht2⟩) : ℤ) ∧
    0 ≤ rv.toInt := by
  let w : Fin r → Fin a → ℝ := fun k => vecR ((C.brows k).vecFin a)
  let σ : Equiv.Perm (Fin r) := Equiv.swap ⟨ell, by omega⟩ ⟨t, ht2⟩
  let w' : Fin r → Fin a → ℝ := fun k => w (σ k)
  have hdet_eq : (gramMat w').det = (gramMat w).det := by
    have hm : gramMat w' = (gramMat w).submatrix σ σ := by ext i j; rfl
    rw [hm, Matrix.det_submatrix_equiv_self]
  have hfisch := gramMat_det_le_prefix_mul_suffix (show ell + 1 ≤ r by omega) w'
  rw [hdet_eq] at hfisch
  -- Show `(gramMat (fun k : Fin (ell + 1) => w' ⟨k.1, _⟩)).det = (computeR (C.brows t) ...).toInt`!
  have hpre_eq : (fun k : Fin (ell + 1) => w' ⟨k.1, by omega⟩) =
      Fin.snoc (fun j : Fin ell => vecR ((C.brows ⟨j.1, by omega⟩).vecFin a)) (vecR ((C.brows ⟨t, ht2⟩).vecFin a)) := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Fin.snoc_last, Fin.val_last, w', w, σ]; simp
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc, w', w, σ]
      have hne1 : (⟨j.1, by have := j.2; omega⟩ : Fin r) ≠ ⟨ell, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; have := j.2; omega
      have hne2 : (⟨j.1, by have := j.2; omega⟩ : Fin r) ≠ ⟨t, ht2⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; have := j.2; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  obtain ⟨hrv_orth, hrv_det, hrv_nn⟩ := computeR_spec hb (C.hvalid ⟨t, ht2⟩).1
  have hpre_det : (gramMat (fun k : Fin (ell + 1) => w' ⟨k.1, by omega⟩)).det =
      ((computeR (C.brows ⟨t, ht2⟩) ell a dPrev uRows).toInt : ℝ) := by
    rw [hpre_eq, ← hrv_det]
  -- Show `∏_{k ≥ ell + 1} normSq (w' k) = ∏_{i : Fin (r - (ell + 1))} l1Weight (h (ell + 1 + i))`!
  have hnorm_w : ∀ k : Fin r, normSq (w k) = (l1Weight (h k) : ℝ) := fun k => by
    rw [← (C.hvalid k).2, (C.hvalid k).1.wt_eq_sum_natAbs]
    unfold normSq dotVec w vecR BitRow.vecFin; push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases (C.hvalid k).1.vec_ternary c.1 with hv | hv | hv <;> rw [hv] <;> norm_num
  have hsuf_eq : (∏ k ∈ Finset.univ.filter (fun k : Fin r => ell + 1 ≤ k.1), normSq (w' k)) =
      ((∏ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩) : ℕ) : ℝ) := by
    push_cast
    refine Finset.prod_bij (fun k hk => (⟨k.1 - (ell + 1), by have := (Finset.mem_filter.mp hk).2; have := k.2; omega⟩ : Fin (r - (ell + 1))))
      (fun _ _ => Finset.mem_univ _)
      (fun a1 ha1 a2 ha2 heq => Fin.ext (by
        have h1 := (Finset.mem_filter.mp ha1).2; have h2 := (Finset.mem_filter.mp ha2).2
        have := congrArg Fin.val heq; dsimp at this; omega))
      (fun i _ => ⟨⟨ell + 1 + i.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩)
      (fun k hk => by
        have hk1 := (Finset.mem_filter.mp hk).2
        dsimp only [w']; rw [hnorm_w]
        have hidx : (⟨ell + 1 + (k.1 - (ell + 1)), by have := k.2; omega⟩ : Fin r) = k := Fin.ext (by dsimp; omega)
        rw [hidx]
        by_cases hkt : k = ⟨t, ht2⟩
        · subst hkt; simp [σ, heq_wt]
        · have hne1 : k ≠ ⟨ell, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hkt])
  -- Upper bound `rv.toInt ≤ GRAM_LIM * l1Weight (h t)`:
  have hrv_ub : (computeR (C.brows ⟨t, ht2⟩) ell a dPrev uRows).toInt ≤ GRAM_LIM.toInt * (l1Weight (h ⟨t, ht2⟩) : ℤ) := by
    have hR : ((computeR (C.brows ⟨t, ht2⟩) ell a dPrev uRows).toInt : ℝ) ≤
        ((GRAM_LIM.toInt * (l1Weight (h ⟨t, ht2⟩) : ℤ) : ℤ) : ℝ) := by
      rw [hrv_orth]
      have hd_bd := hb.hd_spec ⟨ell, Nat.lt_succ_self ell⟩
      have hd_le : prefixDet (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) ell le_rfl ≤ (GRAM_LIM.toInt : ℝ) := by
        rw [← hd_bd.1]; exact_mod_cast hd_bd.2.2
      have horth_le : normSq (orthProj (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) (w ⟨t, ht2⟩)) ≤
          normSq (w ⟨t, ht2⟩) := normSq_orthProj_le hb.hli (w ⟨t, ht2⟩)
      have hnorm_nn : 0 ≤ normSq (orthProj (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) (w ⟨t, ht2⟩)) :=
        normSq_nonneg _
      have hlim_nn : (0 : ℝ) ≤ (GRAM_LIM.toInt : ℝ) := by rw [gramLim_toInt]; norm_num
      rw [hnorm_w ⟨t, ht2⟩] at horth_le
      push_cast
      exact mul_le_mul hd_le horth_le hnorm_nn hlim_nn
    exact_mod_cast hR
  rw [hpre_det, hsuf_eq] at hfisch
  exact ⟨hfisch, hrv_ub, hrv_nn⟩

/-- Under `¬ CellCapGoal v h maxg`, `(gramMat (vecR ∘ C.brows)).det ≥ maxg + 1` (as a real). -/
lemma det_ge_gMin_of_not_cellCapGoal {n r a maxg : ℕ}
    {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    (hno : ¬ CellCapGoal v h maxg) :
    ((maxg + 1 : ℕ) : ℝ) ≤ (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det := by
  have hgt : (maxg : ℝ) < (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det := by
    by_contra hle
    apply hno
    obtain ⟨b, hb_li, hb_orth, hb_span, hb_det⟩ := C.liftBasisBack C.hliR rfl
    have hdet_pos : 0 < (gramMat (fun k => vecR (b k))).det := prefixDet_pos hb_li r le_rfl
    have hle' : (gramMat (fun k => vecR (b k))).det ≤ (maxg : ℝ) := by rw [hb_det]; linarith
    have hne0 : maxg ≠ 0 := by intro h0; rw [h0] at hle'; norm_num at hle'; linarith
    exact ⟨hne0, b, hb_li, hb_orth, hb_span, hle'⟩
  -- Since `gramMat (vecR ∘ C.brows)` is an integer matrix, its determinant is an integer!
  let GZ : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => ∑ c : Fin a, (C.brows i).vec c.1 * (C.brows j).vec c.1
  have hGZ_eq : gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a)) = (Int.castRingHom ℝ).mapMatrix GZ := by
    ext i j; simp [gramMat, dotVec, vecR, BitRow.vecFin, GZ]
  have hdet_int : (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det = (GZ.det : ℝ) := by
    rw [hGZ_eq, ← RingHom.map_det (Int.castRingHom ℝ) GZ]; rfl
  rw [hdet_int] at hgt ⊢
  have hgtZ : (maxg : ℤ) < GZ.det := by exact_mod_cast hgt
  exact_mod_cast (by omega : ((maxg + 1 : ℕ) : ℤ) ≤ GZ.det)

/-- Under `¬ CellCapGoal v h maxg`, `rThreshNat ≤ maxRv`, `rThresh ≤ rv`, and `0 < rv.toInt`
for any `t ∈ [ell, r)` with `l1Weight (h t) = l1Weight (h ell)`! -/
lemma remProd_thresh_necessary {n r a maxg ell t : ℕ}
    {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {dPrev uRows : Array Int64}
    (ht1 : ell ≤ t) (ht2 : t < r)
    (hb : BareissInv ell a (fun k : Fin ell => (C.brows ⟨k.1, by omega⟩).vecFin a) dPrev uRows)
    (heq_wt : l1Weight (h ⟨t, ht2⟩) = l1Weight (h ⟨ell, by omega⟩))
    (hno : ¬ CellCapGoal v h maxg) :
    let w := l1Weight (h ⟨ell, by omega⟩)
    let remProd := ∏ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩)
    let maxRv := GRAM_LIM_NAT * w
    let rThreshNat := min ((maxg + 1 + remProd - 1) / remProd) (maxRv + 1)
    let rv := computeR (C.brows ⟨t, ht2⟩) ell a dPrev uRows
    rThreshNat ≤ maxRv ∧ (Int64.ofNat rThreshNat : Int64) ≤ rv ∧ (0 : Int64) < rv := by
  intro w remProd maxRv rThreshNat rv
  have hdet_ge := det_ge_gMin_of_not_cellCapGoal C hno
  obtain ⟨hfisch, hrv_ub, hrv_nn⟩ := gramMat_det_le_computeR_mul_remProd C ht1 ht2 hb heq_wt
  have hmul_R : ((maxg + 1 : ℕ) : ℝ) ≤ (rv.toInt : ℝ) * (remProd : ℝ) := le_trans hdet_ge hfisch
  have hrv_nat_eq : (rv.toInt.toNat : ℤ) = rv.toInt := Int.toNat_of_nonneg hrv_nn
  have hmul_nat : maxg + 1 ≤ rv.toInt.toNat * remProd := by
    have : ((maxg + 1 : ℕ) : ℝ) ≤ ((rv.toInt.toNat * remProd : ℕ) : ℝ) := by
      push_cast at hmul_R ⊢; rw [show (rv.toInt.toNat : ℝ) = (rv.toInt : ℝ) by exact_mod_cast hrv_nat_eq]; exact hmul_R
    exact_mod_cast this
  have hrem_pos : 0 < remProd := Finset.prod_pos fun i _ => by have := (C.hwt_ge3 ⟨ell + 1 + i.1, by omega⟩).1; omega
  have hrv_pos : 0 < rv.toInt.toNat := by
    by_contra h0; have hz : rv.toInt.toNat = 0 := by omega
    rw [hz, Nat.zero_mul] at hmul_nat; omega
  have hrv_le_max : rv.toInt.toNat ≤ maxRv := by
    have hlim : GRAM_LIM.toInt = (GRAM_LIM_NAT : ℤ) := by decide
    rw [hlim, heq_wt] at hrv_ub
    have hZ : (rv.toInt.toNat : ℤ) ≤ ((GRAM_LIM_NAT * w : ℕ) : ℤ) := by
      rw [hrv_nat_eq]; push_cast; exact hrv_ub
    exact_mod_cast hZ
  have hceil_le : (maxg + 1 + remProd - 1) / remProd ≤ rv.toInt.toNat :=
    (Nat.div_le_iff_le_mul_add_pred hrem_pos).mpr (by rw [Nat.mul_comm] at hmul_nat; omega)
  have hrt_eq : rThreshNat = (maxg + 1 + remProd - 1) / remProd := Nat.min_eq_left (by omega)
  have hrt_le_max : rThreshNat ≤ maxRv := by omega
  have hmax_lt : maxRv < 2 ^ 63 := by
    have hw20 : w ≤ 20 := by have := (C.hwt_ge3 ⟨ell, by omega⟩).2.1; have := hb.ha; omega
    have hlim : GRAM_LIM_NAT = 50000000 := rfl
    dsimp only [maxRv]; rw [hlim]; omega
  refine ⟨hrt_le_max, ?_, ?_⟩
  · rw [Int64.le_iff_toInt_le, int64_toInt_ofNat (by omega)]; omega
  · rw [Int64.lt_iff_toInt_lt]; change (0 : ℤ) < rv.toInt; omega

/-- Helper: early-exit `forIn` over `[lo : hi)` returning `Option Bool × σ`. -/
private lemma forIn_range_early_state {σ : Type} (lo hi : ℕ) (init : σ)
    (step : ℕ → σ → ForInStep (Option Bool × σ)) :
    (∀ (k : ℕ) (_hk1 : lo ≤ k) (_hk2 : k < hi) (s : σ),
      ∃ s', step k s = ForInStep.yield (none, s')) →
    (forIn (m := Id) [lo : hi] ((none : Option Bool), init) fun i p => step i p.2).1 = none := by
  intro hall
  have hrew := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) ([lo : hi] : Std.Legacy.Range)
    ((none : Option Bool), init) (fun i p => step i p.2)
  have hst : ([lo : hi] : Std.Legacy.Range).start = lo := rfl
  have hsz : ([lo : hi] : Std.Legacy.Range).size = hi - lo := by simp [Std.Legacy.Range.size]
  have hsp : ([lo : hi] : Std.Legacy.Range).step = 1 := rfl
  rw [hrew, hst, hsz, hsp]
  have hgo : ∀ (len start : ℕ) (s : σ), lo ≤ start → start + len ≤ hi →
      (forIn (m := Id) (List.range' start len 1) ((none : Option Bool), s) fun i p => step i p.2).1 = none := by
    intro len; induction len with
    | zero => intro _ _ _ _; rfl
    | succ len ih =>
      intro start s hlo hhi
      rw [List.range'_succ, List.forIn_cons]
      obtain ⟨s', hs'⟩ := hall start hlo (by omega) s
      dsimp only [bind, pure, Id.run] at hs' ⊢
      rw [hs']; exact ih (start + 1) s' (by omega) (by omega)
  by_cases hle : lo ≤ hi
  · exact hgo (hi - lo) lo init le_rfl (by omega)
  · have h0 : hi - lo = 0 := by omega
    rw [h0]; rfl

/-- Helper: if an early-exit `forIn` over `[lo : hi)` does NOT return `some false` and maintains an
invariant `P i s` across every yielded step `i ∈ [lo, i0)`, where every step before `i0` either
yields `(none, s')` preserving `P` or early-exits with `done (some false, s')`, then at `i0`
the invariant `P i0 s` holds and `step i0 s` CANNOT early-exit with `done (some false, _)`. -/
private lemma forIn_range_early_visit {σ : Type} (lo hi i0 : ℕ) (hi0_lo : lo ≤ i0) (hi0_hi : i0 < hi)
    (init : σ) (P : ℕ → σ → Prop) (hP0 : P lo init)
    (step : ℕ → σ → ForInStep (Option Bool × σ))
    (hstep_P : ∀ i s, lo ≤ i → i < i0 → P i s →
      (∀ o s', step i s = ForInStep.yield (o, s') → o = none ∧ P (i + 1) s') ∧
      (∀ o s', step i s = ForInStep.done (o, s') → o = some false))
    (hres : (forIn (m := Id) [lo : hi] ((none : Option Bool), init) fun i p => step i p.2).1 ≠ some false) :
    ∃ s, P i0 s ∧ (∀ s', step i0 s ≠ ForInStep.done (some false, s')) := by
  have hrew := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) ([lo : hi] : Std.Legacy.Range)
    ((none : Option Bool), init) (fun i p => step i p.2)
  have hst : ([lo : hi] : Std.Legacy.Range).start = lo := rfl
  have hsz : ([lo : hi] : Std.Legacy.Range).size = hi - lo := by simp [Std.Legacy.Range.size]
  have hsp : ([lo : hi] : Std.Legacy.Range).step = 1 := rfl
  rw [hrew, hst, hsz, hsp] at hres
  have hgo : ∀ (d start : ℕ) (s : σ), lo ≤ start → start + d = i0 → P start s →
      (forIn (m := Id) (List.range' start (hi - start) 1) ((none : Option Bool), s) fun i p => step i p.2).1 ≠ some false →
      ∃ s0, P i0 s0 ∧ (∀ s', step i0 s0 ≠ ForInStep.done (some false, s')) := by
    intro d; induction d with
    | zero =>
      intro start s _ hEq hP hne
      have hs0 : start = i0 := by omega
      subst hs0
      refine ⟨s, hP, fun s' hdone => hne ?_⟩
      have hpos : hi - start = (hi - start - 1) + 1 := by omega
      rw [hpos, List.range'_succ, List.forIn_cons]
      dsimp only [bind, pure]
      rw [hdone]
    | succ d ih =>
      intro start s hlo hEq hP hne
      have hpos : hi - start = (hi - (start + 1)) + 1 := by omega
      rw [hpos, List.range'_succ, List.forIn_cons] at hne
      dsimp only [bind, pure] at hne
      cases hst_v : step start s with
      | done a =>
        rcases a with ⟨o, s'⟩
        have hof := (hstep_P start s hlo (by omega) hP).2 o s' hst_v
        subst hof
        rw [hst_v] at hne; exact (hne rfl).elim
      | yield a =>
        rcases a with ⟨o, s'⟩
        obtain ⟨hon, hP'⟩ := (hstep_P start s hlo (by omega) hP).1 o s' hst_v
        subst hon
        rw [hst_v] at hne
        exact ih (start + 1) s' (by omega) (by omega) hP' hne
  exact hgo (i0 - lo) lo init le_rfl (by omega) hP0 hres

/-- Helper: same early-exit visitor lemma for `forIn` over an `Array α` (used in `searchEqTail` `rem == 1`). -/
private lemma forIn_array_early_visit {α σ : Type} (arr : Array α) {i0 : ℕ} (hi0 : i0 < arr.size)
    (init : σ) (P : σ → Prop) (hP0 : P init)
    (step : α → σ → ForInStep (Option Bool × σ))
    (hstep_P : ∀ x s, P s →
      (∀ o s', step x s = ForInStep.yield (o, s') → o = none ∧ P s') ∧
      (∀ o s', step x s = ForInStep.done (o, s') → o = some false))
    (hres : (forIn (m := Id) arr ((none : Option Bool), init) fun x p => step x p.2).1 ≠ some false) :
    ∃ s, P s ∧ (∀ s', step (arr[i0]'hi0) s ≠ ForInStep.done (some false, s')) := by
  rw [← Array.forIn_toList] at hres
  have hgo : ∀ (l : List α) (k : ℕ) (hk : k < l.length) (s : σ), P s →
      (forIn (m := Id) l ((none : Option Bool), s) fun x p => step x p.2).1 ≠ some false →
      ∃ s0, P s0 ∧ (∀ s', step (l[k]'hk) s0 ≠ ForInStep.done (some false, s')) := by
    intro l; induction l with
    | nil => intro k hk; simp at hk
    | cons x xs ih =>
      intro k hk s hP hne
      rw [List.forIn_cons] at hne
      dsimp only [bind, pure] at hne
      cases k with
      | zero =>
        refine ⟨s, hP, fun s' hdone => hne ?_⟩
        simp only [List.getElem_cons_zero] at hdone
        rw [hdone]
      | succ k' =>
        cases hst_v : step x s with
        | done a =>
          rcases a with ⟨o, s'⟩
          have hof := (hstep_P x s hP).2 o s' hst_v
          subst hof
          rw [hst_v] at hne; exact (hne rfl).elim
        | yield a =>
          rcases a with ⟨o, s'⟩
          obtain ⟨hon, hP'⟩ := (hstep_P x s hP).1 o s' hst_v
          subst hon
          rw [hst_v] at hne
          exact ih k' (by simpa using hk) s' hP' hne
  have hlt : i0 < arr.toList.length := by simpa using hi0
  obtain ⟨s0, hP0', hne0⟩ := hgo arr.toList i0 hlt init hP0 hres
  simpa [Array.getElem_toList] using ⟨s0, hP0', hne0⟩


/-! ## §6C. Soundness of Equal-Weight Suffix Search (`searchEqTail_sound`) -/

/-- Helper: given `AvailInv ell C avail`, construct strictly increasing indices `idx : Fin (r - ell) → ℕ`
locating `C.brows ⟨ell + k, _⟩` inside `avail`, proving `r - ell ≤ avail.size` and `idx 0 < avail.size - (r - ell - 1)`. -/
private lemma avail_locate_canonical {n r a ell : ℕ}
    {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ} {C : CanonicalDFSBasis (a := a) v h}
    {avail : Array AvailCand} (hav : AvailInv ell C avail) :
    ∃ (idx : Fin (r - ell) → ℕ) (hidx_lt : ∀ k, idx k < avail.size),
      (∀ k, (avail[idx k]'(hidx_lt k)).br = C.brows ⟨ell + k.1, by omega⟩) ∧
      (∀ k1 k2 : Fin (r - ell), k1 < k2 → idx k1 < idx k2) ∧
      (∀ k : Fin (r - ell), idx k + (r - ell - 1 - k.1) < avail.size) ∧
      r - ell ≤ avail.size := by
  classical
  let idx : Fin (r - ell) → ℕ := fun k => Classical.choose (hav.hmem (ell + k.1) (by omega) (by omega))
  have hspec : ∀ k : Fin (r - ell), ∃ hi : idx k < avail.size, (avail[idx k]'hi).br = C.brows ⟨ell + k.1, by omega⟩ :=
    fun k => Classical.choose_spec (hav.hmem (ell + k.1) (by omega) (by omega))
  have hidx_lt : ∀ k, idx k < avail.size := fun k => (hspec k).1
  have hidx_br : ∀ k, (avail[idx k]'(hidx_lt k)).br = C.brows ⟨ell + k.1, by omega⟩ := fun k => (hspec k).2
  have hmono : ∀ k1 k2 : Fin (r - ell), k1 < k2 → idx k1 < idx k2 := by
    intro k1 k2 hk12
    have hlex : (C.brows ⟨ell + k1.1, by omega⟩).gt (C.brows ⟨ell + k2.1, by omega⟩) = true :=
      C.hrow_lex ⟨ell + k1.1, by omega⟩ ⟨ell + k2.1, by omega⟩ (by dsimp; have := hav.hell2; omega)
        (by dsimp; omega) fun j hj1 hj2 => by
          dsimp at hj1 hj2
          exact ⟨by rw [hav.heq_tail j.1 j.2 (by omega), hav.heq_tail (ell + k1.1) (by omega) (by omega)],
           (C.kNews_eq_zero_of_uSeq_eq_a (by omega) hav.hu_eq (by omega) j.2).2⟩
    by_contra hge
    by_cases heq : idx k1 = idx k2
    · have hbr_eq : C.brows ⟨ell + k1.1, by omega⟩ = C.brows ⟨ell + k2.1, by omega⟩ := by
        rw [← hidx_br k1, ← hidx_br k2]; simp only [heq]
      rw [hbr_eq, BitRow.gt_irrefl (C.hvalid ⟨ell + k2.1, by omega⟩).1] at hlex
      cases hlex
    · have hgt : idx k2 < idx k1 := by omega
      have hdesc := hav.hdesc (idx k2) (idx k1) hgt (hidx_lt k1)
      rw [hidx_br k2, hidx_br k1] at hdesc
      have hself := BitRow.gt_trans (C.hvalid ⟨ell + k1.1, by omega⟩).1 (C.hvalid ⟨ell + k2.1, by omega⟩).1
        (C.hvalid ⟨ell + k1.1, by omega⟩).1 hlex hdesc
      rw [BitRow.gt_irrefl (C.hvalid ⟨ell + k1.1, by omega⟩).1] at hself
      cases hself
  have htail_lt : ∀ d (k : Fin (r - ell)), d = r - ell - 1 - k.1 → idx k + d < avail.size := by
    intro d; induction d with
    | zero => intro k _; simpa using hidx_lt k
    | succ d ih =>
      intro k hd
      have hk1 : k.1 + 1 < r - ell := by have := k.2; omega
      have h1 := ih ⟨k.1 + 1, hk1⟩ (by dsimp; omega)
      have h2 := hmono k ⟨k.1 + 1, hk1⟩ (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hrem_le : r - ell ≤ avail.size := by
    have h0 := htail_lt (r - ell - 1) ⟨0, by have := hav.hellr; omega⟩ (by simp)
    have := hav.hellr; omega
  exact ⟨idx, hidx_lt, hidx_br, hmono, fun k => htail_lt _ k rfl, hrem_le⟩

/-- Helper: `uRows` update loop in `searchEqTail`, `searchRec`, and `expandTasks` equals `pushOrthRow_spec`'s `uRowsNew` and preserves size `r * a`. -/
private lemma uRows_update_size {a ell : ℕ} {uRows uNew : Array Int64} (_hsz : (ell + 1) * a ≤ uRows.size) :
    (Id.run (forIn [0 : a] uRows fun c arr => pure (ForInStep.yield (arr.set! (ell * a + c) uNew[c]!)))).size = uRows.size := by
  have h1 := forIn_range_foldl 0 a uRows (fun c arr => arr.set! (ell * a + c) uNew[c]!)
  simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1
  rw [h1]
  have hgen : ∀ m, ((List.range m).foldl (fun arr c => arr.set! (ell * a + c) uNew[c]!) uRows).size = uRows.size := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_set!, ih]
  exact hgen a

set_option maxHeartbeats 1600000 in
/-- **Master Soundness Theorem for `searchEqTail`:**
If `searchEqTail fuel ell sh st avail = true` under `SharedInv`, `DfsInv ell`, and `AvailInv ell`,
then `CellCapGoal v h maxg` holds! -/
theorem searchEqTail_sound {n r a maxg dNum dDen : ℕ}
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {sh : ProfileShared} {entries : Array (OrbitMatchKey × String)}
    (hsh : SharedInv maxg C sh entries dNum dDen) :
    ∀ (fuel ell : ℕ) (st : DfsState) (avail : Array AvailCand),
      DfsInv ell dNum dDen C st →
      AvailInv ell C avail →
      searchEqTail fuel ell sh st avail = true →
      CellCapGoal v h maxg := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hret; cases hret
  | succ fuel' ih =>
    intro ell st avail hst hav hret
    by_contra hno
    have hdet_ge := det_ge_gMin_of_not_cellCapGoal C hno
    let rem := r - ell
    let m := avail.size
    obtain ⟨idx, hidx_lt, hidx_br, hidx_mono, hidx_tail, hrem_le⟩ := avail_locate_canonical hav
    unfold searchEqTail at hret
    dsimp only [Id.run, pure, bind] at hret
    rw [hsh.hsh_r, hsh.hsh_a] at hret
    have hm_not_lt : ¬ (avail.size < r - ell) := by omega
    simp only [hm_not_lt, ↓reduceIte] at hret
    have hw_eq : sh.profile[ell]! = l1Weight (h ⟨ell, hav.hellr⟩) := hsh.hsh_prof ell hav.hellr
    -- Case 1: `rem = 1` (final row `ell + 1 = r`)
    by_cases hrem1 : (r - ell == 1) = true
    · simp only [hrem1, ↓reduceIte] at hret
      have hrem1' : rem = 1 := by have := beq_iff_eq.mp hrem1; omega
      have hell_r1 : ell + 1 = r := by omega
      let i0 := idx ⟨0, by omega⟩
      have hi0_lt : i0 < avail.size := hidx_lt ⟨0, by omega⟩
      have hi0_br : (avail[i0]'hi0_lt).br = C.brows ⟨ell, hav.hellr⟩ := by
        simpa [i0] using hidx_br ⟨0, by omega⟩
      let item0 := avail[i0]'hi0_lt
      -- `item0.rVal` is the exact full Gram determinant `det(G(C.brows))`!
      have hitem0_det : (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det = (item0.rVal.toInt : ℝ) := by
        have hrsp := (hav.hrVal_spec i0 hi0_lt).1
        have hsnoc := gramMat_snoc_det_eq hst.hbareiss.hli (vecR ((C.brows ⟨ell, hav.hellr⟩).vecFin a))
        have hfeq : (fun k : Fin r => vecR ((C.brows k).vecFin a)) =
            (Fin.snoc (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
              (vecR ((C.brows ⟨ell, hav.hellr⟩).vecFin a))) ∘ Fin.cast hell_r1.symm := by
          funext k
          by_cases hk : k.1 < ell
          · have hc : Fin.cast hell_r1.symm k = Fin.castSucc ⟨k.1, hk⟩ := Fin.ext rfl
            simp only [Function.comp_apply, hc, Fin.snoc_castSucc]
          · have hc : Fin.cast hell_r1.symm k = Fin.last ell := Fin.ext (by simp; omega)
            simp only [Function.comp_apply, hc, Fin.snoc_last]
            have hk_eq : k.1 = ell := by have := k.2; omega
            have hke : k = ⟨ell, hav.hellr⟩ := Fin.ext hk_eq
            rw [hke]
        have hgm : (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det =
            (gramMat (Fin.snoc (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
              (vecR ((C.brows ⟨ell, hav.hellr⟩).vecFin a)))).det := by
          rw [hfeq]
          have hsub : gramMat ((Fin.snoc (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
                (vecR ((C.brows ⟨ell, hav.hellr⟩).vecFin a))) ∘ Fin.cast hell_r1.symm) =
              (gramMat (Fin.snoc (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
                (vecR ((C.brows ⟨ell, hav.hellr⟩).vecFin a)))).submatrix (Fin.cast hell_r1.symm) (Fin.cast hell_r1.symm) := by
            ext i j; rfl
          rw [hsub]
          exact Matrix.det_submatrix_equiv_self (finCongr hell_r1.symm) _
        rw [hgm, hsnoc, ← hi0_br]; exact hrsp.symm
      have hitem0_ge : sh.gMinI64 ≤ item0.rVal := by
        rw [Int64.le_iff_toInt_le, hsh.hsh_gMinI64]
        have : ((maxg + 1 : ℕ) : ℝ) ≤ (item0.rVal.toInt : ℝ) := by rw [← hitem0_det]; exact hdet_ge
        exact_mod_cast this
      have hitem0_pos : 0 < item0.rVal.toInt := by
        have := Int64.le_iff_toInt_le.mp hitem0_ge; rw [hsh.hsh_gMinI64] at this; omega
      -- Step through the `for item in avail` loop using `forIn_array_early_visit`!
      let P_brows (brows : Array BitRow) : Prop :=
        brows.size = r ∧ ∀ k : Fin ell, brows[k.1]! = C.brows ⟨k.1, by omega⟩
      have hP0 : P_brows st.brows := ⟨hst.hbrows_sz, hst.hbrows_eq⟩
      let step1 (item : AvailCand) (brows : Array BitRow) : ForInStep (Option Bool × Array BitRow) :=
        if item.rVal ≥ sh.gMinI64 then
          if (!decide (st.blocks.size > 0) || blocksOk st.blocks item.br) = true then
            if f2CandRieszOk item.br.supp ell sh.profile[ell]! r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs = true then
              let brows' := brows.set! ell item.br
              if (!evalLeaf sh brows' item.rVal) = true then ForInStep.done (some false, brows')
              else ForInStep.yield (none, brows')
            else ForInStep.yield (none, brows)
          else ForInStep.yield (none, brows)
        else ForInStep.yield (none, brows)
      have hloop_ne : (forIn (m := Id) avail ((none : Option Bool), st.brows) fun item p => step1 item p.2).1 ≠ some false := by
        intro hbad
        have hstep_eq : (forIn (m := Id) avail ((none : Option Bool), st.brows) fun item p => step1 item p.2) =
            (forIn (m := Id) avail ((none : Option Bool), st.brows) fun item __s =>
              if item.rVal ≥ sh.gMinI64 then
                if (!decide (st.blocks.size > 0) || blocksOk st.blocks item.br) = true then
                  if f2CandRieszOk item.br.supp ell sh.profile[ell]! r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs = true then
                    if (!evalLeaf sh (__s.2.set! ell item.br) item.rVal) = true then ForInStep.done (some false, __s.2.set! ell item.br)
                    else ForInStep.yield (none, __s.2.set! ell item.br)
                  else ForInStep.yield (none, __s.2)
                else ForInStep.yield (none, __s.2)
              else ForInStep.yield (none, __s.2)) := by
          apply congrArg (fun g => forIn (m := Id) avail ((none : Option Bool), st.brows) g)
          funext item p; dsimp only [step1]
        rw [← hstep_eq, hbad] at hret; cases hret
      obtain ⟨brows0, hPb0, hnot_done⟩ := forIn_array_early_visit avail hi0_lt st.brows P_brows hP0 step1
        (fun item brows hP => by
          dsimp only [step1]
          by_cases h1 : item.rVal ≥ sh.gMinI64
          · simp only [h1, ↓reduceIte]
            by_cases h2 : (!decide (st.blocks.size > 0) || blocksOk st.blocks item.br) = true
            · simp only [h2, ↓reduceIte]
              by_cases h3 : f2CandRieszOk item.br.supp ell sh.profile[ell]! r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs = true
              · simp only [h3, ↓reduceIte]
                by_cases h4 : (!evalLeaf sh (brows.set! ell item.br) item.rVal) = true
                · simp only [h4, ↓reduceIte]; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
                · simp only [h4]
                  refine ⟨fun o s' h => ?_, fun _ _ h => by cases h⟩
                  cases h; refine ⟨rfl, by simp [hP.1], fun k => ?_⟩
                  rw [array_getElem!_set!_of_ne _ _ _ _ (by omega)]; exact hP.2 k
              · simp only [h3]; exact ⟨(fun _ _ h => by cases h; exact ⟨rfl, hP⟩), (fun _ _ h => by cases h)⟩
            · simp only [h2]; exact ⟨(fun _ _ h => by cases h; exact ⟨rfl, hP⟩), (fun _ _ h => by cases h)⟩
          · simp only [h1, ↓reduceIte]; exact ⟨(fun _ _ h => by cases h; exact ⟨rfl, hP⟩), (fun _ _ h => by cases h)⟩) hloop_ne
      have hblk_ok : blocksOk st.blocks item0.br = true := by
        rw [hi0_br]; exact blocksOk_necessary C hav.hell2 hav.hellr (by simpa [hst.huCurr_eq] using hst.hblocks hav.hellr)
      have hf2_ok : f2CandRieszOk item0.br.supp ell sh.profile[ell]! r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs = true := by
        rw [hi0_br, hw_eq]
        exact f2CandRieszOk_necessary hv_pos hv_inj C hsh.hr1 hsh.hr7 hsh.hra hsh.ha20 hav.hellr
          hsh.hdNum_le hsh.hdDen_pos hsh.hdDen_le hsh.hδ sh.profile sh.binomA sh.fInt sh.rieszRhs
          hsh.hsh_prof_sz hsh.hsh_prof hsh.hsh_binomA hsh.hsh_fInt hsh.hsh_rieszRhs hst.hf2
      have heval_t : evalLeaf sh (brows0.set! ell item0.br) item0.rVal = true := by
        by_contra hf
        have hbf : evalLeaf sh (brows0.set! ell item0.br) item0.rVal = false := Bool.eq_false_iff.mpr hf
        have hge0 : item0.rVal ≥ sh.gMinI64 := hitem0_ge
        dsimp only [item0] at hge0 hblk_ok hf2_ok hbf
        apply hnot_done (brows0.set! ell item0.br)
        dsimp only [step1]
        simp only [hge0, ↓reduceIte, hblk_ok, Bool.or_true, hf2_ok, hbf, Bool.not_false]; rfl
      have hbrows_all : ∀ k : Fin r, (brows0.set! ell item0.br)[k.1]! = C.brows k := fun k => by
        by_cases hk : k.1 < ell
        · rw [array_getElem!_set!_of_ne _ _ _ _ (by omega)]; exact hPb0.2 ⟨k.1, hk⟩
        · have hke : k.1 = ell := by omega
          rw [hke, array_getElem!_set!_self _ _ _ (by rw [hPb0.1]; omega)]
          exact hi0_br.trans (congrArg C.brows (Fin.ext hke.symm))
      exact hno (evalLeaf_sound hsh.hn hsh.hr1 hsh.hr7 hsh.hra hsh.ha20 hv_pos hv_inj hce C
        hsh.hsh_r hsh.hsh_a hsh.hsh_gMin hsh.hsh_gMinI64 (fun k => hsh.hsh_prof k.1 k.2)
        (fun _ _ => by rw [hsh.hsh_dNum, hsh.hsh_dDen]; exact hsh.hδ)
        hsh.hsh_certs hsh.hcerts_ok (by simp [hPb0.1]) hbrows_all hitem0_pos hitem0_det heval_t)
    -- Case 2: `rem ≥ 2` (`need = rem - 1 ≥ 1`)
    simp only [hrem1, Bool.false_eq_true, ↓reduceIte] at hret
    have hrem2 : 2 ≤ rem := by have := hav.hellr; have : r - ell ≠ 1 := fun h => hrem1 (beq_iff_eq.mpr h); omega
    set need := rem - 1
    have hneed1 : 1 ≤ need := by omega
    set dCurr := st.dPrev[ell]!
    set dCurrNat := dCurr.toInt.toNat
    have hdCurr_spec := hst.hbareiss.hd_spec ⟨ell, Nat.lt_succ_self ell⟩
    have hdCurr_pos : 1 ≤ dCurr.toInt := hdCurr_spec.2.1
    have hdCurr_eqR : (dCurrNat : ℝ) = prefixDet (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) ell le_rfl := by
      rw [← hdCurr_spec.1]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ dCurr.toInt)
    set dPowRemM1 := powNat dCurrNat (rem - 1)
    set dPowNeedM1 := powNat dCurrNat (need - 1)
    have hdPowRem : dPowRemM1 = dCurrNat ^ (rem - 1) := powNat_eq _ _
    have hdPowNeed : dPowNeedM1 = dCurrNat ^ (need - 1) := powNat_eq _ _
    set rhsRem := sh.gMin * dPowRemM1
    -- Characterize suffix top-`need` arrays `(sufNeed, sufNeedM1)` via `forIn_range_foldl` + `TopKInv`!
    let stepSuf (st3 : Array Nat × Array Nat × Array Int64) (idxRev : ℕ) : Array Nat × Array Nat × Array Int64 :=
      let i := m - 1 - idxRev
      let pm1 := prodTopNat st3.2.2 (need - 1)
      let pn := pm1 * (if st3.2.2[need - 1]! <= 0 then 0 else st3.2.2[need - 1]!.toInt.toNat)
      (st3.1.set! i pn, st3.2.1.set! i pm1, insertTopK st3.2.2 need avail[i]!.rVal)
    let sufInit : Array Nat × Array Nat × Array Int64 :=
      (Array.replicate m 0, Array.replicate m 1, Array.replicate need (0 : Int64))
    let sufRes := (List.range m).foldl stepSuf sufInit
    have hsuf_loop_eq : (Id.run (forIn [0 : m] sufInit fun idxRev p => pure (ForInStep.yield (stepSuf p idxRev)))) = sufRes := by
      have h1 := forIn_range_foldl 0 m sufInit (fun idxRev p => stepSuf p idxRev)
      simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1; exact h1
    have hsuf_inv : ∀ k ≤ m,
        let r := (List.range k).foldl stepSuf sufInit
        let xs : List Int64 := (List.range k).map fun t => avail[m - 1 - t]!.rVal
        r.1.size = m ∧ r.2.1.size = m ∧ TopKInv need xs r.2.2 ∧
        ∀ t < k,
          let xsT : List Int64 := (List.range t).map fun u => avail[m - 1 - u]!.rVal
          (∀ S : Finset (Fin xsT.length), S.card = need →
            ∏ q ∈ S, (xsT[q.1]'q.2).toInt.toNat ≤ r.1[m - 1 - t]!) ∧
          (∀ S : Finset (Fin xsT.length), S.card = need - 1 →
            ∏ q ∈ S, (xsT[q.1]'q.2).toInt.toNat ≤ r.2.1[m - 1 - t]!) := by
      intro k; induction k with
      | zero => intro _; exact ⟨by simp [sufInit], by simp [sufInit], topKInv_nil need, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
      | succ k ihk =>
        intro hk
        obtain ⟨hs1, hs2, htop, hprev⟩ := ihk (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set prev := (List.range k).foldl stepSuf sufInit
        have hxs_succ : ((List.range (k + 1)).map fun t => avail[m - 1 - t]!.rVal) =
            ((List.range k).map fun t => avail[m - 1 - t]!.rVal) ++ [avail[m - 1 - k]!.rVal] := by
          rw [List.range_succ, List.map_append]; rfl
        have hrVal_nn_k : 0 ≤ (avail[m - 1 - k]!.rVal).toInt := by
          rw [getElem!_pos avail (m - 1 - k) (by omega)]; exact (hav.hrVal_spec (m - 1 - k) (by omega)).2
        have htop' : TopKInv need ((List.range (k + 1)).map fun t => avail[m - 1 - t]!.rVal)
            (insertTopK prev.2.2 need avail[m - 1 - k]!.rVal) := by
          rw [hxs_succ]; exact topKInv_insert htop _ hrVal_nn_k
        refine ⟨by simp [stepSuf, hs1], by simp [stepSuf, hs2], ?_, fun t ht => ?_⟩
        · dsimp only [stepSuf]; rw [List.map_append]; exact topKInv_insert htop _ hrVal_nn_k
        by_cases htk : t < k
        · have hne : m - 1 - k ≠ m - 1 - t := by omega
          dsimp only [stepSuf]
          rw [array_getElem!_set!_of_ne _ _ _ _ hne, array_getElem!_set!_of_ne _ _ _ _ hne]
          exact hprev t htk
        · have hte : t = k := by omega
          rw [hte]
          dsimp only [stepSuf]
          have hlt_i : m - 1 - k < m := by omega
          rw [array_getElem!_set!_self _ _ _ (by rw [hs1]; exact hlt_i),
            array_getElem!_set!_self _ _ _ (by rw [hs2]; exact hlt_i)]
          have hpm1 : prodTopNat prev.2.2 (need - 1) = ∏ j : Fin (need - 1), (prev.2.2[j.1]!).toInt.toNat :=
            prodTopNat_eq prev.2.2 (need - 1) (fun i hi => htop.hnn i (by omega))
          have hlast_eq : (if prev.2.2[need - 1]! ≤ 0 then 0 else (prev.2.2[need - 1]!).toInt.toNat) =
              (prev.2.2[need - 1]!).toInt.toNat := by
            have hnn_l := htop.hnn (need - 1) (by omega)
            split_ifs with hle
            · have hleZ : (prev.2.2[need - 1]!).toInt ≤ 0 := Int64.le_iff_toInt_le.mp hle
              have : (prev.2.2[need - 1]!).toInt = 0 := by omega
              rw [this]; rfl
            · rfl
          have hpn : prodTopNat prev.2.2 (need - 1) *
              (if prev.2.2[need - 1]! ≤ 0 then 0 else (prev.2.2[need - 1]!).toInt.toNat) =
              ∏ j : Fin need, (prev.2.2[j.1]!).toInt.toNat := by
            rw [hpm1, hlast_eq]
            have hneed_eq : need = (need - 1) + 1 := by omega
            have hprod_split : (∏ j : Fin need, (prev.2.2[j.1]!).toInt.toNat) =
                (∏ j : Fin (need - 1), (prev.2.2[j.1]!).toInt.toNat) * (prev.2.2[need - 1]!).toInt.toNat := by
              have h1 := Fin.prod_univ_castSucc (n := need - 1) (f := fun j : Fin ((need - 1) + 1) => (prev.2.2[j.1]!).toInt.toNat)
              simp only [Fin.val_castSucc, Fin.val_last] at h1
              rw [← h1]
              refine Finset.prod_bij (fun j _ => (⟨j.1, by omega⟩ : Fin ((need - 1) + 1)))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
            exact hprod_split.symm
          have hxs_nn : ∀ q : Fin ((List.range k).map fun u => avail[m - 1 - u]!.rVal).length,
              0 ≤ (((List.range k).map fun u => avail[m - 1 - u]!.rVal)[q.1]'q.2).toInt := fun q => by
            simp only [List.getElem_map, List.getElem_range]
            have hqlt : q.1 < k := by simpa using q.2
            rw [getElem!_pos avail (m - 1 - q.1) (by omega)]
            exact (hav.hrVal_spec (m - 1 - q.1) (by omega)).2
          exact ⟨fun S hS => by rw [hpn]; exact htop.hbound need le_rfl S hS (fun q _ => hxs_nn q),
                 fun S hS => by rw [hpm1]; exact htop.hbound (need - 1) (by omega) S hS (fun q _ => hxs_nn q)⟩
    obtain ⟨_, _, _, hsuf_bd⟩ := hsuf_inv m le_rfl
    -- Now visit `i0 = idx 0 < maxI = m - need` in the outer `for i in [0 : maxI]` loop!
    let i0 := idx ⟨0, by omega⟩
    have hi0_lt_maxI : i0 < m - need := by
      have htl := hidx_tail ⟨0, by omega⟩; dsimp only [i0, m, need, rem] at htl ⊢; omega
    have hi0_lt : i0 < avail.size := hidx_lt ⟨0, by omega⟩
    have hi0_br : (avail[i0]'hi0_lt).br = C.brows ⟨ell, hav.hellr⟩ := by
      simpa [i0] using hidx_br ⟨0, by omega⟩
    let item0 := avail[i0]'hi0_lt
    -- Bound the product of the `need` suffix canonical `rVal`s by `sufRes.1[i0]!` and any `need - 1` of them by `sufRes.2.1[i0]!`!
    have ht0_lt : m - 1 - i0 < m := by omega
    have hm_t0 : m - 1 - (m - 1 - i0) = i0 := by omega
    obtain ⟨hbd_need, hbd_needM1⟩ := hsuf_bd (m - 1 - i0) ht0_lt
    rw [hm_t0] at hbd_need hbd_needM1
    set xs0 : List Int64 := (List.range (m - 1 - i0)).map fun u => avail[m - 1 - u]!.rVal
    let mapK (k : Fin need) : Fin xs0.length :=
      ⟨m - 1 - idx ⟨k.1 + 1, by have := k.2; omega⟩, by
        have hlt := hidx_lt ⟨k.1 + 1, by have := k.2; omega⟩
        have hgt := hidx_mono ⟨0, by omega⟩ ⟨k.1 + 1, by have := k.2; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        simp only [xs0, List.length_map, List.length_range]; dsimp only [i0, m] at hlt hgt ⊢; omega⟩
    have hmapK_inj : Function.Injective mapK := fun k1 k2 heq => by
      have h1 := congrArg Fin.val heq; dsimp only [mapK] at h1
      have hlt1 := hidx_lt ⟨k1.1 + 1, by have := k1.2; omega⟩
      have hlt2 := hidx_lt ⟨k2.1 + 1, by have := k2.2; omega⟩
      have heq_idx : idx ⟨k1.1 + 1, by have := k1.2; omega⟩ = idx ⟨k2.1 + 1, by have := k2.2; omega⟩ := by
        dsimp only [m] at h1; omega
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hidx_mono ⟨k1.1 + 1, by have := k1.2; omega⟩ ⟨k2.1 + 1, by have := k2.2; omega⟩ (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hlt 1)); omega
      · have := hidx_mono ⟨k2.1 + 1, by have := k2.2; omega⟩ ⟨k1.1 + 1, by have := k1.2; omega⟩ (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hgt 1)); omega
    have hxs0_mapK : ∀ k : Fin need, xs0[(mapK k).1]'(mapK k).2 = (avail[idx ⟨k.1 + 1, by have := k.2; omega⟩]'(hidx_lt ⟨k.1 + 1, by have := k.2; omega⟩)).rVal := fun k => by
      dsimp only [xs0, mapK]; simp only [List.getElem_map, List.getElem_range]
      have hlt := hidx_lt ⟨k.1 + 1, by have := k.2; omega⟩
      have heq : m - 1 - (m - 1 - idx ⟨k.1 + 1, by have := k.2; omega⟩) = idx ⟨k.1 + 1, by have := k.2; omega⟩ := by dsimp only [m]; omega
      rw [heq, getElem!_pos avail _ hlt]
    have hprod_need_le : ∏ k : Fin need, ((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat ≤ sufRes.1[i0]! := by
      let S : Finset (Fin xs0.length) := Finset.univ.image mapK
      have hSc : S.card = need := by rw [Finset.card_image_of_injective _ hmapK_inj, Finset.card_fin]
      have hS_eq : ∏ q ∈ S, (xs0[q.1]'q.2).toInt.toNat =
          ∏ k : Fin need, ((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat := by
        dsimp only [S]; rw [Finset.prod_image (fun _ _ _ _ h => hmapK_inj h)]
        refine Finset.prod_congr rfl fun k _ => by rw [hxs0_mapK k]
      rw [← hS_eq]; exact hbd_need S hSc
    have hprod_needM1_le : ∀ k0 : Fin need,
        ∏ k ∈ Finset.univ.erase k0, ((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat ≤ sufRes.2.1[i0]! := fun k0 => by
      let S : Finset (Fin xs0.length) := (Finset.univ.erase k0).image mapK
      have hSc : S.card = need - 1 := by
        rw [Finset.card_image_of_injective _ hmapK_inj, Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_fin]
      have hS_eq : ∏ q ∈ S, (xs0[q.1]'q.2).toInt.toNat =
          ∏ k ∈ Finset.univ.erase k0, ((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat := by
        dsimp only [S]; rw [Finset.prod_image (fun _ _ _ _ h => hmapK_inj h)]
        refine Finset.prod_congr rfl fun k _ => by rw [hxs0_mapK k]
      rw [← hS_eq]; exact hbd_needM1 S hSc
    -- Hadamard inequality at `i0` via `gramMat_det_mul_pow_le_prod_rVal`!
    have hitem0_prod_ge : rhsRem ≤ item0.rVal.toInt.toNat * sufRes.1[i0]! ∧ 0 < item0.rVal.toInt := by
      have hhad := gramMat_det_mul_pow_le_prod_rVal (ell := ell) hav.hellr C.hliR
      have hLHS : ((rhsRem : ℕ) : ℝ) ≤
          prefixDet (fun k : Fin r => vecR ((C.brows k).vecFin a)) ell (by omega) ^ (rem - 1) *
            (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det := by
        dsimp only [rhsRem]; rw [hsh.hsh_gMin, hdPowRem]
        have hpd_eq : prefixDet (fun k : Fin r => vecR ((C.brows k).vecFin a)) ell (by omega) = (dCurrNat : ℝ) := by
          rw [hdCurr_eqR]; rfl
        rw [hpd_eq]
        have hmul := mul_le_mul_of_nonneg_left hdet_ge (by positivity : (0 : ℝ) ≤ (dCurrNat : ℝ) ^ (rem - 1))
        push_cast at hmul ⊢; linarith
      have hRHS : (∏ k : Fin rem,
            (prefixDet (fun j : Fin r => vecR ((C.brows j).vecFin a)) ell (by omega) *
              normSq (orthProj (fun j : Fin ell => vecR ((C.brows ⟨j.1, by omega⟩).vecFin a))
                (vecR ((C.brows ⟨ell + k.1, by omega⟩).vecFin a))))) =
          (item0.rVal.toInt.toNat : ℝ) *
            ((∏ k : Fin need, ((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat : ℕ) : ℝ) := by
        have hcast : (∏ k : Fin rem,
            (prefixDet (fun j : Fin r => vecR ((C.brows j).vecFin a)) ell (by omega) *
              normSq (orthProj (fun j : Fin ell => vecR ((C.brows ⟨j.1, by omega⟩).vecFin a))
                (vecR ((C.brows ⟨ell + k.1, by omega⟩).vecFin a))))) =
            (∏ k : Fin (need + 1),
              (prefixDet (fun j : Fin r => vecR ((C.brows j).vecFin a)) ell (by omega) *
                normSq (orthProj (fun j : Fin ell => vecR ((C.brows ⟨j.1, by omega⟩).vecFin a))
                  (vecR ((C.brows ⟨ell + k.1, by omega⟩).vecFin a))))) :=
          Finset.prod_bij (fun k _ => (⟨k.1, by omega⟩ : Fin (need + 1))) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hcast, Fin.prod_univ_succ]
        congr 1
        · have hsp0 := hav.hrVal_spec i0 hi0_lt
          have hnn0 : (item0.rVal.toInt.toNat : ℝ) = (item0.rVal.toInt : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsp0.2
          rw [hnn0]; change _ = (item0.rVal.toInt : ℝ)
          dsimp only [item0]; rw [hsp0.1, hi0_br]; rfl
        · push_cast; refine Finset.prod_congr rfl fun k _ => ?_
          have hspk := hav.hrVal_spec (idx ⟨k.1 + 1, by omega⟩) (hidx_lt ⟨k.1 + 1, by omega⟩)
          have hnnk : (((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat : ℝ) =
              (((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hspk.2
          rw [hnnk, hspk.1, hidx_br ⟨k.1 + 1, by omega⟩]; rfl
      have hle_R : ((rhsRem : ℕ) : ℝ) ≤ (item0.rVal.toInt.toNat : ℝ) *
          ((∏ k : Fin need, ((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat : ℕ) : ℝ) := by
        rw [← hRHS]; exact le_trans hLHS hhad
      have hle_nat : rhsRem ≤ item0.rVal.toInt.toNat *
          ∏ k : Fin need, ((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat := by
        have hle_R' : ((rhsRem : ℕ) : ℝ) ≤ ((item0.rVal.toInt.toNat * ∏ k : Fin need, ((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat : ℕ) : ℝ) := by
          conv_rhs => rw [Nat.cast_mul]
          exact hle_R
        exact_mod_cast hle_R'
      have hle_suf := le_trans hle_nat (Nat.mul_le_mul_left _ hprod_need_le)
      have hrhs_pos : 0 < rhsRem := by
        dsimp only [rhsRem]; rw [hsh.hsh_gMin, hdPowRem]
        exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
      have hpos_nat : 0 < item0.rVal.toInt.toNat := by
        by_contra h0; have hz : item0.rVal.toInt.toNat = 0 := by omega
        rw [hz, Nat.zero_mul] at hle_suf; omega
      have hnn0 := (hav.hrVal_spec i0 hi0_lt).2
      exact ⟨hle_suf, by omega⟩
    -- Unpack the outer `for i in [0 : maxI]` loop at `i0` using `forIn_range_early_visit`!
    -- Rewrite the `sufNeed/sufNeedM1/top` loop to `sufRes` inside `hret`:
    have hret_step : ∀ (f : ℕ → Unit → ForInStep (Option Bool × Unit)),
        (match (forIn (m := Id) [0 : m - need] ((none : Option Bool), ()) fun i p => f i p.2).1 with
          | some r => r | none => true) = true →
        (∀ i, i < i0 → (∀ o u, f i () = ForInStep.yield (o, u) → o = none) ∧
                       (∀ o u, f i () = ForInStep.done (o, u) → o = some false)) →
        ∀ u, f i0 () ≠ ForInStep.done (some false, u) := fun f hf hstep => by
      have hne : (forIn (m := Id) [0 : m - need] ((none : Option Bool), ()) fun i p => f i p.2).1 ≠ some false := by
        intro hbad; rw [hbad] at hf; cases hf
      obtain ⟨_, _, hnd⟩ := forIn_range_early_visit 0 (m - need) i0 (Nat.zero_le _) hi0_lt_maxI ()
        (fun _ _ => True) trivial f (fun i _ _ hi _ => ⟨fun o u h => ⟨(hstep i hi).1 o u h, trivial⟩, (hstep i hi).2⟩) hne
      exact hnd
    -- Express the outer loop body `outerBody i` cleanly!
    let outerBody (i : ℕ) (_ : Unit) : ForInStep (Option Bool × Unit) :=
      let item := avail[i]!
      let spNeed := sufRes.1[i]!
      let spNeedM1 := sufRes.2.1[i]!
      if (item.rVal <= 0 || item.rVal.toInt.toNat * spNeed < rhsRem) = true then ForInStep.yield (none, ())
      else if (st.blocks.size > 0 && !blocksOk st.blocks item.br) = true then ForInStep.yield (none, ())
      else
        match pushOrthRow item.br ell a st.dPrev st.uRows with
        | none => ForInStep.done (some false, ())
        | some (dNew, uNew) =>
          if dNew.toInt.toNat * spNeed < rhsRem then ForInStep.yield (none, ())
          else
            match f2PushAndCheck item.br.supp ell sh.profile[ell]! r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs with
            | none => ForInStep.yield (none, ())
            | some f2New =>
              let browsNew := st.brows.set! ell item.br
              let remCands := m - 1 - i
              if (decide (ell < r - 1) && decide (remCands > 192)) = true then
                if (!checkTernarySpanFast browsNew sh.profile (ell + 1) a false sh.dNum sh.dDen) = true then
                  ForInStep.yield (none, ())
                else
                  let include3 := need == 1 || remCands <= 128
                  let newPairs := buildNewPairs23 st.brows ell item.br include3
                  let dNewNat := dNew.toInt.toNat
                  let maxRNew := dNewNat * sh.profile[ell]!
                  let rhsNextSingle := sh.gMin * dPowNeedM1
                  let nextRThreshNat :=
                    if spNeedM1 == 0 then maxRNew + 1
                    else min ((rhsNextSingle + spNeedM1 - 1) / spNeedM1) (maxRNew + 1)
                  if nextRThreshNat > maxRNew then ForInStep.yield (none, ())
                  else
                    let nextRThresh : Int64 := Int64.ofNat nextRThreshNat
                    let rhsNextGroup := sh.gMin * powNat dNewNat (need - 1)
                    let checkF2Next := f2New.exact && (ell + 1) < MAX_F2_RANK
                    let resNext := Id.run (forIn [i + 1 : m] (Array.mkEmpty remCands, Array.replicate need (0 : Int64)) fun j p =>
                      let c := avail[j]!
                      let proj := c.br.dotInt64 uNew 0
                      let rNew := (dNew * c.rVal - proj * proj) / dCurr
                      if (rNew >= nextRThresh && rNew > 0) = true then
                        if c.br.pairOk item.br = true then
                          if allPairOkOddMin newPairs c.br (UInt32.ofNat sh.profile[ell]!) = true then
                            if (!checkF2Next || f2CandRieszOk c.br.supp (ell + 1) sh.profile[ell]! r a f2New sh.profile sh.binomA sh.fInt sh.rieszRhs) = true then
                              pure (ForInStep.yield (p.1.push { br := c.br, rVal := rNew }, insertTopK p.2 need rNew))
                            else pure (ForInStep.yield (p.1, p.2))
                          else pure (ForInStep.yield (p.1, p.2))
                        else pure (ForInStep.yield (p.1, p.2))
                      else pure (ForInStep.yield (p.1, p.2)))
                    if resNext.1.size < need then ForInStep.yield (none, ())
                    else if prodTopNat resNext.2 need < rhsNextGroup then ForInStep.yield (none, ())
                    else if (decide (ell < r - 1) && decide (remCands <= 192)) = true then
                      if (!checkTernarySpanFast browsNew sh.profile (ell + 1) a false sh.dNum sh.dDen) = true then
                        ForInStep.yield (none, ())
                      else
                        let blocksNew := if st.blocks.size > 0 then refineBlocks st.blocks item.br a 0 else st.blocks
                        let dPrevNew := st.dPrev.set! (ell + 1) dNew
                        let uRowsNew := Id.run (forIn [0 : a] st.uRows fun c arr => pure (ForInStep.yield (arr.set! (ell * a + c) uNew[c]!)))
                        let stNew : DfsState := {
                          brows := browsNew, kNews := st.kNews.set! ell 0, uCurr := a,
                          dPrev := dPrevNew, uRows := uRowsNew, blocks := blocksNew, f2 := f2New
                        }
                        if (!searchEqTail fuel' (ell + 1) sh stNew resNext.1) = true then ForInStep.done (some false, ())
                        else ForInStep.yield (none, ())
                    else
                      let blocksNew := if st.blocks.size > 0 then refineBlocks st.blocks item.br a 0 else st.blocks
                      let dPrevNew := st.dPrev.set! (ell + 1) dNew
                      let uRowsNew := Id.run (forIn [0 : a] st.uRows fun c arr => pure (ForInStep.yield (arr.set! (ell * a + c) uNew[c]!)))
                      let stNew : DfsState := {
                        brows := browsNew, kNews := st.kNews.set! ell 0, uCurr := a,
                        dPrev := dPrevNew, uRows := uRowsNew, blocks := blocksNew, f2 := f2New
                      }
                      if (!searchEqTail fuel' (ell + 1) sh stNew resNext.1) = true then ForInStep.done (some false, ())
                      else ForInStep.yield (none, ())
              else
                let include3 := need == 1 || remCands <= 128
                let newPairs := buildNewPairs23 st.brows ell item.br include3
                let dNewNat := dNew.toInt.toNat
                let maxRNew := dNewNat * sh.profile[ell]!
                let rhsNextSingle := sh.gMin * dPowNeedM1
                let nextRThreshNat :=
                  if spNeedM1 == 0 then maxRNew + 1
                  else min ((rhsNextSingle + spNeedM1 - 1) / spNeedM1) (maxRNew + 1)
                if nextRThreshNat > maxRNew then ForInStep.yield (none, ())
                else
                  let nextRThresh : Int64 := Int64.ofNat nextRThreshNat
                  let rhsNextGroup := sh.gMin * powNat dNewNat (need - 1)
                  let checkF2Next := f2New.exact && (ell + 1) < MAX_F2_RANK
                  let resNext := Id.run (forIn [i + 1 : m] (Array.mkEmpty remCands, Array.replicate need (0 : Int64)) fun j p =>
                    let c := avail[j]!
                    let proj := c.br.dotInt64 uNew 0
                    let rNew := (dNew * c.rVal - proj * proj) / dCurr
                    if (rNew >= nextRThresh && rNew > 0) = true then
                      if c.br.pairOk item.br = true then
                        if allPairOkOddMin newPairs c.br (UInt32.ofNat sh.profile[ell]!) = true then
                          if (!checkF2Next || f2CandRieszOk c.br.supp (ell + 1) sh.profile[ell]! r a f2New sh.profile sh.binomA sh.fInt sh.rieszRhs) = true then
                            pure (ForInStep.yield (p.1.push { br := c.br, rVal := rNew }, insertTopK p.2 need rNew))
                          else pure (ForInStep.yield (p.1, p.2))
                        else pure (ForInStep.yield (p.1, p.2))
                      else pure (ForInStep.yield (p.1, p.2))
                    else pure (ForInStep.yield (p.1, p.2)))
                  if resNext.1.size < need then ForInStep.yield (none, ())
                  else if prodTopNat resNext.2 need < rhsNextGroup then ForInStep.yield (none, ())
                  else if (decide (ell < r - 1) && decide (remCands <= 192)) = true then
                    if (!checkTernarySpanFast browsNew sh.profile (ell + 1) a false sh.dNum sh.dDen) = true then
                      ForInStep.yield (none, ())
                    else
                      let blocksNew := if st.blocks.size > 0 then refineBlocks st.blocks item.br a 0 else st.blocks
                      let dPrevNew := st.dPrev.set! (ell + 1) dNew
                      let uRowsNew := Id.run (forIn [0 : a] st.uRows fun c arr => pure (ForInStep.yield (arr.set! (ell * a + c) uNew[c]!)))
                      let stNew : DfsState := {
                        brows := browsNew, kNews := st.kNews.set! ell 0, uCurr := a,
                        dPrev := dPrevNew, uRows := uRowsNew, blocks := blocksNew, f2 := f2New
                      }
                      if (!searchEqTail fuel' (ell + 1) sh stNew resNext.1) = true then ForInStep.done (some false, ())
                      else ForInStep.yield (none, ())
                  else
                    let blocksNew := if st.blocks.size > 0 then refineBlocks st.blocks item.br a 0 else st.blocks
                    let dPrevNew := st.dPrev.set! (ell + 1) dNew
                    let uRowsNew := Id.run (forIn [0 : a] st.uRows fun c arr => pure (ForInStep.yield (arr.set! (ell * a + c) uNew[c]!)))
                    let stNew : DfsState := {
                      brows := browsNew, kNews := st.kNews.set! ell 0, uCurr := a,
                      dPrev := dPrevNew, uRows := uRowsNew, blocks := blocksNew, f2 := f2New
                    }
                    if (!searchEqTail fuel' (ell + 1) sh stNew resNext.1) = true then ForInStep.done (some false, ())
                    else ForInStep.yield (none, ())
    have houter_match : (match (forIn (m := Id) [0 : m - need] ((none : Option Bool), ()) fun i p => outerBody i p.2).1 with
        | some r => r | none => true) = true := by
      have hsuf_eq : (forIn (m := Id) [0 : m] (Array.replicate m 0, Array.replicate m 1, Array.replicate need (0 : Int64)) fun idxRev p =>
          let i := m - 1 - idxRev
          let pm1 := prodTopNat p.2.2 (need - 1)
          let pn := pm1 * (if p.2.2[need - 1]! <= 0 then 0 else p.2.2[need - 1]!.toInt.toNat)
          ForInStep.yield (p.1.set! i pn, p.2.1.set! i pm1, insertTopK p.2.2 need avail[i]!.rVal)) = sufRes := by
        dsimp only [Id.run, pure] at hsuf_loop_eq; exact hsuf_loop_eq
      have hret_rw := hret
      rw [hsuf_eq] at hret_rw
      have hfor_by : ∀ (f2 : ℕ → Option Bool × Unit → ForInStep (Option Bool × Unit)),
          (∀ i p, outerBody i p.2 = f2 i p) →
          forIn (m := Id) [0 : m - need] ((none : Option Bool), ()) (fun i p => outerBody i p.2) =
          forIn (m := Id) [0 : m - need] ((none : Option Bool), ()) f2 :=
        fun _ hf => by congr 1; funext i p; exact hf i p
      split at hret_rw
      rename_i rb hr
      suffices h1 : (forIn (m := Id) [0 : m - need] ((none : Option Bool), ()) fun i p => outerBody i p.2).1 = some rb by
        rw [h1]; exact hret_rw
      refine Eq.trans ?_ hr; apply congrArg Prod.fst; apply hfor_by; rotate_left
      rename_i hr
      suffices h1 : (forIn (m := Id) [0 : m - need] ((none : Option Bool), ()) fun i p => outerBody i p.2).1 = none by
        rw [h1]
      refine Eq.trans ?_ hr; apply congrArg Prod.fst; apply hfor_by
      all_goals (
        intro i p; dsimp only [outerBody, Id.run, pure]
        by_cases h1 : (avail[i]!.rVal <= 0 || avail[i]!.rVal.toInt.toNat * sufRes.1[i]! < rhsRem) = true
        · simp only [h1, ↓reduceIte]
        simp only [h1]
        by_cases h2 : (st.blocks.size > 0 && !blocksOk st.blocks avail[i]!.br) = true
        · simp only [h2, ↓reduceIte]
        simp only [h2]
        cases pushOrthRow avail[i]!.br ell a st.dPrev st.uRows with
        | none => rfl
        | some du =>
          rcases du with ⟨dNew, uNew⟩; dsimp only
          by_cases h3 : dNew.toInt.toNat * sufRes.1[i]! < rhsRem
          · simp only [h3, ↓reduceIte]
          simp only [h3, ↓reduceIte]
          cases f2PushAndCheck avail[i]!.br.supp ell sh.profile[ell]! r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs with
          | none => rfl
          | some f2New => rfl)
    -- Apply `hret_step` to `outerBody`: every `i < i0` either yields `(none, ())` or exits `done (some false, ())`!
    have hbody_not_false : ∀ u, outerBody i0 () ≠ ForInStep.done (some false, u) :=
      hret_step outerBody houter_match fun i _ => by
        dsimp only [outerBody]
        have hy : (∀ o u, ForInStep.yield ((none : Option Bool), ()) = ForInStep.yield (o, u) → o = none) ∧
                  (∀ o u, ForInStep.yield ((none : Option Bool), ()) = ForInStep.done (o, u) → o = some false) :=
          ⟨(fun _ _ h => by cases h; rfl), (fun _ _ h => by cases h)⟩
        have hd : (∀ o u, ForInStep.done (some false, ()) = ForInStep.yield (o, u) → o = none) ∧
                  (∀ o u, ForInStep.done (some false, ()) = ForInStep.done (o, u) → o = some false) :=
          ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
        have htail_ok : ∀ (c1 c2 c3 c4 c5 : Prop) [Decidable c1] [Decidable c2] [Decidable c3] [Decidable c4] [Decidable c5],
            let v := if c1 then ForInStep.yield ((none : Option Bool), ())
                     else if c2 then ForInStep.yield (none, ())
                     else if c3 then
                       if c4 then ForInStep.yield (none, ())
                       else if c5 then ForInStep.done (some false, ()) else ForInStep.yield (none, ())
                     else if c5 then ForInStep.done (some false, ()) else ForInStep.yield (none, ())
            (∀ o u, v = ForInStep.yield (o, u) → o = none) ∧ (∀ o u, v = ForInStep.done (o, u) → o = some false) := by
          intro c1 c2 c3 c4 c5 _ _ _ _ _
          dsimp only
          by_cases h1 : c1
          · simp only [h1, ↓reduceIte]; exact hy
          simp only [h1, ↓reduceIte]
          by_cases h2 : c2
          · simp only [h2, ↓reduceIte]; exact hy
          simp only [h2, ↓reduceIte]
          by_cases h3 : c3
          · simp only [h3, ↓reduceIte]
            by_cases h4 : c4
            · simp only [h4, ↓reduceIte]; exact hy
            simp only [h4, ↓reduceIte]
            by_cases h5 : c5 <;> simp only [h5, ↓reduceIte]
            · exact hd
            · exact hy
          simp only [h3, ↓reduceIte]
          by_cases h5 : c5 <;> simp only [h5, ↓reduceIte]
          · exact hd
          · exact hy
        by_cases h1 : (avail[i]!.rVal <= 0 || avail[i]!.rVal.toInt.toNat * sufRes.1[i]! < rhsRem) = true
        · simp only [h1, ↓reduceIte]; exact hy
        simp only [h1]
        by_cases h2 : (st.blocks.size > 0 && !blocksOk st.blocks avail[i]!.br) = true
        · simp only [h2, ↓reduceIte]; exact hy
        simp only [h2]
        cases pushOrthRow avail[i]!.br ell a st.dPrev st.uRows with
        | none => exact hd
        | some du =>
          rcases du with ⟨dNew, uNew⟩; dsimp only
          by_cases h3 : dNew.toInt.toNat * sufRes.1[i]! < rhsRem
          · simp only [h3, ↓reduceIte]; exact hy
          simp only [h3, ↓reduceIte]
          cases f2PushAndCheck avail[i]!.br.supp ell sh.profile[ell]! r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs with
          | none => exact hy
          | some f2New =>
            dsimp only
            by_cases h4 : (decide (ell < r - 1) && decide (m - 1 - i > 192)) = true
            · simp only [h4, ↓reduceIte]
              by_cases h5 : (!checkTernarySpanFast (st.brows.set! ell avail[i]!.br) sh.profile (ell + 1) a false sh.dNum sh.dDen) = true
              · simp only [h5, ↓reduceIte]; exact hy
              simp only [h5]
              by_cases h6 : (if sufRes.2.1[i]! == 0 then dNew.toInt.toNat * sh.profile[ell]! + 1 else min ((sh.gMin * dPowNeedM1 + sufRes.2.1[i]! - 1) / sufRes.2.1[i]!) (dNew.toInt.toNat * sh.profile[ell]! + 1)) > dNew.toInt.toNat * sh.profile[ell]!
              · simp only [h6, ↓reduceIte]; exact hy
              simp only [h6, ↓reduceIte]
              exact htail_ok _ _ _ _ _
            · simp only [h4]
              by_cases h6 : (if sufRes.2.1[i]! == 0 then dNew.toInt.toNat * sh.profile[ell]! + 1 else min ((sh.gMin * dPowNeedM1 + sufRes.2.1[i]! - 1) / sufRes.2.1[i]!) (dNew.toInt.toNat * sh.profile[ell]! + 1)) > dNew.toInt.toNat * sh.profile[ell]!
              · simp only [h6, ↓reduceIte]; exact hy
              simp only [h6, ↓reduceIte]
              exact htail_ok _ _ _ _ _
    -- Now evaluate `outerBody i0 ()` step by step!
    have hitem0_eq : avail[i0]! = item0 := getElem!_pos avail i0 hi0_lt
    have hcond1 : (item0.rVal <= 0 || item0.rVal.toInt.toNat * sufRes.1[i0]! < rhsRem) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨fun h => by have := Int64.le_iff_toInt_le.mp h; change item0.rVal.toInt ≤ 0 at this; omega,
             by omega⟩
    have hblk_ok : blocksOk st.blocks item0.br = true := by
      rw [hi0_br]; exact blocksOk_necessary C hav.hell2 hav.hellr (by simpa [hst.huCurr_eq] using hst.hblocks hav.hellr)
    have hcond2 : (st.blocks.size > 0 && !blocksOk st.blocks item0.br) = false := by simp [hblk_ok]
    -- `pushOrthRow` MUST return `some (dNew, uNew)`!
    cases hpush : pushOrthRow item0.br ell a st.dPrev st.uRows with
    | none =>
      exfalso; apply hbody_not_false ()
      dsimp only [outerBody]; rw [hitem0_eq, hcond1, hcond2]; simp [hpush]
    | some du =>
      rcases du with ⟨dNew, uNew⟩
      obtain ⟨hdNew_eq, huNew_sz, huNew_spec, hbareiss_new⟩ :=
        pushOrthRow_spec hst.hbareiss (by rw [hi0_br]; exact (C.hvalid ⟨ell, hav.hellr⟩).1) hpush
          (by rw [hst.hdPrev_sz]; omega) (by rw [hst.huRows_sz]; exact Nat.mul_le_mul_right a (by omega))
      -- `dNew.toInt = item0.rVal.toInt` (both equal `D_ell * ‖(C.brows ell)_⊥‖²`)!
      have hdNew_toInt : dNew.toInt = item0.rVal.toInt := by
        have h1 := (computeR_spec hst.hbareiss (br := item0.br) (by rw [hi0_br]; exact (C.hvalid ⟨ell, hav.hellr⟩).1)).1
        have h2 := (hav.hrVal_spec i0 hi0_lt).1
        have hR : (dNew.toInt : ℝ) = (item0.rVal.toInt : ℝ) := by rw [hdNew_eq, h1, ← h2]
        exact_mod_cast hR
      have hdNew_ge : ¬ (dNew.toInt.toNat * sufRes.1[i0]! < rhsRem) := by
        rw [hdNew_toInt]; omega
      -- `f2PushAndCheck` MUST return `some f2New`!
      obtain ⟨f2New, hf2_push, hf2_inv_new⟩ := f2PushAndCheck_necessary hv_pos hv_inj C hsh.hr1 hsh.hr7 hsh.hra hsh.ha20
        hav.hellr hsh.hdNum_le hsh.hdDen_pos hsh.hdDen_le hsh.hδ sh.profile sh.binomA sh.fInt sh.rieszRhs
        hsh.hsh_prof_sz hsh.hsh_prof hsh.hsh_binomA hsh.hsh_fInt hsh.hsh_rieszRhs hst.hf2
      rw [← hi0_br, ← hw_eq] at hf2_push
      -- `browsNew` matches `C.brows` on `0..ell`, so `checkTernarySpanFast` MUST return `true`!
      let browsNew := st.brows.set! ell item0.br
      have hbrowsNew_eq : ∀ k : Fin (ell + 1), browsNew[k.1]! = C.brows ⟨k.1, by omega⟩ := fun k => by
        by_cases hk : k.1 < ell
        · dsimp only [browsNew]; rw [array_getElem!_set!_of_ne _ _ _ _ (by omega)]; exact hst.hbrows_eq ⟨k.1, hk⟩
        · have hke : k.1 = ell := by have := k.2; omega
          have hceq : (⟨k.1, by omega⟩ : Fin r) = ⟨ell, hav.hellr⟩ := Fin.ext hke
          rw [hceq]; dsimp only [browsNew]
          rw [hke, array_getElem!_set!_self _ ell _ (by rw [hst.hbrows_sz]; exact hav.hellr), hi0_br]
      have hts_ok : checkTernarySpanFast browsNew sh.profile (ell + 1) a false sh.dNum sh.dDen = true :=
        checkTernarySpanFast_necessary hsh.hn hsh.hr7 hsh.hra hsh.ha20 (by omega) (by omega) le_rfl
          hv_pos hv_inj C (fun k c hc => (C.hvalid ⟨k.1, by omega⟩).1.vec_eq_zero_of_ge hc)
          (by simp [browsNew, hst.hbrows_sz]; omega) hbrowsNew_eq
          (fun k => hsh.hsh_prof k.1 (by omega)) false (fun h => Bool.noConfusion h) sh.dNum sh.dDen (fun h => Bool.noConfusion h)
      -- Show `rNew` bounds for every canonical tail row `k0 : Fin need`!
      set dNewNat := dNew.toInt.toNat
      set maxRNew := dNewNat * sh.profile[ell]!
      set rhsNextSingle := sh.gMin * dPowNeedM1
      set spNeedM1 := sufRes.2.1[i0]!
      have hdNew_le_lim : dNew.toInt ≤ GRAM_LIM.toInt := by
        have := hbareiss_new.hd_spec ⟨ell + 1, Nat.lt_succ_self _⟩
        rw [array_getElem!_set!_self _ (ell + 1) _ (by rw [hst.hdPrev_sz]; omega)] at this
        exact this.2.2
      have hmaxRNew_lt : maxRNew < 2 ^ 63 := by
        have hw20 : sh.profile[ell]! ≤ 20 := by rw [hw_eq]; have := (C.hwt_ge3 ⟨ell, hav.hellr⟩).2.1; have := hsh.ha20; omega
        have hlim : GRAM_LIM.toInt = 50000000 := gramLim_toInt
        have hd_ub : dNewNat ≤ 50000000 := by dsimp only [dNewNat]; omega
        have hmul : dNewNat * sh.profile[ell]! ≤ 50000000 * 20 := Nat.mul_le_mul hd_ub hw20
        dsimp only [maxRNew]; omega
      have hsnoc_item0 : Fin.snoc (fun k : Fin ell => (C.brows ⟨k.1, by omega⟩).vecFin a) (item0.br.vecFin a) =
          (fun k : Fin (ell + 1) => (C.brows ⟨k.1, by omega⟩).vecFin a) := by
        funext k
        by_cases hk : k.1 < ell
        · rw [show k = Fin.castSucc ⟨k.1, hk⟩ from Fin.ext rfl, Fin.snoc_castSucc]; rfl
        · have hke : k.1 = ell := by have := k.2; omega
          rw [show k = Fin.last ell from Fin.ext hke, Fin.snoc_last, hi0_br]; rfl
      -- Compute exact `rNew` for each `j ∈ [i0 + 1, m)` via `bareiss_step_rVal`!
      have hstep_rVal : ∀ (j : ℕ) (hj : j < m),
          let c := avail[j]'hj
          let proj := c.br.dotInt64 uNew 0
          let rNew := (dNew * c.rVal - proj * proj) / dCurr
          (rNew.toInt : ℝ) =
            prefixDet (fun k : Fin (ell + 1) => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) (ell + 1) le_rfl *
              normSq (orthProj (fun k : Fin (ell + 1) => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
                (vecR (c.br.vecFin a))) ∧
          0 ≤ rNew.toInt := fun j hj => by
        have hbr := bareiss_step_rVal hst.hbareiss (by rw [hi0_br]; exact (C.hvalid ⟨ell, hav.hellr⟩).1)
          (hav.hvalid j hj) hpush (by rw [hst.hdPrev_sz]; omega)
          (by rw [hst.huRows_sz]; exact Nat.mul_le_mul_right a (by omega))
          (hav.hrVal_spec j hj).1 (hav.hrVal_spec j hj).2
        simpa [hsnoc_item0] using hbr
      -- For every canonical tail row `k0 : Fin need`, `rNew` satisfies `rhsNextSingle ≤ rNew * spNeedM1` and `rNew ≤ maxRNew`!
      have hcanon_rNew_bd : ∀ k0 : Fin need,
          let j := idx ⟨k0.1 + 1, by omega⟩
          let c := avail[j]'(hidx_lt ⟨k0.1 + 1, by omega⟩)
          let rNew := (dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr
          rhsNextSingle ≤ rNew.toInt.toNat * spNeedM1 ∧ rNew.toInt.toNat ≤ maxRNew ∧ 0 < rNew.toInt := by
        intro k0
        let j := idx ⟨k0.1 + 1, by omega⟩
        have hj_lt : j < m := hidx_lt ⟨k0.1 + 1, by omega⟩
        let c := avail[j]'hj_lt
        have hc_br : c.br = C.brows ⟨ell + 1 + k0.1, by omega⟩ := by
          have := hidx_br ⟨k0.1 + 1, by omega⟩; dsimp only [c, j] at *; convert this using 2; exact Fin.ext (by dsimp; omega)
        obtain ⟨hrN_eq, hrN_nn⟩ := hstep_rVal j hj_lt
        have hsing := gramMat_det_mul_pow_le_single_rNew_mul_prod_rVal (ell := ell) (by omega : ell + 1 < r) C.hliR
          ⟨k0.1, by omega⟩
        have hLHS : ((rhsNextSingle : ℕ) : ℝ) ≤
            prefixDet (fun k : Fin r => vecR ((C.brows k).vecFin a)) ell (by omega) ^ (need - 1) *
              (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det := by
          dsimp only [rhsNextSingle]; rw [hsh.hsh_gMin, hdPowNeed]
          have hpd : prefixDet (fun k : Fin r => vecR ((C.brows k).vecFin a)) ell (by omega) = (dCurrNat : ℝ) := by
            rw [hdCurr_eqR]; rfl
          rw [hpd]
          have hmul := mul_le_mul_of_nonneg_left hdet_ge (by positivity : (0 : ℝ) ≤ (dCurrNat : ℝ) ^ (need - 1))
          push_cast at hmul ⊢; linarith
        have hrN_nat_eq : (((dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr).toInt.toNat : ℝ) =
            (((dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr).toInt : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hrN_nn
        have hRHS_eq : (prefixDet (fun k : Fin r => vecR ((C.brows k).vecFin a)) (ell + 1) (by omega) *
              normSq (orthProj (fun k : Fin (ell + 1) => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
                (vecR ((C.brows ⟨ell + 1 + k0.1, by omega⟩).vecFin a)))) *
            (∏ k ∈ Finset.univ.erase (⟨k0.1, by omega⟩ : Fin (r - (ell + 1))),
              (prefixDet (fun k : Fin r => vecR ((C.brows k).vecFin a)) ell (by omega) *
                normSq (orthProj (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
                  (vecR ((C.brows ⟨ell + 1 + k.1, by omega⟩).vecFin a))))) =
            ((((dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr).toInt.toNat : ℕ) : ℝ) *
              ((∏ k ∈ Finset.univ.erase k0, ((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat : ℕ) : ℝ) := by
          congr 1
          · rw [hrN_nat_eq, hrN_eq, hc_br]; rfl
          · push_cast
            refine Finset.prod_bij (fun k _ => (⟨k.1, by omega⟩ : Fin need))
              (fun k hk => by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢; intro h; exact hk (Fin.ext (congrArg Fin.val h)))
              (fun _ _ _ _ h => Fin.ext (congrArg Fin.val h))
              (fun k hk => ⟨⟨k.1, by omega⟩, by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢; intro h; exact hk (Fin.ext (congrArg Fin.val h)), Fin.ext rfl⟩)
              (fun k _ => by
                have hspk := hav.hrVal_spec (idx ⟨k.1 + 1, by omega⟩) (hidx_lt ⟨k.1 + 1, by omega⟩)
                have hnnk : (((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat : ℝ) =
                    (((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt : ℝ) := by
                  exact_mod_cast Int.toNat_of_nonneg hspk.2
                rw [hnnk, hspk.1, hidx_br ⟨k.1 + 1, by omega⟩]
                have hf_eq : (⟨ell + 1 + k.1, by omega⟩ : Fin r) = ⟨ell + (k.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hf_eq]; rfl)
        have hle_nat : rhsNextSingle ≤
            ((dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr).toInt.toNat * spNeedM1 := by
          have h1 : ((rhsNextSingle : ℕ) : ℝ) ≤
              ((((dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr).toInt.toNat *
                ∏ k ∈ Finset.univ.erase k0, ((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat : ℕ) : ℝ) := by
            conv_rhs => rw [Nat.cast_mul]
            rw [← hRHS_eq]; exact le_trans hLHS hsing
          have h2 : rhsNextSingle ≤
              ((dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr).toInt.toNat *
                ∏ k ∈ Finset.univ.erase k0, ((avail[idx ⟨k.1 + 1, by omega⟩]'(hidx_lt ⟨k.1 + 1, by omega⟩)).rVal).toInt.toNat := by
            exact_mod_cast h1
          exact le_trans h2 (Nat.mul_le_mul_left _ (hprod_needM1_le k0))
        have hrhs_pos : 0 < rhsNextSingle := by
          dsimp only [rhsNextSingle]; rw [hsh.hsh_gMin, hdPowNeed]
          exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
        have hrN_pos : 0 < ((dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr).toInt.toNat := by
          by_contra h0
          have hz : ((dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr).toInt.toNat = 0 := by omega
          rw [hz, Nat.zero_mul] at hle_nat; omega
        have hrN_ub : ((dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr).toInt.toNat ≤ maxRNew := by
          have hdNew_eqR : (dNewNat : ℝ) = prefixDet (fun k : Fin (ell + 1) => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) (ell + 1) le_rfl := by
            have := hbareiss_new.hd_spec ⟨ell + 1, Nat.lt_succ_self _⟩
            rw [array_getElem!_set!_self _ (ell + 1) _ (by rw [hst.hdPrev_sz]; omega)] at this
            rw [hsnoc_item0] at this
            rw [← this.1]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ dNew.toInt)
          have hnorm_c : normSq (vecR (c.br.vecFin a)) = (sh.profile[ell]! : ℝ) := by
            rw [hc_br, hw_eq, ← hav.heq_tail (ell + 1 + k0.1) (by omega) (by omega),
              ← (C.hvalid ⟨ell + 1 + k0.1, by omega⟩).2, (C.hvalid ⟨ell + 1 + k0.1, by omega⟩).1.wt_eq_sum_natAbs]
            unfold normSq dotVec vecR BitRow.vecFin; push_cast
            refine Finset.sum_congr rfl fun col _ => ?_
            rcases (C.hvalid ⟨ell + 1 + k0.1, by omega⟩).1.vec_ternary col.1 with hv | hv | hv <;> simp [hv]
          have hleR : (((dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr).toInt.toNat : ℝ) ≤ (maxRNew : ℝ) := by
            rw [hrN_nat_eq, hrN_eq, ← hdNew_eqR]; dsimp only [maxRNew]; push_cast
            rw [← hnorm_c]
            have hli_ell1 : LinearIndependent ℝ (fun k : Fin (ell + 1) => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) := by
              simpa [hsnoc_item0] using hbareiss_new.hli
            exact mul_le_mul_of_nonneg_left (normSq_orthProj_le hli_ell1 _) (by positivity)
          exact_mod_cast hleR
        have hrN_posZ : 0 < ((dNew * c.rVal - (c.br.dotInt64 uNew 0) * (c.br.dotInt64 uNew 0)) / dCurr).toInt := by
          dsimp only [c] at hrN_nn hrN_pos ⊢; omega
        exact ⟨hle_nat, hrN_ub, hrN_posZ⟩
      -- Hence `spNeedM1 ≠ 0` and `nextRThreshNat ≤ maxRNew`!
      obtain ⟨h0_mul, h0_ub, _⟩ := hcanon_rNew_bd ⟨0, hneed1⟩
      have hspM1_pos : 0 < spNeedM1 := by
        by_contra h0; have hz : spNeedM1 = 0 := by omega
        rw [hz, Nat.mul_zero] at h0_mul
        have : 0 < rhsNextSingle := by dsimp only [rhsNextSingle]; rw [hsh.hsh_gMin, hdPowNeed]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
        omega
      let nextRThreshNat := if spNeedM1 == 0 then maxRNew + 1 else min ((rhsNextSingle + spNeedM1 - 1) / spNeedM1) (maxRNew + 1)
      have hceil_le : ∀ k0 : Fin need,
          nextRThreshNat ≤ ((dNew * (avail[idx ⟨k0.1 + 1, by omega⟩]'(hidx_lt ⟨k0.1 + 1, by omega⟩)).rVal -
            ((avail[idx ⟨k0.1 + 1, by omega⟩]'(hidx_lt ⟨k0.1 + 1, by omega⟩)).br.dotInt64 uNew 0) *
            ((avail[idx ⟨k0.1 + 1, by omega⟩]'(hidx_lt ⟨k0.1 + 1, by omega⟩)).br.dotInt64 uNew 0)) / dCurr).toInt.toNat := fun k0 => by
        obtain ⟨hmul, hub, _⟩ := hcanon_rNew_bd k0
        have hc : (rhsNextSingle + spNeedM1 - 1) / spNeedM1 ≤
            ((dNew * (avail[idx ⟨k0.1 + 1, by omega⟩]'(hidx_lt ⟨k0.1 + 1, by omega⟩)).rVal -
              ((avail[idx ⟨k0.1 + 1, by omega⟩]'(hidx_lt ⟨k0.1 + 1, by omega⟩)).br.dotInt64 uNew 0) *
              ((avail[idx ⟨k0.1 + 1, by omega⟩]'(hidx_lt ⟨k0.1 + 1, by omega⟩)).br.dotInt64 uNew 0)) / dCurr).toInt.toNat := by
          rw [Nat.div_le_iff_le_mul_add_pred hspM1_pos, Nat.mul_comm]; omega
        dsimp only [nextRThreshNat]; simp only [show (spNeedM1 == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]
        exact le_trans (Nat.min_le_left _ _) hc
      have hnextThresh_le_max : nextRThreshNat ≤ maxRNew := le_trans (hceil_le ⟨0, hneed1⟩) h0_ub
      -- Analyze the inner loop `for j in [i0 + 1 : m]` via `forIn_range_foldl`!
      let include3 := need == 1 || (m - 1 - i0) <= 128
      let newPairs := buildNewPairs23 st.brows ell item0.br include3
      let nextRThresh : Int64 := Int64.ofNat nextRThreshNat
      let checkF2Next := f2New.exact && (ell + 1) < MAX_F2_RANK
      let stepNext (p : Array AvailCand × Array Int64) (j : ℕ) : Array AvailCand × Array Int64 :=
        let c := avail[j]!
        let proj := c.br.dotInt64 uNew 0
        let rNew := (dNew * c.rVal - proj * proj) / dCurr
        if rNew >= nextRThresh && rNew > 0 then
          if c.br.pairOk item0.br then
            if allPairOkOddMin newPairs c.br (UInt32.ofNat sh.profile[ell]!) then
              if !checkF2Next || f2CandRieszOk c.br.supp (ell + 1) sh.profile[ell]! r a f2New sh.profile sh.binomA sh.fInt sh.rieszRhs then
                (p.1.push { br := c.br, rVal := rNew }, insertTopK p.2 need rNew)
              else p else p else p else p
      let nextRes := ((List.range (m - (i0 + 1))).map (· + (i0 + 1))).foldl stepNext
        (Array.mkEmpty (m - 1 - i0), Array.replicate need (0 : Int64))
      have hnext_loop_eq : (Id.run (forIn [i0 + 1 : m] (Array.mkEmpty (m - 1 - i0), Array.replicate need (0 : Int64)) fun j p =>
          let c := avail[j]!; let proj := c.br.dotInt64 uNew 0; let rNew := (dNew * c.rVal - proj * proj) / dCurr
          if (rNew >= nextRThresh && rNew > 0) = true then
            if c.br.pairOk item0.br = true then
              if allPairOkOddMin newPairs c.br (UInt32.ofNat sh.profile[ell]!) = true then
                if (!checkF2Next || f2CandRieszOk c.br.supp (ell + 1) sh.profile[ell]! r a f2New sh.profile sh.binomA sh.fInt sh.rieszRhs) = true then
                  pure (ForInStep.yield (p.1.push { br := c.br, rVal := rNew }, insertTopK p.2 need rNew))
                else pure (ForInStep.yield (p.1, p.2)) else pure (ForInStep.yield (p.1, p.2)) else pure (ForInStep.yield (p.1, p.2)) else pure (ForInStep.yield (p.1, p.2)))) =
          nextRes := by
        have h1 := forIn_range_foldl (i0 + 1) m (Array.mkEmpty (m - 1 - i0), Array.replicate need (0 : Int64)) (fun j p => stepNext p j)
        dsimp only [nextRes]; rw [← h1]; apply congrArg (fun g => Id.run (forIn [i0 + 1 : m] _ g)); funext j p; dsimp only [stepNext]; split_ifs <;> rfl
      -- Inductive invariant on `nextRes`: builds `AvailInv (ell + 1) C nextRes.1` AND `TopKInv need ... nextRes.2`!
      have hnext_inv : ∀ d (hd : i0 + 1 + d ≤ m),
          let cur := ((List.range d).map (· + (i0 + 1))).foldl stepNext
            (Array.mkEmpty (m - 1 - i0), Array.replicate need (0 : Int64))
          (∀ q (hq : q < cur.1.size), ValidBitRow a (cur.1[q]'hq).br) ∧
          (∀ q1 q2, (hq12 : q1 < q2) → (hq2 : q2 < cur.1.size) →
            (cur.1[q1]'(by omega)).br.gt (cur.1[q2]'hq2).br = true) ∧
          (∀ q (hq : q < cur.1.size), ∃ j, ∃ hj : j < i0 + 1 + d,
            (cur.1[q]'hq).br = (avail[j]'(Nat.lt_of_lt_of_le hj hd)).br ∧
            ((cur.1[q]'hq).rVal.toInt : ℝ) =
              prefixDet (fun k : Fin (ell + 1) => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) (ell + 1) le_rfl *
                normSq (orthProj (fun k : Fin (ell + 1) => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
                  (vecR ((cur.1[q]'hq).br.vecFin a))) ∧
            0 ≤ (cur.1[q]'hq).rVal.toInt) ∧
          TopKInv need (cur.1.toList.map AvailCand.rVal) cur.2 ∧
          (∀ k0 : Fin need, idx ⟨k0.1 + 1, by omega⟩ < i0 + 1 + d →
            ∃ q, ∃ hq : q < cur.1.size, (cur.1[q]'hq).br = C.brows ⟨ell + 1 + k0.1, by omega⟩) := by
        intro d; induction d with
        | zero =>
          intro _
          refine ⟨fun _ hq => by simp at hq, fun _ _ _ hq2 => by simp at hq2,
            fun _ hq => by simp at hq, by simpa using topKInv_nil need,
            fun k0 hk => by
              have hgt := hidx_mono ⟨0, by omega⟩ ⟨k0.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
              dsimp only [i0] at hk; omega⟩
        | succ d ihd =>
          intro hd
          obtain ⟨hv_d, hdesc_d, hex_d, htop_d, hmem_d⟩ := ihd (by omega)
          set cur := ((List.range d).map (· + (i0 + 1))).foldl stepNext
            (Array.mkEmpty (m - 1 - i0), Array.replicate need (0 : Int64))
          set j := d + (i0 + 1)
          have hstep_fold : ((List.range (d + 1)).map (· + (i0 + 1))).foldl stepNext
              (Array.mkEmpty (m - 1 - i0), Array.replicate need (0 : Int64)) = stepNext cur j := by
            rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
          refine (?_ : ∀ cur1, cur1 = stepNext cur j →
            (∀ q (hq : q < cur1.1.size), ValidBitRow a (cur1.1[q]'hq).br) ∧
            (∀ q1 q2, (hq12 : q1 < q2) → (hq2 : q2 < cur1.1.size) →
              (cur1.1[q1]'(by omega)).br.gt (cur1.1[q2]'hq2).br = true) ∧
            (∀ q (hq : q < cur1.1.size), ∃ j', ∃ hj' : j' < i0 + 1 + (d + 1),
              (cur1.1[q]'hq).br = (avail[j']'(Nat.lt_of_lt_of_le hj' hd)).br ∧
              ((cur1.1[q]'hq).rVal.toInt : ℝ) =
                prefixDet (fun k : Fin (ell + 1) => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) (ell + 1) le_rfl *
                  normSq (orthProj (fun k : Fin (ell + 1) => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
                    (vecR ((cur1.1[q]'hq).br.vecFin a))) ∧
              0 ≤ (cur1.1[q]'hq).rVal.toInt) ∧
            TopKInv need (cur1.1.toList.map AvailCand.rVal) cur1.2 ∧
            (∀ k0 : Fin need, idx ⟨k0.1 + 1, by omega⟩ < i0 + 1 + (d + 1) →
              ∃ q, ∃ hq : q < cur1.1.size, (cur1.1[q]'hq).br = C.brows ⟨ell + 1 + k0.1, by omega⟩)) _ hstep_fold
          rintro _ rfl
          have hj_lt : j < m := by omega
          have hav_j : avail[j]! = avail[j]'hj_lt := getElem!_pos avail j hj_lt
          dsimp only [stepNext]
          split_ifs with h1 h2 h3 h4
          · -- Pushed!
            obtain ⟨hrN_eq, hrN_nn⟩ := hstep_rVal j hj_lt
            let rN := (dNew * avail[j]!.rVal - avail[j]!.br.dotInt64 uNew 0 * avail[j]!.br.dotInt64 uNew 0) / dCurr
            have hpush_top : TopKInv need ((cur.1.push { br := avail[j]!.br, rVal := rN }).toList.map AvailCand.rVal)
                (insertTopK cur.2 need rN) := by
              rw [Array.toList_push, List.map_append, List.map_singleton]
              exact topKInv_insert htop_d rN (by dsimp only [rN]; rw [hav_j]; exact hrN_nn)
            refine ⟨fun q hq => ?_, fun q1 q2 hq12 hq2 => ?_, fun q hq => ?_, hpush_top, fun k0 hk0 => ?_⟩
            · rw [Array.getElem_push]; split_ifs with hql
              · exact hv_d q hql
              · rw [hav_j]; exact hav.hvalid j hj_lt
            · rw [Array.getElem_push, Array.getElem_push]
              by_cases hq2l : q2 < cur.1.size
              · have hq1l : q1 < cur.1.size := by omega
                simp only [hq1l, hq2l, ↓reduceDIte]; exact hdesc_d q1 q2 hq12 hq2l
              · have hq1l : q1 < cur.1.size := by rw [Array.size_push] at hq2; omega
                simp only [hq1l, hq2l, ↓reduceDIte, hav_j]
                obtain ⟨j1, hj1_lt, hj1_br, _⟩ := hex_d q1 hq1l
                rw [hj1_br]; exact hav.hdesc j1 j (by omega) hj_lt
            · rw [Array.getElem_push]; split_ifs with hql
              · obtain ⟨j1, hj1, hrest⟩ := hex_d q hql
                exact ⟨j1, by omega, hrest⟩
              · refine ⟨j, by omega, ?_, ?_, ?_⟩
                · rw [hav_j]
                · rw [hav_j]; exact hrN_eq
                · rw [hav_j]; exact hrN_nn
            · by_cases hprev : idx ⟨k0.1 + 1, by omega⟩ < i0 + 1 + d
              · obtain ⟨q, hq, hq_br⟩ := hmem_d k0 hprev
                exact ⟨q, by rw [Array.size_push]; omega, by rw [Array.getElem_push_lt hq]; exact hq_br⟩
              · have heq : idx ⟨k0.1 + 1, by omega⟩ = j := by omega
                refine ⟨cur.1.size, by simp, ?_⟩
                rw [Array.getElem_push_eq, hav_j]
                have := hidx_br ⟨k0.1 + 1, by omega⟩
                simp only [heq] at this; convert this using 2; exact Fin.ext (by dsimp; omega)
          -- Four "not pushed" branches: prove `idx ⟨k0 + 1⟩ ≠ j` so `hmem_d` still suffices!
          all_goals
            refine ⟨hv_d, hdesc_d, fun q hq => let ⟨j1, hj1, hr⟩ := hex_d q hq; ⟨j1, by omega, hr⟩, htop_d, fun k0 hk0 => ?_⟩
            by_cases hprev : idx ⟨k0.1 + 1, by omega⟩ < i0 + 1 + d
            · exact hmem_d k0 hprev
            · exfalso
              have heq_j : idx ⟨k0.1 + 1, by omega⟩ = j := by omega
              have hj_br : (avail[j]!).br = C.brows ⟨ell + 1 + k0.1, by omega⟩ := by
                rw [hav_j]; have := hidx_br ⟨k0.1 + 1, by omega⟩
                simp only [heq_j] at this; convert this using 2; exact Fin.ext (by dsimp; omega)
              have hwt_k0 : l1Weight (h ⟨ell + 1 + k0.1, by omega⟩) = l1Weight (h ⟨ell + 1, by omega⟩) := by
                rw [hav.heq_tail (ell + 1 + k0.1) (by omega) (by omega), hav.heq_tail (ell + 1) (by omega) (by omega)]
              have hwt_ell1 : l1Weight (h ⟨ell + 1, by omega⟩) = l1Weight (h ⟨ell, hav.hellr⟩) :=
                hav.heq_tail (ell + 1) (by omega) (by omega)
              -- Establish all 4 conditions hold for `j = idx ⟨k0 + 1⟩`:
              have hcond_r : ((dNew * avail[j]!.rVal - avail[j]!.br.dotInt64 uNew 0 * avail[j]!.br.dotInt64 uNew 0) / dCurr ≥ nextRThresh &&
                  (dNew * avail[j]!.rVal - avail[j]!.br.dotInt64 uNew 0 * avail[j]!.br.dotInt64 uNew 0) / dCurr > 0) = true := by
                rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
                change nextRThresh ≤ _ ∧ 0 < _
                rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, int64_toInt_ofNat (by omega)]
                obtain ⟨_, _, hpos⟩ := hcanon_rNew_bd k0
                have hce := hceil_le k0
                rw [hav_j]; simp only [← heq_j]; exact ⟨by omega, hpos⟩
              have hcond_p : avail[j]!.br.pairOk item0.br = true := by
                rw [hj_br, hi0_br]
                exact (pairOk_and_oddMin_of_span hv_pos hv_inj C (ell := ell + 1) (t := ell + 1 + k0.1)
                  (by omega) (by omega) hwt_k0 (C.hvalid ⟨ell, hav.hellr⟩).1
                  (Submodule.subset_span ⟨⟨ell, Nat.lt_succ_self ell⟩, rfl⟩)).1
              have hcond_np : allPairOkOddMin newPairs avail[j]!.br (UInt32.ofNat sh.profile[ell]!) = true := by
                rw [allPairOkOddMin_iff]; intro qi hqi
                have hpm : newPairs[qi]! ∈ newPairs.toList := by
                  rw [getElem!_pos _ qi hqi]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hqi)
                obtain ⟨hpv, _, hpspan⟩ := buildNewPairs23_spec
                  (fun i hi => by rw [hst.hbrows_eq ⟨i, hi⟩]; exact (C.hvalid ⟨i, by omega⟩).1)
                  (by rw [hi0_br]; exact (C.hvalid ⟨ell, hav.hellr⟩).1) newPairs[qi]! hpm
                have hpspan' : vecQ (newPairs[qi]!.vecFin a) ∈
                    Submodule.span ℚ (Set.range fun q : Fin (ell + 1) => vecQ ((C.brows ⟨q.1, by omega⟩).vecFin a)) := by
                  refine Submodule.span_le.mpr ?_ hpspan
                  rintro _ (rfl | ⟨k, rfl⟩)
                  · exact Submodule.subset_span ⟨⟨ell, Nat.lt_succ_self ell⟩, by dsimp only [item0]; rw [hi0_br]⟩
                  · exact Submodule.subset_span ⟨⟨k.1, by omega⟩, by simp [hst.hbrows_eq k]⟩
                rw [hj_br, hw_eq, ← hwt_ell1]
                exact (pairOk_and_oddMin_of_span hv_pos hv_inj C (ell := ell + 1) (t := ell + 1 + k0.1)
                  (by omega) (by omega) hwt_k0 hpv hpspan').2
              have hcond_f2 : (!checkF2Next || f2CandRieszOk avail[j]!.br.supp (ell + 1) sh.profile[ell]! r a f2New
                  sh.profile sh.binomA sh.fInt sh.rieszRhs) = true := by
                rw [Bool.or_eq_true]; right
                rw [hj_br, hw_eq, ← hwt_ell1]
                exact f2CandRieszOk_necessary_any_eq hv_pos hv_inj C hsh.hr1 hsh.hr7 hsh.hra hsh.ha20
                  (by omega) (by omega)
                  (fun t ht1 ht2 => by rw [hav.heq_tail t ht2 (by omega), hav.heq_tail (ell + 1) (by omega) (by omega)])
                  hsh.hdNum_le hsh.hdDen_pos hsh.hdDen_le hsh.hδ sh.profile sh.binomA sh.fInt sh.rieszRhs
                  hsh.hsh_prof_sz hsh.hsh_prof hsh.hsh_binomA hsh.hsh_fInt hsh.hsh_rieszRhs hf2_inv_new
              first | exact h1 hcond_r | exact h2 hcond_p | exact h3 hcond_np | exact h4 hcond_f2
      obtain ⟨hn_valid, hn_desc, hn_ex, hn_top, hn_mem⟩ := hnext_inv (m - (i0 + 1)) (by omega)
      have hk0_eq0 : C.kNews ⟨ell, hav.hellr⟩ = 0 := (C.kNews_eq_zero_of_uSeq_eq_a (by have := hav.hell2; omega) hav.hu_eq le_rfl hav.hellr).2
      have hu1_eq_a : C.uSeq ⟨ell + 1, by omega⟩ = a := by
        simpa [hav.hu_eq, hk0_eq0] using C.hu_step ⟨ell, hav.hellr⟩
      have hnext_avail_inv : AvailInv (ell + 1) C nextRes.1 :=
        ⟨by have := hav.hell2; omega, by have := hrem2; dsimp only [rem] at this; omega, hu1_eq_a,
         fun j hj hj1 => by rw [hav.heq_tail j hj (by omega), hav.heq_tail (ell + 1) (by omega) (by omega)],
         hn_valid, hn_desc,
         fun q hq => let ⟨_, _, _, hspec⟩ := hn_ex q hq; hspec,
         fun t ht ht1 => by
           have hk0 : t - (ell + 1) < need := by dsimp only [need, rem]; omega
           obtain ⟨q, hq, hq_br⟩ := hn_mem ⟨t - (ell + 1), hk0⟩ (by
             have := hidx_lt ⟨t - (ell + 1) + 1, by dsimp only [rem, need] at *; omega⟩
             dsimp only [m] at *; omega)
           exact ⟨q, hq, by convert hq_br using 2; exact Fin.ext (by dsimp; omega)⟩⟩
      obtain ⟨idx', hidx'_lt, hidx'_br, hidx'_mono, _, hneed_le_sz⟩ := avail_locate_canonical hnext_avail_inv
      have hsz_ge_need : ¬ (nextRes.1.size < need) := by
        have : r - (ell + 1) = need := by dsimp only [need, rem]; omega
        omega
      -- Show `prodTopNat nextRes.2 need ≥ rhsNextGroup` via `gramMat_det_mul_pow_le_prod_rVal` at `ell + 1`!
      set rhsNextGroup := sh.gMin * powNat dNewNat (need - 1)
      have htop_ge_group : ¬ (prodTopNat nextRes.2 need < rhsNextGroup) := by
        have hhad1 := gramMat_det_mul_pow_le_prod_rVal (ell := ell + 1) (by omega : ell + 1 < r) C.hliR
        have hpd1 : prefixDet (fun k : Fin r => vecR ((C.brows k).vecFin a)) (ell + 1) (by omega) = (dNewNat : ℝ) := by
          have := hbareiss_new.hd_spec ⟨ell + 1, Nat.lt_succ_self _⟩
          rw [array_getElem!_set!_self _ (ell + 1) _ (by rw [hst.hdPrev_sz]; omega)] at this
          rw [hsnoc_item0] at this
          change prefixDet (fun i : Fin (ell + 1) => vecR ((C.brows ⟨i.1, by omega⟩).vecFin a)) (ell + 1) le_rfl = (dNewNat : ℝ)
          rw [← this.1]; exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ dNew.toInt)).symm
        have hLHS1 : ((rhsNextGroup : ℕ) : ℝ) ≤
            prefixDet (fun k : Fin r => vecR ((C.brows k).vecFin a)) (ell + 1) (by omega) ^ (r - (ell + 1) - 1) *
              (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det := by
          dsimp only [rhsNextGroup]; rw [hsh.hsh_gMin, powNat_eq, hpd1, show r - (ell + 1) - 1 = need - 1 by dsimp only [need, rem]; omega]
          have hmul := mul_le_mul_of_nonneg_left hdet_ge (by positivity : (0 : ℝ) ≤ (dNewNat : ℝ) ^ (need - 1))
          push_cast at hmul ⊢; linarith
        have hRHS1 : (∏ k : Fin (r - (ell + 1)),
              (prefixDet (fun j : Fin r => vecR ((C.brows j).vecFin a)) (ell + 1) (by omega) *
                normSq (orthProj (fun j : Fin (ell + 1) => vecR ((C.brows ⟨j.1, by omega⟩).vecFin a))
                  (vecR ((C.brows ⟨ell + 1 + k.1, by omega⟩).vecFin a))))) =
            ((∏ k : Fin (r - (ell + 1)), ((nextRes.1[idx' k]'(hidx'_lt k)).rVal).toInt.toNat : ℕ) : ℝ) := by
          push_cast; refine Finset.prod_congr rfl fun k _ => ?_
          have hsp := hnext_avail_inv.hrVal_spec (idx' k) (hidx'_lt k)
          have hnn : (((nextRes.1[idx' k]'(hidx'_lt k)).rVal).toInt.toNat : ℝ) =
              (((nextRes.1[idx' k]'(hidx'_lt k)).rVal).toInt : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsp.2
          rw [hnn, hsp.1, hidx'_br k]; rfl
        have hprod_ge : rhsNextGroup ≤ ∏ k : Fin (r - (ell + 1)), ((nextRes.1[idx' k]'(hidx'_lt k)).rVal).toInt.toNat := by
          have hR : ((rhsNextGroup : ℕ) : ℝ) ≤ ((∏ k : Fin (r - (ell + 1)), ((nextRes.1[idx' k]'(hidx'_lt k)).rVal).toInt.toNat : ℕ) : ℝ) := by
            rw [← hRHS1]; exact le_trans hLHS1 hhad1
          exact_mod_cast hR
        let S' : Finset (Fin (nextRes.1.toList.map AvailCand.rVal).length) :=
          Finset.univ.image fun k : Fin (r - (ell + 1)) => ⟨idx' k, by simpa using hidx'_lt k⟩
        have hinj' : Function.Injective (fun k : Fin (r - (ell + 1)) => (⟨idx' k, by simpa using hidx'_lt k⟩ : Fin (nextRes.1.toList.map AvailCand.rVal).length)) :=
          fun k1 k2 heq => by
            by_contra hne
            have hval : idx' k1 = idx' k2 := congrArg Fin.val heq
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · have := hidx'_mono k1 k2 hlt; omega
            · have := hidx'_mono k2 k1 hgt; omega
        have hS'_card : S'.card = need := by rw [Finset.card_image_of_injective _ hinj', Finset.card_fin]; dsimp only [need, rem]; omega
        have htop_bd := hn_top.hbound need le_rfl S' hS'_card (fun q _ => by
          simp only [List.getElem_map, Array.getElem_toList]
          have hql : q.1 < nextRes.1.size := by have := q.2; simp at this; exact this
          exact (hnext_avail_inv.hrVal_spec q.1 hql).2)
        have hS'_eq : ∏ q ∈ S', ((nextRes.1.toList.map AvailCand.rVal)[q.1]'q.2).toInt.toNat =
            ∏ k : Fin (r - (ell + 1)), ((nextRes.1[idx' k]'(hidx'_lt k)).rVal).toInt.toNat := by
          dsimp only [S']; rw [Finset.prod_image (fun _ _ _ _ h => hinj' h)]
          refine Finset.prod_congr rfl fun k _ => by simp
        rw [prodTopNat_eq nextRes.2 need hn_top.hnn]; rw [hS'_eq] at htop_bd
        have hle2 : rhsNextGroup ≤ ∏ i : Fin need, (nextRes.2[i.1]!).toInt.toNat := le_trans hprod_ge htop_bd
        omega
      -- Build `DfsInv (ell + 1) dNum dDen C stNew`!
      let blocksNew := if st.blocks.size > 0 then refineBlocks st.blocks item0.br a 0 else st.blocks
      let dPrevNew := st.dPrev.set! (ell + 1) dNew
      let uRowsNew := Id.run (forIn [0 : a] st.uRows fun c arr => pure (ForInStep.yield (arr.set! (ell * a + c) uNew[c]!)))
      let stNew : DfsState := {
        brows := browsNew, kNews := st.kNews.set! ell 0, uCurr := a,
        dPrev := dPrevNew, uRows := uRowsNew, blocks := blocksNew, f2 := f2New
      }
      have hstNew_inv : DfsInv (ell + 1) dNum dDen C stNew := by
        refine ⟨by omega, by omega, by simp [stNew, browsNew, hst.hbrows_sz], hbrowsNew_eq,
          by simp [stNew, hst.hkNews_sz], fun k => ?_, hu1_eq_a.symm,
          by simp [stNew, dPrevNew, hst.hdPrev_sz],
          by dsimp only [stNew, uRowsNew]; rw [uRows_update_size (by rw [hst.huRows_sz]; exact Nat.mul_le_mul_right a (by omega)), hst.huRows_sz],
          by rwa [hsnoc_item0] at hbareiss_new, ?_, hf2_inv_new⟩
        · by_cases hk : k.1 < ell
          · dsimp only [stNew]; rw [array_getElem!_set!_of_ne _ _ _ _ (by omega)]; exact hst.hkNews_eq ⟨k.1, hk⟩
          · have hke : k.1 = ell := by have := k.2; omega
            have hceq : (⟨k.1, by omega⟩ : Fin r) = ⟨ell, hav.hellr⟩ := Fin.ext hke
            rw [hceq]; dsimp only [stNew]
            rw [hke, array_getElem!_set!_self _ ell _ (by rw [hst.hkNews_sz]; exact hav.hellr), hk0_eq0]
        · intro _
          dsimp only [stNew, blocksNew]
          split_ifs with hsz
          · have href := refineBlocks_spec (a := a) (u := a) (kNew := 0) (ell := ell)
              (brows := fun k => if hk : k < r then C.brows ⟨k, hk⟩ else default)
              (oldBlocks := st.blocks) (br := item0.br) hsh.ha20 (by omega)
              (by rw [hi0_br]; exact (C.hvalid ⟨ell, hav.hellr⟩).1)
              (fun k hk c hc => by simp only [show k < r by omega, ↓reduceDIte]; exact (C.hvalid ⟨k, by omega⟩).1.vec_eq_zero_of_ge hc)
              (fun _ hc1 hc2 => by omega) (by simpa [hst.huCurr_eq, hav.hu_eq] using hst.hblocks hav.hellr)
              (fun k _ => by
                by_cases hke : k = ell
                · subst hke; simp [item0, hav.hellr, hi0_br]
                · simp [hke])
            simpa using href
          · intro m hm
            have h0 : st.blocks.size = 0 := by omega
            rw [Array.mem_toList_iff] at hm; exact absurd hm (by simp [Array.size_eq_zero_iff.mp h0])
      -- Therefore `searchEqTail fuel' (ell + 1) sh stNew nextRes.1` MUST be `true`!
      have hrec_t : searchEqTail fuel' (ell + 1) sh stNew nextRes.1 = true := by
        by_contra hf
        have hbf : searchEqTail fuel' (ell + 1) sh stNew nextRes.1 = false := Bool.eq_false_iff.mpr hf
        dsimp only [browsNew] at hts_ok
        dsimp only [dNewNat] at hdNew_ge
        dsimp only [rhsNextGroup, dNewNat] at htop_ge_group
        dsimp only [stNew, browsNew, blocksNew, dPrevNew, uRowsNew, Id.run, pure] at hbf
        have hnext_not_gt : ¬ (nextRThreshNat > maxRNew) := by omega
        dsimp only [nextRThreshNat, dNewNat, maxRNew, rhsNextSingle, spNeedM1] at hnext_not_gt
        dsimp only [Id.run, pure, include3, newPairs, nextRThresh, checkF2Next, nextRThreshNat, dNewNat, maxRNew, rhsNextSingle, spNeedM1] at hnext_loop_eq
        apply hbody_not_false ()
        dsimp only [outerBody, Id.run, pure]
        rw [hitem0_eq, hcond1, hcond2, hpush]
        simp only [Bool.false_eq_true, ↓reduceIte, hdNew_ge]
        rw [hf2_push]; dsimp only
        by_cases hpre : (decide (ell < r - 1) && decide (m - 1 - i0 > 192)) = true
        · have hpost_f : (decide (ell < r - 1) && decide (m - 1 - i0 <= 192)) = false := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
          simp only [hpre, ↓reduceIte, hts_ok, Bool.not_true, Bool.false_eq_true, hnext_not_gt]
          rw [hnext_loop_eq]
          simp only [hsz_ge_need, htop_ge_group, hpost_f, Bool.false_eq_true, hbf, Bool.not_false, ↓reduceIte]
        · simp only [hpre, Bool.false_eq_true, ↓reduceIte, hnext_not_gt]
          rw [hnext_loop_eq]
          simp only [hsz_ge_need, htop_ge_group, ↓reduceIte]
          by_cases hpost : (decide (ell < r - 1) && decide (m - 1 - i0 <= 192)) = true
          · simp only [hpost, ↓reduceIte, hts_ok, Bool.not_true, Bool.false_eq_true, hbf, Bool.not_false]
          · simp only [hpost, Bool.false_eq_true, ↓reduceIte, hbf, Bool.not_false]
      exact hno (ih (ell + 1) stNew nextRes.1 hstNew_inv hnext_avail_inv hrec_t)

/-! ## §6D. Soundness of General DFS Recursion (`searchRec_sound`) -/

set_option maxHeartbeats 1600000 in
/-- **Master Soundness Theorem for `searchRec`:**
If `searchRec fuel ell sh st = true` under `SharedInv` and `DfsInv ell`, then `CellCapGoal v h maxg` holds! -/
theorem searchRec_sound {n r a maxg dNum dDen : ℕ}
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {sh : ProfileShared} {entries : Array (OrbitMatchKey × String)}
    (hsh : SharedInv maxg C sh entries dNum dDen) :
    ∀ (fuel ell : ℕ) (st : DfsState),
      DfsInv ell dNum dDen C st →
      searchRec fuel ell sh st = true →
      CellCapGoal v h maxg := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hret; cases hret
  | succ fuel' ih =>
    intro ell st hst hret
    by_contra hno
    have hdet_ge := det_ge_gMin_of_not_cellCapGoal C hno
    unfold searchRec at hret
    dsimp only [Id.run, pure, bind] at hret
    rw [hsh.hsh_r, hsh.hsh_a] at hret
    -- Base case `ell == r`:
    by_cases herr : (ell == r) = true
    · simp only [herr, ↓reduceIte] at hret
      have hreq : ell = r := beq_iff_eq.mp herr
      subst hreq
      have hu_eq_a : st.uCurr = a := by rw [hst.huCurr_eq, C.hur]
      have hne_a : (st.uCurr != a) = false := by simp [hu_eq_a]
      simp only [hne_a, Bool.false_eq_true, ↓reduceIte] at hret
      have hdet_spec := hst.hbareiss.hd_spec ⟨ell, Nat.lt_succ_self ell⟩
      have hdet_pos : 0 < (st.dPrev[ell]!).toInt := by have h1 := hdet_spec.2.1; dsimp at h1; omega
      have hdet_eq : (gramMat (fun k : Fin ell => vecR ((C.brows k).vecFin a))).det = ((st.dPrev[ell]!).toInt : ℝ) := by
        rw [hdet_spec.1]; rfl
      exact hno (evalLeaf_sound hsh.hn hsh.hr1 hsh.hr7 hsh.hra hsh.ha20 hv_pos hv_inj hce C
        hsh.hsh_r hsh.hsh_a hsh.hsh_gMin hsh.hsh_gMinI64 (fun k => hsh.hsh_prof k.1 k.2)
        (fun _ _ => by rw [hsh.hsh_dNum, hsh.hsh_dDen]; exact hsh.hδ)
        hsh.hsh_certs hsh.hcerts_ok (by rw [hst.hbrows_sz]) hst.hbrows_eq hdet_pos hdet_eq hret)
    simp only [herr, Bool.false_eq_true, ↓reduceIte] at hret
    have hellr : ell < r := by have := hst.hellr; have : ell ≠ r := fun h => herr (beq_iff_eq.mpr h); omega
    have hw_eq : sh.profile[ell]! = l1Weight (h ⟨ell, hellr⟩) := hsh.hsh_prof ell hellr
    have hremP_eq : sh.remProds[ell]! = ∏ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩) :=
      hsh.hsh_remProds ell hellr
    -- `remProd` threshold cannot prune the canonical row `C.brows ⟨ell, hellr⟩`!
    obtain ⟨hrt_le_max, hrt_le_rv, hrv_pos⟩ := remProd_thresh_necessary C le_rfl hellr hst.hbareiss rfl hno
    rw [← hw_eq, ← hremP_eq, ← hsh.hsh_gMin] at hrt_le_max hrt_le_rv
    have hrt_not_gt : ¬ (min ((sh.gMin + sh.remProds[ell]! - 1) / sh.remProds[ell]!) (GRAM_LIM_NAT * sh.profile[ell]! + 1) >
        GRAM_LIM_NAT * sh.profile[ell]!) := by omega
    simp only [hrt_not_gt, ↓reduceIte] at hret
    set u := st.uCurr
    set w := sh.profile[ell]!
    set rThreshNat := min ((sh.gMin + sh.remProds[ell]! - 1) / sh.remProds[ell]!) (GRAM_LIM_NAT * w + 1)
    set rThresh : Int64 := Int64.ofNat rThreshNat
    set pairs2 := buildPairs23 st.brows ell
    -- Branch A: Equal-weight suffix transition into `searchEqTail`!
    by_cases heqT : (u == a && ell >= 2 && ell >= sh.eqStart && ell + 2 <= r) = true
    · simp only [heqT, ↓reduceIte] at hret
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at heqT
      obtain ⟨⟨⟨hu_a, hell2⟩, hell_eq⟩, hell_r2⟩ := heqT
      have huSeq_a : C.uSeq ⟨ell, by omega⟩ = a := by dsimp only [u] at hu_a; rw [← hst.huCurr_eq, hu_a]
      have heq_tail : ∀ j (hj : j < r), ell ≤ j → l1Weight (h ⟨j, hj⟩) = l1Weight (h ⟨ell, hellr⟩) := fun j hj hj1 => by
        rw [hsh.hsh_eqStart j hj (by omega), hsh.hsh_eqStart ell hellr hell_eq]
      -- `sh.cands.get ell a 0 = generateRows ell a w 0` via `CandTable.get_eq`!
      have hcands_eq : sh.cands.get ell a 0 = generateRows ell a w 0 := by
        rw [hsh.hsh_cands]
        have hu_lo : sh.profile[0]! ≤ a := by rw [hsh.hsh_prof 0 (by omega)]; exact (C.hwt_ge3 ⟨0, by omega⟩).2.1
        have hu_hi : a ≤ min (∑ i : Fin ell, sh.profile[i.1]!) a := by
          refine le_min ?_ le_rfl
          have h1 := C.uSeq_le_sum_wt ell (by omega)
          rw [huSeq_a] at h1
          refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun i _ => (hsh.hsh_prof i.1 (by omega)).symm))
        exact CandTable.get_eq hst.hell1 (by rw [hsh.hsh_prof_sz]; exact hellr) hu_lo hu_hi (by omega) (by omega)
      set cands := sh.cands.get ell a 0
      obtain ⟨hgen_v, hgen_desc, hgen_mem⟩ := generateRows_spec_of_eq hcands_eq
        hsh.ha20 (by omega) (Nat.zero_le _) (by rw [Nat.sub_zero, hw_eq]; exact (C.hwt_ge3 ⟨ell, hellr⟩).2.1)
      set enforceLex := ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && st.kNews[ell - 1]! == 0
      set startIdx := if enforceLex then findLexStart cands st.brows[ell - 1]! else 0
      have hstart_le : startIdx ≤ cands.size := by
        dsimp only [startIdx]; split_ifs
        · exact (findLexStart_spec (by rw [hst.hbrows_eq ⟨ell - 1, by omega⟩]; exact (C.hvalid ⟨ell - 1, by omega⟩).1)
            (fun i hi => (hgen_v _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))).1) hgen_desc).1
        · exact Nat.zero_le _
      -- Every canonical tail row `C.brows ⟨t, ht⟩` (`ell ≤ t < r`) lies in `cands[startIdx..cands.size)`!
      have hcanon_in_cands : ∀ t (ht : t < r), ell ≤ t →
          ∃ ci, startIdx ≤ ci ∧ ∃ hci : ci < cands.size, cands[ci]'hci = C.brows ⟨t, ht⟩ := by
        intro t ht ht1
        have hwt_t : (C.brows ⟨t, ht⟩).wt.toNat = w := by rw [(C.hvalid ⟨t, ht⟩).2, heq_tail t ht ht1, hw_eq]
        have hk0_t := (C.kNews_eq_zero_of_uSeq_eq_a (by omega) huSeq_a ht1 ht).2
        have hut_a := (C.kNews_eq_zero_of_uSeq_eq_a (by omega) huSeq_a ht1 ht).1
        have hmem_l : C.brows ⟨t, ht⟩ ∈ cands.toList :=
          hgen_mem (C.brows ⟨t, ht⟩) (C.hvalid ⟨t, ht⟩).1 hwt_t (fun _ h1 h2 => by omega)
            (fun c hc => (C.hvalid ⟨t, ht⟩).1.vec_eq_zero_of_ge (by omega))
            (fun h1 => by omega)
            (fun _ _ => by
              have hfnz := C.hrow_firstNz ⟨t, ht⟩ (by dsimp; omega) (by rw [hk0_t, Nat.sub_zero]; have := (C.hwt_ge3 ⟨t, ht⟩).1; omega)
              rwa [hut_a] at hfnz)
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hmem_l
        obtain ⟨ci, hci, hci_eq⟩ := hmem_l
        refine ⟨ci, ?_, hci, hci_eq⟩
        dsimp only [startIdx]; split_ifs with henf
        · simp only [enforceLex, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at henf
          obtain ⟨⟨hell3, hprof_eq⟩, hk_prev⟩ := henf
          have hk_prev' : C.kNews ⟨ell - 1, by omega⟩ = 0 := by rw [← hst.hkNews_eq ⟨ell - 1, by omega⟩]; exact hk_prev
          have hu_prev_a : C.uSeq ⟨ell - 1, by omega⟩ = a := by
            have := C.hu_step ⟨ell - 1, by omega⟩
            have heq : (⟨(ell - 1) + 1, by omega⟩ : Fin (r + 1)) = ⟨ell, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq, huSeq_a, hk_prev', Nat.add_zero] at this; exact this.symm
          have hgt : (C.brows ⟨ell - 1, by omega⟩).gt (C.brows ⟨t, ht⟩) = true :=
            C.hrow_lex ⟨ell - 1, by omega⟩ ⟨t, ht⟩ (by dsimp; omega) (by dsimp; omega) fun j hj1 hj2 => by
              dsimp at hj1 hj2
              refine ⟨?_, (C.kNews_eq_zero_of_uSeq_eq_a (by omega) hu_prev_a hj1 j.2).2⟩
              by_cases hje : j.1 = ell - 1
              · exact congrArg (fun x => l1Weight (h x)) (Fin.ext hje)
              · rw [heq_tail j.1 j.2 (by omega), show l1Weight (h ⟨ell, hellr⟩) = sh.profile[ell]! from hw_eq.symm, hprof_eq, hsh.hsh_prof (ell - 1) (by omega)]
          have hprev_eq : st.brows[ell - 1]! = C.brows ⟨ell - 1, by omega⟩ := hst.hbrows_eq ⟨ell - 1, by omega⟩
          have hfl := (findLexStart_spec (prev := st.brows[ell - 1]!) (by rw [hprev_eq]; exact (C.hvalid ⟨ell - 1, by omega⟩).1)
            (fun i hi => (hgen_v _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))).1) hgen_desc).2 ci hci
          rw [hprev_eq]; rw [hprev_eq, hci_eq] at hfl
          exact hfl hgt
        · exact Nat.zero_le _
      -- Analyze the `avail0` / `top` collection loop via `forIn_range_foldl`!
      set rem := r - ell
      set dCurrNat := st.dPrev[ell]!.toInt.toNat
      set rhsRem := sh.gMin * powNat dCurrNat (rem - 1)
      let stepAv (p : Array AvailCand × Array Int64) (ci : ℕ) : Array AvailCand × Array Int64 :=
        let br := cands[ci]!
        let rv := computeR br ell a st.dPrev st.uRows
        if rv >= rThresh && rv > 0 then
          if allPairOk st.brows ell br then
            if allPairOkOddMin pairs2 br (UInt32.ofNat w) then
              if f2CandRieszOk br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs then
                (p.1.push { br, rVal := rv }, insertTopK p.2 rem rv)
              else p else p else p else p
      let avRes := ((List.range (cands.size - startIdx)).map (· + startIdx)).foldl stepAv
        (Array.mkEmpty (cands.size - startIdx), Array.replicate rem (0 : Int64))
      have hav_loop_eq : Id.run (forIn [startIdx : cands.size] (Array.mkEmpty (cands.size - startIdx), Array.replicate rem (0 : Int64))
          fun ci p =>
            let br := cands[ci]!; let rv := computeR br ell a st.dPrev st.uRows
            if (rv >= rThresh && rv > 0) = true then
              if allPairOk st.brows ell br = true then
                if allPairOkOddMin pairs2 br (UInt32.ofNat w) = true then
                  if f2CandRieszOk br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs = true then
                    pure (ForInStep.yield (p.1.push { br, rVal := rv }, insertTopK p.2 rem rv))
                  else pure (ForInStep.yield (p.1, p.2)) else pure (ForInStep.yield (p.1, p.2)) else pure (ForInStep.yield (p.1, p.2)) else pure (ForInStep.yield (p.1, p.2))) = avRes := by
        have h1 := forIn_range_foldl startIdx cands.size (Array.mkEmpty (cands.size - startIdx), Array.replicate rem (0 : Int64))
          (fun ci p => stepAv p ci)
        dsimp only [avRes]; rw [← h1]; apply congrArg (fun g => Id.run (forIn [startIdx : cands.size] _ g))
        funext ci p; dsimp only [stepAv]; split_ifs <;> rfl
      have hav_inv : ∀ d (hd : startIdx + d ≤ cands.size),
          let cur := ((List.range d).map (· + startIdx)).foldl stepAv
            (Array.mkEmpty (cands.size - startIdx), Array.replicate rem (0 : Int64))
          (∀ q (hq : q < cur.1.size), ValidBitRow a (cur.1[q]'hq).br) ∧
          (∀ q1 q2, (hq12 : q1 < q2) → (hq2 : q2 < cur.1.size) →
            (cur.1[q1]'(by omega)).br.gt (cur.1[q2]'hq2).br = true) ∧
          (∀ q (hq : q < cur.1.size), ∃ ci, ∃ hci : ci < startIdx + d,
            (cur.1[q]'hq).br = cands[ci]'(Nat.lt_of_lt_of_le hci hd) ∧
            ((cur.1[q]'hq).rVal.toInt : ℝ) =
              prefixDet (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) ell le_rfl *
                normSq (orthProj (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
                  (vecR ((cur.1[q]'hq).br.vecFin a))) ∧
            0 ≤ (cur.1[q]'hq).rVal.toInt) ∧
          TopKInv rem (cur.1.toList.map AvailCand.rVal) cur.2 ∧
          (∀ t (ht : t < r), ell ≤ t →
            (∃ ci, ∃ hci : ci < startIdx + d, startIdx ≤ ci ∧ cands[ci]'(Nat.lt_of_lt_of_le hci hd) = C.brows ⟨t, ht⟩) →
            ∃ q, ∃ hq : q < cur.1.size, (cur.1[q]'hq).br = C.brows ⟨t, ht⟩) := by
        intro d; induction d with
        | zero =>
          intro _
          refine ⟨fun _ hq => by simp at hq, fun _ _ _ hq2 => by simp at hq2,
            fun _ hq => by simp at hq, by simpa using topKInv_nil rem,
            fun _ _ _ ⟨ci, h1, h2, _⟩ => by omega⟩
        | succ d ihd =>
          intro hd
          obtain ⟨hv_d, hdesc_d, hex_d, htop_d, hmem_d⟩ := ihd (by omega)
          set cur := ((List.range d).map (· + startIdx)).foldl stepAv
            (Array.mkEmpty (cands.size - startIdx), Array.replicate rem (0 : Int64))
          set ci := d + startIdx
          have hstep_fold : ((List.range (d + 1)).map (· + startIdx)).foldl stepAv
              (Array.mkEmpty (cands.size - startIdx), Array.replicate rem (0 : Int64)) = stepAv cur ci := by
            rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
          refine (?_ : ∀ cur1, cur1 = stepAv cur ci →
            (∀ q (hq : q < cur1.1.size), ValidBitRow a (cur1.1[q]'hq).br) ∧
            (∀ q1 q2, (hq12 : q1 < q2) → (hq2 : q2 < cur1.1.size) →
              (cur1.1[q1]'(by omega)).br.gt (cur1.1[q2]'hq2).br = true) ∧
            (∀ q (hq : q < cur1.1.size), ∃ ci', ∃ hci' : ci' < startIdx + (d + 1),
              (cur1.1[q]'hq).br = cands[ci']'(Nat.lt_of_lt_of_le hci' hd) ∧
              ((cur1.1[q]'hq).rVal.toInt : ℝ) =
                prefixDet (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a)) ell le_rfl *
                  normSq (orthProj (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
                    (vecR ((cur1.1[q]'hq).br.vecFin a))) ∧
              0 ≤ (cur1.1[q]'hq).rVal.toInt) ∧
            TopKInv rem (cur1.1.toList.map AvailCand.rVal) cur1.2 ∧
            (∀ t (ht : t < r), ell ≤ t →
              (∃ ci', ∃ hci' : ci' < startIdx + (d + 1), startIdx ≤ ci' ∧ cands[ci']'(Nat.lt_of_lt_of_le hci' hd) = C.brows ⟨t, ht⟩) →
              ∃ q, ∃ hq : q < cur1.1.size, (cur1.1[q]'hq).br = C.brows ⟨t, ht⟩)) _ hstep_fold
          rintro _ rfl
          have hci_lt : ci < cands.size := by omega
          have hci_get : cands[ci]! = cands[ci]'hci_lt := getElem!_pos cands ci hci_lt
          have hci_v : ValidBitRow a (cands[ci]'hci_lt) := (hgen_v _ (Array.mem_toList_iff.mpr (Array.getElem_mem hci_lt))).1
          dsimp only [stepAv]
          split_ifs with h1 h2 h3 h4
          · obtain ⟨hrv_eq, _, hrv_nn⟩ := computeR_spec hst.hbareiss hci_v
            have htop' : TopKInv rem ((cur.1.push { br := cands[ci]!, rVal := computeR cands[ci]! ell a st.dPrev st.uRows }).toList.map AvailCand.rVal)
                (insertTopK cur.2 rem (computeR cands[ci]! ell a st.dPrev st.uRows)) := by
              rw [Array.toList_push, List.map_append, List.map_singleton]
              exact topKInv_insert htop_d _ (by rw [hci_get]; exact hrv_nn)
            refine ⟨fun q hq => ?_, fun q1 q2 hq12 hq2 => ?_, fun q hq => ?_, htop', fun t ht ht1 ⟨ci', hci'1, hci'2, hci'e⟩ => ?_⟩
            · rw [Array.getElem_push]; split_ifs with hql
              · exact hv_d q hql
              · rw [hci_get]; exact hci_v
            · rw [Array.getElem_push, Array.getElem_push]
              by_cases hq2l : q2 < cur.1.size
              · have hq1l : q1 < cur.1.size := by omega
                simp only [hq1l, hq2l, ↓reduceDIte]; exact hdesc_d q1 q2 hq12 hq2l
              · have hq1l : q1 < cur.1.size := by rw [Array.size_push] at hq2; omega
                simp only [hq1l, hq2l, ↓reduceDIte, hci_get]
                obtain ⟨c1, hc1, hc1_e, _⟩ := hex_d q1 hq1l
                rw [hc1_e]; exact hgen_desc c1 ci (by omega) hci_lt
            · rw [Array.getElem_push]; split_ifs with hql
              · obtain ⟨c1, hc1, hr⟩ := hex_d q hql; exact ⟨c1, by omega, hr⟩
              · exact ⟨ci, by omega, hci_get, by rw [hci_get]; exact hrv_eq, by rw [hci_get]; exact hrv_nn⟩
            · by_cases hprev : ci' < startIdx + d
              · obtain ⟨q, hq, hqe⟩ := hmem_d t ht ht1 ⟨ci', hprev, hci'2, hci'e⟩
                exact ⟨q, by rw [Array.size_push]; omega, by rw [Array.getElem_push_lt hq]; exact hqe⟩
              · have heq_ci : ci' = ci := by omega
                refine ⟨cur.1.size, by simp, ?_⟩
                rw [Array.getElem_push_eq, hci_get]; simpa [heq_ci] using hci'e
          all_goals
            refine ⟨hv_d, hdesc_d, fun q hq => let ⟨c1, hc1, hr⟩ := hex_d q hq; ⟨c1, by omega, hr⟩, htop_d,
              fun t ht ht1 ⟨ci', hci'1, hci'2, hci'e⟩ => ?_⟩
            by_cases hprev : ci' < startIdx + d
            · exact hmem_d t ht ht1 ⟨ci', hprev, hci'2, hci'e⟩
            · exfalso
              have heq_ci : ci' = ci := by omega
              have hbr_t : cands[ci]! = C.brows ⟨t, ht⟩ := by rw [hci_get]; simpa [heq_ci] using hci'e
              have hwt_t := heq_tail t ht ht1
              have hcond_r : (computeR cands[ci]! ell a st.dPrev st.uRows ≥ rThresh &&
                  computeR cands[ci]! ell a st.dPrev st.uRows > 0) = true := by
                rw [hbr_t, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
                obtain ⟨_, hr1, hr2⟩ := remProd_thresh_necessary C ht1 ht hst.hbareiss hwt_t hno
                rw [← hw_eq, ← hremP_eq, ← hsh.hsh_gMin] at hr1
                exact ⟨hr1, hr2⟩
              have hcond_p : allPairOk st.brows ell cands[ci]! = true := by
                rw [hbr_t, allPairOk_iff]; intro j hj
                rw [hst.hbrows_eq ⟨j, hj⟩]
                exact (pairOk_and_oddMin_of_span hv_pos hv_inj C ht1 ht hwt_t (C.hvalid ⟨j, by omega⟩).1
                  (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)).1
              have hcond_np : allPairOkOddMin pairs2 cands[ci]! (UInt32.ofNat w) = true := by
                rw [hbr_t, allPairOkOddMin_iff]; intro j hj
                have hpm : pairs2[j]! ∈ pairs2.toList := by
                  rw [getElem!_pos _ j hj]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hj)
                obtain ⟨hpv, _, hpspan⟩ := buildPairs23_spec
                  (fun i hi => by rw [hst.hbrows_eq ⟨i, hi⟩]; exact (C.hvalid ⟨i, by omega⟩).1) pairs2[j]! hpm
                have hpspan' : vecQ (pairs2[j]!.vecFin a) ∈
                    Submodule.span ℚ (Set.range fun q : Fin ell => vecQ ((C.brows ⟨q.1, by omega⟩).vecFin a)) := by
                  refine Submodule.span_le.mpr ?_ hpspan
                  rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, by simp [hst.hbrows_eq k]⟩
                rw [hw_eq]
                exact (pairOk_and_oddMin_of_span hv_pos hv_inj C ht1 ht hwt_t hpv hpspan').2
              have hcond_f2 : f2CandRieszOk cands[ci]!.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs = true := by
                rw [hbr_t, hw_eq]
                exact f2CandRieszOk_necessary_any_eq hv_pos hv_inj C hsh.hr1 hsh.hr7 hsh.hra hsh.ha20 ht1 ht (fun j h1 h2 => heq_tail j h2 h1)
                  hsh.hdNum_le hsh.hdDen_pos hsh.hdDen_le hsh.hδ sh.profile sh.binomA sh.fInt sh.rieszRhs
                  hsh.hsh_prof_sz hsh.hsh_prof hsh.hsh_binomA hsh.hsh_fInt hsh.hsh_rieszRhs hst.hf2
              first | exact h1 hcond_r | exact h2 hcond_p | exact h3 hcond_np | exact h4 hcond_f2
      obtain ⟨ha_v, ha_desc, ha_ex, ha_top, ha_mem⟩ := hav_inv (cands.size - startIdx) (by omega)
      have hav0_inv : AvailInv ell C avRes.1 :=
        ⟨hell2, hellr, huSeq_a, heq_tail, ha_v, ha_desc, fun q hq => let ⟨_, _, _, hs⟩ := ha_ex q hq; hs,
         fun t ht ht1 => by
           obtain ⟨ci, hci1, hci2, hcie⟩ := hcanon_in_cands t ht ht1
           exact ha_mem t ht ht1 ⟨ci, by omega, hci1, hcie⟩⟩
      obtain ⟨idx0, hidx0_lt, hidx0_br, hidx0_mono, _, hrem_le_sz⟩ := avail_locate_canonical hav0_inv
      have hsz_not_lt : ¬ (avRes.1.size < rem) := by omega
      have htop_not_lt : ¬ (prodTopNat avRes.2 rem < rhsRem) := by
        have hhad := gramMat_det_mul_pow_le_prod_rVal (ell := ell) hellr C.hliR
        have hdCurr_spec := hst.hbareiss.hd_spec ⟨ell, Nat.lt_succ_self ell⟩
        have hdCurr_eqR : (dCurrNat : ℝ) = prefixDet (fun k : Fin r => vecR ((C.brows k).vecFin a)) ell (by omega) := by
          have hd_pos : 0 ≤ (st.dPrev[ell]!).toInt := by have h1 := hdCurr_spec.2.1; dsimp at h1; omega
          have : (dCurrNat : ℝ) = ((st.dPrev[ell]!).toInt : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hd_pos
          rw [this, hdCurr_spec.1]; rfl
        have hLHS : ((rhsRem : ℕ) : ℝ) ≤
            prefixDet (fun k : Fin r => vecR ((C.brows k).vecFin a)) ell (by omega) ^ (rem - 1) *
              (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det := by
          dsimp only [rhsRem]; rw [hsh.hsh_gMin, powNat_eq, ← hdCurr_eqR]
          have hmul : (dCurrNat : ℝ) ^ (rem - 1) * ((maxg + 1 : ℕ) : ℝ) ≤
              (dCurrNat : ℝ) ^ (rem - 1) * (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det :=
            mul_le_mul_of_nonneg_left hdet_ge (by positivity)
          push_cast at hmul ⊢; linarith
        have hRHS : (∏ k : Fin rem,
              (prefixDet (fun j : Fin r => vecR ((C.brows j).vecFin a)) ell (by omega) *
                normSq (orthProj (fun j : Fin ell => vecR ((C.brows ⟨j.1, by omega⟩).vecFin a))
                  (vecR ((C.brows ⟨ell + k.1, by omega⟩).vecFin a))))) =
            ((∏ k : Fin rem, ((avRes.1[idx0 k]'(hidx0_lt k)).rVal).toInt.toNat : ℕ) : ℝ) := by
          push_cast; refine Finset.prod_congr rfl fun k _ => ?_
          have hsp := hav0_inv.hrVal_spec (idx0 k) (hidx0_lt k)
          have hnn : (((avRes.1[idx0 k]'(hidx0_lt k)).rVal).toInt.toNat : ℝ) =
              (((avRes.1[idx0 k]'(hidx0_lt k)).rVal).toInt : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsp.2
          rw [hnn, hsp.1, hidx0_br k]; rfl
        have hprod_ge : rhsRem ≤ ∏ k : Fin rem, ((avRes.1[idx0 k]'(hidx0_lt k)).rVal).toInt.toNat := by
          have hR : ((rhsRem : ℕ) : ℝ) ≤ ((∏ k : Fin rem, ((avRes.1[idx0 k]'(hidx0_lt k)).rVal).toInt.toNat : ℕ) : ℝ) := by
            rw [← hRHS]; exact le_trans hLHS hhad
          exact_mod_cast hR
        let S0 : Finset (Fin (avRes.1.toList.map AvailCand.rVal).length) :=
          Finset.univ.image fun k : Fin rem => ⟨idx0 k, by simpa using hidx0_lt k⟩
        have hinj0 : Function.Injective (fun k : Fin rem => (⟨idx0 k, by simpa using hidx0_lt k⟩ : Fin (avRes.1.toList.map AvailCand.rVal).length)) :=
          fun k1 k2 heq => by
            by_contra hne
            have hval : idx0 k1 = idx0 k2 := congrArg Fin.val heq
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · have := hidx0_mono k1 k2 hlt; omega
            · have := hidx0_mono k2 k1 hgt; omega
        have hS0_card : S0.card = rem := by rw [Finset.card_image_of_injective _ hinj0, Finset.card_fin]
        have htop_bd := ha_top.hbound rem le_rfl S0 hS0_card (fun q _ => by
          simp only [List.getElem_map, Array.getElem_toList]
          have hql : q.1 < avRes.1.size := by have := q.2; simp at this; exact this
          exact (hav0_inv.hrVal_spec q.1 hql).2)
        have hS0_eq : ∏ q ∈ S0, ((avRes.1.toList.map AvailCand.rVal)[q.1]'q.2).toInt.toNat =
            ∏ k : Fin rem, ((avRes.1[idx0 k]'(hidx0_lt k)).rVal).toInt.toNat := by
          dsimp only [S0]; rw [Finset.prod_image (fun _ _ _ _ h => hinj0 h)]
          refine Finset.prod_congr rfl fun k _ => by simp
        rw [prodTopNat_eq avRes.2 rem ha_top.hnn]; rw [hS0_eq] at htop_bd
        have hle2 : rhsRem ≤ ∏ i : Fin rem, (avRes.2[i.1]!).toInt.toNat := le_trans hprod_ge htop_bd
        omega
      -- Substitute `avRes` into `hret` and apply `searchEqTail_sound`!
      dsimp only [Id.run, pure] at hav_loop_eq
      rw [hav_loop_eq] at hret
      simp only [hsz_not_lt, htop_not_lt, ↓reduceIte] at hret
      exact hno (searchEqTail_sound hv_pos hv_inj hce C hsh rem ell st avRes.1 hst hav0_inv hret)
    -- Branch B: General `kNew` / `ci` double loop!
    simp only [heqT, Bool.false_eq_true, ↓reduceIte] at hret
    -- Evaluate `remMaxSum = ∑ i : Fin (r - (ell + 1)), sh.profile[ell + 1 + i.1]!`!
    have hremMax_eq : Id.run (forIn [ell + 1 : r] (0 : ℕ) fun i s => pure (ForInStep.yield (s + sh.profile[i]!))) =
        ∑ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩) := by
      have h1 := forIn_range_foldl (ell + 1) r (0 : ℕ) (fun i s => s + sh.profile[i]!)
      rw [h1]
      have hgen : ∀ d (hd : ell + 1 + d ≤ r),
          ((List.range d).map (· + (ell + 1))).foldl (fun s i => s + sh.profile[i]!) 0 =
            ∑ i : Fin d, l1Weight (h ⟨ell + 1 + i.1, by omega⟩) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil,
            ihd (by omega), Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]; rw [show d + (ell + 1) = ell + 1 + d by omega, hsh.hsh_prof (ell + 1 + d) (by omega)]
      exact hgen (r - (ell + 1)) (by omega)
    dsimp only [Id.run, pure] at hremMax_eq
    set remMaxSum := ∑ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩)
    set minKNew := (a - u) - min (a - u) remMaxSum
    set maxKNew := min w (a - u)
    let k0 := C.kNews ⟨ell, hellr⟩
    have hk0_lo : minKNew ≤ k0 := by
      have hrem := C.rem_u_le_sum_wt ell hellr
      rw [← hst.huCurr_eq] at hrem; dsimp only [minKNew, remMaxSum, k0]; omega
    have hk0_hi : k0 < maxKNew + 1 := by
      have hkl := C.hk_le ⟨ell, hellr⟩
      rw [← hst.huCurr_eq] at hkl; dsimp only [maxKNew, k0]; rw [show w = l1Weight (h ⟨ell, hellr⟩) from hw_eq]; omega
    -- Visit `kNew = k0` in the outer `for kNew in [minKNew : maxKNew + 1]` loop!
    let ciStep (kNew ci : ℕ) : ForInStep (Option Bool × Unit) :=
      let cands := sh.cands.get ell u kNew
      let br := cands[ci]!
      if (ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks br) = true then ForInStep.yield (none, ())
      else
        let rv := computeR br ell a st.dPrev st.uRows
        if (rv < rThresh || rv <= 0) = true then ForInStep.yield (none, ())
        else if (!allPairOk st.brows ell br) = true then ForInStep.yield (none, ())
        else if (!allPairOkOddMin pairs2 br (UInt32.ofNat w)) = true then ForInStep.yield (none, ())
        else if (!f2CandRieszOk br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs) = true then ForInStep.yield (none, ())
        else
          let browsNew := st.brows.set! ell br
          if (ell + 1 == r) = true then
            if (u + kNew == a) = true then
              if (!evalLeaf sh browsNew rv) = true then ForInStep.done (some false, ())
              else ForInStep.yield (none, ())
            else ForInStep.yield (none, ())
          else
            match pushOrthRow br ell a st.dPrev st.uRows with
            | none => ForInStep.done (some false, ())
            | some (dNew, uNew) =>
              if dNew < rThresh then ForInStep.yield (none, ())
              else
                match f2PushAndCheck br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs with
                | none => ForInStep.yield (none, ())
                | some f2New =>
                  let blocksNew := refineBlocks st.blocks br u kNew
                  if ((ell >= 1 && ell < r - 1) && !checkTernarySpanFast browsNew sh.profile (ell + 1) (u + kNew) false sh.dNum sh.dDen) = true then
                    ForInStep.yield (none, ())
                  else
                    let dPrevNew := st.dPrev.set! (ell + 1) dNew
                    let uRowsNew := forIn (m := Id) [0 : a] st.uRows fun c arr => ForInStep.yield (arr.set! (ell * a + c) uNew[c]!)
                    let stNew : DfsState := {
                      brows := browsNew, kNews := st.kNews.set! ell kNew, uCurr := u + kNew,
                      dPrev := dPrevNew, uRows := uRowsNew, blocks := blocksNew, f2 := f2New
                    }
                    if (!searchRec fuel' (ell + 1) sh stNew) = true then ForInStep.done (some false, ())
                    else ForInStep.yield (none, ())
    let kStep (kNew : ℕ) (_ : Unit) : Option Bool × Unit :=
      let enforceLex := ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0
      let cands := sh.cands.get ell u kNew
      let startIdx := if enforceLex then findLexStart cands st.brows[ell - 1]! else 0
      forIn (m := Id) [startIdx : cands.size] ((none : Option Bool), ()) fun ci _ => ciStep kNew ci
    -- Inner loop only produces `(none, ())` or `(some false, ())`!
    have hci_only : ∀ (kNew ci : ℕ),
        (∀ o u_, ciStep kNew ci = ForInStep.yield (o, u_) → o = none) ∧
        (∀ o u_, ciStep kNew ci = ForInStep.done (o, u_) → o = some false) := by
      intro kNew ci; dsimp only [ciStep]
      have hy : (∀ o u_, ForInStep.yield ((none : Option Bool), ()) = ForInStep.yield (o, u_) → o = none) ∧
                (∀ o u_, ForInStep.yield ((none : Option Bool), ()) = ForInStep.done (o, u_) → o = some false) :=
        ⟨(fun _ _ h => by cases h; rfl), (fun _ _ h => by cases h)⟩
      have hd : (∀ o u_, ForInStep.done (some false, ()) = ForInStep.yield (o, u_) → o = none) ∧
                (∀ o u_, ForInStep.done (some false, ()) = ForInStep.done (o, u_) → o = some false) :=
        ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
      by_cases h1 : (ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks (sh.cands.get ell u kNew)[ci]!) = true
      · simp only [h1, ↓reduceIte]; exact hy
      simp only [h1]
      by_cases h2 : (computeR (sh.cands.get ell u kNew)[ci]! ell a st.dPrev st.uRows < rThresh || computeR (sh.cands.get ell u kNew)[ci]! ell a st.dPrev st.uRows <= 0) = true
      · simp only [h2, ↓reduceIte]; exact hy
      simp only [h2]
      by_cases h3 : (!allPairOk st.brows ell (sh.cands.get ell u kNew)[ci]!) = true
      · simp only [h3, ↓reduceIte]; exact hy
      simp only [h3]
      by_cases h4 : (!allPairOkOddMin pairs2 (sh.cands.get ell u kNew)[ci]! (UInt32.ofNat w)) = true
      · simp only [h4, ↓reduceIte]; exact hy
      simp only [h4]
      by_cases h5 : (!f2CandRieszOk (sh.cands.get ell u kNew)[ci]!.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs) = true
      · simp only [h5, ↓reduceIte]; exact hy
      simp only [h5]
      by_cases hleaf : (ell + 1 == r) = true
      · simp only [hleaf, ↓reduceIte]
        by_cases hu_eq : (u + kNew == a) = true
        · simp only [hu_eq, ↓reduceIte]
          by_cases hev : (!evalLeaf sh (st.brows.set! ell (sh.cands.get ell u kNew)[ci]!) (computeR (sh.cands.get ell u kNew)[ci]! ell a st.dPrev st.uRows)) = true
          · simp only [hev, ↓reduceIte]; exact hd
          · simp only [hev]; exact hy
        · simp only [hu_eq]; exact hy
      simp only [hleaf]
      cases pushOrthRow (sh.cands.get ell u kNew)[ci]! ell a st.dPrev st.uRows with
      | none => exact hd
      | some du =>
        rcases du with ⟨dNew, uNew⟩; dsimp only
        by_cases h6 : dNew < rThresh
        · simp only [h6, ↓reduceIte]; exact hy
        simp only [h6]
        cases f2PushAndCheck (sh.cands.get ell u kNew)[ci]!.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs with
        | none => exact hy
        | some f2New =>
          dsimp only
          by_cases h7 : (ell >= 1 && ell < r - 1 && !checkTernarySpanFast (st.brows.set! ell (sh.cands.get ell u kNew)[ci]!) sh.profile (ell + 1) (u + kNew) false sh.dNum sh.dDen) = true
          · simp only [h7, ↓reduceIte]; exact hy
          simp only [h7]
          by_cases hrec : (!searchRec fuel' (ell + 1) sh
            { brows := st.brows.set! ell (sh.cands.get ell u kNew)[ci]!, kNews := st.kNews.set! ell kNew,
              uCurr := u + kNew, dPrev := st.dPrev.set! (ell + 1) dNew,
              uRows := forIn (m := Id) [0 : a] st.uRows fun c arr => ForInStep.yield (arr.set! (ell * a + c) uNew[c]!),
              blocks := refineBlocks st.blocks (sh.cands.get ell u kNew)[ci]! u kNew, f2 := f2New }) = true
          · simp only [hrec, ↓reduceIte]; exact hd
          · simp only [hrec]; exact hy
    -- Notice in `searchRec`, the outer `for kNew` wraps the inner `for ci` via `match inner.1 with | some r => done (some r, ()) | none => yield (none, ())`!
    let kWrap (kNew : ℕ) (_ : Unit) : ForInStep (Option Bool × Unit) :=
      match (kStep kNew ()).1 with
      | some res => ForInStep.done (some res, ())
      | none => ForInStep.yield (none, ())
    have hk_ne : (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option Bool), ()) fun kNew p => kWrap kNew p.2).1 ≠ some false := by
      intro hbad
      rw [hremMax_eq] at hret
      have hloop_eq : (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option Bool), ()) fun kNew p => kWrap kNew p.2) =
          (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option Bool), ()) fun kNew _ =>
            match kStep kNew () with
            | (some res, ()) => ForInStep.done (some res, ())
            | (none, ()) => ForInStep.yield (none, ())) := by
        apply congrArg (fun g => forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option Bool), ()) g)
        funext kNew p; dsimp only [kWrap]
        rcases kStep kNew () with ⟨o, ⟨⟩⟩; cases o <;> rfl
      have hret' : (match (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option Bool), ()) fun kNew p => kWrap kNew p.2).1 with
          | some res => res | none => true) = true := by
        have houter_by : ∀ (f2 : ℕ → Option Bool × Unit → ForInStep (Option Bool × Unit)),
            (∀ kNew p, kWrap kNew p.2 = f2 kNew p) →
            forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option Bool), ()) (fun kNew p => kWrap kNew p.2) =
            forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option Bool), ()) f2 :=
          fun _ hf => by congr 1; funext kNew p; exact hf kNew p
        have hci_by : ∀ (kNew : ℕ) (fci : ℕ → Option Bool × Unit → ForInStep (Option Bool × Unit)),
            (∀ ci q, ciStep kNew ci = fci ci q) →
            forIn (m := Id) [if (ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0) = true then findLexStart (sh.cands.get ell u kNew) st.brows[ell - 1]! else 0 : (sh.cands.get ell u kNew).size] ((none : Option Bool), ()) (fun ci _ => ciStep kNew ci) =
            forIn (m := Id) [if (ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0) = true then findLexStart (sh.cands.get ell u kNew) st.brows[ell - 1]! else 0 : (sh.cands.get ell u kNew).size] ((none : Option Bool), ()) fci :=
          fun _ _ hf => by congr 1; funext ci q; exact hf ci q
        split at hret
        rename_i rb hr
        suffices h1 : (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option Bool), ()) fun kNew p => kWrap kNew p.2).1 = some rb by
          rw [h1]; exact hret
        refine Eq.trans ?_ hr; apply congrArg Prod.fst; apply houter_by; rotate_left
        rename_i hr
        suffices h1 : (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option Bool), ()) fun kNew p => kWrap kNew p.2).1 = none by
          rw [h1]
        refine Eq.trans ?_ hr; apply congrArg Prod.fst; apply houter_by
        all_goals (
          intro kNew p; dsimp only [kWrap, kStep]
          cases hci : forIn (m := Id) [if (ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0) = true then findLexStart (sh.cands.get ell u kNew) st.brows[ell - 1]! else 0 : (sh.cands.get ell u kNew).size] ((none : Option Bool), ()) (fun ci _ => ciStep kNew ci) with
          | mk oci uci =>
            cases oci
            dsimp only; split
            rename_i r2 hr2; exfalso; suffices hbad : (none, uci).1 = some r2 by cases hbad
            rw [← hci]; refine Eq.trans ?_ hr2; apply congrArg Prod.fst; apply hci_by; rotate_left
            rename_i hr2; rfl
            rename_i r1; dsimp only; split
            rename_i r2 hr2
            suffices h1 : some r1 = some r2 by cases h1; rfl
            rw [show some r1 = (some r1, uci).1 from rfl, ← hci]
            refine Eq.trans ?_ hr2; apply congrArg Prod.fst; apply hci_by; rotate_left
            rename_i hr2; exfalso; suffices hbad : (some r1, uci).1 = none by cases hbad
            rw [← hci]; refine Eq.trans ?_ hr2; apply congrArg Prod.fst; apply hci_by
            all_goals (
              intro ci q; dsimp only [ciStep]
              by_cases h1 : (ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks (sh.cands.get ell u kNew)[ci]!) = true
              · simp only [h1, ↓reduceIte]
              simp only [h1]
              by_cases h2 : (computeR (sh.cands.get ell u kNew)[ci]! ell a st.dPrev st.uRows < rThresh || computeR (sh.cands.get ell u kNew)[ci]! ell a st.dPrev st.uRows <= 0) = true
              · simp only [h2, ↓reduceIte]
              simp only [h2]
              by_cases h3 : (!allPairOk st.brows ell (sh.cands.get ell u kNew)[ci]!) = true
              · simp only [h3, ↓reduceIte]
              simp only [h3]
              by_cases h4 : (!allPairOkOddMin pairs2 (sh.cands.get ell u kNew)[ci]! (UInt32.ofNat w)) = true
              · simp only [h4, ↓reduceIte]
              simp only [h4]
              by_cases h5 : (!f2CandRieszOk (sh.cands.get ell u kNew)[ci]!.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs) = true
              · simp only [h5, ↓reduceIte]
              simp only [h5]
              by_cases hleaf : (ell + 1 == r) = true
              · simp only [hleaf, ↓reduceIte]
              simp only [hleaf]
              cases pushOrthRow (sh.cands.get ell u kNew)[ci]! ell a st.dPrev st.uRows with
              | none => rfl
              | some du =>
                rcases du with ⟨dNew, uNew⟩; dsimp only
                by_cases h6 : dNew < rThresh
                · simp only [h6, ↓reduceIte]
                simp only [h6, ↓reduceIte]
                cases f2PushAndCheck (sh.cands.get ell u kNew)[ci]!.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs with
                | none => rfl
                | some f2New =>
                  dsimp only
                  by_cases h7a : (decide (ell ≥ 1) && decide (ell < r - 1)) = true
                  · simp only [h7a, Bool.true_and, ↓reduceIte]
                  · simp only [h7a, Bool.false_and, Bool.false_eq_true, ↓reduceIte]))
      rw [hbad] at hret'; cases hret'
    have hkWrap_inv : ∀ kNew, minKNew ≤ kNew → kNew < k0 →
        (∀ o u_, kWrap kNew () = ForInStep.yield (o, u_) → o = none) ∧
        (∀ o u_, kWrap kNew () = ForInStep.done (o, u_) → o = some false) := fun kNew _ _ => by
      -- Every `kStep kNew ()` has `.1 = none ∨ .1 = some false`!
      have hks_opt : (kStep kNew ()).1 = none ∨ (kStep kNew ()).1 = some false := by
        dsimp only [kStep]
        set lo := if (ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0) = true
          then findLexStart (sh.cands.get ell u kNew) st.brows[ell - 1]! else 0
        set hi := (sh.cands.get ell u kNew).size
        have hrew := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) ([lo : hi] : Std.Legacy.Range) ((none : Option Bool), ())
          (fun ci _ => ciStep kNew ci)
        rw [hrew]
        have hgo : ∀ (l : List ℕ),
            (forIn (m := Id) l ((none : Option Bool), ()) fun ci _ => ciStep kNew ci).1 = none ∨
            (forIn (m := Id) l ((none : Option Bool), ()) fun ci _ => ciStep kNew ci).1 = some false := by
          intro l; induction l with
          | nil => exact Or.inl rfl
          | cons ci cis ihc =>
            rw [List.forIn_cons]; dsimp only [bind, pure]
            cases hst_ci : ciStep kNew ci with
            | done p =>
              rcases p with ⟨o, u_⟩
              have hof := (hci_only kNew ci).2 o u_ hst_ci
              subst hof; right; rfl
            | yield p =>
              rcases p with ⟨o, u_⟩
              have hon := (hci_only kNew ci).1 o u_ hst_ci
              subst hon; exact ihc
        exact hgo _
      dsimp only [kWrap]
      rcases hks_opt with h | h <;> rw [h]
      · exact ⟨(fun _ _ he => by cases he; rfl), (fun _ _ he => by cases he)⟩
      · exact ⟨(fun _ _ he => by cases he), (fun _ _ he => by cases he; rfl)⟩
    obtain ⟨_, _, hk0_not_done⟩ := forIn_range_early_visit minKNew (maxKNew + 1) k0 hk0_lo hk0_hi ()
      (fun _ _ => True) trivial kWrap (fun kNew _ h1 h2 _ => ⟨fun o u_ h => ⟨(hkWrap_inv kNew h1 h2).1 o u_ h, trivial⟩,
        (hkWrap_inv kNew h1 h2).2⟩) hk_ne
    have hkStep0_ne : (kStep k0 ()).1 ≠ some false := fun hbad => hk0_not_done () (by dsimp only [kWrap]; rw [hbad])
    -- Now locate `C.brows ⟨ell, hellr⟩` inside `cands0 := sh.cands.get ell u k0` at index `ci0 ≥ startIdx0`!
    have hcands0_eq : sh.cands.get ell u k0 = generateRows ell u w k0 := by
      rw [hsh.hsh_cands]
      have hu_lo : sh.profile[0]! ≤ u := by
        dsimp only [u]; rw [hsh.hsh_prof 0 (by omega), ← (C.hrow0 (by omega)).1, hst.huCurr_eq]
        exact C.uSeq_mono (Fin.mk_le_mk.mpr hst.hell1)
      have hu_hi : u ≤ min (∑ i : Fin ell, sh.profile[i.1]!) a := by
        dsimp only [u]; refine le_min ?_ ?_
        · rw [hst.huCurr_eq]
          exact le_trans (C.uSeq_le_sum_wt ell (by omega)) (le_of_eq (Finset.sum_congr rfl fun i _ => (hsh.hsh_prof i.1 (by omega)).symm))
        · rw [hst.huCurr_eq]
          have h1 := C.uSeq_mono (i := ⟨ell, by omega⟩) (j := ⟨r, Nat.lt_succ_self r⟩) (Fin.mk_le_mk.mpr (by omega))
          rwa [C.hur] at h1
      have hk_lo' : (a - u) - min (a - u) (∑ i : Fin (sh.profile.size - (ell + 1)), sh.profile[ell + 1 + i.1]!) ≤ k0 := by
        have hsum_eq : ∑ i : Fin (sh.profile.size - (ell + 1)), sh.profile[ell + 1 + i.1]! = remMaxSum := by
          dsimp only [remMaxSum]
          have hsz_eq : sh.profile.size - (ell + 1) = r - (ell + 1) := by rw [hsh.hsh_prof_sz]
          refine Finset.sum_bij (fun i _ => Fin.cast hsz_eq i)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => (Fin.cast_injective hsz_eq) h)
            (fun i _ => ⟨Fin.cast hsz_eq.symm i, Finset.mem_univ _, by simp⟩)
            (fun i _ => hsh.hsh_prof (ell + 1 + i.1) (by have := i.2; omega))
        rw [hsum_eq]; exact hk0_lo
      exact CandTable.get_eq hst.hell1 (by rw [hsh.hsh_prof_sz]; exact hellr) hu_lo hu_hi hk_lo' (by omega)
    set cands0 := sh.cands.get ell u k0
    have hkOld_le_u : w - k0 ≤ u := by
      have hbr_v := (C.hvalid ⟨ell, hellr⟩).1
      have hu1 := C.hu_step ⟨ell, hellr⟩
      rw [← hst.huCurr_eq] at hu1
      -- `C.brows ell` has weight `w`, equals `1` on `[u, u + k0)`, `0` on `≥ u + k0`, so `w - k0` nonzeros on `[0, u)`!
      have hcnt : w = (Finset.univ.filter fun c : Fin a => (C.brows ⟨ell, hellr⟩).vec c.1 ≠ 0).card := by
        rw [hw_eq, ← (C.hvalid ⟨ell, hellr⟩).2, hbr_v.wt_eq_sum_natAbs]
        have : ∀ c : Fin a, ((C.brows ⟨ell, hellr⟩).vec c.1).natAbs = if (C.brows ⟨ell, hellr⟩).vec c.1 ≠ 0 then 1 else 0 := fun c => by
          rcases hbr_v.vec_ternary c.1 with h' | h' | h' <;> simp [h']
        simp_rw [this, ← Finset.card_filter]
      have hsub : (Finset.univ.filter fun c : Fin a => (C.brows ⟨ell, hellr⟩).vec c.1 ≠ 0) ⊆
          (Finset.univ.filter fun c : Fin a => c.1 < u + k0) := fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        by_contra hge
        exact hc (C.hrow_hi ⟨ell, hellr⟩ c.1 (by rw [hu1]; omega))
      have hcard_le : (Finset.univ.filter fun c : Fin a => c.1 < u + k0).card ≤ u + k0 := by
        refine le_trans (Finset.card_le_card_of_injOn Fin.val (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
          (fun _ _ _ _ h => Fin.ext h)) (by simp)
      have hle := le_trans (Finset.card_le_card hsub) hcard_le
      omega
    obtain ⟨hgen_v, hgen_desc, hgen_mem⟩ := generateRows_spec_of_eq hcands0_eq
      hsh.ha20 (by have := (C.hk_le ⟨ell, hellr⟩).2; rw [← hst.huCurr_eq] at this; exact this)
      (by have := (C.hk_le ⟨ell, hellr⟩).1; rw [hw_eq]; exact this) hkOld_le_u
    have hbr_mem : C.brows ⟨ell, hellr⟩ ∈ cands0.toList :=
      hgen_mem (C.brows ⟨ell, hellr⟩) (C.hvalid ⟨ell, hellr⟩).1 (by rw [(C.hvalid ⟨ell, hellr⟩).2, hw_eq])
        (fun c h1 h2 => C.hrow_new ⟨ell, hellr⟩ c (by rw [← hst.huCurr_eq]; exact h1) (by rw [C.hu_step ⟨ell, hellr⟩, ← hst.huCurr_eq]; exact h2))
        (fun c h1 => C.hrow_hi ⟨ell, hellr⟩ c (by rw [C.hu_step ⟨ell, hellr⟩, ← hst.huCurr_eq]; exact h1))
        (fun h1 => by
          subst h1
          obtain ⟨p, m, hpm, hmp, hpmu, h1p, h1m, h1z⟩ := C.hrow1 hellr
          exact ⟨p, m, by rw [hw_eq]; exact hpm, hmp, by dsimp only [u]; rw [hst.huCurr_eq]; exact hpmu,
            h1p, h1m, fun c hc1 hc2 => h1z c hc1 (by dsimp only [u] at hc2; rw [← hst.huCurr_eq]; exact hc2)⟩)
        (fun hne1 hpos => by
          have h2 : 2 ≤ ell := by have := hst.hell1; omega
          dsimp only [u]; rw [hst.huCurr_eq]
          exact C.hrow_firstNz ⟨ell, hellr⟩ h2 (by rw [← hw_eq]; exact hpos))
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hbr_mem
    obtain ⟨ci0, hci0_lt, hci0_eq⟩ := hbr_mem
    set enforceLex0 := ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && k0 == 0 && st.kNews[ell - 1]! == 0
    set startIdx0 := if enforceLex0 then findLexStart cands0 st.brows[ell - 1]! else 0
    have hstart0_le_ci0 : startIdx0 ≤ ci0 := by
      dsimp only [startIdx0]; split_ifs with henf
      · simp only [enforceLex0, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at henf
        obtain ⟨⟨⟨hell3, hprof_eq⟩, hk0_z⟩, hk_prev⟩ := henf
        have hk_prev' : C.kNews ⟨ell - 1, by omega⟩ = 0 := by rw [← hst.hkNews_eq ⟨ell - 1, by omega⟩]; exact hk_prev
        have hgt : (C.brows ⟨ell - 1, by omega⟩).gt (C.brows ⟨ell, hellr⟩) = true :=
          C.hrow_lex ⟨ell - 1, by omega⟩ ⟨ell, hellr⟩ (by dsimp; omega) (by dsimp; omega) fun j hj1 hj2 => by
            dsimp at hj1 hj2
            by_cases hje : j.1 = ell - 1
            · exact ⟨congrArg (fun x => l1Weight (h x)) (Fin.ext hje), (Fin.ext hje : j = ⟨ell - 1, by omega⟩) ▸ hk_prev'⟩
            · have hje' : j.1 = ell := by omega
              exact ⟨by rw [show j = ⟨ell, hellr⟩ from Fin.ext hje', show l1Weight (h ⟨ell, hellr⟩) = sh.profile[ell]! from hw_eq.symm, hprof_eq, hsh.hsh_prof (ell - 1) (by omega)],
                     (Fin.ext hje' : j = ⟨ell, hellr⟩) ▸ hk0_z⟩
        have hprev_eq : st.brows[ell - 1]! = C.brows ⟨ell - 1, by omega⟩ := hst.hbrows_eq ⟨ell - 1, by omega⟩
        have hfl := (findLexStart_spec (prev := st.brows[ell - 1]!) (by rw [hprev_eq]; exact (C.hvalid ⟨ell - 1, by omega⟩).1)
          (fun i hi => (hgen_v _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))).1) hgen_desc).2 ci0 hci0_lt
        rw [hprev_eq]; rw [hprev_eq, hci0_eq] at hfl
        exact hfl hgt
      · exact Nat.zero_le _
    -- Visit `ci0` inside `kStep k0 ()` via `forIn_range_early_visit`!
    dsimp only [kStep] at hkStep0_ne
    obtain ⟨_, _, hci0_not_done⟩ := forIn_range_early_visit startIdx0 cands0.size ci0 hstart0_le_ci0 hci0_lt ()
      (fun _ _ => True) trivial _ (fun ci _ _ _ _ => ⟨fun o u_ h => ⟨(hci_only k0 ci).1 o u_ h, trivial⟩, (hci_only k0 ci).2⟩) hkStep0_ne
    -- All 5 filters pass at `ci0` (`cands0[ci0]! = C.brows ⟨ell, hellr⟩`):
    have hbr0 : cands0[ci0]! = C.brows ⟨ell, hellr⟩ := by rw [getElem!_pos cands0 ci0 hci0_lt, hci0_eq]
    have hblk_false : (ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks cands0[ci0]!) = false := by
      by_cases h2 : ell ≥ 2
      · have := blocksOk_necessary C h2 hellr (by simpa [hst.huCurr_eq] using hst.hblocks hellr); simp [hbr0, this]
      · simp [h2]
    have hrv_false : (computeR cands0[ci0]! ell a st.dPrev st.uRows < rThresh || computeR cands0[ci0]! ell a st.dPrev st.uRows <= 0) = false := by
      rw [hbr0, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      rw [Int64.le_iff_toInt_le] at hrt_le_rv; rw [Int64.lt_iff_toInt_lt] at hrv_pos
      exact ⟨fun h => by have := Int64.lt_iff_toInt_lt.mp h; omega, fun h => by have := Int64.le_iff_toInt_le.mp h; omega⟩
    have hap_true : allPairOk st.brows ell cands0[ci0]! = true := by
      rw [hbr0, allPairOk_iff]; intro j hj; rw [hst.hbrows_eq ⟨j, hj⟩]
      exact (pairOk_and_oddMin_of_span hv_pos hv_inj C le_rfl hellr rfl (C.hvalid ⟨j, by omega⟩).1
        (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)).1
    have hapm_true : allPairOkOddMin pairs2 cands0[ci0]! (UInt32.ofNat w) = true := by
      rw [hbr0, allPairOkOddMin_iff]; intro j hj
      have hpm : pairs2[j]! ∈ pairs2.toList := by rw [getElem!_pos _ j hj]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hj)
      obtain ⟨hpv, _, hpspan⟩ := buildPairs23_spec
        (fun i hi => by rw [hst.hbrows_eq ⟨i, hi⟩]; exact (C.hvalid ⟨i, by omega⟩).1) pairs2[j]! hpm
      have hpspan' : vecQ (pairs2[j]!.vecFin a) ∈
          Submodule.span ℚ (Set.range fun q : Fin ell => vecQ ((C.brows ⟨q.1, by omega⟩).vecFin a)) := by
        refine Submodule.span_le.mpr ?_ hpspan; rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, by simp [hst.hbrows_eq k]⟩
      rw [hw_eq]; exact (pairOk_and_oddMin_of_span hv_pos hv_inj C le_rfl hellr rfl hpv hpspan').2
    have hf2c_true : f2CandRieszOk cands0[ci0]!.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs = true := by
      rw [hbr0, hw_eq]
      exact f2CandRieszOk_necessary hv_pos hv_inj C hsh.hr1 hsh.hr7 hsh.hra hsh.ha20 hellr
        hsh.hdNum_le hsh.hdDen_pos hsh.hdDen_le hsh.hδ sh.profile sh.binomA sh.fInt sh.rieszRhs
        hsh.hsh_prof_sz hsh.hsh_prof hsh.hsh_binomA hsh.hsh_fInt hsh.hsh_rieszRhs hst.hf2
    let browsNew := st.brows.set! ell cands0[ci0]!
    have hbrowsNew_eq : ∀ k : Fin (ell + 1), browsNew[k.1]! = C.brows ⟨k.1, by omega⟩ := fun k => by
      by_cases hk : k.1 < ell
      · dsimp only [browsNew]; rw [array_getElem!_set!_of_ne _ _ _ _ (by omega)]; exact hst.hbrows_eq ⟨k.1, hk⟩
      · have hke : k.1 = ell := by have := k.2; omega
        have hceq : (⟨k.1, by omega⟩ : Fin r) = ⟨ell, hellr⟩ := Fin.ext hke
        rw [hceq]; dsimp only [browsNew]
        rw [hke, array_getElem!_set!_self _ ell _ (by rw [hst.hbrows_sz]; exact hellr), hbr0]
    have hce0 : sh.cands.get ell u k0 = cands0 := rfl
    -- Subcase B1: `ell + 1 = r` (leaf!)
    by_cases hleaf : ell + 1 = r
    · have huNext_a : u + k0 = a := by
        have hstep := C.hu_step ⟨ell, hellr⟩
        rw [← hst.huCurr_eq] at hstep
        have heq : (⟨ell + 1, by omega⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hleaf
        rw [heq, C.hur] at hstep; exact hstep.symm
      have heval_t : evalLeaf sh browsNew (computeR cands0[ci0]! ell a st.dPrev st.uRows) = true := by
        by_contra hf
        have hbf := Bool.eq_false_iff.mpr hf
        dsimp only [browsNew] at hbf
        apply hci0_not_done ()
        dsimp only [ciStep]
        simp only [hce0, hblk_false, hrv_false, hap_true, hapm_true, hf2c_true, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
          show (ell + 1 == r) = true by simp [hleaf], huNext_a, beq_self_eq_true, hbf, Bool.not_false]
      obtain ⟨_, hdet_snoc, _⟩ := computeR_spec hst.hbareiss (br := cands0[ci0]!) (by rw [hbr0]; exact (C.hvalid ⟨ell, hellr⟩).1)
      have hdet_eq : (gramMat (fun k : Fin r => vecR ((C.brows k).vecFin a))).det =
          ((computeR cands0[ci0]! ell a st.dPrev st.uRows).toInt : ℝ) := by
        rw [hdet_snoc]
        have hfeq : (fun k : Fin r => vecR ((C.brows k).vecFin a)) =
            (Fin.snoc (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
              (vecR (cands0[ci0]!.vecFin a))) ∘ Fin.cast hleaf.symm := by
          funext k; by_cases hk : k.1 < ell
          · simp only [Function.comp_apply, show Fin.cast hleaf.symm k = Fin.castSucc ⟨k.1, hk⟩ from Fin.ext rfl, Fin.snoc_castSucc]
          · simp only [Function.comp_apply, show Fin.cast hleaf.symm k = Fin.last ell from Fin.ext (by simp; omega), Fin.snoc_last, hbr0]
            have hk_eq : k.1 = ell := by have := k.2; omega
            rw [show k = ⟨ell, hellr⟩ from Fin.ext hk_eq]
        rw [hfeq]
        have hsub : gramMat ((Fin.snoc (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
              (vecR (cands0[ci0]!.vecFin a))) ∘ Fin.cast hleaf.symm) =
            (gramMat (Fin.snoc (fun k : Fin ell => vecR ((C.brows ⟨k.1, by omega⟩).vecFin a))
              (vecR (cands0[ci0]!.vecFin a)))).submatrix (Fin.cast hleaf.symm) (Fin.cast hleaf.symm) := by
          ext i j; rfl
        rw [hsub]
        exact Matrix.det_submatrix_equiv_self (finCongr hleaf.symm) _
      have hrv_posZ : 0 < (computeR cands0[ci0]! ell a st.dPrev st.uRows).toInt := by
        rw [hbr0]; exact Int64.lt_iff_toInt_lt.mp hrv_pos
      exact hno (evalLeaf_sound hsh.hn hsh.hr1 hsh.hr7 hsh.hra hsh.ha20 hv_pos hv_inj hce C
        hsh.hsh_r hsh.hsh_a hsh.hsh_gMin hsh.hsh_gMinI64 (fun k => hsh.hsh_prof k.1 k.2)
        (fun _ _ => by rw [hsh.hsh_dNum, hsh.hsh_dDen]; exact hsh.hδ)
        hsh.hsh_certs hsh.hcerts_ok (by simp [browsNew, hst.hbrows_sz])
        (fun k => by simpa [hleaf] using hbrowsNew_eq ⟨k.1, by omega⟩) hrv_posZ hdet_eq heval_t)
    -- Subcase B2: `ell + 1 < r` (recurse!)
    have hell_lt_r1 : ell + 1 < r := by omega
    cases hpush : pushOrthRow cands0[ci0]! ell a st.dPrev st.uRows with
    | none =>
      exfalso; apply hci0_not_done ()
      dsimp only [ciStep]
      simp only [hce0, hblk_false, hrv_false, hap_true, hapm_true, hf2c_true, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
        show (ell + 1 == r) = false by simp; omega, hpush]
    | some du =>
      rcases du with ⟨dNew, uNew⟩
      obtain ⟨hdNew_eq, _, _, hbareiss_new⟩ :=
        pushOrthRow_spec hst.hbareiss (by rw [hbr0]; exact (C.hvalid ⟨ell, hellr⟩).1) hpush
          (by rw [hst.hdPrev_sz]; omega) (by rw [hst.huRows_sz]; exact Nat.mul_le_mul_right a (by omega))
      have hdNew_not_lt : ¬ (dNew < rThresh) := by
        rw [Int64.le_iff_toInt_le] at hrt_le_rv
        intro h; have h1 := Int64.lt_iff_toInt_lt.mp h; rw [hdNew_eq, hbr0] at h1; omega
      obtain ⟨f2New, hf2_push, hf2_inv_new⟩ := f2PushAndCheck_necessary hv_pos hv_inj C hsh.hr1 hsh.hr7 hsh.hra hsh.ha20
        hellr hsh.hdNum_le hsh.hdDen_pos hsh.hdDen_le hsh.hδ sh.profile sh.binomA sh.fInt sh.rieszRhs
        hsh.hsh_prof_sz hsh.hsh_prof hsh.hsh_binomA hsh.hsh_fInt hsh.hsh_rieszRhs hst.hf2
      rw [← hbr0, ← hw_eq] at hf2_push
      have huNext_eq : u + k0 = C.uSeq ⟨ell + 1, by omega⟩ := by
        dsimp only [u]; rw [C.hu_step ⟨ell, hellr⟩, hst.huCurr_eq]
      have hts_ok : checkTernarySpanFast browsNew sh.profile (ell + 1) (u + k0) false sh.dNum sh.dDen = true :=
        checkTernarySpanFast_necessary hsh.hn hsh.hr7 hsh.hra hsh.ha20 (by omega) (by omega)
          (by rw [huNext_eq]; have h1 := C.uSeq_mono (i := ⟨ell + 1, by omega⟩) (j := ⟨r, Nat.lt_succ_self r⟩) (Fin.mk_le_mk.mpr (by omega)); rwa [C.hur] at h1)
          hv_pos hv_inj C
          (fun k c hc => C.hrow_hi ⟨k.1, by omega⟩ c (by
            have h1 := C.uSeq_mono (i := ⟨k.1 + 1, by omega⟩) (j := ⟨ell + 1, by omega⟩) (Fin.mk_le_mk.mpr (by have := k.2; omega))
            rw [← huNext_eq] at h1; exact le_trans h1 hc))
          (by simp [browsNew, hst.hbrows_sz]; omega) hbrowsNew_eq
          (fun k => hsh.hsh_prof k.1 (by omega)) false (fun h => Bool.noConfusion h) sh.dNum sh.dDen (fun h => Bool.noConfusion h)
      let stNew : DfsState := {
        brows := browsNew, kNews := st.kNews.set! ell k0, uCurr := u + k0,
        dPrev := st.dPrev.set! (ell + 1) dNew,
        uRows := forIn (m := Id) [0 : a] st.uRows fun c arr => ForInStep.yield (arr.set! (ell * a + c) uNew[c]!),
        blocks := refineBlocks st.blocks cands0[ci0]! u k0, f2 := f2New
      }
      have hstNew_inv : DfsInv (ell + 1) dNum dDen C stNew := by
        have hsnoc_eq : Fin.snoc (fun k : Fin ell => (C.brows ⟨k.1, by omega⟩).vecFin a) (cands0[ci0]!.vecFin a) =
            (fun k : Fin (ell + 1) => (C.brows ⟨k.1, by omega⟩).vecFin a) := by
          funext k; by_cases hk : k.1 < ell
          · rw [show k = Fin.castSucc ⟨k.1, hk⟩ from Fin.ext rfl, Fin.snoc_castSucc]; rfl
          · have hke : k.1 = ell := by have := k.2; omega
            rw [show k = Fin.last ell from Fin.ext hke, Fin.snoc_last, hbr0]; rfl
        refine ⟨by omega, by omega, by simp [stNew, browsNew, hst.hbrows_sz], hbrowsNew_eq,
          by simp [stNew, hst.hkNews_sz], fun k => ?_, huNext_eq,
          by simp [stNew, hst.hdPrev_sz],
          by dsimp only [stNew]; exact (uRows_update_size (by rw [hst.huRows_sz]; exact Nat.mul_le_mul_right a (by omega))).trans hst.huRows_sz,
          by rwa [hsnoc_eq] at hbareiss_new, ?_, hf2_inv_new⟩
        · by_cases hk : k.1 < ell
          · dsimp only [stNew]; rw [array_getElem!_set!_of_ne _ _ _ _ (by omega)]; exact hst.hkNews_eq ⟨k.1, hk⟩
          · have hke : k.1 = ell := by have := k.2; omega
            have hceq : (⟨k.1, by omega⟩ : Fin r) = ⟨ell, hellr⟩ := Fin.ext hke
            rw [hceq]; dsimp only [stNew]
            rw [hke, array_getElem!_set!_self _ ell _ (by rw [hst.hkNews_sz]; exact hellr)]
        · intro _
          exact refineBlocks_spec hsh.ha20 (by have := (C.hk_le ⟨ell, hellr⟩).2; rw [← hst.huCurr_eq] at this; exact this)
            (by rw [hbr0]; exact (C.hvalid ⟨ell, hellr⟩).1)
            (fun k hk c hc => by
              simp only [show k < r by omega, ↓reduceDIte]
              exact C.hrow_hi ⟨k, by omega⟩ c (by
                have h1 := C.uSeq_mono (i := ⟨k + 1, by omega⟩) (j := ⟨ell, by omega⟩) (Fin.mk_le_mk.mpr (by omega))
                rw [← hst.huCurr_eq] at h1; exact le_trans h1 hc))
            (fun c hc1 hc2 => by
              rw [hbr0]; exact C.hrow_new ⟨ell, hellr⟩ c (by rw [← hst.huCurr_eq]; exact hc1)
                (by rw [C.hu_step ⟨ell, hellr⟩, ← hst.huCurr_eq]; exact hc2))
            (hst.hblocks hellr)
            (fun k _ => by
              by_cases hke : k = ell
              · subst hke; simp [hellr, hbr0]
              · simp [hke])
      have hrec_t : searchRec fuel' (ell + 1) sh stNew = true := by
        by_contra hf
        have hbf := Bool.eq_false_iff.mpr hf
        dsimp only [browsNew] at hts_ok
        dsimp only [stNew, browsNew] at hbf
        apply hci0_not_done ()
        dsimp only [ciStep]
        simp only [hce0, hblk_false, hrv_false, hap_true, hapm_true, hf2c_true, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
          show (ell + 1 == r) = false by simp; omega, hpush, hdNew_not_lt, hf2_push, hts_ok, Bool.and_false, hbf, Bool.not_false]
      exact hno (ih (ell + 1) stNew hstNew_inv hrec_t)

/-! ## §6E. Initialization (`initProfile_inv`) & Task Expansion (`expandTasks_sound`) -/

/-- Extract all parameter bounds from `validProfileParams = true`. -/
lemma validProfileParams_spec {r a gMin dNum dDen : ℕ} {profile : Array ℕ}
    (hvp : validProfileParams r a gMin dNum dDen profile = true) :
    1 ≤ r ∧ r ≤ 7 ∧ r < a ∧ a ≤ 20 ∧ profile.size = r ∧
    1 ≤ gMin ∧ gMin ≤ 1000000000 ∧ dNum ≤ 20000 ∧ 1 ≤ dDen ∧ dDen ≤ 10000 := by
  unfold validProfileParams at hvp
  have h1 : ¬ (r == 0 || r > 7 || r >= a || a > 20 || profile.size != r) = true := by
    intro h; simp [h] at hvp
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at h1
  have hb1 : (r == 0 || r > 7 || r >= a || a > 20 || profile.size != r) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega
  simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hvp
  have h2 : ¬ (gMin == 0 || gMin > 1000000000 || dNum > 20000 || dDen == 0 || dDen > 10000) = true := by
    intro h; simp [h] at hvp
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h2
  omega

set_option maxHeartbeats 1200000 in
/-- **Initialization Invariant (`initProfile_inv`):**
For any `CanonicalDFSBasis C` with `profile` matching `l1Weight ∘ h`, `initProfile` produces
`(sh, st0)` satisfying `SharedInv C sh entries dNum dDen` AND `DfsInv 1 dNum dDen C st0`! -/
theorem initProfile_inv {n r a maxg dNum dDen : ℕ}
    (hn : 2 ≤ n) (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    {v : Fin n → ℕ} {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {profile : Array ℕ} (hprof_eq : ∀ i (hi : i < r), profile[i]! = l1Weight (h ⟨i, hi⟩))
    (hvp : validProfileParams r a (maxg + 1) dNum dDen profile = true)
    {entries : Array (OrbitMatchKey × String)} (hcerts_ok : checkEncodedSOSCerts n r a entries = true) :
    let res := initProfile n r a (maxg + 1) dNum dDen profile (entries.map Prod.fst)
    SharedInv maxg C res.1 entries dNum dDen ∧ DfsInv 1 dNum dDen C res.2 := by
  obtain ⟨hr1, hr7, hra, ha20, hprof_sz, _, hmaxg_le, hdNum_le, hdDen_pos, hdDen_le⟩ :=
    validProfileParams_spec hvp
  unfold initProfile
  dsimp only [Id.run, pure, bind]
  -- 1. `remProds` spec via `forIn_range_foldl`:
  have hremProds_spec : ∀ ell (hell : ell < r),
      (Id.run (forIn [0 : r] (Array.replicate r 1) fun ell' arr =>
        pure (ForInStep.yield (arr.set! ell' (Id.run (forIn [ell' + 1 : r] 1 fun i p => pure (ForInStep.yield (p * profile[i]!))))))))[ell]! =
      ∏ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩) := by
    have hinner : ∀ ell' (hell' : ell' < r),
        Id.run (forIn [ell' + 1 : r] (1 : ℕ) fun i p => pure (ForInStep.yield (p * profile[i]!))) =
        ∏ i : Fin (r - (ell' + 1)), l1Weight (h ⟨ell' + 1 + i.1, by omega⟩) := fun ell' hell' => by
      rw [forIn_range_foldl (ell' + 1) r (1 : ℕ) (fun i p => p * profile[i]!)]
      have hgen : ∀ d (hd : ell' + 1 + d ≤ r),
          ((List.range d).map (· + (ell' + 1))).foldl (fun p i => p * profile[i]!) 1 =
            ∏ i : Fin d, l1Weight (h ⟨ell' + 1 + i.1, by omega⟩) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil,
            ihd (by omega), Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]; rw [show d + (ell' + 1) = ell' + 1 + d by omega, hprof_eq (ell' + 1 + d) (by omega)]
      exact hgen (r - (ell' + 1)) (by omega)
    have h1 := forIn_range_foldl 0 r (Array.replicate r (1 : ℕ))
      (fun ell' arr => arr.set! ell' (Id.run (forIn [ell' + 1 : r] 1 fun i p => pure (ForInStep.yield (p * profile[i]!)))))
    simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1
    have hfold : ∀ m (hm : m ≤ r),
        ((List.range m).foldl (fun arr ell' => arr.set! ell'
          (Id.run (forIn [ell' + 1 : r] 1 fun i p => pure (ForInStep.yield (p * profile[i]!))))) (Array.replicate r 1)).size = r ∧
        ∀ ell < m,
          ((List.range m).foldl (fun arr ell' => arr.set! ell'
            (Id.run (forIn [ell' + 1 : r] 1 fun i p => pure (ForInStep.yield (p * profile[i]!))))) (Array.replicate r 1))[ell]! =
          ∏ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩) := by
      intro m; induction m with
      | zero => intro _; exact ⟨by simp, fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ m ihm =>
        intro hm; obtain ⟨hs, hv⟩ := ihm (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨by rw [Array.size_set!, hs], fun ell hell => ?_⟩
        by_cases hlt : ell < m
        · rw [array_getElem!_set!_of_ne _ _ _ _ (by omega)]; exact hv ell hlt
        · have heq : ell = m := by omega
          subst heq
          rw [array_getElem!_set!_self _ _ _ (by rw [hs]; omega)]
          exact hinner ell (by omega)
    intro ell hell
    rw [h1]
    exact (hfold r le_rfl).2 ell hell
  -- 2. `eqStart` spec via `forIn_range_foldl`:
  have heqStart_spec :
      let es := Id.run (forIn [0 : r - 1] (r - 1) fun step eqS =>
        let idx := r - 2 - step
        if (eqS == idx + 1 && profile[idx]! == profile[r - 1]!) = true then pure (ForInStep.yield idx) else pure (ForInStep.yield eqS))
      es < r ∧ ∀ i (hi : i < r), es ≤ i → l1Weight (h ⟨i, hi⟩) = l1Weight (h ⟨r - 1, by omega⟩) := by
    have h1 := forIn_range_foldl 0 (r - 1) (r - 1)
      (fun step eqS => let idx := r - 2 - step; if (eqS == idx + 1 && profile[idx]! == profile[r - 1]!) = true then idx else eqS)
    simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1
    have hfold : ∀ m (hm : m ≤ r - 1),
        let es := (List.range m).foldl (fun eqS step =>
          let idx := r - 2 - step; if (eqS == idx + 1 && profile[idx]! == profile[r - 1]!) = true then idx else eqS) (r - 1)
        es < r ∧ ∀ i (hi : i < r), es ≤ i → l1Weight (h ⟨i, hi⟩) = l1Weight (h ⟨r - 1, by omega⟩) := by
      intro m; induction m with
      | zero =>
        intro _; simp only [List.range_zero, List.foldl_nil]
        refine ⟨by omega, fun i hi hge => congrArg (fun x => l1Weight (h x)) (Fin.ext (by dsimp; omega))⟩
      | succ m ihm =>
        intro hm; obtain ⟨hlt, hall⟩ := ihm (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        split_ifs with hc
        · obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc
          rw [beq_iff_eq] at hc1 hc2
          refine ⟨by omega, fun i hi hge => ?_⟩
          by_cases heq : i = r - 2 - m
          · subst heq; rw [← hprof_eq (r - 2 - m) hi, hc2, hprof_eq (r - 1) (by omega)]
          · have hge' : (List.range m).foldl (fun eqS step =>
                let idx := r - 2 - step
                if (eqS == idx + 1 && profile[idx]! == profile[r - 1]!) = true then idx else eqS) (r - 1) ≤ i := by
              rw [hc1]; omega
            exact hall i hi hge'
        · exact ⟨hlt, hall⟩
    dsimp only
    have hrew : Id.run (forIn [0 : r - 1] (r - 1) fun step eqS =>
        let idx := r - 2 - step
        if (eqS == idx + 1 && profile[idx]! == profile[r - 1]!) = true then pure (ForInStep.yield idx) else pure (ForInStep.yield eqS)) =
        (List.range (r - 1)).foldl (fun eqS step =>
          let idx := r - 2 - step; if (eqS == idx + 1 && profile[idx]! == profile[r - 1]!) = true then idx else eqS) (r - 1) := by
      rw [← h1]; apply congrArg (fun g => Id.run (forIn [0 : r - 1] (r - 1) g))
      funext step eqS; dsimp only; split_ifs <;> rfl
    rw [hrew]
    exact hfold (r - 1) le_rfl
  -- 3. `fInt` (`.1`) and `binomA` (`.2`) spec via `forIn_range_foldl`:
  have hfb_spec :
      let res := Id.run (forIn [0 : a + 1] (Array.replicate (a + 1) (0 : Int64), Array.replicate (a + 1) (0 : ℕ)) fun u p =>
        if (u >= 3 && u % 2 == 1) = true then
          let term := (2 * (Int64.ofNat dNum + Int64.ofNat u * Int64.ofNat dDen)) * ((1 : UInt64) <<< UInt64.ofNat (a - u)).toInt64
          pure (ForInStep.yield (p.1.set! u term, p.2.set! u (FastGenum.subspaceOddWtCap a (a - min a r) u)))
        else pure (ForInStep.yield p))
      (∀ u ≤ a, u ≥ 3 → u % 2 = 1 → (res.1[u]!).toInt = (fIntVal a dNum dDen u : ℤ)) ∧
      (∀ u ≤ a, u ≥ 3 → u % 2 = 1 → res.2[u]! = FastGenum.subspaceOddWtCap a (a - r) u) := by
    let stepFB (p : Array Int64 × Array ℕ) (u : ℕ) : Array Int64 × Array ℕ :=
      if (u >= 3 && u % 2 == 1) = true then
        let term := (2 * (Int64.ofNat dNum + Int64.ofNat u * Int64.ofNat dDen)) * ((1 : UInt64) <<< UInt64.ofNat (a - u)).toInt64
        (p.1.set! u term, p.2.set! u (FastGenum.subspaceOddWtCap a (a - min a r) u))
      else p
    have h1 := forIn_range_foldl 0 (a + 1) (Array.replicate (a + 1) (0 : Int64), Array.replicate (a + 1) (0 : ℕ))
      (fun u p => stepFB p u)
    simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at h1
    have hfold : ∀ m (hm : m ≤ a + 1),
        let cur := (List.range m).foldl stepFB (Array.replicate (a + 1) 0, Array.replicate (a + 1) 0)
        cur.1.size = a + 1 ∧ cur.2.size = a + 1 ∧
        (∀ u < m, u ≥ 3 → u % 2 = 1 → (cur.1[u]!).toInt = (fIntVal a dNum dDen u : ℤ)) ∧
        (∀ u < m, u ≥ 3 → u % 2 = 1 → cur.2[u]! = FastGenum.subspaceOddWtCap a (a - r) u) := by
      intro m; induction m with
      | zero => intro _; exact ⟨by simp, by simp, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ m ihm =>
        intro hm; obtain ⟨hs1, hs2, hf, hb⟩ := ihm (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := (List.range m).foldl stepFB (Array.replicate (a + 1) 0, Array.replicate (a + 1) 0)
        dsimp only [stepFB]; split_ifs with hc
        · refine ⟨by simp [hs1], by simp [hs2], fun u hu h3 ho => ?_, fun u hu h3 ho => ?_⟩
          · by_cases hlt : u < m
            · rw [array_getElem!_set!_of_ne _ _ _ _ (by omega)]; exact hf u hlt h3 ho
            · have heq : u = m := by omega
              subst heq; rw [array_getElem!_set!_self _ _ _ (by rw [hs1]; omega)]
              have hdN : (Int64.ofNat dNum).toInt = (dNum : ℤ) := int64_toInt_ofNat (by omega)
              have hdD : (Int64.ofNat dDen).toInt = (dDen : ℤ) := int64_toInt_ofNat (by omega)
              have huI : (Int64.ofNat u).toInt = (u : ℤ) := int64_toInt_ofNat (by omega)
              have h2I : (2 : Int64).toInt = 2 := by decide
              have hsh := uint64_shl_one_toInt64_toInt_s (show a - u ≤ 20 by omega)
              have hpow_le : (2 ^ (a - u) : ℤ) ≤ 131072 := by
                have : 2 ^ (a - u) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega); exact_mod_cast this
              have hpow_nn : (0 : ℤ) ≤ 2 ^ (a - u) := by positivity
              have hmul1 : (Int64.ofNat u * Int64.ofNat dDen).toInt = (u : ℤ) * (dDen : ℤ) := by
                rw [int64_toInt_mul (by rw [huI, hdD]; nlinarith) (by rw [huI, hdD]; nlinarith), huI, hdD]
              have hadd1 : (Int64.ofNat dNum + Int64.ofNat u * Int64.ofNat dDen).toInt = (dNum : ℤ) + (u : ℤ) * (dDen : ℤ) := by
                rw [int64_toInt_add (by rw [hdN, hmul1]; nlinarith) (by rw [hdN, hmul1]; nlinarith), hdN, hmul1]
              have hmul2 : (2 * (Int64.ofNat dNum + Int64.ofNat u * Int64.ofNat dDen)).toInt = 2 * ((dNum : ℤ) + (u : ℤ) * (dDen : ℤ)) := by
                rw [int64_toInt_mul (by rw [h2I, hadd1]; nlinarith) (by rw [h2I, hadd1]; nlinarith), h2I, hadd1]
              have hmul2_ub : 2 * ((dNum : ℤ) + (u : ℤ) * (dDen : ℤ)) ≤ 440000 := by
                have hu20 : (u : ℤ) ≤ 20 := by omega
                have hdN20 : (dNum : ℤ) ≤ 20000 := by exact_mod_cast hdNum_le
                have hdD10 : (dDen : ℤ) ≤ 10000 := by exact_mod_cast hdDen_le
                nlinarith
              have hmul2_nn : (0 : ℤ) ≤ 2 * ((dNum : ℤ) + (u : ℤ) * (dDen : ℤ)) := by positivity
              rw [int64_toInt_mul (by rw [hmul2, hsh]; nlinarith [hmul2_nn, hpow_nn])
                  (by rw [hmul2, hsh]; nlinarith [hmul2_ub, hpow_le, hpow_nn]), hmul2, hsh]
              unfold fIntVal; push_cast; ring
          · by_cases hlt : u < m
            · rw [array_getElem!_set!_of_ne _ _ _ _ (by omega)]; exact hb u hlt h3 ho
            · have heq : u = m := by omega
              subst heq; rw [array_getElem!_set!_self _ _ _ (by rw [hs2]; omega), show min a r = r by omega]
        · refine ⟨hs1, hs2, fun u hu h3 ho => ?_, fun u hu h3 ho => ?_⟩
          · have hlt : u < m := by
              by_contra hge; have heq : u = m := by omega
              subst heq; exact hc (by simp [h3, ho])
            exact hf u hlt h3 ho
          · have hlt : u < m := by
              by_contra hge; have heq : u = m := by omega
              subst heq; exact hc (by simp [h3, ho])
            exact hb u hlt h3 ho
    have h1' : Id.run (forIn [0 : a + 1] (Array.replicate (a + 1) (0 : Int64), Array.replicate (a + 1) (0 : ℕ)) fun u p =>
        if (u >= 3 && u % 2 == 1) = true then
          let term := (2 * (Int64.ofNat dNum + Int64.ofNat u * Int64.ofNat dDen)) * ((1 : UInt64) <<< UInt64.ofNat (a - u)).toInt64
          pure (ForInStep.yield (p.1.set! u term, p.2.set! u (FastGenum.subspaceOddWtCap a (a - min a r) u)))
        else pure (ForInStep.yield p)) =
        (List.range (a + 1)).foldl stepFB (Array.replicate (a + 1) 0, Array.replicate (a + 1) 0) := by
      rw [← h1]; apply congrArg (fun g => Id.run (forIn [0 : a + 1] _ g)); funext u p; dsimp only [stepFB]; split_ifs <;> rfl
    dsimp only; rw [h1']
    obtain ⟨_, _, hf, hb⟩ := hfold (a + 1) le_rfl
    exact ⟨fun u hu => hf u (by omega), fun u hu => hb u (by omega)⟩
  -- 4. `rieszRhs` spec:
  have hrhs_eq : (Int64.ofNat dNum * ((1 : UInt64) <<< UInt64.ofNat a).toInt64).toInt = ((dNum * 2 ^ a : ℕ) : ℤ) := by
    have hdN : (Int64.ofNat dNum).toInt = (dNum : ℤ) := int64_toInt_ofNat (by omega)
    have hsh := uint64_shl_one_toInt64_toInt_s ha20
    have hpow_le : (2 ^ a : ℤ) ≤ 1048576 := by have : 2 ^ a ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) ha20; exact_mod_cast this
    have hpow_nn : (0 : ℤ) ≤ 2 ^ a := by positivity
    rw [int64_toInt_mul (by rw [hdN, hsh]; nlinarith) (by rw [hdN, hsh]; nlinarith), hdN, hsh]; push_cast; rfl
  -- Assemble `SharedInv` and `DfsInv 1`!
  have hw0_eq : profile[0]! = l1Weight (h ⟨0, hr1⟩) := hprof_eq 0 hr1
  obtain ⟨hw0_3, hw0_a, _⟩ := C.hwt_ge3 ⟨0, hr1⟩
  have hrow0 := C.hrow0 hr1
  dsimp only [Id.run, pure] at hremProds_spec heqStart_spec hfb_spec
  constructor
  · exact ⟨hn, hr1, hr7, hra, ha20, hmaxg_le, hdNum_le, hdDen_pos, hdDen_le, hδ,
      rfl, rfl, rfl, rfl, int64_toInt_ofNat (by omega), int64_toInt_ofNat (by omega), int64_toInt_ofNat (by omega),
      hprof_sz, hprof_eq, hremProds_spec, heqStart_spec.1, heqStart_spec.2, rfl,
      hfb_spec.1, hfb_spec.2, hrhs_eq, rfl, hcerts_ok⟩
  · refine ⟨le_rfl, hr1, by simp, fun k => ?_, by simp, fun k => ?_, by rw [hw0_eq, hrow0.1],
      by simp, ?_, ?_, ?_, ?_⟩
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hk0; dsimp only
      rw [array_getElem!_set!_self _ 0 _ (by simp; omega), hw0_eq, ← hrow0.2]
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hk0
      have hkn0 : C.kNews ⟨0, hr1⟩ = l1Weight (h ⟨0, hr1⟩) := by
        have hst0 := C.hu_step ⟨0, hr1⟩
        have h1 : C.uSeq ⟨1, by omega⟩ = C.uSeq ⟨0, by omega⟩ + C.kNews ⟨0, hr1⟩ := hst0
        rw [C.hu0, Nat.zero_add, hrow0.1] at h1; exact h1.symm
      dsimp only
      rw [array_getElem!_set!_self _ 0 _ (by simp; omega), hw0_eq, ← hkn0]
    · have h1 := forIn_range_foldl 0 profile[0]! (Array.replicate (r * a) (0 : Int64)) (fun c arr => arr.set! c 1)
      simp only [Nat.sub_zero, Nat.add_zero, List.map_id', Id.run, pure] at h1
      dsimp only; rw [h1]
      have hgen : ∀ m, ((List.range m).foldl (fun arr c => arr.set! c 1) (Array.replicate (r * a) (0 : Int64))).size = r * a := by
        intro m; induction m with
        | zero => simp
        | succ m ihm => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_set!, ihm]
      exact hgen _
    · have hbi := bareissInv_init (r := r) (a := a) (w0 := l1Weight (h ⟨0, hr1⟩)) hr1 ha20 (by omega) hw0_a
      dsimp only [Id.run, pure] at hbi
      have hfn : (fun k : Fin 1 => (C.brows ⟨k.1, by omega⟩).vecFin a) =
          (fun _ : Fin 1 => ({ pos := ((1 : UInt32) <<< UInt32.ofNat (l1Weight (h ⟨0, hr1⟩))) - 1,
                               neg := 0, wt := UInt32.ofNat (l1Weight (h ⟨0, hr1⟩)) } : BitRow).vecFin a) := by
        funext k; have hk0 : k.1 = 0 := by omega
        rw [show (⟨k.1, by omega⟩ : Fin r) = ⟨0, hr1⟩ from Fin.ext hk0, hrow0.2]
      rw [hfn]; simpa [hw0_eq] using hbi
    · intro _
      dsimp only
      have hge2 : (profile[0]! ≥ 2) = true := by simp [hw0_eq]; omega
      simp only [hge2, ↓reduceIte]
      intro m hm
      have hmeq : m = ((1 : UInt32) <<< UInt32.ofNat profile[0]!) - 1 := by simpa using hm
      subst hmeq
      refine ⟨fun c hc => by rw [bitAt32_mask_lt (by rw [hw0_eq]; omega)]; simp [show ¬ (c < profile[0]!) by omega],
        fun c1 c2 hb1 hb2 k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      rw [bitAt32_mask_lt (by rw [hw0_eq]; omega)] at hb1 hb2
      have hc1 : c1 < l1Weight (h ⟨0, hr1⟩) := by rw [← hw0_eq]; exact of_decide_eq_true hb1
      have hc2 : c2 < l1Weight (h ⟨0, hr1⟩) := by rw [← hw0_eq]; exact of_decide_eq_true hb2
      dsimp only; simp only [show 0 < r by omega, ↓reduceDIte]
      have hv1 := C.hrow_new ⟨0, hr1⟩ c1 (by rw [C.hu0]; exact Nat.zero_le _) (by rw [hrow0.1]; exact hc1)
      have hv2 := C.hrow_new ⟨0, hr1⟩ c2 (by rw [C.hu0]; exact Nat.zero_le _) (by rw [hrow0.1]; exact hc2)
      rw [hv1, hv2]
    · have hf2i := f2Inv_init C hr1 hr7 ha20 hdNum_le hdDen_le _ hfb_spec.1
      simpa [hw0_eq] using hf2i

/-- `expandTasks` does not inspect `sh.certs`, so replacing `sh.certs` yields the exact same task array! -/
lemma expandTasks_certs_irrel (fuel ell splitEll : ℕ) (sh : ProfileShared) (c1 c2 : Array OrbitMatchKey)
    (st : DfsState) (acc : Array (ℕ × DfsState)) :
    expandTasks fuel ell splitEll { sh with certs := c1 } st acc =
    expandTasks fuel ell splitEll { sh with certs := c2 } st acc := by
  induction fuel generalizing ell st acc with
  | zero => rfl
  | succ fuel' ih =>
    unfold expandTasks
    dsimp only [Id.run, pure, bind]
    simp only [ih]

/-- Helper: for an `Option σ`-returning `do`-loop whose only early exit is `return none`
(`done (some none, _)`), returning `some sOut` implies the invariant `P (max lo hi) sOut` holds! -/
private lemma forIn_range_opt_inv {σ : Type} (lo hi : ℕ) (init : σ)
    (P : ℕ → σ → Prop) (hP0 : P lo init)
    (step : ℕ → σ → ForInStep (Option (Option σ) × σ))
    (hstep : ∀ i s, lo ≤ i → i < hi → P i s →
      (∀ o s', step i s = ForInStep.yield (o, s') → o = none ∧ P (i + 1) s') ∧
      (∀ o s', step i s = ForInStep.done (o, s') → o = some none)) :
    let res := forIn (m := Id) [lo : hi] ((none : Option (Option σ)), init) fun i p => step i p.2
    (res.1 = none ∧ P (max lo hi) res.2) ∨ res.1 = some none := by
  have hrew := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) ([lo : hi] : Std.Legacy.Range)
    ((none : Option (Option σ)), init) (fun i p => step i p.2)
  have hst : ([lo : hi] : Std.Legacy.Range).start = lo := rfl
  have hsz : ([lo : hi] : Std.Legacy.Range).size = hi - lo := by simp [Std.Legacy.Range.size]
  have hsp : ([lo : hi] : Std.Legacy.Range).step = 1 := rfl
  dsimp only; rw [hrew, hst, hsz, hsp]
  have hgo : ∀ (len start : ℕ) (s : σ), lo ≤ start → start + len ≤ hi → P start s →
      let r := forIn (m := Id) (List.range' start len 1) ((none : Option (Option σ)), s) fun i p => step i p.2
      (r.1 = none ∧ P (start + len) r.2) ∨ r.1 = some none := by
    intro len; induction len with
    | zero => intro start s _ _ hP; dsimp only; exact Or.inl ⟨rfl, by rwa [Nat.add_zero]⟩
    | succ len ih =>
      intro start s hlo hhi hP
      dsimp only; rw [List.range'_succ, List.forIn_cons]
      dsimp only [bind, pure]
      cases hst_v : step start s with
      | done a =>
        rcases a with ⟨o, s'⟩
        have hon := (hstep start s hlo (by omega) hP).2 o s' hst_v
        subst hon; right; rfl
      | yield a =>
        rcases a with ⟨o, s'⟩
        obtain ⟨hon, hP'⟩ := (hstep start s hlo (by omega) hP).1 o s' hst_v
        subst hon
        have := ih (start + 1) s' (by omega) (by omega) hP'
        rwa [show start + 1 + len = start + (len + 1) by omega] at this
  by_cases hle : lo ≤ hi
  · have := hgo (hi - lo) lo init le_rfl (by omega) hP0
    rwa [show lo + (hi - lo) = max lo hi by omega] at this
  · have h0 : hi - lo = 0 := by omega
    rw [h0]
    exact Or.inl ⟨rfl, by rwa [show max lo hi = lo by omega]⟩

/-- Explicit unfolded `forIn` form of `expandTasks` (avoiding `do`-generated auxiliary matcher
unification mismatches in both `expandTasks_mono` and `expandTasks_sound`). -/
private theorem expandTasks_body_eq (fuel' ell splitEll : ℕ) (sh : ProfileShared) (st : DfsState)
    (acc : Array (ℕ × DfsState))
    (hb1 : ¬ (ell == splitEll || ell == sh.r) = true)
    (hb2 : ¬ min ((sh.gMin + sh.remProds[ell]! - 1) / sh.remProds[ell]!) (GRAM_LIM_NAT * sh.profile[ell]! + 1) > GRAM_LIM_NAT * sh.profile[ell]!) :
    let u := st.uCurr
    let w := sh.profile[ell]!
    let remProd := sh.remProds[ell]!
    let maxRv := GRAM_LIM_NAT * w
    let rThreshNat := min ((sh.gMin + remProd - 1) / remProd) (maxRv + 1)
    let rThresh : Int64 := Int64.ofNat rThreshNat
    let pairs2 := buildPairs23 st.brows ell
    let remMaxSum := forIn (m := Id) [ell + 1 : sh.r] (0 : ℕ) fun i s => ForInStep.yield (s + sh.profile[i]!)
    let minKNew := (sh.a - u) - min (sh.a - u) remMaxSum
    let maxKNew := min w (sh.a - u)
    let ciBody (kNew : ℕ) (ci : ℕ) (t : Array (ℕ × DfsState)) :
        ForInStep (Option (Option (Array (ℕ × DfsState))) × Array (ℕ × DfsState)) :=
      let cands := sh.cands.get ell u kNew
      let br := cands[ci]!
      if (ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks br) = true then ForInStep.yield (none, t)
      else
        let rv := computeR br ell sh.a st.dPrev st.uRows
        if (rv < rThresh || rv <= 0) = true then ForInStep.yield (none, t)
        else if (!allPairOk st.brows ell br) = true then ForInStep.yield (none, t)
        else if (!allPairOkOddMin pairs2 br (UInt32.ofNat w)) = true then ForInStep.yield (none, t)
        else if (!f2CandRieszOk br.supp ell w sh.r sh.a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs) = true then ForInStep.yield (none, t)
        else match pushOrthRow br ell sh.a st.dPrev st.uRows with
        | none => ForInStep.done (some none, t)
        | some (dNew, uNew) =>
          if dNew < rThresh then ForInStep.yield (none, t)
          else match f2PushAndCheck br.supp ell w sh.r sh.a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs with
          | none => ForInStep.yield (none, t)
          | some f2New =>
            let browsNew := st.brows.set! ell br
            if (!checkTernarySpanFast browsNew sh.profile (ell + 1) (u + kNew) false sh.dNum sh.dDen) = true then ForInStep.yield (none, t)
            else
              let blocksNew := if ell + 1 < sh.r then refineBlocks st.blocks br u kNew else st.blocks
              let dPrevNew := st.dPrev.set! (ell + 1) dNew
              let uRowsNew := forIn (m := Id) [0 : sh.a] st.uRows fun c arr => ForInStep.yield (arr.set! (ell * sh.a + c) uNew[c]!)
              let stNew : DfsState := {
                brows := browsNew, kNews := st.kNews.set! ell kNew, uCurr := u + kNew,
                dPrev := dPrevNew, uRows := uRowsNew, blocks := blocksNew, f2 := f2New
              }
              match expandTasks fuel' (ell + 1) splitEll sh stNew t with
              | none => ForInStep.done (some none, t)
              | some t' => ForInStep.yield (none, t')
    let kBody (kNew : ℕ) (t : Array (ℕ × DfsState)) :
        ForInStep (Option (Option (Array (ℕ × DfsState))) × Array (ℕ × DfsState)) :=
      let cands := sh.cands.get ell u kNew
      let startIdx := if (ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0) = true then
          findLexStart cands st.brows[ell - 1]! else 0
      match forIn (m := Id) [startIdx : cands.size] ((none : Option (Option (Array (ℕ × DfsState)))), t) fun ci p => ciBody kNew ci p.2 with
      | (some r, t') => ForInStep.done (some r, t')
      | (none, t') => ForInStep.yield (none, t')
    expandTasks (fuel' + 1) ell splitEll sh st acc =
    (match (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option (Option (Array (ℕ × DfsState)))), acc) fun kNew p => kBody kNew p.2).1 with
     | some r => r
     | none => some (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option (Option (Array (ℕ × DfsState)))), acc) fun kNew p => kBody kNew p.2).2) := by
  intro u w remProd maxRv rThreshNat rThresh pairs2 remMaxSum minKNew maxKNew ciBody kBody
  unfold expandTasks; dsimp only [Id.run, pure, bind]
  simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
  have houter_by : ∀ (f2 : ℕ → Option (Option (Array (ℕ × DfsState))) × Array (ℕ × DfsState) →
      ForInStep (Option (Option (Array (ℕ × DfsState))) × Array (ℕ × DfsState))),
      (∀ kNew p, kBody kNew p.2 = f2 kNew p) →
      forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option (Option (Array (ℕ × DfsState)))), acc) (fun kNew p => kBody kNew p.2) =
      forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option (Option (Array (ℕ × DfsState)))), acc) f2 :=
    fun _ hf => by congr 1; funext kNew p; exact hf kNew p
  have hci_by : ∀ (kNew : ℕ) (p : Option (Option (Array (ℕ × DfsState))) × Array (ℕ × DfsState))
      (fci : ℕ → Option (Option (Array (ℕ × DfsState))) × Array (ℕ × DfsState) →
        ForInStep (Option (Option (Array (ℕ × DfsState))) × Array (ℕ × DfsState))),
      (∀ ci q, ciBody kNew ci q.2 = fci ci q) →
      forIn (m := Id) [if (ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0) = true then findLexStart (sh.cands.get ell u kNew) st.brows[ell - 1]! else 0 : (sh.cands.get ell u kNew).size] ((none : Option (Option (Array (ℕ × DfsState)))), p.2) (fun ci q => ciBody kNew ci q.2) =
      forIn (m := Id) [if (ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0) = true then findLexStart (sh.cands.get ell u kNew) st.brows[ell - 1]! else 0 : (sh.cands.get ell u kNew).size] ((none : Option (Option (Array (ℕ × DfsState)))), p.2) fci :=
    fun _ _ _ hf => by congr 1; funext ci q; exact hf ci q
  have hprod_mk : ∀ {α β : Type _} {a1 a2 : α} {b1 b2 : β}, a1 = a2 → b1 = b2 → (a1, b1) = (a2, b2) :=
    fun h1 h2 => h1 ▸ h2 ▸ rfl
  cases h_rhs : forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option (Option (Array (ℕ × DfsState)))), acc) (fun kNew p => kBody kNew p.2) with
  | mk o_r t_r =>
    cases o_r
    dsimp only; split
    rename_i r hr; exfalso; suffices hbad : (none, t_r).1 = some r by cases hbad
    rw [← h_rhs]; refine Eq.trans ?_ hr; apply congrArg Prod.fst; apply houter_by; rotate_left
    rename_i hr; congr 1; rw [show t_r = (none, t_r).2 from rfl, ← h_rhs]; apply congrArg Prod.snd; apply Eq.symm; apply houter_by; rotate_left
    rename_i r_rhs; dsimp only; split
    rename_i r hr; suffices h1 : some r_rhs = some r by cases h1; rfl
    rw [show some r_rhs = (some r_rhs, t_r).1 from rfl, ← h_rhs]
    refine Eq.trans ?_ hr; apply congrArg Prod.fst; apply houter_by; rotate_left
    rename_i hr; exfalso; suffices hbad : (some r_rhs, t_r).1 = none by cases hbad
    rw [← h_rhs]; refine Eq.trans ?_ hr; apply congrArg Prod.fst; apply houter_by
    all_goals (
      intro kNew p; dsimp only [kBody]
      cases hci : forIn (m := Id) [if (ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0) = true then findLexStart (sh.cands.get ell u kNew) st.brows[ell - 1]! else 0 : (sh.cands.get ell u kNew).size] ((none : Option (Option (Array (ℕ × DfsState)))), p.2) (fun ci q => ciBody kNew ci q.2) with
      | mk oci tci =>
        cases oci
        dsimp only; split
        rename_i r2 hr2; exfalso; suffices hbad : (none, tci).1 = some r2 by cases hbad
        rw [← hci]; refine Eq.trans ?_ hr2; apply congrArg Prod.fst; apply hci_by; rotate_left
        rename_i hr2; congr 1; congr 1
        rw [show tci = (none, tci).2 from rfl, ← hci]; apply congrArg Prod.snd; apply hci_by; rotate_left
        rename_i r1; dsimp only; split
        rename_i r2 hr2
        apply congrArg ForInStep.done; apply hprod_mk
        rw [show some r1 = (some r1, tci).1 from rfl, ← hci]; refine Eq.trans ?_ hr2; apply congrArg Prod.fst; apply hci_by; rotate_left
        rw [show tci = (some r1, tci).2 from rfl, ← hci]; apply congrArg Prod.snd; apply hci_by; rotate_left
        rename_i hr2; exfalso; suffices hbad : (some r1, tci).1 = none by cases hbad
        rw [← hci]; refine Eq.trans ?_ hr2; apply congrArg Prod.fst; apply hci_by
        all_goals (
          intro ci q
          dsimp only [ciBody, u, w, remProd, maxRv, rThreshNat, rThresh, pairs2]
          by_cases h1 : (ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks (sh.cands.get ell st.uCurr kNew)[ci]!) = true
          · simp only [h1, ↓reduceIte]
          simp only [h1]
          by_cases h2 : (computeR (sh.cands.get ell st.uCurr kNew)[ci]! ell sh.a st.dPrev st.uRows < Int64.ofNat (min ((sh.gMin + sh.remProds[ell]! - 1) / sh.remProds[ell]!) (GRAM_LIM_NAT * sh.profile[ell]! + 1)) || computeR (sh.cands.get ell st.uCurr kNew)[ci]! ell sh.a st.dPrev st.uRows <= 0) = true
          · simp only [h2, ↓reduceIte]
          simp only [h2]
          by_cases h3 : (!allPairOk st.brows ell (sh.cands.get ell st.uCurr kNew)[ci]!) = true
          · simp only [h3, ↓reduceIte]
          simp only [h3]
          by_cases h4 : (!allPairOkOddMin (buildPairs23 st.brows ell) (sh.cands.get ell st.uCurr kNew)[ci]! (UInt32.ofNat sh.profile[ell]!)) = true
          · simp only [h4, ↓reduceIte]
          simp only [h4]
          by_cases h5 : (!f2CandRieszOk (sh.cands.get ell st.uCurr kNew)[ci]!.supp ell sh.profile[ell]! sh.r sh.a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs) = true
          · simp only [h5, ↓reduceIte]
          simp only [h5]
          cases pushOrthRow (sh.cands.get ell st.uCurr kNew)[ci]! ell sh.a st.dPrev st.uRows with
          | none => rfl
          | some du =>
            rcases du with ⟨dNew, uNew⟩; dsimp only
            by_cases h6 : dNew < Int64.ofNat (min ((sh.gMin + sh.remProds[ell]! - 1) / sh.remProds[ell]!) (GRAM_LIM_NAT * sh.profile[ell]! + 1))
            · simp only [h6, ↓reduceIte]
            simp only [h6, ↓reduceIte]
            cases f2PushAndCheck (sh.cands.get ell st.uCurr kNew)[ci]!.supp ell sh.profile[ell]! sh.r sh.a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs with
            | none => rfl
            | some f2New =>
              dsimp only
              by_cases h7 : (!checkTernarySpanFast (st.brows.set! ell (sh.cands.get ell st.uCurr kNew)[ci]!) sh.profile (ell + 1) (st.uCurr + kNew) false sh.dNum sh.dDen) = true
              · simp only [h7, ↓reduceIte]
              simp only [h7]
              cases expandTasks fuel' (ell + 1) splitEll sh _ q.2 <;> rfl))

/-- Monotonicity of `expandTasks`: every element already in `acc` remains in the returned `tasks`. -/
private lemma expandTasks_mono (splitEll : ℕ) (sh : ProfileShared) :
    ∀ (fuel ell : ℕ) (st : DfsState) (acc tasks : Array (ℕ × DfsState)),
      expandTasks fuel ell splitEll sh st acc = some tasks →
      ∀ x ∈ acc.toList, x ∈ tasks.toList := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel' ih =>
    intro ell st acc tasks hret
    have hret_orig := hret
    unfold expandTasks at hret; dsimp only [Id.run, pure, bind] at hret
    by_cases hb1 : (ell == splitEll || ell == sh.r) = true
    · simp only [hb1, ↓reduceIte, Option.some.injEq] at hret
      subst hret; intro x hx; rw [Array.toList_push]; simp [hx]
    · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hret
      by_cases hb2 : min ((sh.gMin + sh.remProds[ell]! - 1) / sh.remProds[ell]!) (GRAM_LIM_NAT * sh.profile[ell]! + 1) > GRAM_LIM_NAT * sh.profile[ell]!
      · simp only [hb2, ↓reduceIte, Option.some.injEq] at hret
        subst hret; exact fun _ hx => hx
      · simp only [hb2, ↓reduceIte] at hret
        set u := st.uCurr
        set w := sh.profile[ell]!
        set remProd := sh.remProds[ell]!
        set maxRv := GRAM_LIM_NAT * w
        set rThreshNat := min ((sh.gMin + remProd - 1) / remProd) (maxRv + 1)
        set rThresh : Int64 := Int64.ofNat rThreshNat
        set pairs2 := buildPairs23 st.brows ell
        set remMaxSum := forIn (m := Id) [ell + 1 : sh.r] (0 : ℕ) fun i s => ForInStep.yield (s + sh.profile[i]!)
        set minKNew := (sh.a - u) - min (sh.a - u) remMaxSum
        set maxKNew := min w (sh.a - u)
        let ciBody (kNew : ℕ) (ci : ℕ) (t : Array (ℕ × DfsState)) :
            ForInStep (Option (Option (Array (ℕ × DfsState))) × Array (ℕ × DfsState)) :=
          let cands := sh.cands.get ell u kNew
          let br := cands[ci]!
          if (ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks br) = true then ForInStep.yield (none, t)
          else
            let rv := computeR br ell sh.a st.dPrev st.uRows
            if (rv < rThresh || rv <= 0) = true then ForInStep.yield (none, t)
            else if (!allPairOk st.brows ell br) = true then ForInStep.yield (none, t)
            else if (!allPairOkOddMin pairs2 br (UInt32.ofNat w)) = true then ForInStep.yield (none, t)
            else if (!f2CandRieszOk br.supp ell w sh.r sh.a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs) = true then ForInStep.yield (none, t)
            else match pushOrthRow br ell sh.a st.dPrev st.uRows with
            | none => ForInStep.done (some none, t)
            | some (dNew, uNew) =>
              if dNew < rThresh then ForInStep.yield (none, t)
              else match f2PushAndCheck br.supp ell w sh.r sh.a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs with
              | none => ForInStep.yield (none, t)
              | some f2New =>
                let browsNew := st.brows.set! ell br
                if (!checkTernarySpanFast browsNew sh.profile (ell + 1) (u + kNew) false sh.dNum sh.dDen) = true then ForInStep.yield (none, t)
                else
                  let blocksNew := if ell + 1 < sh.r then refineBlocks st.blocks br u kNew else st.blocks
                  let dPrevNew := st.dPrev.set! (ell + 1) dNew
                  let uRowsNew := forIn (m := Id) [0 : sh.a] st.uRows fun c arr => ForInStep.yield (arr.set! (ell * sh.a + c) uNew[c]!)
                  let stNew : DfsState := {
                    brows := browsNew, kNews := st.kNews.set! ell kNew, uCurr := u + kNew,
                    dPrev := dPrevNew, uRows := uRowsNew, blocks := blocksNew, f2 := f2New
                  }
                  match expandTasks fuel' (ell + 1) splitEll sh stNew t with
                  | none => ForInStep.done (some none, t)
                  | some t' => ForInStep.yield (none, t')
        let kBody (kNew : ℕ) (t : Array (ℕ × DfsState)) :
            ForInStep (Option (Option (Array (ℕ × DfsState))) × Array (ℕ × DfsState)) :=
          let enforceLex := ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0
          let cands := sh.cands.get ell u kNew
          let startIdx := if enforceLex then findLexStart cands st.brows[ell - 1]! else 0
          match forIn (m := Id) [startIdx : cands.size] ((none : Option (Option (Array (ℕ × DfsState)))), t) fun ci p => ciBody kNew ci p.2 with
          | (some r, t') => ForInStep.done (some r, t')
          | (none, t') => ForInStep.yield (none, t')
        let Psub (_ : ℕ) (t : Array (ℕ × DfsState)) : Prop := ∀ x ∈ acc.toList, x ∈ t.toList
        have hci_step : ∀ (kNew : ℕ) (t0 : Array (ℕ × DfsState)), Psub 0 t0 →
            let enforceLex := ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0
            let cands := sh.cands.get ell u kNew
            let startIdx := if enforceLex then findLexStart cands st.brows[ell - 1]! else 0
            let res := forIn (m := Id) [startIdx : cands.size] ((none : Option (Option (Array (ℕ × DfsState)))), t0) fun ci p => ciBody kNew ci p.2
            (res.1 = none ∧ Psub 0 res.2) ∨ res.1 = some none := fun kNew t0 ht0 =>
          forIn_range_opt_inv _ _ t0 (fun _ t => Psub 0 t) ht0 (ciBody kNew) fun ci t _ _ ht => by
            dsimp only [ciBody]
            have hy : (∀ o t', ForInStep.yield ((none : Option (Option (Array (ℕ × DfsState)))), t) = ForInStep.yield (o, t') → o = none ∧ Psub 0 t') ∧
                      (∀ o t', ForInStep.yield ((none : Option (Option (Array (ℕ × DfsState)))), t) = ForInStep.done (o, t') → o = some none) :=
              ⟨(fun _ _ h => by cases h; exact ⟨rfl, ht⟩), (fun _ _ h => by cases h)⟩
            have hd : (∀ o t', ForInStep.done (some (none : Option (Array (ℕ × DfsState))), t) = ForInStep.yield (o, t') → o = none ∧ Psub 0 t') ∧
                      (∀ o t', ForInStep.done (some (none : Option (Array (ℕ × DfsState))), t) = ForInStep.done (o, t') → o = some none) :=
              ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
            by_cases h1 : (ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks (sh.cands.get ell u kNew)[ci]!) = true
            · simp only [h1, ↓reduceIte]; exact hy
            simp only [h1]
            by_cases h2 : (computeR (sh.cands.get ell u kNew)[ci]! ell sh.a st.dPrev st.uRows < rThresh || computeR (sh.cands.get ell u kNew)[ci]! ell sh.a st.dPrev st.uRows <= 0) = true
            · simp only [h2, ↓reduceIte]; exact hy
            simp only [h2]
            by_cases h3 : (!allPairOk st.brows ell (sh.cands.get ell u kNew)[ci]!) = true
            · simp only [h3, ↓reduceIte]; exact hy
            simp only [h3]
            by_cases h4 : (!allPairOkOddMin pairs2 (sh.cands.get ell u kNew)[ci]! (UInt32.ofNat w)) = true
            · simp only [h4, ↓reduceIte]; exact hy
            simp only [h4]
            by_cases h5 : (!f2CandRieszOk (sh.cands.get ell u kNew)[ci]!.supp ell w sh.r sh.a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs) = true
            · simp only [h5, ↓reduceIte]; exact hy
            simp only [h5]
            cases pushOrthRow _ _ _ _ _ with
            | none => exact hd
            | some du =>
              rcases du with ⟨dNew, uNew⟩; dsimp only
              by_cases h6 : dNew < rThresh
              · simp only [h6, ↓reduceIte]; exact hy
              simp only [h6, ↓reduceIte]
              cases f2PushAndCheck _ _ _ _ _ _ _ _ _ _ with
              | none => exact hy
              | some f2New =>
                dsimp only
                by_cases h7 : (!checkTernarySpanFast (st.brows.set! ell (sh.cands.get ell u kNew)[ci]!) sh.profile (ell + 1) (u + kNew) false sh.dNum sh.dDen) = true
                · simp only [h7, ↓reduceIte]; exact hy
                simp only [h7]
                cases hex : expandTasks fuel' (ell + 1) splitEll sh _ t with
                | none => exact hd
                | some t' =>
                  exact ⟨(fun _ _ h => by cases h; exact ⟨rfl, fun x hx => ih _ _ _ _ hex x (ht x hx)⟩), (fun _ _ h => by cases h)⟩
        have houter := forIn_range_opt_inv minKNew (maxKNew + 1) acc Psub (fun _ hx => hx) kBody fun kNew t _ _ ht => by
          dsimp only [kBody]
          have h1 := hci_step kNew t ht
          dsimp only at h1
          cases hlp : (forIn (m := Id) [if (ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0) = true then findLexStart (sh.cands.get ell u kNew) st.brows[ell - 1]! else 0 : (sh.cands.get ell u kNew).size] ((none : Option (Option (Array (ℕ × DfsState)))), t) fun ci p => ciBody kNew ci p.2) with
          | mk o t' =>
            rw [hlp] at h1
            rcases h1 with ⟨rfl, ht'⟩ | rfl
            · exact ⟨(fun _ _ h => by cases h; exact ⟨rfl, ht'⟩), (fun _ _ h => by cases h)⟩
            · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
        have hmatch : (match (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option (Option (Array (ℕ × DfsState)))), acc)
            fun kNew p => kBody kNew p.2).1 with
            | some r => r
            | none => some (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option (Option (Array (ℕ × DfsState)))), acc)
                fun kNew p => kBody kNew p.2).2) = some tasks := by
          have hbe := expandTasks_body_eq fuel' ell splitEll sh st acc hb1 hb2
          exact hbe.symm.trans hret_orig
        cases hres : (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option (Option (Array (ℕ × DfsState)))), acc)
            fun kNew p => kBody kNew p.2) with
        | mk o t' =>
          rw [hres] at houter hmatch
          rcases houter with ⟨rfl, ht'⟩ | rfl
          · simp only [Option.some.injEq] at hmatch; subst hmatch; exact ht'
          · cases hmatch

set_option maxHeartbeats 1600000 in
/-- **Soundness of `expandTasks` (`expandTasks_sound`):**
If `expandTasks fuel ell splitEll sh st acc = some tasks` under `SharedInv` and `DfsInv ell`,
then EITHER `CellCapGoal v h maxg` ALREADY holds, OR there exists a task `(ell', st') ∈ tasks`
satisfying `DfsInv ell' dNum dDen C st'`! -/
theorem expandTasks_sound {n r a maxg dNum dDen : ℕ}
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {sh : ProfileShared} {entries : Array (OrbitMatchKey × String)}
    (hsh : SharedInv maxg C sh entries dNum dDen) :
    ∀ (fuel ell splitEll : ℕ) (st : DfsState) (acc tasks : Array (ℕ × DfsState)),
      DfsInv ell dNum dDen C st →
      expandTasks fuel ell splitEll sh st acc = some tasks →
      CellCapGoal v h maxg ∨ ∃ p ∈ tasks.toList, DfsInv p.1 dNum dDen C p.2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hret; cases hret
  | succ fuel' ih =>
    intro ell splitEll st acc tasks hst hret
    by_cases hgoal : CellCapGoal v h maxg
    · exact Or.inl hgoal
    right
    have hret_orig := hret
    unfold expandTasks at hret
    dsimp only [Id.run, pure, bind] at hret
    rw [hsh.hsh_r, hsh.hsh_a] at hret
    by_cases hbase : (ell == splitEll || ell == r) = true
    · simp only [hbase, ↓reduceIte, Option.some.injEq] at hret
      subst hret
      exact ⟨(ell, st), by rw [Array.toList_push]; simp, hst⟩
    simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hret
    have hellr : ell < r := by
      have := hst.hellr; have hne : ell ≠ r := fun h => hbase (by simp [h]); omega
    have hw_eq : sh.profile[ell]! = l1Weight (h ⟨ell, hellr⟩) := hsh.hsh_prof ell hellr
    have hremP_eq : sh.remProds[ell]! = ∏ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩) :=
      hsh.hsh_remProds ell hellr
    obtain ⟨hrt_le_max, hrt_le_rv, hrv_pos⟩ := remProd_thresh_necessary C le_rfl hellr hst.hbareiss rfl hgoal
    rw [← hw_eq, ← hremP_eq, ← hsh.hsh_gMin] at hrt_le_max hrt_le_rv
    have hrt_not_gt : ¬ (min ((sh.gMin + sh.remProds[ell]! - 1) / sh.remProds[ell]!) (GRAM_LIM_NAT * sh.profile[ell]! + 1) >
        GRAM_LIM_NAT * sh.profile[ell]!) := by omega
    simp only [hrt_not_gt, ↓reduceIte] at hret
    set u := st.uCurr
    set w := sh.profile[ell]!
    set rThreshNat := min ((sh.gMin + sh.remProds[ell]! - 1) / sh.remProds[ell]!) (GRAM_LIM_NAT * w + 1)
    set rThresh : Int64 := Int64.ofNat rThreshNat
    set pairs2 := buildPairs23 st.brows ell
    have hremMax_eq : Id.run (forIn [ell + 1 : r] (0 : ℕ) fun i s => pure (ForInStep.yield (s + sh.profile[i]!))) =
        ∑ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩) := by
      rw [forIn_range_foldl (ell + 1) r (0 : ℕ) (fun i s => s + sh.profile[i]!)]
      have hgen : ∀ d (hd : ell + 1 + d ≤ r),
          ((List.range d).map (· + (ell + 1))).foldl (fun s i => s + sh.profile[i]!) 0 =
            ∑ i : Fin d, l1Weight (h ⟨ell + 1 + i.1, by omega⟩) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil,
            ihd (by omega), Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]; rw [show d + (ell + 1) = ell + 1 + d by omega, hsh.hsh_prof (ell + 1 + d) (by omega)]
      exact hgen (r - (ell + 1)) (by omega)
    dsimp only [Id.run, pure] at hremMax_eq
    set remMaxSum := ∑ i : Fin (r - (ell + 1)), l1Weight (h ⟨ell + 1 + i.1, by omega⟩)
    set minKNew := (a - u) - min (a - u) remMaxSum
    set maxKNew := min w (a - u)
    let k0 := C.kNews ⟨ell, hellr⟩
    have hk0_lo : minKNew ≤ k0 := by
      have hrem := C.rem_u_le_sum_wt ell hellr; rw [← hst.huCurr_eq] at hrem; dsimp only [minKNew, remMaxSum, k0]; omega
    have hk0_hi : k0 < maxKNew + 1 := by
      have hkl := C.hk_le ⟨ell, hellr⟩; rw [← hst.huCurr_eq] at hkl; dsimp only [maxKNew, k0]; rw [show w = l1Weight (h ⟨ell, hellr⟩) from hw_eq]; omega
    -- Locate `C.brows ⟨ell, hellr⟩` inside `cands0 := sh.cands.get ell u k0` at `ci0 ≥ startIdx0`:
    have hcands0_eq : sh.cands.get ell u k0 = generateRows ell u w k0 := by
      rw [hsh.hsh_cands]
      have hu_lo : sh.profile[0]! ≤ u := by
        dsimp only [u]; rw [hsh.hsh_prof 0 (by omega), ← (C.hrow0 (by omega)).1, hst.huCurr_eq]; exact C.uSeq_mono (Fin.mk_le_mk.mpr hst.hell1)
      have hu_hi : u ≤ min (∑ i : Fin ell, sh.profile[i.1]!) a := by
        dsimp only [u]; refine le_min ?_ ?_
        · rw [hst.huCurr_eq]; exact le_trans (C.uSeq_le_sum_wt ell (by omega))
            (le_of_eq (Finset.sum_congr rfl fun i _ => (hsh.hsh_prof i.1 (by omega)).symm))
        · rw [hst.huCurr_eq]
          have h1 := C.uSeq_mono (i := ⟨ell, by omega⟩) (j := ⟨r, Nat.lt_succ_self r⟩) (Fin.mk_le_mk.mpr (by omega))
          rwa [C.hur] at h1
      have hk_lo' : (a - u) - min (a - u) (∑ i : Fin (sh.profile.size - (ell + 1)), sh.profile[ell + 1 + i.1]!) ≤ k0 := by
        have hsum_eq : ∑ i : Fin (sh.profile.size - (ell + 1)), sh.profile[ell + 1 + i.1]! = remMaxSum := by
          dsimp only [remMaxSum]
          have hsz_eq : sh.profile.size - (ell + 1) = r - (ell + 1) := by rw [hsh.hsh_prof_sz]
          refine Finset.sum_bij (fun i _ => Fin.cast hsz_eq i)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => (Fin.cast_injective hsz_eq) h)
            (fun i _ => ⟨Fin.cast hsz_eq.symm i, Finset.mem_univ _, by simp⟩)
            (fun i _ => hsh.hsh_prof (ell + 1 + i.1) (by have := i.2; omega))
        rw [hsum_eq]; exact hk0_lo
      exact CandTable.get_eq hst.hell1 (by rw [hsh.hsh_prof_sz]; exact hellr) hu_lo hu_hi hk_lo' (by omega)
    set cands0 := sh.cands.get ell u k0
    have hkOld_le_u : w - k0 ≤ u := by
      have hbr_v := (C.hvalid ⟨ell, hellr⟩).1
      have hu1 := C.hu_step ⟨ell, hellr⟩; rw [← hst.huCurr_eq] at hu1
      have hcnt : w = (Finset.univ.filter fun c : Fin a => (C.brows ⟨ell, hellr⟩).vec c.1 ≠ 0).card := by
        rw [hw_eq, ← (C.hvalid ⟨ell, hellr⟩).2, hbr_v.wt_eq_sum_natAbs]
        have : ∀ c : Fin a, ((C.brows ⟨ell, hellr⟩).vec c.1).natAbs = if (C.brows ⟨ell, hellr⟩).vec c.1 ≠ 0 then 1 else 0 := fun c => by
          rcases hbr_v.vec_ternary c.1 with h' | h' | h' <;> simp [h']
        simp_rw [this, ← Finset.card_filter]
      have hsub : (Finset.univ.filter fun c : Fin a => (C.brows ⟨ell, hellr⟩).vec c.1 ≠ 0) ⊆
          (Finset.univ.filter fun c : Fin a => c.1 < u + k0) := fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        by_contra hge; exact hc (C.hrow_hi ⟨ell, hellr⟩ c.1 (by rw [hu1]; omega))
      have hcard_le : (Finset.univ.filter fun c : Fin a => c.1 < u + k0).card ≤ u + k0 :=
        le_trans (Finset.card_le_card_of_injOn Fin.val (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
          (fun _ _ _ _ h => Fin.ext h)) (by simp)
      have := le_trans (Finset.card_le_card hsub) hcard_le; omega
    obtain ⟨hgen_v, hgen_desc, hgen_mem⟩ := generateRows_spec_of_eq hcands0_eq
      hsh.ha20 (by have := (C.hk_le ⟨ell, hellr⟩).2; rw [← hst.huCurr_eq] at this; exact this)
      (by have := (C.hk_le ⟨ell, hellr⟩).1; rw [hw_eq]; exact this) hkOld_le_u
    have hbr_mem : C.brows ⟨ell, hellr⟩ ∈ cands0.toList :=
      hgen_mem (C.brows ⟨ell, hellr⟩) (C.hvalid ⟨ell, hellr⟩).1 (by rw [(C.hvalid ⟨ell, hellr⟩).2, hw_eq])
        (fun c h1 h2 => C.hrow_new ⟨ell, hellr⟩ c (by rw [← hst.huCurr_eq]; exact h1) (by rw [C.hu_step ⟨ell, hellr⟩, ← hst.huCurr_eq]; exact h2))
        (fun c h1 => C.hrow_hi ⟨ell, hellr⟩ c (by rw [C.hu_step ⟨ell, hellr⟩, ← hst.huCurr_eq]; exact h1))
        (fun h1 => by
          subst h1
          obtain ⟨p, m, hpm, hmp, hpmu, h1p, h1m, h1z⟩ := C.hrow1 hellr
          exact ⟨p, m, by rw [hw_eq]; exact hpm, hmp, by dsimp only [u]; rw [hst.huCurr_eq]; exact hpmu,
            h1p, h1m, fun c hc1 hc2 => h1z c hc1 (by dsimp only [u] at hc2; rw [← hst.huCurr_eq]; exact hc2)⟩)
        (fun hne1 hpos => by
          have h2 : 2 ≤ ell := by have := hst.hell1; omega
          dsimp only [u]; rw [hst.huCurr_eq]
          exact C.hrow_firstNz ⟨ell, hellr⟩ h2 (by rw [← hw_eq]; exact hpos))
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hbr_mem
    obtain ⟨ci0, hci0_lt, hci0_eq⟩ := hbr_mem
    set enforceLex0 := ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && k0 == 0 && st.kNews[ell - 1]! == 0
    set startIdx0 := if enforceLex0 then findLexStart cands0 st.brows[ell - 1]! else 0
    have hstart0_le_ci0 : startIdx0 ≤ ci0 := by
      dsimp only [startIdx0]; split_ifs with henf
      · simp only [enforceLex0, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at henf
        obtain ⟨⟨⟨hell3, hprof_eq⟩, hk0_z⟩, hk_prev⟩ := henf
        have hk_prev' : C.kNews ⟨ell - 1, by omega⟩ = 0 := by rw [← hst.hkNews_eq ⟨ell - 1, by omega⟩]; exact hk_prev
        have hgt : (C.brows ⟨ell - 1, by omega⟩).gt (C.brows ⟨ell, hellr⟩) = true :=
          C.hrow_lex ⟨ell - 1, by omega⟩ ⟨ell, hellr⟩ (by dsimp; omega) (by dsimp; omega) fun j hj1 hj2 => by
            dsimp at hj1 hj2
            by_cases hje : j.1 = ell - 1
            · exact ⟨congrArg (fun x => l1Weight (h x)) (Fin.ext hje), (Fin.ext hje : j = ⟨ell - 1, by omega⟩) ▸ hk_prev'⟩
            · have hje' : j.1 = ell := by omega
              exact ⟨by rw [show j = ⟨ell, hellr⟩ from Fin.ext hje', show l1Weight (h ⟨ell, hellr⟩) = sh.profile[ell]! from hw_eq.symm, hprof_eq, hsh.hsh_prof (ell - 1) (by omega)],
                     (Fin.ext hje' : j = ⟨ell, hellr⟩) ▸ hk0_z⟩
        have hprev_eq : st.brows[ell - 1]! = C.brows ⟨ell - 1, by omega⟩ := hst.hbrows_eq ⟨ell - 1, by omega⟩
        have hfl := (findLexStart_spec (prev := st.brows[ell - 1]!) (by rw [hprev_eq]; exact (C.hvalid ⟨ell - 1, by omega⟩).1)
          (fun i hi => (hgen_v _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))).1) hgen_desc).2 ci0 hci0_lt
        rw [hprev_eq]; rw [hprev_eq, hci0_eq] at hfl; exact hfl hgt
      · exact Nat.zero_le _
    -- Define `ciBody` and `kBody` and run `forIn_range_opt_inv` with invariant `P kNew t := k0 < kNew → ∃ p ∈ t.toList, DfsInv ...`!
    let ciBody (kNew : ℕ) (ci : ℕ) (t : Array (ℕ × DfsState)) :
        ForInStep (Option (Option (Array (ℕ × DfsState))) × Array (ℕ × DfsState)) :=
      let cands := sh.cands.get ell u kNew
      let br := cands[ci]!
      if (ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks br) = true then ForInStep.yield (none, t)
      else
        let rv := computeR br ell a st.dPrev st.uRows
        if (rv < rThresh || rv <= 0) = true then ForInStep.yield (none, t)
        else if (!allPairOk st.brows ell br) = true then ForInStep.yield (none, t)
        else if (!allPairOkOddMin pairs2 br (UInt32.ofNat w)) = true then ForInStep.yield (none, t)
        else if (!f2CandRieszOk br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs) = true then ForInStep.yield (none, t)
        else match pushOrthRow br ell a st.dPrev st.uRows with
        | none => ForInStep.done (some none, t)
        | some (dNew, uNew) =>
          if dNew < rThresh then ForInStep.yield (none, t)
          else match f2PushAndCheck br.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs with
          | none => ForInStep.yield (none, t)
          | some f2New =>
            let browsNew := st.brows.set! ell br
            if (!checkTernarySpanFast browsNew sh.profile (ell + 1) (u + kNew) false sh.dNum sh.dDen) = true then ForInStep.yield (none, t)
            else
              let blocksNew := if ell + 1 < r then refineBlocks st.blocks br u kNew else st.blocks
              let dPrevNew := st.dPrev.set! (ell + 1) dNew
              let uRowsNew := forIn (m := Id) [0 : a] st.uRows fun c arr => ForInStep.yield (arr.set! (ell * a + c) uNew[c]!)
              let stNew : DfsState := {
                brows := browsNew, kNews := st.kNews.set! ell kNew, uCurr := u + kNew,
                dPrev := dPrevNew, uRows := uRowsNew, blocks := blocksNew, f2 := f2New
              }
              match expandTasks fuel' (ell + 1) splitEll sh stNew t with
              | none => ForInStep.done (some none, t)
              | some t' => ForInStep.yield (none, t')
    let kBody (kNew : ℕ) (t : Array (ℕ × DfsState)) :
        ForInStep (Option (Option (Array (ℕ × DfsState))) × Array (ℕ × DfsState)) :=
      let enforceLex := ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0
      let cands := sh.cands.get ell u kNew
      let startIdx := if enforceLex then findLexStart cands st.brows[ell - 1]! else 0
      match forIn (m := Id) [startIdx : cands.size] ((none : Option (Option (Array (ℕ × DfsState)))), t) fun ci p => ciBody kNew ci p.2 with
      | (some r, t') => ForInStep.done (some r, t')
      | (none, t') => ForInStep.yield (none, t')
    -- General preservation of `∃ p ∈ t.toList, DfsInv ...` across any `ciBody kNew ci t`!
    have hci_pres : ∀ (kNew ci : ℕ) (t : Array (ℕ × DfsState)),
        (∀ o t', ciBody kNew ci t = ForInStep.yield (o, t') → o = none ∧ ∀ x ∈ t.toList, x ∈ t'.toList) ∧
        (∀ o t', ciBody kNew ci t = ForInStep.done (o, t') → o = some none) := fun kNew ci t => by
      dsimp only [ciBody]
      have hy : (∀ o t', ForInStep.yield ((none : Option (Option (Array (ℕ × DfsState)))), t) = ForInStep.yield (o, t') → o = none ∧ ∀ x ∈ t.toList, x ∈ t'.toList) ∧
                (∀ o t', ForInStep.yield ((none : Option (Option (Array (ℕ × DfsState)))), t) = ForInStep.done (o, t') → o = some none) :=
        ⟨(fun _ _ h => by cases h; exact ⟨rfl, fun _ hx => hx⟩), (fun _ _ h => by cases h)⟩
      have hd : (∀ o t', ForInStep.done (some (none : Option (Array (ℕ × DfsState))), t) = ForInStep.yield (o, t') → o = none ∧ ∀ x ∈ t.toList, x ∈ t'.toList) ∧
                (∀ o t', ForInStep.done (some (none : Option (Array (ℕ × DfsState))), t) = ForInStep.done (o, t') → o = some none) :=
        ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
      by_cases h1 : (ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks (sh.cands.get ell u kNew)[ci]!) = true
      · simp only [h1, ↓reduceIte]; exact hy
      simp only [h1]
      by_cases h2 : (computeR (sh.cands.get ell u kNew)[ci]! ell a st.dPrev st.uRows < rThresh || computeR (sh.cands.get ell u kNew)[ci]! ell a st.dPrev st.uRows <= 0) = true
      · simp only [h2, ↓reduceIte]; exact hy
      simp only [h2]
      by_cases h3 : (!allPairOk st.brows ell (sh.cands.get ell u kNew)[ci]!) = true
      · simp only [h3, ↓reduceIte]; exact hy
      simp only [h3]
      by_cases h4 : (!allPairOkOddMin pairs2 (sh.cands.get ell u kNew)[ci]! (UInt32.ofNat w)) = true
      · simp only [h4, ↓reduceIte]; exact hy
      simp only [h4]
      by_cases h5 : (!f2CandRieszOk (sh.cands.get ell u kNew)[ci]!.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs) = true
      · simp only [h5, ↓reduceIte]; exact hy
      simp only [h5]
      cases pushOrthRow _ _ _ _ _ with
      | none => exact hd
      | some du =>
        rcases du with ⟨dNew, uNew⟩; dsimp only
        by_cases h6 : dNew < rThresh
        · simp only [h6, ↓reduceIte]; exact hy
        simp only [h6, ↓reduceIte]
        cases f2PushAndCheck _ _ _ _ _ _ _ _ _ _ with
        | none => exact hy
        | some f2New =>
          dsimp only
          by_cases h7 : (!checkTernarySpanFast (st.brows.set! ell (sh.cands.get ell u kNew)[ci]!) sh.profile (ell + 1) (u + kNew) false sh.dNum sh.dDen) = true
          · simp only [h7, ↓reduceIte]; exact hy
          simp only [h7]
          cases hex : expandTasks fuel' (ell + 1) splitEll sh _ t with
          | none => exact hd
          | some t' =>
            exact ⟨(fun _ _ h => by cases h; exact ⟨rfl, expandTasks_mono splitEll sh fuel' (ell + 1) _ t t' hex⟩), (fun _ _ h => by cases h)⟩
    -- Specifically at `(k0, ci0)`, `ciBody k0 ci0 t` EITHER aborts (`done (some none, _)`) OR yields `t'` containing a valid `DfsInv` task!
    have hci0_finds : ∀ (t : Array (ℕ × DfsState)) o t',
        ciBody k0 ci0 t = ForInStep.yield (o, t') → o = none ∧ ∃ p ∈ t'.toList, DfsInv p.1 dNum dDen C p.2 := by
      intro t o t' hy
      have hbr0 : cands0[ci0]! = C.brows ⟨ell, hellr⟩ := by rw [getElem!_pos cands0 ci0 hci0_lt, hci0_eq]
      have hblk_false : (ell >= 2 && st.blocks.size > 0 && !blocksOk st.blocks cands0[ci0]!) = false := by
        by_cases h2 : ell ≥ 2
        · have := blocksOk_necessary C h2 hellr (by simpa [hst.huCurr_eq] using hst.hblocks hellr); simp [hbr0, this]
        · simp [h2]
      have hrv_false : (computeR cands0[ci0]! ell a st.dPrev st.uRows < rThresh || computeR cands0[ci0]! ell a st.dPrev st.uRows <= 0) = false := by
        rw [hbr0, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        rw [Int64.le_iff_toInt_le] at hrt_le_rv; rw [Int64.lt_iff_toInt_lt] at hrv_pos
        exact ⟨fun h => by have := Int64.lt_iff_toInt_lt.mp h; omega, fun h => by have := Int64.le_iff_toInt_le.mp h; omega⟩
      have hap_true : allPairOk st.brows ell cands0[ci0]! = true := by
        rw [hbr0, allPairOk_iff]; intro j hj; rw [hst.hbrows_eq ⟨j, hj⟩]
        exact (pairOk_and_oddMin_of_span hv_pos hv_inj C le_rfl hellr rfl (C.hvalid ⟨j, by omega⟩).1
          (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)).1
      have hapm_true : allPairOkOddMin pairs2 cands0[ci0]! (UInt32.ofNat w) = true := by
        rw [hbr0, allPairOkOddMin_iff]; intro j hj
        have hpm : pairs2[j]! ∈ pairs2.toList := by rw [getElem!_pos _ j hj]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hj)
        obtain ⟨hpv, _, hpspan⟩ := buildPairs23_spec
          (fun i hi => by rw [hst.hbrows_eq ⟨i, hi⟩]; exact (C.hvalid ⟨i, by omega⟩).1) pairs2[j]! hpm
        have hpspan' : vecQ (pairs2[j]!.vecFin a) ∈
            Submodule.span ℚ (Set.range fun q : Fin ell => vecQ ((C.brows ⟨q.1, by omega⟩).vecFin a)) := by
          refine Submodule.span_le.mpr ?_ hpspan; rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, by simp [hst.hbrows_eq k]⟩
        rw [hw_eq]; exact (pairOk_and_oddMin_of_span hv_pos hv_inj C le_rfl hellr rfl hpv hpspan').2
      have hf2c_true : f2CandRieszOk cands0[ci0]!.supp ell w r a st.f2 sh.profile sh.binomA sh.fInt sh.rieszRhs = true := by
        rw [hbr0, hw_eq]
        exact f2CandRieszOk_necessary hv_pos hv_inj C hsh.hr1 hsh.hr7 hsh.hra hsh.ha20 hellr
          hsh.hdNum_le hsh.hdDen_pos hsh.hdDen_le hsh.hδ sh.profile sh.binomA sh.fInt sh.rieszRhs
          hsh.hsh_prof_sz hsh.hsh_prof hsh.hsh_binomA hsh.hsh_fInt hsh.hsh_rieszRhs hst.hf2
      dsimp only [ciBody] at hy
      have hce0 : sh.cands.get ell u k0 = cands0 := rfl
      simp only [hce0, hblk_false, hrv_false, hap_true, hapm_true, hf2c_true, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hy
      cases hpush : pushOrthRow cands0[ci0]! ell a st.dPrev st.uRows with
      | none => rw [hpush] at hy; cases hy
      | some du =>
        rcases du with ⟨dNew, uNew⟩; rw [hpush] at hy; dsimp only at hy
        obtain ⟨hdNew_eq, _, _, hbareiss_new⟩ :=
          pushOrthRow_spec hst.hbareiss (by rw [hbr0]; exact (C.hvalid ⟨ell, hellr⟩).1) hpush
            (by rw [hst.hdPrev_sz]; omega) (by rw [hst.huRows_sz]; exact Nat.mul_le_mul_right a (by omega))
        have hdNew_not_lt : ¬ (dNew < rThresh) := by
          rw [Int64.le_iff_toInt_le] at hrt_le_rv
          intro h; have h1 := Int64.lt_iff_toInt_lt.mp h; rw [hdNew_eq, hbr0] at h1; omega
        obtain ⟨f2New, hf2_push, hf2_inv_new⟩ := f2PushAndCheck_necessary hv_pos hv_inj C hsh.hr1 hsh.hr7 hsh.hra hsh.ha20
          hellr hsh.hdNum_le hsh.hdDen_pos hsh.hdDen_le hsh.hδ sh.profile sh.binomA sh.fInt sh.rieszRhs
          hsh.hsh_prof_sz hsh.hsh_prof hsh.hsh_binomA hsh.hsh_fInt hsh.hsh_rieszRhs hst.hf2
        rw [← hbr0, ← hw_eq] at hf2_push
        let browsNew := st.brows.set! ell cands0[ci0]!
        have hbrowsNew_eq : ∀ k : Fin (ell + 1), browsNew[k.1]! = C.brows ⟨k.1, by omega⟩ := fun k => by
          by_cases hk : k.1 < ell
          · dsimp only [browsNew]; rw [array_getElem!_set!_of_ne _ _ _ _ (by omega)]; exact hst.hbrows_eq ⟨k.1, hk⟩
          · have hke : k.1 = ell := by have := k.2; omega
            have hceq : (⟨k.1, by omega⟩ : Fin r) = ⟨ell, hellr⟩ := Fin.ext hke
            rw [hceq]; dsimp only [browsNew]
            rw [hke, array_getElem!_set!_self _ ell _ (by rw [hst.hbrows_sz]; exact hellr), hbr0]
        have huNext_eq : u + k0 = C.uSeq ⟨ell + 1, by omega⟩ := by
          dsimp only [u]; rw [C.hu_step ⟨ell, hellr⟩, hst.huCurr_eq]
        have hts_ok : checkTernarySpanFast browsNew sh.profile (ell + 1) (u + k0) false sh.dNum sh.dDen = true :=
          checkTernarySpanFast_necessary hsh.hn hsh.hr7 hsh.hra hsh.ha20 (by omega) (by omega)
            (by rw [huNext_eq]; have h1 := C.uSeq_mono (i := ⟨ell + 1, by omega⟩) (j := ⟨r, Nat.lt_succ_self r⟩) (Fin.mk_le_mk.mpr (by omega)); rwa [C.hur] at h1)
            hv_pos hv_inj C
            (fun k c hc => C.hrow_hi ⟨k.1, by omega⟩ c (by
              have h1 := C.uSeq_mono (i := ⟨k.1 + 1, by omega⟩) (j := ⟨ell + 1, by omega⟩) (Fin.mk_le_mk.mpr (by have := k.2; omega))
              rw [← huNext_eq] at h1; exact le_trans h1 hc))
            (by simp [browsNew, hst.hbrows_sz]; omega) hbrowsNew_eq
            (fun k => hsh.hsh_prof k.1 (by omega)) false (fun h => Bool.noConfusion h) sh.dNum sh.dDen (fun h => Bool.noConfusion h)
        dsimp only [browsNew] at hts_ok
        simp only [hdNew_not_lt, ↓reduceIte, hf2_push, hts_ok, Bool.not_true, Bool.false_eq_true] at hy
        let blocksNew := if ell + 1 < r then refineBlocks st.blocks cands0[ci0]! u k0 else st.blocks
        let stNew : DfsState := {
          brows := browsNew, kNews := st.kNews.set! ell k0, uCurr := u + k0,
          dPrev := st.dPrev.set! (ell + 1) dNew,
          uRows := forIn (m := Id) [0 : a] st.uRows fun c arr => ForInStep.yield (arr.set! (ell * a + c) uNew[c]!),
          blocks := blocksNew, f2 := f2New
        }
        have hstNew_inv : DfsInv (ell + 1) dNum dDen C stNew := by
          have hsnoc_eq : Fin.snoc (fun k : Fin ell => (C.brows ⟨k.1, by omega⟩).vecFin a) (cands0[ci0]!.vecFin a) =
              (fun k : Fin (ell + 1) => (C.brows ⟨k.1, by omega⟩).vecFin a) := by
            funext k; by_cases hk : k.1 < ell
            · rw [show k = Fin.castSucc ⟨k.1, hk⟩ from Fin.ext rfl, Fin.snoc_castSucc]; rfl
            · have hke : k.1 = ell := by have := k.2; omega
              rw [show k = Fin.last ell from Fin.ext hke, Fin.snoc_last, hbr0]; rfl
          refine ⟨by omega, by omega, by simp [stNew, browsNew, hst.hbrows_sz], hbrowsNew_eq,
            by simp [stNew, hst.hkNews_sz], fun k => ?_, huNext_eq,
            by simp [stNew, hst.hdPrev_sz],
            by dsimp only [stNew]; exact (uRows_update_size (by rw [hst.huRows_sz]; exact Nat.mul_le_mul_right a (by omega))).trans hst.huRows_sz,
            by rwa [hsnoc_eq] at hbareiss_new, ?_, hf2_inv_new⟩
          · by_cases hk : k.1 < ell
            · dsimp only [stNew]; rw [array_getElem!_set!_of_ne _ _ _ _ (by omega)]; exact hst.hkNews_eq ⟨k.1, hk⟩
            · have hke : k.1 = ell := by have := k.2; omega
              have hceq : (⟨k.1, by omega⟩ : Fin r) = ⟨ell, hellr⟩ := Fin.ext hke
              rw [hceq]; dsimp only [stNew]
              rw [hke, array_getElem!_set!_self _ ell _ (by rw [hst.hkNews_sz]; exact hellr)]
          · intro hlt_r
            dsimp only [stNew, blocksNew]
            simp only [hlt_r, ↓reduceIte]
            exact refineBlocks_spec hsh.ha20 (by have := (C.hk_le ⟨ell, hellr⟩).2; rw [← hst.huCurr_eq] at this; exact this)
              (by rw [hbr0]; exact (C.hvalid ⟨ell, hellr⟩).1)
              (fun k hk c hc => by
                simp only [show k < r by omega, ↓reduceDIte]
                exact C.hrow_hi ⟨k, by omega⟩ c (by
                  have h1 := C.uSeq_mono (i := ⟨k + 1, by omega⟩) (j := ⟨ell, by omega⟩) (Fin.mk_le_mk.mpr (by omega))
                  rw [← hst.huCurr_eq] at h1; exact le_trans h1 hc))
              (fun c hc1 hc2 => by
                rw [hbr0]; exact C.hrow_new ⟨ell, hellr⟩ c (by rw [← hst.huCurr_eq]; exact hc1)
                  (by rw [C.hu_step ⟨ell, hellr⟩, ← hst.huCurr_eq]; exact hc2))
              (hst.hblocks hellr)
              (fun k _ => by
                by_cases hke : k = ell
                · subst hke; simp [hellr, hbr0]
                · simp [hke])
        cases hex : expandTasks fuel' (ell + 1) splitEll sh stNew t with
        | none => rw [hex] at hy; cases hy
        | some t'' =>
          rw [hex] at hy; cases hy
          exact ⟨rfl, (ih (ell + 1) splitEll stNew t t' hstNew_inv hex).resolve_left hgoal⟩
    -- Run outer `forIn_range_opt_inv` with `Pk kNew t := k0 < kNew → ∃ p ∈ t.toList, DfsInv p.1 dNum dDen C p.2`!
    let Pk (kNew : ℕ) (t : Array (ℕ × DfsState)) : Prop :=
      k0 < kNew → ∃ p ∈ t.toList, DfsInv p.1 dNum dDen C p.2
    have houter := forIn_range_opt_inv minKNew (maxKNew + 1) acc Pk (fun h => by omega) kBody fun kNew t _ _ ht => by
      dsimp only [kBody]
      by_cases hkeq : kNew = k0
      · subst hkeq
        let Pci (ci : ℕ) (cur : Array (ℕ × DfsState)) : Prop :=
          ci0 < ci → ∃ p ∈ cur.toList, DfsInv p.1 dNum dDen C p.2
        have hinner := forIn_range_opt_inv startIdx0 cands0.size t Pci (fun h => by omega) (ciBody k0) fun ci cur _ _ hcur => by
          refine ⟨fun o cur' hy => ?_, (hci_pres k0 ci cur).2⟩
          obtain ⟨rfl, hsub⟩ := (hci_pres k0 ci cur).1 o cur' hy
          refine ⟨rfl, fun hlt => ?_⟩
          by_cases hceq : ci = ci0
          · subst hceq; exact (hci0_finds cur none cur' hy).2
          · obtain ⟨p, hp, hp_inv⟩ := hcur (by omega)
            exact ⟨p, hsub p hp, hp_inv⟩
        cases hlp : (forIn (m := Id) [startIdx0 : cands0.size] ((none : Option (Option (Array (ℕ × DfsState)))), t) fun ci p => ciBody k0 ci p.2) with
        | mk o t' =>
          rw [hlp] at hinner
          rcases hinner with ⟨rfl, hP⟩ | rfl
          · exact ⟨(fun _ _ h => by cases h; exact ⟨rfl, fun _ => hP (by omega)⟩), (fun _ _ h => by cases h)⟩
          · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
      · have hinner := forIn_range_opt_inv
            (if (ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0) = true
             then findLexStart (sh.cands.get ell u kNew) st.brows[ell - 1]! else 0)
            (sh.cands.get ell u kNew).size t (fun _ cur => ∀ x ∈ t.toList, x ∈ cur.toList) (fun _ hx => hx) (ciBody kNew)
          fun ci cur _ _ hcur => ⟨fun o cur' hy => let ⟨rfl, hsub⟩ := (hci_pres kNew ci cur).1 o cur' hy; ⟨rfl, fun x hx => hsub x (hcur x hx)⟩,
            (hci_pres kNew ci cur).2⟩
        cases hlp : (forIn (m := Id) [if (ell >= 3 && sh.profile[ell]! == sh.profile[ell - 1]! && kNew == 0 && st.kNews[ell - 1]! == 0) = true then findLexStart (sh.cands.get ell u kNew) st.brows[ell - 1]! else 0 : (sh.cands.get ell u kNew).size] ((none : Option (Option (Array (ℕ × DfsState)))), t) fun ci p => ciBody kNew ci p.2) with
        | mk o t' =>
          rw [hlp] at hinner
          rcases hinner with ⟨rfl, hsub⟩ | rfl
          · exact ⟨(fun _ _ h => by cases h; exact ⟨rfl, fun hlt => let ⟨p, hp, hi⟩ := ht (by omega); ⟨p, hsub p hp, hi⟩⟩), (fun _ _ h => by cases h)⟩
          · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
    have hmatch : (match (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option (Option (Array (ℕ × DfsState)))), acc)
        fun kNew p => kBody kNew p.2).1 with
        | some r => r
        | none => some (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option (Option (Array (ℕ × DfsState)))), acc)
            fun kNew p => kBody kNew p.2).2) = some tasks := by
      have hbe := expandTasks_body_eq fuel' ell splitEll sh st acc (by rw [hsh.hsh_r]; exact hbase) hrt_not_gt
      rw [hsh.hsh_r, hsh.hsh_a, hremMax_eq] at hbe
      exact hbe.symm.trans hret_orig
    cases hres : (forIn (m := Id) [minKNew : maxKNew + 1] ((none : Option (Option (Array (ℕ × DfsState)))), acc)
        fun kNew p => kBody kNew p.2) with
    | mk o t' =>
      rw [hres] at houter hmatch
      rcases houter with ⟨rfl, ht'⟩ | rfl
      · simp only [Option.some.injEq] at hmatch; subst hmatch
        exact ht' (by omega)
      · cases hmatch

/-! ## §6F. Top-Level Entry Points (`checkProfile_sound`, `checkProfileTaskRange_sound`, `hasRelationCellCaps_of_cells`) -/

/-- **Top-Level Single-Profile Soundness (`checkProfile_sound`):**
If `FastGenum.checkProfile n r a (maxg + 1) dNum dDen profile (entries.map Prod.fst) = true`
with verified SOS orbit certificates `checkEncodedSOSCerts n r a entries = true` and
`(dNum : ℝ) / dDen ≤ rieszDelta n`, then EVERY `CanonicalDFSBasis` matching `profile` satisfies
`CellCapGoal v h maxg`! -/
theorem checkProfile_sound {n r a maxg dNum dDen : ℕ}
    (hn : 2 ≤ n) (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {profile : Array ℕ} (hprof_eq : ∀ i (hi : i < r), profile[i]! = l1Weight (h ⟨i, hi⟩))
    {entries : Array (OrbitMatchKey × String)} (hcerts_ok : checkEncodedSOSCerts n r a entries = true)
    (hchk : checkProfile n r a (maxg + 1) dNum dDen profile (entries.map Prod.fst) = true) :
    CellCapGoal v h maxg := by
  unfold checkProfile at hchk
  by_cases hvp : validProfileParams r a (maxg + 1) dNum dDen profile = true
  · simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨hsh, hst0⟩ := initProfile_inv hn hδ C hprof_eq hvp hcerts_ok
    exact searchRec_sound hv_pos hv_inj hce C hsh (r + 1) 1 _ hst0 hchk
  · simp [Bool.eq_false_iff.mpr hvp] at hchk

/-- **Top-Level Sharded Profile Soundness (`checkProfileTaskRange_sound`):**
If a profile's expanded tasks `[0, totalTasks)` are covered by a list of shards `(lo, hi)` that
each satisfy `checkProfileTaskRange n r a (maxg + 1) dNum dDen profile splitEll lo hi certs = true`
(with `totalTasks = countProfileTasks ...`), then `CellCapGoal v h maxg` holds! -/
theorem checkProfileTaskRange_sound {n r a maxg dNum dDen splitEll : ℕ}
    (hn : 2 ≤ n) (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)
    {profile : Array ℕ} (hprof_eq : ∀ i (hi : i < r), profile[i]! = l1Weight (h ⟨i, hi⟩))
    {entries : Array (OrbitMatchKey × String)} (hcerts_ok : checkEncodedSOSCerts n r a entries = true)
    (hvp : validProfileParams r a (maxg + 1) dNum dDen profile = true)
    (hcover : ∀ idx < countProfileTasks n r a (maxg + 1) dNum dDen profile splitEll,
      ∃ lo hi, lo ≤ idx ∧ idx < hi ∧
        checkProfileTaskRange n r a (maxg + 1) dNum dDen profile splitEll lo hi (entries.map Prod.fst) = true)
    (hnonempty : 0 < countProfileTasks n r a (maxg + 1) dNum dDen profile splitEll ∨
      checkProfileTaskRange n r a (maxg + 1) dNum dDen profile splitEll 0 1 (entries.map Prod.fst) = true) :
    CellCapGoal v h maxg := by
  obtain ⟨hsh, hst0⟩ := initProfile_inv hn hδ C hprof_eq hvp hcerts_ok
  set initC := initProfile n r a (maxg + 1) dNum dDen profile (entries.map Prod.fst)
  set initE := initProfile n r a (maxg + 1) dNum dDen profile #[]
  have hsh_eq : initC.1 = { initE.1 with certs := entries.map Prod.fst } := rfl
  have hst_eq : initC.2 = initE.2 := rfl
  have hexp_eq : expandTasks (r + 1) 1 splitEll initC.1 initC.2 #[] =
      expandTasks (r + 1) 1 splitEll initE.1 initE.2 #[] := by
    rw [hsh_eq, hst_eq]
    exact expandTasks_certs_irrel (r + 1) 1 splitEll initE.1 (entries.map Prod.fst) #[] initE.2 #[]
  cases hexp : expandTasks (r + 1) 1 splitEll initC.1 initC.2 #[] with
  | none =>
    exfalso
    rcases hnonempty with hpos | hchk0
    · unfold countProfileTasks at hpos
      simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpos
      rw [← hexp_eq, hexp] at hpos; exact Nat.not_lt_zero 0 hpos
    · unfold checkProfileTaskRange at hchk0
      simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk0
      rw [hexp] at hchk0; cases hchk0
  | some tasks =>
    rcases expandTasks_sound hv_pos hv_inj C hsh (r + 1) 1 splitEll initC.2 #[] tasks hst0 hexp with hgoal | ⟨p, hp_mem, hp_inv⟩
    · exact hgoal
    · rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hp_mem
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := hp_mem
      have hcnt_eq : countProfileTasks n r a (maxg + 1) dNum dDen profile splitEll = tasks.size := by
        unfold countProfileTasks
        simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [← hexp_eq, hexp]
      obtain ⟨lo, hi, hlo, hhi, hchk⟩ := hcover idx (by rw [hcnt_eq]; exact hidx_lt)
      unfold checkProfileTaskRange at hchk
      simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      rw [hexp] at hchk
      dsimp only [Id.run, pure, bind] at hchk
      have hidx_lt_min : idx < min hi tasks.size := lt_min hhi hidx_lt
      let stepT (j : ℕ) (_ : Unit) : ForInStep (Option Bool × Unit) :=
        if (!searchRec (r + 1) tasks[j]!.1 initC.1 tasks[j]!.2) = true then ForInStep.done (some false, ())
        else ForInStep.yield (none, ())
      have hne : (forIn (m := Id) [lo : min hi tasks.size] ((none : Option Bool), ()) fun j p => stepT j p.2).1 ≠ some false := by
        intro hbad
        have hstep_eq : (forIn (m := Id) [lo : min hi tasks.size] ((none : Option Bool), ()) fun j p => stepT j p.2) =
            (forIn (m := Id) [lo : min hi tasks.size] ((none : Option Bool), ()) fun idx __s =>
              if (!searchRec (r + 1) tasks[idx]!.1 (initProfile n r a (maxg + 1) dNum dDen profile (Array.map Prod.fst entries)).1 tasks[idx]!.2) = true then
                ForInStep.done (some false, ())
              else ForInStep.yield (none, ())) := by
          apply congrArg (fun g => forIn (m := Id) [lo : min hi tasks.size] ((none : Option Bool), ()) g)
          funext j p; dsimp only [stepT, initC]
        rw [← hstep_eq] at hchk
        rw [hbad] at hchk; cases hchk
      obtain ⟨_, _, hnot_done⟩ := forIn_range_early_visit lo (min hi tasks.size) idx hlo hidx_lt_min ()
        (fun _ _ => True) trivial stepT
        (fun j _ _ _ _ => by
          dsimp only [stepT]; split_ifs
          · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
          · exact ⟨(fun _ _ h => by cases h; exact ⟨rfl, trivial⟩), (fun _ _ h => by cases h)⟩) hne
      have hrec_t : searchRec (r + 1) p.1 initC.1 p.2 = true := by
        by_contra hf
        have hbf := Bool.eq_false_iff.mpr hf
        apply hnot_done ()
        dsimp only [stepT]
        rw [getElem!_pos tasks idx hidx_lt, hidx_eq, hbf]; rfl
      exact searchRec_sound hv_pos hv_inj hce C hsh (r + 1) p.1 p.2 hp_inv hrec_t

/-- **Hybrid SC + FastGenum Cell Verification (`cellCapGoal_of_sc_and_profiles`):**
Discharges a single cell `(r, a, maxg)` by combining:
1. `checkAllNonSCInList r a maxg dNum dDen allowed = true` (every profile NOT in `allowed` is killed by Hadamard or `checkSeqProfileSC`), AND
2. A per-profile proof (e.g. via `checkProfile_sound` or `checkProfileTaskRange_sound`) for each `prof ∈ allowed`! -/
theorem cellCapGoal_of_sc_and_profiles {n r a maxg dNum dDen : ℕ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hra : r < a) (ha20 : a ≤ 20)
    (hdNum : 0 < dNum) (hdDen : 0 < dDen) (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    {allowed : List (List ℕ)}
    (hallow : checkAllNonSCInList r a maxg dNum dDen allowed = true)
    (hprofs : ∀ prof ∈ allowed,
      ∀ (v : Fin n → ℕ), (∀ i, 0 < v i) → Function.Injective v → ¬ HasLR v →
      ∀ (h : Fin r → Fin n → ℤ) (_C : CanonicalDFSBasis (a := a) v h),
        (∀ i (hi : i < r), prof.toArray[i]! = l1Weight (h ⟨i, hi⟩)) →
        CellCapGoal v h maxg)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin r → Fin n → ℤ} (hh : GenumCaps.IsGreedyOddBasis v h)
    (hsupp : (suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h k)))).card = a) :
    CellCapGoal v h maxg := by
  have hδ_nn : 0 ≤ rieszDelta n := le_trans (by positivity) hδ
  obtain ⟨C⟩ := exists_canonical_basis_for_dfs hn hr1 hr7 hra ha20 hδ_nn hv_pos hv_inj hce hh hsupp
  rcases checkAllNonSCInList_spec hr1 hra ha20 hdNum hdDen hδ hallow hv_pos hv_inj C with hgoal | hmem
  · exact hgoal
  · refine hprofs (List.ofFn fun k : Fin r => l1Weight (h k)) hmem v hv_pos hv_inj hce h C ?_
    intro i hi
    rw [getElem!_pos _ i (by simp [hi])]; simp

/-- **Pure-SC Cell Wrapper (`cellCapGoal_of_sc_fast`):**
Discharges an entire cell `(r, a, maxg)` directly from `RelationCaps.checkProfileSCFast = true`! -/
theorem cellCapGoal_of_sc_fast {n r a maxg dNum dDen : ℕ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hra : r < a) (ha20 : a ≤ 20)
    (hdNum : 0 < dNum) (hdDen : 0 < dDen) (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    (hchk : RelationCaps.checkProfileSCFast r a maxg dNum dDen = true)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin r → Fin n → ℤ} (hh : GenumCaps.IsGreedyOddBasis v h)
    (hsupp : (suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h k)))).card = a) :
    CellCapGoal v h maxg := by
  have hδ_nn : 0 ≤ rieszDelta n := le_trans (by positivity) hδ
  obtain ⟨C⟩ := exists_canonical_basis_for_dfs hn hr1 hr7 hra ha20 hδ_nn hv_pos hv_inj hce hh hsupp
  exact cellCapGoal_of_checkProfileSCFast hr1 hra hdNum hdDen hδ hchk hv_pos hv_inj C

/-- **Table Assembly (`hasRelationCellCaps_of_cells`):**
Assembles per-cell `CellCapGoal` proofs for every `e ∈ caps` into `GenumCaps.HasRelationCellCaps n caps`! -/
theorem hasRelationCellCaps_of_cells {n : ℕ} {caps : List CellCapEntry}
    (hcells : ∀ e ∈ caps,
      ∀ (v : Fin n → ℕ), (∀ i, 0 < v i) → Function.Injective v → ¬ HasLR v →
      ∀ (h : Fin e.r → Fin n → ℤ),
        GenumCaps.IsGreedyOddBasis v h →
        (suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h k)))).card = e.a →
        CellCapGoal v h e.maxg) :
    GenumCaps.HasRelationCellCaps n caps :=
  fun v hv_pos hv_inj hce e he h hh hsupp => hcells e he v hv_pos hv_inj hce h hh hsupp

end LonelyRunner.FastGenumSound

