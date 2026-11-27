module

public meta import FastSieve
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-!
# Soundness of FastSieve capacity pruning (`capOK`)

Relaxation of cut 1: at a node with `rem` speeds left, prune if
`|U| > rem · max_v c_v`. This is implied by the `rem`-largest-sum cut used in
`tools/solver` (that sum is `≤ rem · max`).
-/

namespace LonelyRunner

theorem capMax_of_mem {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ capMax l
  | y :: ys, h => by
    simp only [capMax]
    rcases List.mem_cons.mp h with rfl | hys
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (capMax_of_mem hys) (Nat.le_max_right _ _)

theorem le_sum_of_mem {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ l.sum
  | y :: ys, h => by
    simp [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hys
    · omega
    · exact Nat.le_trans (le_sum_of_mem hys) (Nat.le_add_left _ _)

theorem sum_map_add (f g : ℕ → ℕ) : ∀ ws : List ℕ,
    (ws.map fun w => f w + g w).sum = (ws.map f).sum + (ws.map g).sum
  | [] => rfl
  | w :: ws => by
    simp [sum_map_add f g ws, Nat.add_assoc, Nat.add_left_comm]

theorem sum_map_zero : ∀ l : List ℕ, (l.map fun _ => (0 : ℕ)).sum = 0
  | [] => rfl
  | _ :: xs => by simp [sum_map_zero xs]

theorem capInsertDesc_perm (c : ℕ) : ∀ xs : List ℕ, (capInsertDesc c xs).Perm (c :: xs)
  | [] => by simp [capInsertDesc]
  | x :: xs => by
    simp only [capInsertDesc]
    split_ifs
    · exact .refl _
    · exact ((capInsertDesc_perm c xs).cons x).trans (List.Perm.swap x c xs).symm

theorem capCollectFrom_perm (half : ℕ) (uncov forb : BitSet4) (masks : Array BitSet4) :
    ∀ v n : ℕ,
      (capCollectFrom half uncov forb masks v n).Perm
        ((List.range n).filterMap fun i =>
          if forb.test (v + i) = true then none
          else some ((masks[v + i]?.getD BitSet4.zero).countAndLt uncov half))
  | v, 0 => by simp [capCollectFrom]
  | v, n + 1 => by
    rw [capCollectFrom, List.range_succ_eq_map, List.filterMap_cons]
    have ih := capCollectFrom_perm half uncov forb masks (v + 1) n
    have hshift :
        ((List.range n).map (· + 1)).filterMap
            (fun i =>
              if forb.test (v + i) = true then none
              else some ((masks[v + i]?.getD BitSet4.zero).countAndLt uncov half)) =
          (List.range n).filterMap fun i =>
            if forb.test (v + 1 + i) = true then none
            else some ((masks[v + 1 + i]?.getD BitSet4.zero).countAndLt uncov half) := by
      simp [List.filterMap_map]
      congr 1
      ext i
      simp [Nat.add_left_comm, Nat.add_comm]
    by_cases hf : forb.test v = true
    · simpa [hf, hshift] using ih
    · simpa [hf, hshift] using (capInsertDesc_perm _ _).trans (ih.cons _)

theorem capOf_mem_collect {half : ℕ} {uncov forb : BitSet4} {masks : Array BitSet4} {w : ℕ}
    (h1 : 1 ≤ w) (hle : w ≤ half) (hforb : forb.test w = false) :
    (masks[w]?.getD BitSet4.zero).countAndLt uncov half ∈
      capCollectFrom half uncov forb masks 1 half := by
  have hp := capCollectFrom_perm half uncov forb masks 1 half
  refine hp.mem_iff.mpr ?_
  refine List.mem_filterMap.mpr ⟨w - 1, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · have : 1 + (w - 1) = w := Nat.add_sub_cancel' h1
    simp [hforb, this]

theorem countLt_le_list_sum (uncov : BitSet4) :
    ∀ (half : ℕ) (ws : List ℕ) (masks : Array BitSet4),
      (∀ t < half, uncov.test t = true →
        ∃ w ∈ ws, (masks[w]?.getD BitSet4.zero).test t = true) →
      uncov.countLt half ≤
        (ws.map fun w => (masks[w]?.getD BitSet4.zero).countAndLt uncov half).sum
  | 0, ws, masks, _ => by simp [BitSet4.countLt]
  | n + 1, ws, masks, h => by
    have ih := countLt_le_list_sum uncov n ws masks
      (fun t ht => h t (Nat.lt_succ_of_lt ht))
    let f (w : ℕ) :=
      if (masks[w]?.getD BitSet4.zero).test n && uncov.test n then 1 else 0
    let g (w : ℕ) := (masks[w]?.getD BitSet4.zero).countAndLt uncov n
    have hmap :
        (ws.map fun w => (masks[w]?.getD BitSet4.zero).countAndLt uncov (n + 1)).sum =
          (ws.map f).sum + (ws.map g).sum := by
      have : (ws.map fun w => (masks[w]?.getD BitSet4.zero).countAndLt uncov (n + 1)) =
          ws.map fun w => f w + g w := by
        simp [f, g, BitSet4.countAndLt]
      rw [this, sum_map_add f g ws]
    by_cases hu : uncov.test n = true
    · obtain ⟨w0, hw0, hmask⟩ := h n (Nat.lt_succ_self _) hu
      have hf1 : f w0 = 1 := by simp [f, hmask, hu]
      have hpos : 1 ≤ (ws.map f).sum :=
        hf1 ▸ le_sum_of_mem (List.mem_map_of_mem hw0)
      simp only [BitSet4.countLt, hu, hmap, g]
      exact Nat.add_le_add hpos ih
    · simp only [BitSet4.countLt, hu, hmap, g]
      have hf0 : ws.map f = ws.map fun _ => 0 :=
        List.map_congr_left fun w _ => by simp [f, hu]
      rw [hf0, sum_map_zero]
      simp [ih]

theorem list_sum_le_length_mul_capMax (f : ℕ → ℕ) :
    ∀ ws : List ℕ, (ws.map f).sum ≤ ws.length * capMax (ws.map f)
  | [] => by simp
  | w :: ws => by
    simp [capMax, List.sum_cons]
    have ih := list_sum_le_length_mul_capMax f ws
    have hfw : f w ≤ max (f w) (capMax (ws.map f)) := Nat.le_max_left _ _
    have hrest : capMax (ws.map f) ≤ max (f w) (capMax (ws.map f)) := Nat.le_max_right _ _
    have hsum : (ws.map f).sum ≤ ws.length * max (f w) (capMax (ws.map f)) :=
      Nat.le_trans ih (Nat.mul_le_mul_left _ hrest)
    calc
      f w + (ws.map f).sum
          ≤ max (f w) (capMax (ws.map f)) +
              ws.length * max (f w) (capMax (ws.map f)) :=
            Nat.add_le_add hfw hsum
      _ = (ws.length + 1) * max (f w) (capMax (ws.map f)) := by
            rw [Nat.add_comm, ← Nat.succ_mul]

theorem capMax_map_le_of_mem {half : ℕ} {uncov forb : BitSet4} {masks : Array BitSet4}
    {ws : List ℕ}
    (hS : ∀ w ∈ ws, 1 ≤ w ∧ w ≤ half ∧ forb.test w = false) :
    capMax (ws.map fun w => (masks[w]?.getD BitSet4.zero).countAndLt uncov half) ≤
      capMax (capCollectFrom half uncov forb masks 1 half) := by
  induction ws with
  | nil => simp [capMax]
  | cons w ws ih =>
    simp only [List.map, capMax]
    have hw := hS w (List.mem_cons.mpr (Or.inl rfl))
    have hmem :=
      capOf_mem_collect (uncov := uncov) (masks := masks) hw.1 hw.2.1 hw.2.2
    have hle := capMax_of_mem hmem
    have ih' := ih (fun x hx => hS x (List.mem_cons_of_mem _ hx))
    exact Nat.max_le.mpr ⟨hle, ih'⟩

theorem length_range_filter_ge {n k : ℕ} (hk : k ≤ n) :
    ((List.range n).filter fun i => k ≤ i).length = n - k := by
  induction n with
  | zero =>
    cases k <;> simp at hk ⊢
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter]
    by_cases hkn : k ≤ n
    · have : k ≤ n + 1 := Nat.le_succ_of_le hkn
      simp [hkn, ih hkn]
      omega
    · have hk' : k = n + 1 := by omega
      subst hk'
      have hempty : (List.range n).filter (fun i => n + 1 ≤ i) = [] := by
        refine List.filter_eq_nil_iff.mpr ?_
        intro i hi
        simp only [decide_eq_true_eq]
        have hi' : i < n := List.mem_range.mp hi
        omega
      simp [Nat.not_le.mpr (Nat.lt_succ_self n), hempty]

/-- Cut 1 (relaxation) is sound: an allowed covering of length `≤ rem` forces `capOK`. -/
theorem capOK_of_cover {half rem : ℕ} {full covered forb : BitSet4} {masks : Array BitSet4}
    (ws : List ℕ)
    (hlen : ws.length ≤ rem)
    (hS : ∀ w ∈ ws, 1 ≤ w ∧ w ≤ half ∧ forb.test w = false)
    (hcover : ∀ t < half, (full.andNot covered).test t = true →
      ∃ w ∈ ws, (masks[w]?.getD BitSet4.zero).test t = true) :
    capOK half rem full covered forb masks = true := by
  simp only [capOK, decide_eq_true_eq]
  set uncov := full.andNot covered
  let capOf (w : ℕ) := (masks[w]?.getD BitSet4.zero).countAndLt uncov half
  have hneed : uncov.countLt half ≤ (ws.map capOf).sum :=
    countLt_le_list_sum uncov half ws masks hcover
  have hsum : (ws.map capOf).sum ≤ ws.length * capMax (ws.map capOf) :=
    list_sum_le_length_mul_capMax capOf ws
  have hmx := capMax_map_le_of_mem (uncov := uncov) (forb := forb) (masks := masks) hS
  have hmul : ws.length * capMax (ws.map capOf) ≤
      rem * capMax (capCollectFrom half uncov forb masks 1 half) :=
    Nat.mul_le_mul hlen hmx
  exact Nat.le_trans hneed (Nat.le_trans hsum hmul)

end LonelyRunner
