module

public import LonelyRunner.Sieve.RppWSlice
public import LonelyRunner.Sieve.BudgetTablesW16
public import LonelyRunner.Sieve.BudgetTablesW17
public import LonelyRunner.Sieve.BudgetTablesW18
public import LonelyRunner.Sieve.BudgetTablesW19
public import LonelyRunner.Sieve.BudgetTablesW20

@[expose] public section

/-!
# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 16..20`, `Q = 256`, `ρmin = 2`, `M = 2048`)

Re-exports per-`n` modules `BudgetTablesW16..20` (`lr-wbounds rpp-w` at `Q = 256`, `M = 2048`,
verified via dyadic coarse-to-fine `rppPassTableFastWQD`) and provides the combined
`rppWSliceTables` table and `rppAllOKWQ_of_lookup` theorem.
-/

namespace LonelyRunner.BudgetTablesW

open LonelyRunner.RppWSlice

def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) :=
  LonelyRunner.BudgetTablesW16.rppWSliceTables ++
  LonelyRunner.BudgetTablesW17.rppWSliceTables ++
  LonelyRunner.BudgetTablesW18.rppWSliceTables ++
  LonelyRunner.BudgetTablesW19.rppWSliceTables ++
  LonelyRunner.BudgetTablesW20.rppWSliceTables

theorem rppAllOKWQ_table_sound :
    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,
      RppAllOKWQ 256 2 e.1 e.2.1 e.2.2.1 e.2.2.2 2048 entry.2.1 := by
  intro entry hentry e he
  simp only [rppWSliceTables, List.mem_append] at hentry
  rcases hentry with (((h16 | h17) | h18) | h19) | h20
  · exact LonelyRunner.BudgetTablesW16.rppAllOKWQ_table_sound entry h16 e he
  · exact LonelyRunner.BudgetTablesW17.rppAllOKWQ_table_sound entry h17 e he
  · exact LonelyRunner.BudgetTablesW18.rppAllOKWQ_table_sound entry h18 e he
  · exact LonelyRunner.BudgetTablesW19.rppAllOKWQ_table_sound entry h19 e he
  · exact LonelyRunner.BudgetTablesW20.rppAllOKWQ_table_sound entry h20 e he

def lookupRppWShift (n j s : ℕ) (W_hi : ℚ) : Option ℕ :=
  match rppWSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_hi) with
  | none => none
  | some entry =>
    match entry.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with
    | none => none
    | some e => some e.2.2.2

theorem rppAllOKWQ_of_lookup {n j s a : ℕ} {W_hi : ℚ}
    (h : lookupRppWShift n j s W_hi = some a) :
    RppAllOKWQ 256 2 n j s a 2048 W_hi := by
  unfold lookupRppWShift at h
  cases hfind1 : rppWSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_hi) with
  | none => rw [hfind1] at h; dsimp only at h; cases h
  | some entry =>
    rw [hfind1] at h
    dsimp only at h
    have hentry_mem : entry ∈ rppWSliceTables := List.mem_of_find?_eq_some hfind1
    have hentry_pred := List.find?_some hfind1
    simp only [Bool.and_eq_true, beq_iff_eq] at hentry_pred
    cases hfind2 : entry.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with
    | none => rw [hfind2] at h; dsimp only at h; cases h
    | some e =>
      rw [hfind2] at h
      dsimp only at h
      simp only [Option.some.injEq] at h
      have he_mem : e ∈ entry.2.2 := List.mem_of_find?_eq_some hfind2
      have he_pred := List.find?_some hfind2
      simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
      have hok := rppAllOKWQ_table_sound entry hentry_mem e he_mem
      rw [← hentry_pred.2, ← he_pred.1.1, ← he_pred.1.2, ← he_pred.2, ← h]
      exact hok

theorem rppAllOKWQ_s0_of_lookup {n j a : ℕ} {W_hi : ℚ}
    (h : lookupRppWShift n j 0 W_hi = some a) :
    RppAllOKWQ 256 2 n j 0 a 2048 W_hi :=
  rppAllOKWQ_of_lookup h

end LonelyRunner.BudgetTablesW
