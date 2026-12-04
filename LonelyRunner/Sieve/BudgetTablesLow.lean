module

public import LonelyRunner.Sieve.BudgetTablesExt

@[expose] public section

/-!
# Lower-`k` T7 (`Budget.AllOK`) and Lemma R++ (`RppAllOK`) Budget Tables (`n = 6..14`, `k = 7..15`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24662550`), specifically `lean/LRC17/LonelyRunner/BudgetTables.lean`
and `lean/LRC17/LonelyRunner/RppBound.lean` / `Budget.lean`, extended across `n = 6..14`
(`k = 7..15`) and upgraded with Lemma R++ at resolution `M = 16`.

Reuses the fast pure-`ℕ` kernel decision checkers `allOKPassTableFast`, `rppPassTableFast`,
`allOKNatMaxCheck`, and `rppAllOKNatMaxCheck` proved sound in `LonelyRunner.Sieve.BudgetTablesExt`.

All proofs use standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`
and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesLow

open LonelyRunner.BudgetTablesExt

/-! ## §1  Kernel-Verified Budget & R++ Tables (`n = 6..14`, `M = 16`) -/

section VerifiedTables

/-! ### Tables for `n = 6` (`k = 7`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 6`): `(n, j, s, 8σ_max)`. -/
def tableA_6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 3, 0, 0), (6, 3, 1, 0), (6, 3, 2, 0), (6, 4, 0, 2), (6, 4, 1, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 6`). -/
def tableA_6_none : List (ℕ × ℕ × ℕ) :=
  [(6, 1, 0), (6, 1, 1), (6, 2, 0), (6, 2, 1), (6, 2, 2), (6, 3, 3), (6, 4, 2),
   (6, 4, 3), (6, 4, 4)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 6`): `(n, j, s, 8σ_max)`. -/
def tableB_6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 8), (6, 2, 1, 1), (6, 3, 0, 6), (6, 3, 1, 4),
   (6, 3, 2, 0), (6, 4, 0, 2), (6, 4, 1, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 6`). -/
def tableB_6_none : List (ℕ × ℕ × ℕ) :=
  [(6, 1, 1), (6, 2, 2), (6, 3, 3), (6, 4, 2), (6, 4, 3), (6, 4, 4)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 6`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 3, 0, 1), (6, 3, 1, 1), (6, 3, 2, 1), (6, 4, 0, 2), (6, 4, 1, 2),
   (6, 4, 2, 1)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 6`, `M = 16`). -/
def tableRppA_6_none : List (ℕ × ℕ × ℕ) :=
  [(6, 1, 0), (6, 1, 1), (6, 2, 0), (6, 2, 1), (6, 2, 2), (6, 3, 3), (6, 4, 3),
   (6, 4, 4)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 6`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 1, 0, 4), (6, 2, 0, 10), (6, 2, 1, 4), (6, 3, 0, 7), (6, 3, 1, 6),
   (6, 3, 2, 2), (6, 4, 0, 2), (6, 4, 1, 2), (6, 4, 2, 1)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 6`, `M = 16`). -/
def tableRppB_6_none : List (ℕ × ℕ × ℕ) :=
  [(6, 1, 1), (6, 2, 2), (6, 3, 3), (6, 4, 3), (6, 4, 4)]

set_option maxRecDepth 200000 in
theorem tableA_6_pass :
    ∀ e ∈ tableA_6, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_6 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_6_max :
    ∀ e ∈ tableA_6,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_6 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_6_none_fails :
    ∀ e ∈ tableA_6_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_6_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_6_pass :
    ∀ e ∈ tableB_6, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_6 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_6_max :
    ∀ e ∈ tableB_6,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_6 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_6_none_fails :
    ∀ e ∈ tableB_6_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_6_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_6_pass :
    ∀ e ∈ tableRppA_6, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_6 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_6_max :
    ∀ e ∈ tableRppA_6,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_6 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_6_none_fails :
    ∀ e ∈ tableRppA_6_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_6_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_6_pass :
    ∀ e ∈ tableRppB_6, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_6 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_6_max :
    ∀ e ∈ tableRppB_6,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_6 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_6_none_fails :
    ∀ e ∈ tableRppB_6_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_6_none ?_
  decide +kernel

/-! ### Tables for `n = 7` (`k = 8`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 7`): `(n, j, s, 8σ_max)`. -/
def tableA_7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 4, 0, 0), (7, 4, 1, 0), (7, 4, 2, 0), (7, 4, 3, 0), (7, 5, 0, 2),
   (7, 5, 1, 1), (7, 5, 2, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 7`). -/
def tableA_7_none : List (ℕ × ℕ × ℕ) :=
  [(7, 1, 0), (7, 1, 1), (7, 2, 0), (7, 2, 1), (7, 2, 2), (7, 3, 0), (7, 3, 1),
   (7, 3, 2), (7, 3, 3), (7, 4, 4), (7, 5, 3), (7, 5, 4), (7, 5, 5)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 7`): `(n, j, s, 8σ_max)`. -/
def tableB_7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 9), (7, 2, 1, 2), (7, 3, 0, 8), (7, 3, 1, 8),
   (7, 3, 2, 1), (7, 4, 0, 5), (7, 4, 1, 5), (7, 4, 2, 3), (7, 4, 3, 0),
   (7, 5, 0, 2), (7, 5, 1, 1), (7, 5, 2, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 7`). -/
def tableB_7_none : List (ℕ × ℕ × ℕ) :=
  [(7, 1, 1), (7, 2, 2), (7, 3, 3), (7, 4, 4), (7, 5, 3), (7, 5, 4), (7, 5, 5)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 7`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 4, 0, 1), (7, 4, 1, 1), (7, 4, 2, 1), (7, 4, 3, 1), (7, 5, 0, 2),
   (7, 5, 1, 2), (7, 5, 2, 1), (7, 5, 3, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 7`, `M = 16`). -/
def tableRppA_7_none : List (ℕ × ℕ × ℕ) :=
  [(7, 1, 0), (7, 1, 1), (7, 2, 0), (7, 2, 1), (7, 2, 2), (7, 3, 0), (7, 3, 1),
   (7, 3, 2), (7, 3, 3), (7, 4, 4), (7, 5, 4), (7, 5, 5)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 7`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 0, 5), (7, 2, 0, 12), (7, 2, 1, 5), (7, 3, 0, 9), (7, 3, 1, 9),
   (7, 3, 2, 4), (7, 4, 0, 7), (7, 4, 1, 7), (7, 4, 2, 5), (7, 4, 3, 1),
   (7, 5, 0, 2), (7, 5, 1, 2), (7, 5, 2, 1), (7, 5, 3, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 7`, `M = 16`). -/
def tableRppB_7_none : List (ℕ × ℕ × ℕ) :=
  [(7, 1, 1), (7, 2, 2), (7, 3, 3), (7, 4, 4), (7, 5, 4), (7, 5, 5)]

set_option maxRecDepth 200000 in
theorem tableA_7_pass :
    ∀ e ∈ tableA_7, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_7 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_7_max :
    ∀ e ∈ tableA_7,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_7 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_7_none_fails :
    ∀ e ∈ tableA_7_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_7_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_7_pass :
    ∀ e ∈ tableB_7, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_7 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_7_max :
    ∀ e ∈ tableB_7,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_7 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_7_none_fails :
    ∀ e ∈ tableB_7_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_7_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_7_pass :
    ∀ e ∈ tableRppA_7, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_7 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_7_max :
    ∀ e ∈ tableRppA_7,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_7 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_7_none_fails :
    ∀ e ∈ tableRppA_7_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_7_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_7_pass :
    ∀ e ∈ tableRppB_7, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_7 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_7_max :
    ∀ e ∈ tableRppB_7,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_7 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_7_none_fails :
    ∀ e ∈ tableRppB_7_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_7_none ?_
  decide +kernel

/-! ### Tables for `n = 8` (`k = 9`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 8`): `(n, j, s, 8σ_max)`. -/
def tableA_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 5, 0, 0), (8, 5, 1, 0), (8, 5, 2, 0), (8, 5, 3, 0), (8, 5, 4, 0),
   (8, 6, 0, 2), (8, 6, 1, 1), (8, 6, 2, 0), (8, 6, 3, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 8`). -/
def tableA_8_none : List (ℕ × ℕ × ℕ) :=
  [(8, 1, 0), (8, 1, 1), (8, 2, 0), (8, 2, 1), (8, 2, 2), (8, 3, 0), (8, 3, 1),
   (8, 3, 2), (8, 3, 3), (8, 4, 0), (8, 4, 1), (8, 4, 2), (8, 4, 3), (8, 4, 4),
   (8, 5, 5), (8, 6, 4), (8, 6, 5), (8, 6, 6)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 8`): `(n, j, s, 8σ_max)`. -/
def tableB_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 11), (8, 2, 1, 3), (8, 3, 0, 9), (8, 3, 1, 9),
   (8, 3, 2, 3), (8, 4, 0, 8), (8, 4, 1, 8), (8, 4, 2, 8), (8, 4, 3, 1),
   (8, 5, 0, 5), (8, 5, 1, 5), (8, 5, 2, 5), (8, 5, 3, 3), (8, 5, 4, 0),
   (8, 6, 0, 2), (8, 6, 1, 1), (8, 6, 2, 0), (8, 6, 3, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 8`). -/
def tableB_8_none : List (ℕ × ℕ × ℕ) :=
  [(8, 1, 1), (8, 2, 2), (8, 3, 3), (8, 4, 4), (8, 5, 5), (8, 6, 4), (8, 6, 5),
   (8, 6, 6)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 8`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 5, 0, 1), (8, 5, 1, 1), (8, 5, 2, 1), (8, 5, 3, 1), (8, 5, 4, 1),
   (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2), (8, 6, 3, 1), (8, 6, 4, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 8`, `M = 16`). -/
def tableRppA_8_none : List (ℕ × ℕ × ℕ) :=
  [(8, 1, 0), (8, 1, 1), (8, 2, 0), (8, 2, 1), (8, 2, 2), (8, 3, 0), (8, 3, 1),
   (8, 3, 2), (8, 3, 3), (8, 4, 0), (8, 4, 1), (8, 4, 2), (8, 4, 3), (8, 4, 4),
   (8, 5, 5), (8, 6, 5), (8, 6, 6)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 8`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 1, 0, 6), (8, 2, 0, 14), (8, 2, 1, 7), (8, 3, 0, 12), (8, 3, 1, 12),
   (8, 3, 2, 6), (8, 4, 0, 9), (8, 4, 1, 9), (8, 4, 2, 9), (8, 4, 3, 4),
   (8, 5, 0, 6), (8, 5, 1, 6), (8, 5, 2, 6), (8, 5, 3, 5), (8, 5, 4, 1),
   (8, 6, 0, 2), (8, 6, 1, 2), (8, 6, 2, 2), (8, 6, 3, 1), (8, 6, 4, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 8`, `M = 16`). -/
def tableRppB_8_none : List (ℕ × ℕ × ℕ) :=
  [(8, 1, 1), (8, 2, 2), (8, 3, 3), (8, 4, 4), (8, 5, 5), (8, 6, 5), (8, 6, 6)]

set_option maxRecDepth 200000 in
theorem tableA_8_pass :
    ∀ e ∈ tableA_8, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_8 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_8_max :
    ∀ e ∈ tableA_8,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_8 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_8_none_fails :
    ∀ e ∈ tableA_8_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_8_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_8_pass :
    ∀ e ∈ tableB_8, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_8 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_8_max :
    ∀ e ∈ tableB_8,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_8 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_8_none_fails :
    ∀ e ∈ tableB_8_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_8_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_8_pass :
    ∀ e ∈ tableRppA_8, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_8 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_8_max :
    ∀ e ∈ tableRppA_8,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_8 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_8_none_fails :
    ∀ e ∈ tableRppA_8_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_8_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_8_pass :
    ∀ e ∈ tableRppB_8, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_8 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_8_max :
    ∀ e ∈ tableRppB_8,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_8 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_8_none_fails :
    ∀ e ∈ tableRppB_8_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_8_none ?_
  decide +kernel

/-! ### Tables for `n = 9` (`k = 10`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 9`): `(n, j, s, 8σ_max)`. -/
def tableA_9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 6, 0, 0), (9, 6, 1, 0), (9, 6, 2, 0), (9, 6, 3, 0), (9, 6, 4, 0),
   (9, 6, 5, 0), (9, 7, 0, 2), (9, 7, 1, 1), (9, 7, 2, 1), (9, 7, 3, 0),
   (9, 7, 4, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 9`). -/
def tableA_9_none : List (ℕ × ℕ × ℕ) :=
  [(9, 1, 0), (9, 1, 1), (9, 2, 0), (9, 2, 1), (9, 2, 2), (9, 3, 0), (9, 3, 1),
   (9, 3, 2), (9, 3, 3), (9, 4, 0), (9, 4, 1), (9, 4, 2), (9, 4, 3), (9, 4, 4),
   (9, 5, 0), (9, 5, 1), (9, 5, 2), (9, 5, 3), (9, 5, 4), (9, 5, 5), (9, 6, 6),
   (9, 7, 5), (9, 7, 6), (9, 7, 7)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 9`): `(n, j, s, 8σ_max)`. -/
def tableB_9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 12), (9, 2, 1, 4), (9, 3, 0, 11), (9, 3, 1, 11),
   (9, 3, 2, 4), (9, 4, 0, 10), (9, 4, 1, 10), (9, 4, 2, 10), (9, 4, 3, 3),
   (9, 5, 0, 8), (9, 5, 1, 8), (9, 5, 2, 8), (9, 5, 3, 8), (9, 5, 4, 2),
   (9, 6, 0, 5), (9, 6, 1, 5), (9, 6, 2, 5), (9, 6, 3, 5), (9, 6, 4, 3),
   (9, 6, 5, 0), (9, 7, 0, 2), (9, 7, 1, 1), (9, 7, 2, 1), (9, 7, 3, 0),
   (9, 7, 4, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 9`). -/
def tableB_9_none : List (ℕ × ℕ × ℕ) :=
  [(9, 1, 1), (9, 2, 2), (9, 3, 3), (9, 4, 4), (9, 5, 5), (9, 6, 6), (9, 7, 5),
   (9, 7, 6), (9, 7, 7)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 9`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 6, 0, 1), (9, 6, 1, 1), (9, 6, 2, 1), (9, 6, 3, 1), (9, 6, 4, 1),
   (9, 6, 5, 1), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2), (9, 7, 3, 1),
   (9, 7, 4, 1), (9, 7, 5, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 9`, `M = 16`). -/
def tableRppA_9_none : List (ℕ × ℕ × ℕ) :=
  [(9, 1, 0), (9, 1, 1), (9, 2, 0), (9, 2, 1), (9, 2, 2), (9, 3, 0), (9, 3, 1),
   (9, 3, 2), (9, 3, 3), (9, 4, 0), (9, 4, 1), (9, 4, 2), (9, 4, 3), (9, 4, 4),
   (9, 5, 0), (9, 5, 1), (9, 5, 2), (9, 5, 3), (9, 5, 4), (9, 5, 5), (9, 6, 6),
   (9, 7, 6), (9, 7, 7)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 9`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(9, 1, 0, 7), (9, 2, 0, 16), (9, 2, 1, 8), (9, 3, 0, 14), (9, 3, 1, 14),
   (9, 3, 2, 8), (9, 4, 0, 12), (9, 4, 1, 12), (9, 4, 2, 12), (9, 4, 3, 6),
   (9, 5, 0, 9), (9, 5, 1, 9), (9, 5, 2, 9), (9, 5, 3, 9), (9, 5, 4, 4),
   (9, 6, 0, 6), (9, 6, 1, 6), (9, 6, 2, 6), (9, 6, 3, 6), (9, 6, 4, 5),
   (9, 6, 5, 1), (9, 7, 0, 2), (9, 7, 1, 2), (9, 7, 2, 2), (9, 7, 3, 1),
   (9, 7, 4, 1), (9, 7, 5, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 9`, `M = 16`). -/
def tableRppB_9_none : List (ℕ × ℕ × ℕ) :=
  [(9, 1, 1), (9, 2, 2), (9, 3, 3), (9, 4, 4), (9, 5, 5), (9, 6, 6), (9, 7, 6),
   (9, 7, 7)]

set_option maxRecDepth 200000 in
theorem tableA_9_pass :
    ∀ e ∈ tableA_9, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_9 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_9_max :
    ∀ e ∈ tableA_9,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_9 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_9_none_fails :
    ∀ e ∈ tableA_9_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_9_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_9_pass :
    ∀ e ∈ tableB_9, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_9 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_9_max :
    ∀ e ∈ tableB_9,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_9 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_9_none_fails :
    ∀ e ∈ tableB_9_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_9_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_9_pass :
    ∀ e ∈ tableRppA_9, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_9 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_9_max :
    ∀ e ∈ tableRppA_9,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_9 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_9_none_fails :
    ∀ e ∈ tableRppA_9_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_9_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_9_pass :
    ∀ e ∈ tableRppB_9, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_9 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_9_max :
    ∀ e ∈ tableRppB_9,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_9 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_9_none_fails :
    ∀ e ∈ tableRppB_9_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_9_none ?_
  decide +kernel

/-! ### Tables for `n = 10` (`k = 11`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 10`): `(n, j, s, 8σ_max)`. -/
def tableA_10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 0, 0), (10, 7, 1, 0), (10, 7, 2, 0), (10, 7, 3, 0), (10, 7, 4, 0),
   (10, 7, 5, 0), (10, 7, 6, 0), (10, 8, 0, 2), (10, 8, 1, 1), (10, 8, 2, 1),
   (10, 8, 3, 1), (10, 8, 4, 0), (10, 8, 5, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 10`). -/
def tableA_10_none : List (ℕ × ℕ × ℕ) :=
  [(10, 1, 0), (10, 1, 1), (10, 2, 0), (10, 2, 1), (10, 2, 2), (10, 3, 0), (10, 3, 1),
   (10, 3, 2), (10, 3, 3), (10, 4, 0), (10, 4, 1), (10, 4, 2), (10, 4, 3), (10, 4, 4),
   (10, 5, 0), (10, 5, 1), (10, 5, 2), (10, 5, 3), (10, 5, 4), (10, 5, 5), (10, 6, 0),
   (10, 6, 1), (10, 6, 2), (10, 6, 3), (10, 6, 4), (10, 6, 5), (10, 6, 6), (10, 7, 7),
   (10, 8, 6), (10, 8, 7), (10, 8, 8)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 10`): `(n, j, s, 8σ_max)`. -/
def tableB_10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 14), (10, 2, 1, 6), (10, 3, 0, 13), (10, 3, 1, 13),
   (10, 3, 2, 6), (10, 4, 0, 12), (10, 4, 1, 12), (10, 4, 2, 12), (10, 4, 3, 5),
   (10, 5, 0, 10), (10, 5, 1, 10), (10, 5, 2, 10), (10, 5, 3, 10), (10, 5, 4, 4),
   (10, 6, 0, 8), (10, 6, 1, 8), (10, 6, 2, 8), (10, 6, 3, 8), (10, 6, 4, 8),
   (10, 6, 5, 2), (10, 7, 0, 5), (10, 7, 1, 5), (10, 7, 2, 5), (10, 7, 3, 5),
   (10, 7, 4, 5), (10, 7, 5, 3), (10, 7, 6, 0), (10, 8, 0, 2), (10, 8, 1, 1),
   (10, 8, 2, 1), (10, 8, 3, 1), (10, 8, 4, 0), (10, 8, 5, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 10`). -/
def tableB_10_none : List (ℕ × ℕ × ℕ) :=
  [(10, 1, 1), (10, 2, 2), (10, 3, 3), (10, 4, 4), (10, 5, 5), (10, 6, 6), (10, 7, 7),
   (10, 8, 6), (10, 8, 7), (10, 8, 8)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 10`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 7, 0, 1), (10, 7, 1, 1), (10, 7, 2, 1), (10, 7, 3, 1), (10, 7, 4, 1),
   (10, 7, 5, 1), (10, 7, 6, 1), (10, 8, 0, 2), (10, 8, 1, 2), (10, 8, 2, 2),
   (10, 8, 3, 2), (10, 8, 4, 1), (10, 8, 5, 1), (10, 8, 6, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 10`, `M = 16`). -/
def tableRppA_10_none : List (ℕ × ℕ × ℕ) :=
  [(10, 1, 0), (10, 1, 1), (10, 2, 0), (10, 2, 1), (10, 2, 2), (10, 3, 0), (10, 3, 1),
   (10, 3, 2), (10, 3, 3), (10, 4, 0), (10, 4, 1), (10, 4, 2), (10, 4, 3), (10, 4, 4),
   (10, 5, 0), (10, 5, 1), (10, 5, 2), (10, 5, 3), (10, 5, 4), (10, 5, 5), (10, 6, 0),
   (10, 6, 1), (10, 6, 2), (10, 6, 3), (10, 6, 4), (10, 6, 5), (10, 6, 6), (10, 7, 7),
   (10, 8, 7), (10, 8, 8)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 10`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10, 1, 0, 8), (10, 2, 0, 18), (10, 2, 1, 10), (10, 3, 0, 17), (10, 3, 1, 17),
   (10, 3, 2, 10), (10, 4, 0, 15), (10, 4, 1, 15), (10, 4, 2, 15), (10, 4, 3, 9),
   (10, 5, 0, 12), (10, 5, 1, 12), (10, 5, 2, 12), (10, 5, 3, 12), (10, 5, 4, 7),
   (10, 6, 0, 9), (10, 6, 1, 9), (10, 6, 2, 9), (10, 6, 3, 9), (10, 6, 4, 9),
   (10, 6, 5, 4), (10, 7, 0, 6), (10, 7, 1, 6), (10, 7, 2, 6), (10, 7, 3, 6),
   (10, 7, 4, 6), (10, 7, 5, 5), (10, 7, 6, 1), (10, 8, 0, 2), (10, 8, 1, 2),
   (10, 8, 2, 2), (10, 8, 3, 2), (10, 8, 4, 1), (10, 8, 5, 1), (10, 8, 6, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 10`, `M = 16`). -/
def tableRppB_10_none : List (ℕ × ℕ × ℕ) :=
  [(10, 1, 1), (10, 2, 2), (10, 3, 3), (10, 4, 4), (10, 5, 5), (10, 6, 6), (10, 7, 7),
   (10, 8, 7), (10, 8, 8)]

set_option maxRecDepth 200000 in
theorem tableA_10_pass :
    ∀ e ∈ tableA_10, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_10 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_10_max :
    ∀ e ∈ tableA_10,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_10 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_10_none_fails :
    ∀ e ∈ tableA_10_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_10_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_10_pass :
    ∀ e ∈ tableB_10, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_10 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_10_max :
    ∀ e ∈ tableB_10,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_10 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_10_none_fails :
    ∀ e ∈ tableB_10_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_10_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_10_pass :
    ∀ e ∈ tableRppA_10, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_10 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_10_max :
    ∀ e ∈ tableRppA_10,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_10 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_10_none_fails :
    ∀ e ∈ tableRppA_10_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_10_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_10_pass :
    ∀ e ∈ tableRppB_10, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_10 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_10_max :
    ∀ e ∈ tableRppB_10,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_10 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_10_none_fails :
    ∀ e ∈ tableRppB_10_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_10_none ?_
  decide +kernel

/-! ### Tables for `n = 11` (`k = 12`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 11`): `(n, j, s, 8σ_max)`. -/
def tableA_11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 0), (11, 8, 1, 0), (11, 8, 2, 0), (11, 8, 3, 0), (11, 8, 4, 0),
   (11, 8, 5, 0), (11, 8, 6, 0), (11, 8, 7, 0), (11, 9, 0, 2), (11, 9, 1, 1),
   (11, 9, 2, 1), (11, 9, 3, 1), (11, 9, 4, 0), (11, 9, 5, 0), (11, 9, 6, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 11`). -/
def tableA_11_none : List (ℕ × ℕ × ℕ) :=
  [(11, 1, 0), (11, 1, 1), (11, 2, 0), (11, 2, 1), (11, 2, 2), (11, 3, 0), (11, 3, 1),
   (11, 3, 2), (11, 3, 3), (11, 4, 0), (11, 4, 1), (11, 4, 2), (11, 4, 3), (11, 4, 4),
   (11, 5, 0), (11, 5, 1), (11, 5, 2), (11, 5, 3), (11, 5, 4), (11, 5, 5), (11, 6, 0),
   (11, 6, 1), (11, 6, 2), (11, 6, 3), (11, 6, 4), (11, 6, 5), (11, 6, 6), (11, 7, 0),
   (11, 7, 1), (11, 7, 2), (11, 7, 3), (11, 7, 4), (11, 7, 5), (11, 7, 6), (11, 7, 7),
   (11, 8, 8), (11, 9, 7), (11, 9, 8), (11, 9, 9)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 11`): `(n, j, s, 8σ_max)`. -/
def tableB_11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 16), (11, 2, 1, 7), (11, 3, 0, 15), (11, 3, 1, 15),
   (11, 3, 2, 8), (11, 4, 0, 14), (11, 4, 1, 14), (11, 4, 2, 14), (11, 4, 3, 7),
   (11, 5, 0, 12), (11, 5, 1, 12), (11, 5, 2, 12), (11, 5, 3, 12), (11, 5, 4, 6),
   (11, 6, 0, 10), (11, 6, 1, 10), (11, 6, 2, 10), (11, 6, 3, 10), (11, 6, 4, 10),
   (11, 6, 5, 4), (11, 7, 0, 8), (11, 7, 1, 8), (11, 7, 2, 8), (11, 7, 3, 8),
   (11, 7, 4, 8), (11, 7, 5, 8), (11, 7, 6, 2), (11, 8, 0, 5), (11, 8, 1, 5),
   (11, 8, 2, 5), (11, 8, 3, 5), (11, 8, 4, 5), (11, 8, 5, 5), (11, 8, 6, 3),
   (11, 8, 7, 0), (11, 9, 0, 2), (11, 9, 1, 1), (11, 9, 2, 1), (11, 9, 3, 1),
   (11, 9, 4, 0), (11, 9, 5, 0), (11, 9, 6, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 11`). -/
def tableB_11_none : List (ℕ × ℕ × ℕ) :=
  [(11, 1, 1), (11, 2, 2), (11, 3, 3), (11, 4, 4), (11, 5, 5), (11, 6, 6), (11, 7, 7),
   (11, 8, 8), (11, 9, 7), (11, 9, 8), (11, 9, 9)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 11`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 8, 0, 1), (11, 8, 1, 1), (11, 8, 2, 1), (11, 8, 3, 1), (11, 8, 4, 1),
   (11, 8, 5, 1), (11, 8, 6, 1), (11, 8, 7, 1), (11, 9, 0, 2), (11, 9, 1, 2),
   (11, 9, 2, 2), (11, 9, 3, 2), (11, 9, 4, 1), (11, 9, 5, 1), (11, 9, 6, 0),
   (11, 9, 7, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 11`, `M = 16`). -/
def tableRppA_11_none : List (ℕ × ℕ × ℕ) :=
  [(11, 1, 0), (11, 1, 1), (11, 2, 0), (11, 2, 1), (11, 2, 2), (11, 3, 0), (11, 3, 1),
   (11, 3, 2), (11, 3, 3), (11, 4, 0), (11, 4, 1), (11, 4, 2), (11, 4, 3), (11, 4, 4),
   (11, 5, 0), (11, 5, 1), (11, 5, 2), (11, 5, 3), (11, 5, 4), (11, 5, 5), (11, 6, 0),
   (11, 6, 1), (11, 6, 2), (11, 6, 3), (11, 6, 4), (11, 6, 5), (11, 6, 6), (11, 7, 0),
   (11, 7, 1), (11, 7, 2), (11, 7, 3), (11, 7, 4), (11, 7, 5), (11, 7, 6), (11, 7, 7),
   (11, 8, 8), (11, 9, 8), (11, 9, 9)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 11`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_11 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 1, 0, 8), (11, 2, 0, 20), (11, 2, 1, 11), (11, 3, 0, 19), (11, 3, 1, 19),
   (11, 3, 2, 12), (11, 4, 0, 18), (11, 4, 1, 18), (11, 4, 2, 18), (11, 4, 3, 11),
   (11, 5, 0, 15), (11, 5, 1, 15), (11, 5, 2, 15), (11, 5, 3, 15), (11, 5, 4, 10),
   (11, 6, 0, 12), (11, 6, 1, 12), (11, 6, 2, 12), (11, 6, 3, 12), (11, 6, 4, 12),
   (11, 6, 5, 7), (11, 7, 0, 9), (11, 7, 1, 9), (11, 7, 2, 9), (11, 7, 3, 9),
   (11, 7, 4, 9), (11, 7, 5, 9), (11, 7, 6, 4), (11, 8, 0, 6), (11, 8, 1, 6),
   (11, 8, 2, 6), (11, 8, 3, 6), (11, 8, 4, 6), (11, 8, 5, 6), (11, 8, 6, 4),
   (11, 8, 7, 1), (11, 9, 0, 2), (11, 9, 1, 2), (11, 9, 2, 2), (11, 9, 3, 2),
   (11, 9, 4, 1), (11, 9, 5, 1), (11, 9, 6, 0), (11, 9, 7, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 11`, `M = 16`). -/
def tableRppB_11_none : List (ℕ × ℕ × ℕ) :=
  [(11, 1, 1), (11, 2, 2), (11, 3, 3), (11, 4, 4), (11, 5, 5), (11, 6, 6), (11, 7, 7),
   (11, 8, 8), (11, 9, 8), (11, 9, 9)]

set_option maxRecDepth 200000 in
theorem tableA_11_pass :
    ∀ e ∈ tableA_11, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_11 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_11_max :
    ∀ e ∈ tableA_11,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_11 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_11_none_fails :
    ∀ e ∈ tableA_11_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_11_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_11_pass :
    ∀ e ∈ tableB_11, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_11 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_11_max :
    ∀ e ∈ tableB_11,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_11 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_11_none_fails :
    ∀ e ∈ tableB_11_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_11_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_11_pass :
    ∀ e ∈ tableRppA_11, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_11 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_11_max :
    ∀ e ∈ tableRppA_11,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_11 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_11_none_fails :
    ∀ e ∈ tableRppA_11_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_11_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_11_pass :
    ∀ e ∈ tableRppB_11, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_11 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_11_max :
    ∀ e ∈ tableRppB_11,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_11 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_11_none_fails :
    ∀ e ∈ tableRppB_11_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_11_none ?_
  decide +kernel

/-! ### Tables for `n = 12` (`k = 13`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 12`): `(n, j, s, 8σ_max)`. -/
def tableA_12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 0), (12, 9, 1, 0), (12, 9, 2, 0), (12, 9, 3, 0), (12, 9, 4, 0),
   (12, 9, 5, 0), (12, 9, 6, 0), (12, 9, 7, 0), (12, 9, 8, 0), (12, 10, 0, 2),
   (12, 10, 1, 1), (12, 10, 2, 1), (12, 10, 3, 1), (12, 10, 4, 1), (12, 10, 5, 0),
   (12, 10, 6, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 12`). -/
def tableA_12_none : List (ℕ × ℕ × ℕ) :=
  [(12, 1, 0), (12, 1, 1), (12, 2, 0), (12, 2, 1), (12, 2, 2), (12, 3, 0), (12, 3, 1),
   (12, 3, 2), (12, 3, 3), (12, 4, 0), (12, 4, 1), (12, 4, 2), (12, 4, 3), (12, 4, 4),
   (12, 5, 0), (12, 5, 1), (12, 5, 2), (12, 5, 3), (12, 5, 4), (12, 5, 5), (12, 6, 0),
   (12, 6, 1), (12, 6, 2), (12, 6, 3), (12, 6, 4), (12, 6, 5), (12, 6, 6), (12, 7, 0),
   (12, 7, 1), (12, 7, 2), (12, 7, 3), (12, 7, 4), (12, 7, 5), (12, 7, 6), (12, 7, 7),
   (12, 8, 0), (12, 8, 1), (12, 8, 2), (12, 8, 3), (12, 8, 4), (12, 8, 5), (12, 8, 6),
   (12, 8, 7), (12, 8, 8), (12, 9, 9), (12, 10, 7), (12, 10, 8), (12, 10, 9), (12, 10, 10)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 12`): `(n, j, s, 8σ_max)`. -/
def tableB_12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 17), (12, 2, 1, 8), (12, 3, 0, 17), (12, 3, 1, 17),
   (12, 3, 2, 9), (12, 4, 0, 16), (12, 4, 1, 16), (12, 4, 2, 16), (12, 4, 3, 9),
   (12, 5, 0, 15), (12, 5, 1, 15), (12, 5, 2, 15), (12, 5, 3, 15), (12, 5, 4, 8),
   (12, 6, 0, 13), (12, 6, 1, 13), (12, 6, 2, 13), (12, 6, 3, 13), (12, 6, 4, 13),
   (12, 6, 5, 7), (12, 7, 0, 10), (12, 7, 1, 10), (12, 7, 2, 10), (12, 7, 3, 10),
   (12, 7, 4, 10), (12, 7, 5, 10), (12, 7, 6, 5), (12, 8, 0, 8), (12, 8, 1, 8),
   (12, 8, 2, 8), (12, 8, 3, 8), (12, 8, 4, 8), (12, 8, 5, 8), (12, 8, 6, 8),
   (12, 8, 7, 2), (12, 9, 0, 5), (12, 9, 1, 5), (12, 9, 2, 5), (12, 9, 3, 5),
   (12, 9, 4, 5), (12, 9, 5, 5), (12, 9, 6, 5), (12, 9, 7, 3), (12, 9, 8, 0),
   (12, 10, 0, 2), (12, 10, 1, 1), (12, 10, 2, 1), (12, 10, 3, 1), (12, 10, 4, 1),
   (12, 10, 5, 0), (12, 10, 6, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 12`). -/
def tableB_12_none : List (ℕ × ℕ × ℕ) :=
  [(12, 1, 1), (12, 2, 2), (12, 3, 3), (12, 4, 4), (12, 5, 5), (12, 6, 6), (12, 7, 7),
   (12, 8, 8), (12, 9, 9), (12, 10, 7), (12, 10, 8), (12, 10, 9), (12, 10, 10)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 12`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 9, 0, 1), (12, 9, 1, 1), (12, 9, 2, 1), (12, 9, 3, 1), (12, 9, 4, 1),
   (12, 9, 5, 1), (12, 9, 6, 1), (12, 9, 7, 1), (12, 9, 8, 1), (12, 10, 0, 2),
   (12, 10, 1, 2), (12, 10, 2, 2), (12, 10, 3, 2), (12, 10, 4, 1), (12, 10, 5, 1),
   (12, 10, 6, 1), (12, 10, 7, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 12`, `M = 16`). -/
def tableRppA_12_none : List (ℕ × ℕ × ℕ) :=
  [(12, 1, 0), (12, 1, 1), (12, 2, 0), (12, 2, 1), (12, 2, 2), (12, 3, 0), (12, 3, 1),
   (12, 3, 2), (12, 3, 3), (12, 4, 0), (12, 4, 1), (12, 4, 2), (12, 4, 3), (12, 4, 4),
   (12, 5, 0), (12, 5, 1), (12, 5, 2), (12, 5, 3), (12, 5, 4), (12, 5, 5), (12, 6, 0),
   (12, 6, 1), (12, 6, 2), (12, 6, 3), (12, 6, 4), (12, 6, 5), (12, 6, 6), (12, 7, 0),
   (12, 7, 1), (12, 7, 2), (12, 7, 3), (12, 7, 4), (12, 7, 5), (12, 7, 6), (12, 7, 7),
   (12, 8, 0), (12, 8, 1), (12, 8, 2), (12, 8, 3), (12, 8, 4), (12, 8, 5), (12, 8, 6),
   (12, 8, 7), (12, 8, 8), (12, 9, 9), (12, 10, 8), (12, 10, 9), (12, 10, 10)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 12`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(12, 1, 0, 9), (12, 2, 0, 22), (12, 2, 1, 13), (12, 3, 0, 22), (12, 3, 1, 22),
   (12, 3, 2, 14), (12, 4, 0, 20), (12, 4, 1, 20), (12, 4, 2, 20), (12, 4, 3, 14),
   (12, 5, 0, 18), (12, 5, 1, 18), (12, 5, 2, 18), (12, 5, 3, 18), (12, 5, 4, 12),
   (12, 6, 0, 15), (12, 6, 1, 15), (12, 6, 2, 15), (12, 6, 3, 15), (12, 6, 4, 15),
   (12, 6, 5, 10), (12, 7, 0, 12), (12, 7, 1, 12), (12, 7, 2, 12), (12, 7, 3, 12),
   (12, 7, 4, 12), (12, 7, 5, 12), (12, 7, 6, 7), (12, 8, 0, 9), (12, 8, 1, 9),
   (12, 8, 2, 9), (12, 8, 3, 9), (12, 8, 4, 9), (12, 8, 5, 9), (12, 8, 6, 9),
   (12, 8, 7, 4), (12, 9, 0, 6), (12, 9, 1, 6), (12, 9, 2, 6), (12, 9, 3, 6),
   (12, 9, 4, 6), (12, 9, 5, 6), (12, 9, 6, 6), (12, 9, 7, 4), (12, 9, 8, 1),
   (12, 10, 0, 2), (12, 10, 1, 2), (12, 10, 2, 2), (12, 10, 3, 2), (12, 10, 4, 1),
   (12, 10, 5, 1), (12, 10, 6, 1), (12, 10, 7, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 12`, `M = 16`). -/
def tableRppB_12_none : List (ℕ × ℕ × ℕ) :=
  [(12, 1, 1), (12, 2, 2), (12, 3, 3), (12, 4, 4), (12, 5, 5), (12, 6, 6), (12, 7, 7),
   (12, 8, 8), (12, 9, 9), (12, 10, 8), (12, 10, 9), (12, 10, 10)]

set_option maxRecDepth 200000 in
theorem tableA_12_pass :
    ∀ e ∈ tableA_12, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_12 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_12_max :
    ∀ e ∈ tableA_12,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_12 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_12_none_fails :
    ∀ e ∈ tableA_12_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_12_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_12_pass :
    ∀ e ∈ tableB_12, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_12 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_12_max :
    ∀ e ∈ tableB_12,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_12 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_12_none_fails :
    ∀ e ∈ tableB_12_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_12_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_12_pass :
    ∀ e ∈ tableRppA_12, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_12 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_12_max :
    ∀ e ∈ tableRppA_12,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_12 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_12_none_fails :
    ∀ e ∈ tableRppA_12_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_12_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_12_pass :
    ∀ e ∈ tableRppB_12, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_12 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_12_max :
    ∀ e ∈ tableRppB_12,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_12 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_12_none_fails :
    ∀ e ∈ tableRppB_12_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_12_none ?_
  decide +kernel

/-! ### Tables for `n = 13` (`k = 14`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 13`): `(n, j, s, 8σ_max)`. -/
def tableA_13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 0), (13, 10, 1, 0), (13, 10, 2, 0), (13, 10, 3, 0), (13, 10, 4, 0),
   (13, 10, 5, 0), (13, 10, 6, 0), (13, 10, 7, 0), (13, 10, 8, 0), (13, 10, 9, 0),
   (13, 11, 0, 2), (13, 11, 1, 1), (13, 11, 2, 1), (13, 11, 3, 1), (13, 11, 4, 1),
   (13, 11, 5, 1), (13, 11, 6, 0), (13, 11, 7, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 13`). -/
def tableA_13_none : List (ℕ × ℕ × ℕ) :=
  [(13, 1, 0), (13, 1, 1), (13, 2, 0), (13, 2, 1), (13, 2, 2), (13, 3, 0), (13, 3, 1),
   (13, 3, 2), (13, 3, 3), (13, 4, 0), (13, 4, 1), (13, 4, 2), (13, 4, 3), (13, 4, 4),
   (13, 5, 0), (13, 5, 1), (13, 5, 2), (13, 5, 3), (13, 5, 4), (13, 5, 5), (13, 6, 0),
   (13, 6, 1), (13, 6, 2), (13, 6, 3), (13, 6, 4), (13, 6, 5), (13, 6, 6), (13, 7, 0),
   (13, 7, 1), (13, 7, 2), (13, 7, 3), (13, 7, 4), (13, 7, 5), (13, 7, 6), (13, 7, 7),
   (13, 8, 0), (13, 8, 1), (13, 8, 2), (13, 8, 3), (13, 8, 4), (13, 8, 5), (13, 8, 6),
   (13, 8, 7), (13, 8, 8), (13, 9, 0), (13, 9, 1), (13, 9, 2), (13, 9, 3), (13, 9, 4),
   (13, 9, 5), (13, 9, 6), (13, 9, 7), (13, 9, 8), (13, 9, 9), (13, 10, 10), (13, 11, 8),
   (13, 11, 9), (13, 11, 10), (13, 11, 11)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 13`): `(n, j, s, 8σ_max)`. -/
def tableB_13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 18), (13, 2, 1, 9), (13, 3, 0, 19), (13, 3, 1, 19),
   (13, 3, 2, 10), (13, 4, 0, 18), (13, 4, 1, 18), (13, 4, 2, 18), (13, 4, 3, 11),
   (13, 5, 0, 17), (13, 5, 1, 17), (13, 5, 2, 17), (13, 5, 3, 17), (13, 5, 4, 10),
   (13, 6, 0, 15), (13, 6, 1, 15), (13, 6, 2, 15), (13, 6, 3, 15), (13, 6, 4, 15),
   (13, 6, 5, 9), (13, 7, 0, 13), (13, 7, 1, 13), (13, 7, 2, 13), (13, 7, 3, 13),
   (13, 7, 4, 13), (13, 7, 5, 13), (13, 7, 6, 7), (13, 8, 0, 10), (13, 8, 1, 10),
   (13, 8, 2, 10), (13, 8, 3, 10), (13, 8, 4, 10), (13, 8, 5, 10), (13, 8, 6, 10),
   (13, 8, 7, 5), (13, 9, 0, 8), (13, 9, 1, 8), (13, 9, 2, 8), (13, 9, 3, 8),
   (13, 9, 4, 8), (13, 9, 5, 8), (13, 9, 6, 8), (13, 9, 7, 8), (13, 9, 8, 2),
   (13, 10, 0, 5), (13, 10, 1, 5), (13, 10, 2, 5), (13, 10, 3, 5), (13, 10, 4, 5),
   (13, 10, 5, 5), (13, 10, 6, 5), (13, 10, 7, 5), (13, 10, 8, 3), (13, 10, 9, 0),
   (13, 11, 0, 2), (13, 11, 1, 1), (13, 11, 2, 1), (13, 11, 3, 1), (13, 11, 4, 1),
   (13, 11, 5, 1), (13, 11, 6, 0), (13, 11, 7, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 13`). -/
def tableB_13_none : List (ℕ × ℕ × ℕ) :=
  [(13, 1, 1), (13, 2, 2), (13, 3, 3), (13, 4, 4), (13, 5, 5), (13, 6, 6), (13, 7, 7),
   (13, 8, 8), (13, 9, 9), (13, 10, 10), (13, 11, 8), (13, 11, 9), (13, 11, 10), (13, 11, 11)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 13`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 10, 0, 1), (13, 10, 1, 1), (13, 10, 2, 1), (13, 10, 3, 1), (13, 10, 4, 1),
   (13, 10, 5, 1), (13, 10, 6, 1), (13, 10, 7, 1), (13, 10, 8, 1), (13, 10, 9, 1),
   (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 1),
   (13, 11, 5, 1), (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 13`, `M = 16`). -/
def tableRppA_13_none : List (ℕ × ℕ × ℕ) :=
  [(13, 1, 0), (13, 1, 1), (13, 2, 0), (13, 2, 1), (13, 2, 2), (13, 3, 0), (13, 3, 1),
   (13, 3, 2), (13, 3, 3), (13, 4, 0), (13, 4, 1), (13, 4, 2), (13, 4, 3), (13, 4, 4),
   (13, 5, 0), (13, 5, 1), (13, 5, 2), (13, 5, 3), (13, 5, 4), (13, 5, 5), (13, 6, 0),
   (13, 6, 1), (13, 6, 2), (13, 6, 3), (13, 6, 4), (13, 6, 5), (13, 6, 6), (13, 7, 0),
   (13, 7, 1), (13, 7, 2), (13, 7, 3), (13, 7, 4), (13, 7, 5), (13, 7, 6), (13, 7, 7),
   (13, 8, 0), (13, 8, 1), (13, 8, 2), (13, 8, 3), (13, 8, 4), (13, 8, 5), (13, 8, 6),
   (13, 8, 7), (13, 8, 8), (13, 9, 0), (13, 9, 1), (13, 9, 2), (13, 9, 3), (13, 9, 4),
   (13, 9, 5), (13, 9, 6), (13, 9, 7), (13, 9, 8), (13, 9, 9), (13, 10, 10), (13, 11, 9),
   (13, 11, 10), (13, 11, 11)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 13`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13, 1, 0, 10), (13, 2, 0, 24), (13, 2, 1, 14), (13, 3, 0, 24), (13, 3, 1, 24),
   (13, 3, 2, 16), (13, 4, 0, 23), (13, 4, 1, 23), (13, 4, 2, 23), (13, 4, 3, 16),
   (13, 5, 0, 21), (13, 5, 1, 21), (13, 5, 2, 21), (13, 5, 3, 21), (13, 5, 4, 15),
   (13, 6, 0, 18), (13, 6, 1, 18), (13, 6, 2, 18), (13, 6, 3, 18), (13, 6, 4, 18),
   (13, 6, 5, 13), (13, 7, 0, 15), (13, 7, 1, 15), (13, 7, 2, 15), (13, 7, 3, 15),
   (13, 7, 4, 15), (13, 7, 5, 15), (13, 7, 6, 10), (13, 8, 0, 12), (13, 8, 1, 12),
   (13, 8, 2, 12), (13, 8, 3, 12), (13, 8, 4, 12), (13, 8, 5, 12), (13, 8, 6, 12),
   (13, 8, 7, 7), (13, 9, 0, 9), (13, 9, 1, 9), (13, 9, 2, 9), (13, 9, 3, 9),
   (13, 9, 4, 9), (13, 9, 5, 9), (13, 9, 6, 9), (13, 9, 7, 9), (13, 9, 8, 4),
   (13, 10, 0, 6), (13, 10, 1, 6), (13, 10, 2, 6), (13, 10, 3, 6), (13, 10, 4, 6),
   (13, 10, 5, 6), (13, 10, 6, 6), (13, 10, 7, 6), (13, 10, 8, 4), (13, 10, 9, 1),
   (13, 11, 0, 2), (13, 11, 1, 2), (13, 11, 2, 2), (13, 11, 3, 2), (13, 11, 4, 1),
   (13, 11, 5, 1), (13, 11, 6, 1), (13, 11, 7, 1), (13, 11, 8, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 13`, `M = 16`). -/
def tableRppB_13_none : List (ℕ × ℕ × ℕ) :=
  [(13, 1, 1), (13, 2, 2), (13, 3, 3), (13, 4, 4), (13, 5, 5), (13, 6, 6), (13, 7, 7),
   (13, 8, 8), (13, 9, 9), (13, 10, 10), (13, 11, 9), (13, 11, 10), (13, 11, 11)]

set_option maxRecDepth 200000 in
theorem tableA_13_pass :
    ∀ e ∈ tableA_13, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_13 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_13_max :
    ∀ e ∈ tableA_13,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_13 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_13_none_fails :
    ∀ e ∈ tableA_13_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_13_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_13_pass :
    ∀ e ∈ tableB_13, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_13 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_13_max :
    ∀ e ∈ tableB_13,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_13 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_13_none_fails :
    ∀ e ∈ tableB_13_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_13_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_13_pass :
    ∀ e ∈ tableRppA_13, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_13 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_13_max :
    ∀ e ∈ tableRppA_13,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_13 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_13_none_fails :
    ∀ e ∈ tableRppA_13_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_13_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_13_pass :
    ∀ e ∈ tableRppB_13, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_13 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_13_max :
    ∀ e ∈ tableRppB_13,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_13 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_13_none_fails :
    ∀ e ∈ tableRppB_13_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_13_none ?_
  decide +kernel

/-! ### Tables for `n = 14` (`k = 15`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 14`): `(n, j, s, 8σ_max)`. -/
def tableA_14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 0), (14, 11, 1, 0), (14, 11, 2, 0), (14, 11, 3, 0), (14, 11, 4, 0),
   (14, 11, 5, 0), (14, 11, 6, 0), (14, 11, 7, 0), (14, 11, 8, 0), (14, 11, 9, 0),
   (14, 11, 10, 0), (14, 12, 0, 2), (14, 12, 1, 1), (14, 12, 2, 1), (14, 12, 3, 1),
   (14, 12, 4, 1), (14, 12, 5, 1), (14, 12, 6, 0), (14, 12, 7, 0), (14, 12, 8, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 14`). -/
def tableA_14_none : List (ℕ × ℕ × ℕ) :=
  [(14, 1, 0), (14, 1, 1), (14, 2, 0), (14, 2, 1), (14, 2, 2), (14, 3, 0), (14, 3, 1),
   (14, 3, 2), (14, 3, 3), (14, 4, 0), (14, 4, 1), (14, 4, 2), (14, 4, 3), (14, 4, 4),
   (14, 5, 0), (14, 5, 1), (14, 5, 2), (14, 5, 3), (14, 5, 4), (14, 5, 5), (14, 6, 0),
   (14, 6, 1), (14, 6, 2), (14, 6, 3), (14, 6, 4), (14, 6, 5), (14, 6, 6), (14, 7, 0),
   (14, 7, 1), (14, 7, 2), (14, 7, 3), (14, 7, 4), (14, 7, 5), (14, 7, 6), (14, 7, 7),
   (14, 8, 0), (14, 8, 1), (14, 8, 2), (14, 8, 3), (14, 8, 4), (14, 8, 5), (14, 8, 6),
   (14, 8, 7), (14, 8, 8), (14, 9, 0), (14, 9, 1), (14, 9, 2), (14, 9, 3), (14, 9, 4),
   (14, 9, 5), (14, 9, 6), (14, 9, 7), (14, 9, 8), (14, 9, 9), (14, 10, 0), (14, 10, 1),
   (14, 10, 2), (14, 10, 3), (14, 10, 4), (14, 10, 5), (14, 10, 6), (14, 10, 7), (14, 10, 8),
   (14, 10, 9), (14, 10, 10), (14, 11, 11), (14, 12, 9), (14, 12, 10), (14, 12, 11), (14, 12, 12)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 14`): `(n, j, s, 8σ_max)`. -/
def tableB_14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 20), (14, 2, 1, 10), (14, 3, 0, 21), (14, 3, 1, 21),
   (14, 3, 2, 12), (14, 4, 0, 20), (14, 4, 1, 20), (14, 4, 2, 20), (14, 4, 3, 13),
   (14, 5, 0, 20), (14, 5, 1, 20), (14, 5, 2, 20), (14, 5, 3, 20), (14, 5, 4, 12),
   (14, 6, 0, 18), (14, 6, 1, 18), (14, 6, 2, 18), (14, 6, 3, 18), (14, 6, 4, 18),
   (14, 6, 5, 12), (14, 7, 0, 16), (14, 7, 1, 16), (14, 7, 2, 16), (14, 7, 3, 16),
   (14, 7, 4, 16), (14, 7, 5, 16), (14, 7, 6, 10), (14, 8, 0, 13), (14, 8, 1, 13),
   (14, 8, 2, 13), (14, 8, 3, 13), (14, 8, 4, 13), (14, 8, 5, 13), (14, 8, 6, 13),
   (14, 8, 7, 8), (14, 9, 0, 10), (14, 9, 1, 10), (14, 9, 2, 10), (14, 9, 3, 10),
   (14, 9, 4, 10), (14, 9, 5, 10), (14, 9, 6, 10), (14, 9, 7, 10), (14, 9, 8, 5),
   (14, 10, 0, 8), (14, 10, 1, 8), (14, 10, 2, 8), (14, 10, 3, 8), (14, 10, 4, 8),
   (14, 10, 5, 8), (14, 10, 6, 8), (14, 10, 7, 8), (14, 10, 8, 8), (14, 10, 9, 2),
   (14, 11, 0, 5), (14, 11, 1, 5), (14, 11, 2, 5), (14, 11, 3, 5), (14, 11, 4, 5),
   (14, 11, 5, 5), (14, 11, 6, 5), (14, 11, 7, 5), (14, 11, 8, 5), (14, 11, 9, 3),
   (14, 11, 10, 0), (14, 12, 0, 2), (14, 12, 1, 1), (14, 12, 2, 1), (14, 12, 3, 1),
   (14, 12, 4, 1), (14, 12, 5, 1), (14, 12, 6, 0), (14, 12, 7, 0), (14, 12, 8, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 14`). -/
def tableB_14_none : List (ℕ × ℕ × ℕ) :=
  [(14, 1, 1), (14, 2, 2), (14, 3, 3), (14, 4, 4), (14, 5, 5), (14, 6, 6), (14, 7, 7),
   (14, 8, 8), (14, 9, 9), (14, 10, 10), (14, 11, 11), (14, 12, 9), (14, 12, 10), (14, 12, 11),
   (14, 12, 12)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 14`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 11, 0, 1), (14, 11, 1, 1), (14, 11, 2, 1), (14, 11, 3, 1), (14, 11, 4, 1),
   (14, 11, 5, 1), (14, 11, 6, 1), (14, 11, 7, 1), (14, 11, 8, 1), (14, 11, 9, 1),
   (14, 11, 10, 1), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2), (14, 12, 3, 2),
   (14, 12, 4, 2), (14, 12, 5, 1), (14, 12, 6, 1), (14, 12, 7, 1), (14, 12, 8, 1),
   (14, 12, 9, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 14`, `M = 16`). -/
def tableRppA_14_none : List (ℕ × ℕ × ℕ) :=
  [(14, 1, 0), (14, 1, 1), (14, 2, 0), (14, 2, 1), (14, 2, 2), (14, 3, 0), (14, 3, 1),
   (14, 3, 2), (14, 3, 3), (14, 4, 0), (14, 4, 1), (14, 4, 2), (14, 4, 3), (14, 4, 4),
   (14, 5, 0), (14, 5, 1), (14, 5, 2), (14, 5, 3), (14, 5, 4), (14, 5, 5), (14, 6, 0),
   (14, 6, 1), (14, 6, 2), (14, 6, 3), (14, 6, 4), (14, 6, 5), (14, 6, 6), (14, 7, 0),
   (14, 7, 1), (14, 7, 2), (14, 7, 3), (14, 7, 4), (14, 7, 5), (14, 7, 6), (14, 7, 7),
   (14, 8, 0), (14, 8, 1), (14, 8, 2), (14, 8, 3), (14, 8, 4), (14, 8, 5), (14, 8, 6),
   (14, 8, 7), (14, 8, 8), (14, 9, 0), (14, 9, 1), (14, 9, 2), (14, 9, 3), (14, 9, 4),
   (14, 9, 5), (14, 9, 6), (14, 9, 7), (14, 9, 8), (14, 9, 9), (14, 10, 0), (14, 10, 1),
   (14, 10, 2), (14, 10, 3), (14, 10, 4), (14, 10, 5), (14, 10, 6), (14, 10, 7), (14, 10, 8),
   (14, 10, 9), (14, 10, 10), (14, 11, 11), (14, 12, 10), (14, 12, 11), (14, 12, 12)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 14`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 1, 0, 11), (14, 2, 0, 24), (14, 2, 1, 15), (14, 3, 0, 24), (14, 3, 1, 24),
   (14, 3, 2, 18), (14, 4, 0, 24), (14, 4, 1, 24), (14, 4, 2, 24), (14, 4, 3, 18),
   (14, 5, 0, 24), (14, 5, 1, 24), (14, 5, 2, 24), (14, 5, 3, 24), (14, 5, 4, 17),
   (14, 6, 0, 21), (14, 6, 1, 21), (14, 6, 2, 21), (14, 6, 3, 21), (14, 6, 4, 21),
   (14, 6, 5, 16), (14, 7, 0, 19), (14, 7, 1, 19), (14, 7, 2, 19), (14, 7, 3, 19),
   (14, 7, 4, 19), (14, 7, 5, 19), (14, 7, 6, 13), (14, 8, 0, 16), (14, 8, 1, 16),
   (14, 8, 2, 16), (14, 8, 3, 16), (14, 8, 4, 16), (14, 8, 5, 16), (14, 8, 6, 16),
   (14, 8, 7, 11), (14, 9, 0, 12), (14, 9, 1, 12), (14, 9, 2, 12), (14, 9, 3, 12),
   (14, 9, 4, 12), (14, 9, 5, 12), (14, 9, 6, 12), (14, 9, 7, 12), (14, 9, 8, 8),
   (14, 10, 0, 9), (14, 10, 1, 9), (14, 10, 2, 9), (14, 10, 3, 9), (14, 10, 4, 9),
   (14, 10, 5, 9), (14, 10, 6, 9), (14, 10, 7, 9), (14, 10, 8, 9), (14, 10, 9, 4),
   (14, 11, 0, 6), (14, 11, 1, 6), (14, 11, 2, 6), (14, 11, 3, 6), (14, 11, 4, 6),
   (14, 11, 5, 6), (14, 11, 6, 6), (14, 11, 7, 6), (14, 11, 8, 6), (14, 11, 9, 4),
   (14, 11, 10, 1), (14, 12, 0, 2), (14, 12, 1, 2), (14, 12, 2, 2), (14, 12, 3, 2),
   (14, 12, 4, 2), (14, 12, 5, 1), (14, 12, 6, 1), (14, 12, 7, 1), (14, 12, 8, 1),
   (14, 12, 9, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 14`, `M = 16`). -/
def tableRppB_14_none : List (ℕ × ℕ × ℕ) :=
  [(14, 1, 1), (14, 2, 2), (14, 3, 3), (14, 4, 4), (14, 5, 5), (14, 6, 6), (14, 7, 7),
   (14, 8, 8), (14, 9, 9), (14, 10, 10), (14, 11, 11), (14, 12, 10), (14, 12, 11), (14, 12, 12)]

set_option maxRecDepth 200000 in
theorem tableA_14_pass :
    ∀ e ∈ tableA_14, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_14 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_14_max :
    ∀ e ∈ tableA_14,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_14 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_14_none_fails :
    ∀ e ∈ tableA_14_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_14_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_14_pass :
    ∀ e ∈ tableB_14, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_14 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_14_max :
    ∀ e ∈ tableB_14,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_14 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_14_none_fails :
    ∀ e ∈ tableB_14_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_14_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_14_pass :
    ∀ e ∈ tableRppA_14, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_14 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_14_max :
    ∀ e ∈ tableRppA_14,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_14 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_14_none_fails :
    ∀ e ∈ tableRppA_14_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_14_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_14_pass :
    ∀ e ∈ tableRppB_14, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_14 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_14_max :
    ∀ e ∈ tableRppB_14,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_14 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_14_none_fails :
    ∀ e ∈ tableRppB_14_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_14_none ?_
  decide +kernel

end VerifiedTables

/-! ## §2  Combined Lower-`k` Tables (`n = 6..14`, `M = 16`) -/

section CombinedTables

def tableA_low : List (ℕ × ℕ × ℕ × ℕ) :=
  tableA_6 ++ tableA_7 ++ tableA_8 ++ tableA_9 ++ tableA_10 ++
    tableA_11 ++ tableA_12 ++ tableA_13 ++ tableA_14

def tableB_low : List (ℕ × ℕ × ℕ × ℕ) :=
  tableB_6 ++ tableB_7 ++ tableB_8 ++ tableB_9 ++ tableB_10 ++
    tableB_11 ++ tableB_12 ++ tableB_13 ++ tableB_14

def tableRppA_low : List (ℕ × ℕ × ℕ × ℕ) :=
  tableRppA_6 ++ tableRppA_7 ++ tableRppA_8 ++ tableRppA_9 ++ tableRppA_10 ++
    tableRppA_11 ++ tableRppA_12 ++ tableRppA_13 ++ tableRppA_14

def tableRppB_low : List (ℕ × ℕ × ℕ × ℕ) :=
  tableRppB_6 ++ tableRppB_7 ++ tableRppB_8 ++ tableRppB_9 ++ tableRppB_10 ++
    tableRppB_11 ++ tableRppB_12 ++ tableRppB_13 ++ tableRppB_14

theorem tableA_low_pass :
    ∀ e ∈ tableA_low, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [tableA_low, List.mem_append] at he
  rcases he with ((((((((h6 | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14)
  · exact tableA_6_pass e h6
  · exact tableA_7_pass e h7
  · exact tableA_8_pass e h8
  · exact tableA_9_pass e h9
  · exact tableA_10_pass e h10
  · exact tableA_11_pass e h11
  · exact tableA_12_pass e h12
  · exact tableA_13_pass e h13
  · exact tableA_14_pass e h14

theorem tableB_low_pass :
    ∀ e ∈ tableB_low, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [tableB_low, List.mem_append] at he
  rcases he with ((((((((h6 | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14)
  · exact tableB_6_pass e h6
  · exact tableB_7_pass e h7
  · exact tableB_8_pass e h8
  · exact tableB_9_pass e h9
  · exact tableB_10_pass e h10
  · exact tableB_11_pass e h11
  · exact tableB_12_pass e h12
  · exact tableB_13_pass e h13
  · exact tableB_14_pass e h14

theorem tableRppA_low_pass :
    ∀ e ∈ tableRppA_low, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  intro e he
  simp only [tableRppA_low, List.mem_append] at he
  rcases he with ((((((((h6 | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14)
  · exact tableRppA_6_pass e h6
  · exact tableRppA_7_pass e h7
  · exact tableRppA_8_pass e h8
  · exact tableRppA_9_pass e h9
  · exact tableRppA_10_pass e h10
  · exact tableRppA_11_pass e h11
  · exact tableRppA_12_pass e h12
  · exact tableRppA_13_pass e h13
  · exact tableRppA_14_pass e h14

theorem tableRppB_low_pass :
    ∀ e ∈ tableRppB_low, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  intro e he
  simp only [tableRppB_low, List.mem_append] at he
  rcases he with ((((((((h6 | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14)
  · exact tableRppB_6_pass e h6
  · exact tableRppB_7_pass e h7
  · exact tableRppB_8_pass e h8
  · exact tableRppB_9_pass e h9
  · exact tableRppB_10_pass e h10
  · exact tableRppB_11_pass e h11
  · exact tableRppB_12_pass e h12
  · exact tableRppB_13_pass e h13
  · exact tableRppB_14_pass e h14

end CombinedTables

/-! ## §2  Targeted Lemma R++ (`M = 64`, `ρmin = 2`, `s = 0`) Upgrade Table (`n = 6..14`) -/

section RppM64UpgradesLow

/-- Targeted `M = 64` (`ρmin = 2`, `s = 0`) upgrade tuples across `n = 6..14`. -/
def tableRppB_M64_low_upgrades : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 3, 0, 10), (8, 5, 0, 7), (9, 3, 0, 15), (11, 2, 0, 21), (11, 3, 0, 20),
   (12, 2, 0, 23), (13, 6, 0, 19), (13, 7, 0, 16), (14, 6, 0, 22)]

set_option maxRecDepth 200000 in
theorem tableRppB_M64_low_upgrades_pass :
    ∀ e ∈ tableRppB_M64_low_upgrades, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 := by
  refine rppPassTableFast_sound 2 64 (by norm_num) tableRppB_M64_low_upgrades ?_
  decide +kernel

end RppM64UpgradesLow

/-! ## §3  Targeted Lemma R++ (`M = 128`, `ρmin = 2`, `s = 0`) Upgrade Table (`n = 6..14`) -/

section RppM128UpgradesLow

/-- Targeted `M = 128` (`ρmin = 2`, `s = 0`) upgrade tuples across `n = 6..14`. -/
def tableRppB_M128_low_upgrades : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 4, 0, 10), (10, 2, 0, 19), (12, 4, 0, 21), (12, 6, 0, 16), (13, 2, 0, 25)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem tableRppB_M128_low_upgrades_pass :
    ∀ e ∈ tableRppB_M128_low_upgrades, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 := by
  refine rppPassTableFast_sound 2 128 (by norm_num) tableRppB_M128_low_upgrades ?_
  decide +kernel

end RppM128UpgradesLow

end LonelyRunner.BudgetTablesLow
