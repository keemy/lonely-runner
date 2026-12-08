module

public import LonelyRunner.Sieve.CompositeTightLow
public import LonelyRunner.Sieve.CompositeTightRUP

@[expose] public section

/-!
# Sharp Exact-Minimal-`Q₀` Pure-Kernel `k = 15` (`K = 14, N = 15`) Tight-Orbit Closure

Closes `HypTightH 14 Q` and `hasLR_tightLift14_ge901` unconditionally at the **exact minimal
threshold `Q₀ = 901`** (both `d = 3` and `d = 5` are satisfiable at `Q₀ = 900`) via
`d(d - 1) = 20×` symmetry reduction + static `Trie8` pure-kernel RUP verification
(zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

* `d = 3`: `diagLift_14_3_ge901` (`CompositeTightLow.lean`, exact min `Q₀ = 901`).
* `d = 5`: `diagLift_14_5_ge901` (exact min `Q₀ = 901`, 113 used boxes,
  484 active RUP steps, 6487 hints).
* Full closure: `hypTightH_14_ge901` and `hasLR_tightLift14_ge901`.
-/

namespace LonelyRunner.CompositeTight

private theorem factor_15 {p : ℕ} (hp : p.Prime) (hp15 : p ∣ 15) :
    (p = 3 ∧ (15 : ℕ).factorization p = 1) ∨ (p = 5 ∧ (15 : ℕ).factorization p = 1) := by
  have h15 : 3 ^ 1 * 5 ^ 1 = 15 := by decide
  have hp_mul : p ∣ 3 ^ 1 * 5 ^ 1 := h15.symm ▸ hp15
  rcases hp.dvd_mul.mp hp_mul with h1 | h2
  · have hEq : p = 3 := (Nat.prime_three.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h1) |>.symm
    subst hEq
    left
    refine ⟨rfl, ?_⟩
    have h0 : (5 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h15, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_three.factorization_self, h0]
  · have hEq : p = 5 := ((by decide : Nat.Prime 5).dvd_iff_eq hp.ne_one).mp
      (hp.dvd_of_dvd_pow h2) |>.symm
    subst hEq
    right
    refine ⟨rfl, ?_⟩
    have h0 : (3 : ℕ).factorization 5 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h15, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [(by decide : Nat.Prime 5).factorization_self, h0]

def db_K14_d5_901_t0 : Trie8 RUPClause := .node none (.node none .empty (.node (some [86,82,54,84,100,80,52,96,72,90,58,50,92]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [51,53]) .empty (.node (some [70,58,92,106,96,104,84,80,94,102,68,50,108]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [113,115]) .empty (.node (some [50,58,71,96,86,62,84,60]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,101,111,121,135]) .empty (.node (some [50,64,56,94,52,102,84,98,82,54,88,80]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,36,42,58,72,88,94,124,130]) .empty (.node (some [86,102,106,56,52,54,58]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [70,53,96,94,104,82,106,88]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,70,98,76,106,74,78,54,56,62,80]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,80,70,52,98,72,74,76]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t1 : Trie8 RUPClause := .node (some [80,82,84,86,88]) (.node none .empty (.node (some [100,92,79,54,82,84,88,90,72,86,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [55,59]) .empty (.node (some [70,58,102,104,84,88,92,86,106,96,108,60]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [121,127]) .empty (.node (some [70,94,98,106,82,104,108,88,62,58,80,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,18,22,36,40,54,68]) .empty (.node (some [11,50,98,64,56,32,86,52,62,84,90,68,76,108,78,74,102,72,54,66]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [10,30,46,50,66,86,106,126,132]) .empty (.node (some [88,94,54,52,98,102,80,82,84]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [70,50,88,82,54,100,104,96,78]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [50,58,56,100,52,106,80,68,70,76,98,78,92]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [138,46,78,82,50,64,70,62,88,54,134]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t2 : Trie8 RUPClause := .node (some [1,7]) (.node none .empty (.node (some [100,92,54,84,96,94,82,80,58,78,72,88]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [63,69]) .empty (.node (some [32,86,102,54,50,56,58,106,82,66,62,84,90,96,78,74,68,98,88,104,76]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [131,133]) .empty (.node (some [50,58,104,84,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,18,58,62,76,80,94,108]) .empty (.node (some [50,36,106,86,88,84,32,96,38,108,92,52,94,82,54,64,68,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [18,36,54,62,72,80,90,108,126]) .empty (.node (some [60,66,90,106,108,52,80,82,104,84,100,96,98,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [78,100,82,106,70,96,94,61]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [50,78,100,70,52,68,62,76,80,54,98,92,58]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [88,74,56,92,52,98,96,54,106,84,70]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t3 : Trie8 RUPClause := .node (some [11,13]) (.node none .empty (.node (some [59,66,102,88,108,84,70,90,68,72,54,80,78,100,86,106,62,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [73,75]) .empty (.node (some [41,50,102,106,34,86,88,84,96,32,108,36]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [135,139]) .empty (.node (some [50,58,63,106,96,82,86,102,108,104,70,80,88]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,16,52,60,78,86,94,102]) .empty (.node (some [50,64,56,88,106,60,52,80,54,86,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [14,38,52,60,76,84,90,108,122]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,80,52,98,84,70,76,56,50,72]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [124,39,58,98,60,92,104,64,126,102,74,70,56,80,122,82,68]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [86,102,84,82,58,100,52,68,90,62,76,66,72,54,64,74]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t4 : Trie8 RUPClause := .node (some [15,19]) (.node none .empty (.node (some [50,36,58,100,92,74,54,94,88,120,32,68,66]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [81,87]) .empty (.node (some [50,58,32,88,86,104,62,106,56,108,96,74,84,102,82,66]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,27]) .empty (.node (some [40,32,52,58,66,64,38]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,38,44,50,82,98,104,136]) .empty (.node (some [88,60,95,104,54,56,62,106]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,16,46,54,62,70,88,126,134]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [81,78,100,98,70,74,72,92]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [130,32,58,100,98,88,56,86,94,36]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,102,84,58,82,104,94,98,54,56,86,62,88,68,66,52,96,64]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t5 : Trie8 RUPClause := .node (some [23,29]) (.node none .empty (.node (some [105,100,52,58,82,86,80,78,96,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [91,93]) .empty (.node (some [62,66,92,80,106,104,84,108,96,58,102,50]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,55]) .empty (.node (some [50,58,100,88,64,102,86,94,52,70,82,98,104,96,80,90]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,32,44,56,86,98,100,130]) .empty (.node (some [50,64,52,88,82,86,92,94,106,54,96,108,102,72,90,104,56,99]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,20,34,48,64,78,82,108,112,126]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [74,88,56,98,92,106,80,72]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [35,100,92,98,56,70,86,80,108,52,74,60,88,90,68,50,10,72]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,86,58,56,88,98,78,76,54,72,82,52,74]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t6 : Trie8 RUPClause := .node (some [33,35]) (.node none .empty (.node (some [100,92,56,96,50,80,94,82,70,58,84,72,88]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [95,99]) .empty (.node (some [50,58,96,102,84,106,88,86,104,66,108]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,79]) .empty (.node (some [36,70,102,106,88,84,66,60,54,92,90,82,56,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,28,30,56,68,84,96,112,124]) .empty (.node (some [111,91,121,81,82,71,101,66,61,76,96,131,124,68,88,104,136,78,126,62,74,86,122,134,84,128,98,58,94,106]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,20,36,50,66,72,96,102,126,132]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [89,70,52,100,98,72,74,78,80,56,54,92]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,76,108,98,80,70,64,82,68,60,52,56,86,74,88,72,50,102,104,66]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [107,58,84,54,92,72,80,78,76]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t7 : Trie8 RUPClause := .node (some [41,47]) (.node none .empty (.node (some [10,62,70,108,104,100,58,90,68,84,50,74,88,72,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [103,109]) .empty (.node (some [121,30,100,104,64,50,90,84,70,88,66,56,34,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,107]) .empty (.node (some [50,33,54,58,86,62,74,68,82,106,66,102,94,64,108,98,88,84,72,90,56]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [16,32,42,58,68,84,100,126,136]) .empty (.node (some [128,86,98,56,102,74,39,58,84,54,68,66,52,64]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [116,111,101,91,81,82,71,121,66,61,76,96,131,124,68,88,104,136,78,114,126,62,74,86,122,134,84,128,98,112,58,94,106]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,62,56,78,70,76,72,80,88,54,98]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,66,70,80,98,68,52,107,72,64,74,76,60]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [65,58,92,80,84,54,78,96,72]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t8 : Trie8 RUPClause := .node none (.node none .empty (.node (some [100,92,84,54,96,82,86,80,90,58,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [51,55]) .empty (.node (some [72,70,102,106,98,108,96,80,58,84]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [113,117]) .empty (.node (some [50,58,70,84,106,102,96,92,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,101,111,121,137]) .empty (.node (some [50,64,56,87,98,54,52,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,38,46,54,76,84,92,122,130]) .empty (.node (some [86,102,56,100,52,98,96,64,60,58,104,90,108,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [75,94,98,102,60,84,104,96,108]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,68,98,76,74,50,62]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [34,100,92,82,86,80,88,98,54,104,58,50,72,64,70,68,108,10,102,66,56,74,60]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t9 : Trie8 RUPClause := .node (some [90,92,94,96,98]) (.node none .empty (.node (some [59,100,92,84,82,54,86,96,88,94,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [57,59]) .empty (.node (some [50,58,70,106,84,96,102,92,104,108]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [121,129]) .empty (.node (some [50,58,87,96,108,104,84,100,106,70,94,98]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,12,28,34,40,56,62]) .empty (.node (some [35,40,64,54,68,52]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [10,30,48,50,68,88,108,128,136]) .empty (.node (some [55]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [61,50,100,96,98,78,74]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,98,70,80,106,78,56,50,76,52,58]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [131,86,98,82,50,94,54,78,70,34,64,62,88,92,84,58]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t10 : Trie8 RUPClause := .node (some [1,9]) (.node none .empty (.node (some [88,100,92,84,82,80,54,96,94,58,72]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [65,67]) .empty (.node (some [48,50,88,104,108,36,56,84,96,30]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [131,135]) .empty (.node (some [50,58,87,96,108,100,94,84,102,106,70,98]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,12,52,68,74,80,96,102]) .empty (.node (some [120,50,82,86,56,64,104,52,94,38,88,92,108,96,102,62,106,54,84,32,68]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [14,38,52,66,76,80,90,104,128]) .empty (.node (some [60,100,108,96,82,84,98,106,94,104,90,52,66]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [78,70,102,52,100,108,98,74,96,84,72]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,80,98,70,78,76]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [105,70,58,52,84,98,72,96]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t11 : Trie8 RUPClause := .node (some [11,15]) (.node none .empty (.node (some [105,100,80,84,54,72,90,88,78,86,94,92,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [73,77]) .empty (.node (some [50,58,32,106,84,86,102,96,68,64,88,66,31,108]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [137,139]) .empty (.node (some [72,70,102,88,106,82,50,90,108,86,80,56,104,62,52,92,98]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,14,58,60,72,84,96,108]) .empty (.node (some [64,66,56,52,102,84,80,106,98]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [12,34,56,60,78,82,90,104,126]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [57,100,84,88,126,70,72,86,74,98,78,82]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [34,100,92,82,80,58,70,96,74,60,52,126,88,104,56,124,68]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [37,100,92,84,108,98,86,58,102,52,54,56]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t12 : Trie8 RUPClause := .node (some [17,19]) (.node none .empty (.node (some [120,50,58,100,92,94,104,52,54,82,96,80,86,88,74,85,102,68,66,122]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [81,89]) .empty (.node (some [50,58,121,84,108,82,96,78,86,62,74,66,52,106,32,30,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,29]) .empty (.node (some [122,94,98,82,70,104,50,54,32,30,66,38,52,64,58]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,36,48,50,84,96,108,132]) .empty (.node (some [86,102,52,106,82,56,94,60,68]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,14,44,56,68,70,82,124,136]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,54,98,63,70,50,78,80,52]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,56,80,88,96,76,86,70,58,98,52,108,82,54,104,68,72,64,74,60,102,66]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,58,84,82,98,86,88,66,68,54,102,56,52,62,64,74,76,72]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t13 : Trie8 RUPClause := .node (some [25,27]) (.node none .empty (.node (some [100,92,54,96,94,90]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [91,95]) .empty (.node (some [50,58,102,32,86,106,84,96,108,104,66,88,74]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,57]) .empty (.node (some [50,58,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,34,48,52,82,96,100,130]) .empty (.node (some [61,82,56,92,104,54,106,94,80]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,16,24,78,86,94,102,110,128,136]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [72,88,92,70,80,56,82,54,74,78,50,100,62,104]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [138,136,70,68,82,129,80,72,64,56]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,50,86,98,82,54,74,76,78,52]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t14 : Trie8 RUPClause := .node (some [33,37]) (.node none .empty (.node (some [100,92,96,50,82,80,56,94,58,52,90]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [97,99]) .empty (.node (some [50,58,102,66,106,96,108,84,104,86]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,85]) .empty (.node (some [70,94,92,108,106,82,58,104,90,102,86,98,50]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,26,32,52,68,88,94,114,120]) .empty (.node (some [91,96,92,88,36,102,94,86,78,106,81,82,71,101,66,61,76,121,68,104,62,74,84,98,58,46,54,38]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,20,38,50,68,76,98,106,128,136]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,98,70,77]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [136,132,50,98,82,52,92,104,86,108,35]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,88,98,80,78,58,76,82,84,74,72,62,54]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t15 : Trie8 RUPClause := .node (some [41,49]) (.node none .empty (.node (some [32,58,106,100,84,80,64,74,90,68]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [105,107]) .empty (.node (some [10,50,106,104,64,66,90,30,84,70,86]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,109]) .empty (.node (some [86,74,50,53,104,106,98,76,58,92,90,108,102,94,72,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,34,42,50,78,86,94,120,138]) .empty (.node (some [38,76,52,92,90,72,54,36,84,122,64,68]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [86,102,60,94,108,96,78,84,72]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,98,107,70,76,80,72,84,86,78,54]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [35,50,82,106,98,88,76,80,66,54,52,60,68,58]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [105,100,82,78,96,52,86,70,94]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t16 : Trie8 RUPClause := .node none (.node none .empty (.node (some [100,92,82,96,84,50,73]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [51,57]) .empty (.node (some [61,84,98,92,102,70,78,104,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [113,119]) .empty (.node (some [86,102,106,96,58,104,60,84,62,94,108]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,101,111,121,139]) .empty (.node (some [50,94,82,70,100,56,106,98,96,86,64]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,32,44,56,74,86,98,128,130]) .empty (.node (some [71,86,102,58,100,52,68,90,62,66,54,64,108,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [78,88,92,54,104,96,70,80]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [38,62,84,100,108,90,60,76,86,52]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,56,98,104,82,50,68,58,80,102,54,72,88,70,108,74,76]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t17 : Trie8 RUPClause := .node (some [100,102,104,106,108]) (.node none .empty (.node (some [88,58,92,104,84,70,78,86,54,74,72,96,100,82]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [61,63]) .empty (.node (some [49,10,106,82,86,66,122,50,30,126,102,62]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [123,125]) .empty (.node (some [38,76,66,52,104,84,90,108,80,60]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,14,26,38,40,52,64]) .empty (.node (some [128,126,108,50,82,52,68,96,78,34,10,88,30,86,106,66,122,102,62]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [10,30,42,50,62,82,102,122,134]) .empty (.node (some [94,102,52]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [138,136,85,50,58,104,94,102,92,34]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [70,100,102,50,76,108,52,98,78,80,58,69]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [130,100,92,84,98,54,37,56,86]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t18 : Trie8 RUPClause := .node (some [3,5]) (.node none .empty (.node (some [100,92,56,88,96,84,54,79,50,72]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [65,69]) .empty (.node (some [50,58,82,88,76,96,108,95,92,104,84,102,66,78,106,86,68,62,72,74,64]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [131,137]) .empty (.node (some [10,30,86,70,106,66,50,90,108,88,68]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,14,54,66,78,80,92,104]) .empty (.node (some [88,50,92,94,39,56,108,96,104,84,86,52,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [16,32,58,64,74,80,90,106,122]) .empty (.node (some [100,82,90,52,106,84,104,98,94,108,96,66]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [72,94,56,98,106,80,82,70]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [62,76,80,100,70,52,98,72,50,92,74]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [76,70,92,88,84,54,68,64,98,56,58,100,82,52,86,72]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t19 : Trie8 RUPClause := .node (some [11,17]) (.node none .empty (.node (some [100,92,54,84,94,86,80,78,96,88,90]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [73,79]) .empty (.node (some [50,58,121,86,96,74,88,32,104,66,56,106,30,62,82,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [0]) .empty (.node (some [50,58,70,86,104,106,82,52,80,95,108,88,56,102,62]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,18,56,60,74,88,92,106]) .empty (.node (some [50,64,56,88,52,80,102,106,54,84,86]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [18,36,54,60,72,88,90,106,124]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [72,78,56,100,98,70,74,126,50,92,86,84,88,82]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [130,126,100,98,86,56,74,60,32,88]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [47,138,102,36,58,84,98,68,66,54]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t20 : Trie8 RUPClause := .node (some [21,23]) (.node none .empty (.node (some [100,92,58,54,88,94,70,74,50,66,72,80,68,60,64,104,82,85,96,86,90,76]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [83,85]) .empty (.node (some [30,94,92,86,108,52,41,82,106,54]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,35]) .empty (.node (some [50,58,122,86,52,54,94,70,68,102,30,82,98,104,66,64,100,88]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,30,48,56,88,96,104,136]) .empty (.node (some [65,86,102,106,52,54,56,104,82]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,16,44,52,60,78,86,122,130]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [72,74,80,64,58,82,106,122,54,128,100,50,78]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [38,94,52,98,92,80,108,56,86,126,100,74,60,35,88]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [136,32,84,100,58,62,88,104,68,36,54,66,134]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t21 : Trie8 RUPClause := .node (some [25,29]) (.node none .empty (.node (some [50,58,82,100,86,52,96,94,71,80]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [91,97]) .empty (.node (some [58,62,102,80,106,84,96,104,66,108,50]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,59]) .empty (.node (some [86,102,52,94,58,65,108,98]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,32,48,54,80,96,102,138]) .empty (.node (some [50,86,52,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,18,22,36,88,92,106,110,124,138]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [127,50,56,70,82,78,88,68,80,102,90,74,104,62,58]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [128,10,100,82,70,54,50,108,68,88,90,72,64]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,86,54,82,72,98,52,88,78,76,74]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t22 : Trie8 RUPClause := .node (some [33,39]) (.node none .empty (.node (some [100,92,56,58,84,72,88,71,86,52,50]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [101,103]) .empty (.node (some [50,58,102,66,96,106,84,108,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,87]) .empty (.node (some [70,53,82,106,98,94,80,92,108,58,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,22,34,54,66,86,98,118,120]) .empty (.node (some [120,32,104,58,62,88,46,102,84,66,36,54,48]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,20,32,50,62,74,92,104,122,134]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,88,76,107,78,80,62,84,70,86,54]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [131,50,58,85,104,80,82,98,102,92,52,54,86,108]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [78,100,92,54,80,88,98,74,72,76,84,82]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t23 : Trie8 RUPClause := .node (some [43,45]) (.node none .empty (.node (some [50,58,10,100,108,90,70,86,68,62,80,74,64,84,66,88,72,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [105,109]) .empty (.node (some [100,104,102,106,34,56,90,68,66,50,84,80,64,88,30,86,98]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,101,115]) .empty (.node (some [50,58,56,32,108,64,52,66,88,106,86,92,78,102,62,74,82,98,84,68,76,104,90]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,32,46,50,74,88,92,120,134]) .empty (.node (some [86,102,56,106,84,58,54,98,66,52,64,68,88,61,62]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [70,53,96,88,74,92,106,104]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [78,72,98,92,54,80,70,76,56,62,100]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [136,50,58,104,92,68,80,82,66,98,54,34]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,56,84,96,86,80,82,54,62,58,90,72,94]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t24 : Trie8 RUPClause := .node none (.node none .empty (.node (some [100,92,54,50,94,80,86,52,96,82,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [51,59]) .empty (.node (some [32,58,106,102,60,86,74,64,90,80]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [115,117]) .empty (.node (some [50,58,104,86,102,106,64,84,60,62,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [18,36,54,72,90,118,136]) .empty (.node (some [50,64,103,56,86,52,54,98,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,34,48,52,78,82,96,126,130]) .empty (.node (some [86,102,52]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [136,134,80,78,52,92,106,98,58,124,36,34]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,56,98,80,78,70,76,62,54]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,50,76,82,70,58,80,88,98,56,54,72,74]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t25 : Trie8 RUPClause := .node (some [110,112,114,116,118]) (.node none .empty (.node (some [77,100,92,54,84,94,88,96,82,86,72,58,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [61,65]) .empty (.node (some [48,126,84,50,108,96,34,36,82,78,52]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [123,127]) .empty (.node (some [50,58,86,63,100,104,106,108,70,90,84,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,16,50,68,76,84,92,100]) .empty (.node (some [50,64,88,54,10,52,98,82,78,108,68,96,86,106,66,102,62,56,74,32,121,84,76]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [14,24,38,48,62,86,96,110,134]) .empty (.node (some [67,68,106,94,84,60,108,96,58]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [130,122,100,96,76,82,65,52,86,124,78,90]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [78,60,102,88,70,68,82,90,39,108,56,104,62,126,50]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,58,98,94,84,88,54,86,50,70,82,56,78,64,62,90,72]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t26 : Trie8 RUPClause := .node (some [3,7]) (.node none .empty (.node (some [100,92,54,84,94,82,72,96,88,90]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [67,69]) .empty (.node (some [50,33,56,58,106,88,84,96,90,108,54,82,72,104,102,94,66]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [131,139]) .empty (.node (some [50,58,106,86,108,100,63,70,84,90,96,98,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,12,58,64,70,86,92,108]) .empty (.node (some [50,64,86,52,98,54,94,102,56,106]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [12,34,56,68,78,80,90,102,124]) .empty (.node (some [61,80,98,106,88,104,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [100,92,96,70,98,76,52,107,84,72]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [107,58,52,80,62,98,76,66,70,54]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,86,73,70,98,56,82,84,88,52]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t27 : Trie8 RUPClause := .node (some [11,19]) (.node none .empty (.node (some [100,92,96,54,84,94,90]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [75,77]) .empty (.node (some [127,30,52,58,56,84,96,68,88,94,32,120,66,74,86,98,50,76]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,101,111,121,131]) .empty (.node (some [50,58,108,88,106,80,70,82,96,86]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [14,20,44,68,74,98,112,128]) .empty (.node (some [50,86,56,102,52,80,106,88,54,84]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [16,32,58,60,74,86,90,102,128]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [63,74,92,84,70,56,98,88,52]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [129,100,92,98,56,70,86,80,58,52,74,108,88,72,82,96,104,60,68]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [131,100,102,84,82,58,54,52,86,88,92,62,108,104,64,98,36,68,66]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t28 : Trie8 RUPClause := .node (some [21,25]) (.node none .empty (.node (some [100,92,54,64,80,88,94,58,66,68,60,72,70,104,74,82,90,86,76,85,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [83,87]) .empty (.node (some [50,58,32,96,86,108,74,106,82,104,88,62,84,66,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,37]) .empty (.node (some [50,58,100,88,64,68,102,86,94,52,70,82,98,104,66,74,60,96,80,72,90,76]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,30,44,58,84,98,102,138]) .empty (.node (some [38,76,60,52,106,108,68,82,90,84]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,18,42,56,60,74,88,126,130]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [70,66,52,98,92,80,84,78,54]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [51,68,92,108,98,74,72,70,104,60,82,80,64,52,86,88,100,102,76,66]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [131,58,92,86,52,100,108,54,94,82,62,104,88,36,84,68,66,106]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t29 : Trie8 RUPClause := .node (some [27,29]) (.node none .empty (.node (some [109,86,56,82,58,100,104,60,80,94,90,52,70]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [91,99]) .empty (.node (some [70,94,98,102,106,88,84,96,104,66,82]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,65]) .empty (.node (some [50,58,10,80,86,70,90,108,106,94,60,88,64,102,52]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,36,44,52,80,98,106,134]) .empty (.node (some [99,86,58,84,60,82,102,56,52,106]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,28,32,56,60,74,98,102,126,130]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [72,78,56,100,70,98,50,80,74,62,92]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [68,70,56,95,72,80,82,52,64,100,74,60,88,54,50,10,108,98,92,86]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,54,72,76,78,88,74,82,98,86]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t30 : Trie8 RUPClause := .node (some [35,37]) (.node none .empty (.node (some [50,86,84,52,82,100,94,96,58,72,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [101,105]) .empty (.node (some [38,66,52,106,82,80,104,76,90,68]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,89]) .empty (.node (some [32,62,106,104,80,64,58,90,74,88]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,34,42,50,68,94,102,110,128]) .empty (.node (some [36,94,102,88,86,96,92,78,106,81,82,71,101,66,61,76,121,68,104,62,74,84,98,58,46,54,38]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,20,34,50,64,78,94,108,124,138]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [72,70,98,92,76,83,78,54,80,88,56,62,100]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [34,100,92,86,88,50,104,80,52,58,95,108,74,130,82,72,54,64,70,68,10]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,74,98,88,78,72,76]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t31 : Trie8 RUPClause := .node (some [43,47]) (.node none .empty (.node (some [100,92]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [107,109]) .empty (.node (some [86,102,60,84,52,94,98,66]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,101,117]) .empty (.node (some [50,58,56,68,88,94,102,82,64,108,98,62,86,74,76,106,52,90,92,78,66,84,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,38,44,50,76,82,98,120,136]) .empty (.node (some [61,86,106,102,56,52,54,58,88]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [75,78,86,102,104,108,94,98,96,88,84]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [127,68,52,106,80,82,58,90,64,76,74]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [43,134,80,88,50,92,106,52,98]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,56,58,82,84,62,86,80,94,54,96,90]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t32 : Trie8 RUPClause := .node none (.node none .empty (.node (some [105,86,60,84,76,90,62,100,66,52,72,54,82,64]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [53,55]) .empty (.node (some [50,86,92,58,102,82,54,104,80,106,84,70,60,74,98,76,90,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [115,119]) .empty (.node (some [70,68,102,88,82,84,106,96,104,62,58,50]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [14,38,52,76,90,114,138]) .empty (.node (some [86,102,106,94,83,98,56,64,52]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,32,48,54,74,80,96,122,138]) .empty (.node (some [61,78,108,94,80,100,96,98,76,74]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [50,58,124,84,96,108,104,10,30,70,72,90]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,56,70,80,98,78,76,54]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,50,76,98,89,74]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t33 : Trie8 RUPClause := .node (some [120,122,124,126,128]) (.node none .empty (.node (some [105,100,54,84,82,90,58,86,72,76,92,96,94,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [61,67]) .empty (.node (some [33,50,86,52,102,82,78,106,84,90,62,96,108,64,66,76,68]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [123,129]) .empty (.node (some [50,58,96,106,84,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,18,50,64,78,82,96,100]) .empty (.node (some [50,64,106,52,82,68,102,84,72,54,66,93,78,76,108,88,86,62,56,74,98]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [18,36,54,64,72,82,90,100,128]) .empty (.node (some [67,94,106,108,96,52,98]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [78,100,82,106,96,80,98,64,72]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [38,62,66,100,104,86,80,76,90,52]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [10,50,100,52,84,86,98,90,70,62,60,76,64,66]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t34 : Trie8 RUPClause := .node (some [3,9]) (.node none .empty (.node (some [100,92,106,96,74,94,82,70,88,78,56]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [71,73]) .empty (.node (some [50,36,58,56,54,96,84,68,108,32,30,88,66,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [133,135]) .empty (.node (some [50,58,96,84]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,16,54,62,70,88,96,104]) .empty (.node (some [50,64,82,56,52,100,86,96,54,98,108,90,102,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,16,42,50,68,76,84,128,136]) .empty (.node (some [71,100,86,98,80,106,84,60,108,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [76,58,92,54,80,94,108,78,104]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [72,58,56,92,52,70,66,98,80,74,62,76,54]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,58,76,54,70,56,84,98,64,88,82,52,86,72]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t35 : Trie8 RUPClause := .node (some [13,15]) (.node none .empty (.node (some [74,94,56,92,82,88,106,70]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [75,79]) .empty (.node (some [120,32,58,84,96,68,94,52,88,56,30,66,74,86,98,50,76,62,104,106,82,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [15]) .empty (.node (some [126,100,60,56,82,52,86,98,68,88,96,70,74,80,72,64,129]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [18,20,48,66,78,96,114,126]) .empty (.node (some [50,83,52,56,54,102,86]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [14,38,52,68,76,82,90,106,120]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [62,70,88,60,86,54,74,78,52,92,56]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [35,126,86,98,80,52,76,56,72,94,128,100,74,60,88]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [86,82,56,92,58,100,108,62,98,64,104,52,94,54,102,88,96,84,68,66]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t36 : Trie8 RUPClause := .node (some [21,27]) (.node none .empty (.node (some [131,72,56,80,70,82,68,64,129]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [83,89]) .empty (.node (some [58,86,106,102,104,108,60,82,88,96,84]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,39]) .empty (.node (some [50,58,88,86,96,108,82,70,80]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,30,46,52,86,92,108,132]) .empty (.node (some [89,50,98,64,104,82,102,106,52,108,96,56,90]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [10,30,50,66,70,86,90,106,126]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [127,50,58,82,100,72,88,62,64,90,74,80,54,78]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [70,88,92,58,56,60,64,80,72,129,104,34,74,82,68]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [36,100,92,94,98,84,54,88,56,58,86,82,106,52,108,62,104,68,66]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t37 : Trie8 RUPClause := .node (some [31,33]) (.node none .empty (.node (some [50,58,52,70,92,90,56,108,60,82,80,79,104,86,100,94,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [93,95]) .empty (.node (some [50,58,93,84,74,62,86,66,88,68,96,104,106,82,102,108,33,64]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,67]) .empty (.node (some [10,50,86,58,94,104,92,108,82,80,70,90,106,88,102,52,98,64]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,34,46,58,80,92,104,136]) .empty (.node (some [86,102,106,52,82,98,60,80,56,84,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,22,38,54,60,76,92,108,124,130]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,80,98,70,78,74,72,56,50]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [131,70,56,82,94,68,50,64,72,34,102,86,80]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,82,98,86,88,74,78,76,72]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t38 : Trie8 RUPClause := .node (some [35,39]) (.node none .empty (.node (some [100,92,58,96,50,82,56,94,52,90]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [101,107]) .empty (.node (some [32,62,100,84,88,74,68,90,104,58]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,95]) .empty (.node (some [70,94,106,104,102,82,90,108,58,98,92,50]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,30,48,56,64,96,104,112,120]) .empty (.node (some [76,94,92,58,74,88,102,52,86,78,106,81,82,71,66,61,68,62,84,98,54,64]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [111,116,51,101,71,61,81,48,91,121,58,66,68,76,96,131,124,56,88,104,136,78,114,126]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [127,72,106,60,90,88,68,76,52,82,54]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [49,94,92,80,34,58,102,104,50,86]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,98]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t39 : Trie8 RUPClause := .node (some [43,49]) (.node none .empty (.node (some [10,50,106,108,84,96,80,104,88,58,70,68,74,72,102,52]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [111,113]) .empty (.node (some [50,64,100,86,56,106,96,71,98]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,101,119]) .empty (.node (some [40,32,58,54,68,66,52,64]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,30,42,54,70,82,94,122,134]) .empty (.node (some [60,66,92,54,56,88,80,106]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [79,84,98,92,88,104,106,96,108,102]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [89,70,100,98,80,62,78,54,56,76,74,106,92]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [130,100,92,50,88,86,70,106,82,66,109,34,52,74,64,80,58,76,68,60,98,54]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [68,94,56,92,66,82,80,54,73]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t40 : Trie8 RUPClause := .node none (.node none .empty (.node (some [100,92,54,84,90,89,94,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [53,57]) .empty (.node (some [50,58,92,89,98,104,80,76,106,84,68,74,102,60,96,70,90,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [117,119]) .empty (.node (some [50,58,96,84,106,104,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [16,32,58,74,90,116,132]) .empty (.node (some [86,102,82,94,73,56,52,106]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,36,44,52,72,80,98,126,134]) .empty (.node (some [66,94,98,54,104,102,84,108,52,80,90,96,100]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [70,94,92,56,106,98,85]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [127,100,92,96,98,80,82,58,78,106,52,76,65,86,90,68]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,70,98,80,76]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t41 : Trie8 RUPClause := .node (some [130,132,134,136,138]) (.node none .empty (.node (some [88,100,92,82,54,104,84,58,72,90,76,61,96,78,86]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [61,69]) .empty (.node (some [128,41,56,98,86,74,32,84,50,68,76]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [125,127]) .empty (.node (some [50,58,96,98,62,84,102,94,86,108,104,100]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,12,50,66,72,88,94,100]) .empty (.node (some [120,68,106,52,90,102,82,72,84,76,54,66]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [14,38,52,62,76,86,90,100,124]) .empty (.node (some [70,94,106,82,88,104,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [107,76,92,94,86,80,78,52]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,56,98,80,78,70,76]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,98,70,84,88,86,50,82,76]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t42 : Trie8 RUPClause := .node (some [5,7]) (.node none .empty (.node (some [100,92,54,84,96,94,88,82,90]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [71,75]) .empty (.node (some [49,50,58,86,106,66,32,126,30,82,122,102,62]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [133,137]) .empty (.node (some [50,58,80,100,108,62,94,98,86]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,14,56,68,70,82,94,106]) .empty (.node (some [50,86,102,84,100,96,98,66,104,88,52,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,18,46,50,64,78,82,124,138]) .empty (.node (some [94,52]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [66,70,102,87,104,96,62,98]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,70,98,62,52,80,76,72,74]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,98,70]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t43 : Trie8 RUPClause := .node (some [13,17]) (.node none .empty (.node (some [105,70,54,88,72,86,90,74,80,76,82,92,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [77,79]) .empty (.node (some [123,50,56,58,94,108,106,64,68,78,76,32,38,66,98,74,86,34,84]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [17]) .empty (.node (some [40,38,52,64,54,68,36]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [10,28,48,68,76,96,116,124]) .empty (.node (some [50,100,102,52,86,56,54]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [12,34,56,64,78,86,90,108,120]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [126,100,84,82,86,70,88,78,74,92,98,72]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [130,126,56,100,52,82,74,96,60,34,88]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [130,100,92,84,54,38,88,94,58,36]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t44 : Trie8 RUPClause := .node (some [21,29]) (.node none .empty (.node (some [100,92,79,96,90,82,80,88,54,94,86,85]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [85,87]) .empty (.node (some [86,102,58,106,108,88,84,75,96,104,50]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,45]) .empty (.node (some [50,58,88,86,108,74,82,96,94,80,72,78,76]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,30,42,54,82,94,106,134]) .empty (.node (some [60,88,98,92,106,84,102,108,104,56,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [10,30,50,68,70,88,90,108,128]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [57,70,100,98,78,72,80,74,92]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,56,50,58,98,94,82,52,34,80,86,70,104,68,72,64,74,60,88,102,76,66]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [88,100,54,92,104,106,62,64,58,74,68,82,98,76,52,72,84,56,36,86,108,66]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t45 : Trie8 RUPClause := .node (some [31,35]) (.node none .empty (.node (some [100,92,56,82,86,80,70,60,96,50,52,90,104,58,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [93,97]) .empty (.node (some [30,50,82,53,106,108,104,88,94,84,96,36,38,58,72,68,66,76,62,74,86,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,69]) .empty (.node (some [10,58,92,94,70,102,108,80,98,82,104,50,86,90,106,52,64]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,38,42,56,80,94,108,132]) .empty (.node (some [86,102,58,106,82,80,52,60,84,89,54,56]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,26,30,52,66,70,92,106,128,132]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [63,78,92,56,80,98,72,54]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [130,34,56,86,100,52,96,70,50,82,68,94,102,74,60,88]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,55,84,78,88,72,86,98,74]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t46 : Trie8 RUPClause := .node (some [37,39]) (.node none .empty (.node (some [100,92,79,56,94,80,58,88,84,50,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [101,109]) .empty (.node (some [100,104,102,106,66,90,84,58,87,96,98,50,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,97]) .empty (.node (some [50,58,80,86,52,90,108,106,94,70,88,102,92,98,84]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,30,46,52,68,92,108,114,120]) .empty (.node (some [124,38,90,94,52,72,54,58,76,88,36,64,68]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [112,49,106,94,82,74,58,68,54,66,98,128,134]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [70,100,54,106,82,88,62,72,80,68,90,76,66,60,52,98,78,92,108]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [137,86,92,98,94,50,80,126,102,108,52,72,34]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,104,56,102,82,52,106,80,94,84,76,54,72,66,90,62,86,92]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t47 : Trie8 RUPClause := .node (some [45,47]) (.node none .empty (.node (some [88,58,92,80,84,106,96,70,104,102,108,86,94,50,68,74]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [111,115]) .empty (.node (some [100,104,102,106,84,50,88,90,66,86,98,58,96,94]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,101,111,125]) .empty (.node (some [50,86,92,58,106,76,74,104,90,108,94,102,98,78,72]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [18,36,42,54,60,88,106,124,130]) .empty (.node (some [86,102,56,94,106,98,82,80,52,60]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [78,60,92,94,86,88,74,102,106]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [125,68,52,106,80,82,76,90,64,58,74]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [130,42,100,106,82,94,54,88,58,134]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,84,56,92,58,96,82,86,54,80,94,90]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t48 : Trie8 RUPClause := .node none (.node none .empty (.node (some [63,100,92,84,88,74,96,72,76]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [53,59]) .empty (.node (some [50,58,70,84,80,96,106,92,68,104,102,108]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [121,123]) .empty (.node (some [50,58,71,100,108,98,96,84]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [10,30,50,70,90,110,130]) .empty (.node (some [70,94,56,52,98,102,106,84,82]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,34,46,58,78,80,92,124,136]) .empty (.node (some [107,84,54,94,52,80,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [78,61,92,96,54,104,70]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [124,62,106,100,70,68,78,102,50,86,80,90,56,76,66,52,126]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [35,70,82,100,62,90,94,88,98,64,72,58,56,86,54]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t49 : Trie8 RUPClause := .node (some [1,3]) (.node none .empty (.node (some [100,92,84,88,90,82,72,96,94,86,54]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [63,65]) .empty (.node (some [50,58,126,92,66,64,102,72,52,74,96,62,40,32,104,122]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [125,129]) .empty (.node (some [50,33,84,100,94,104,58,108,56,88,96,80]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,14,50,62,74,86,98,100]) .empty (.node (some [10,128,86,50,88,62,108,74,68,122,30,82,106,66,126,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [16,32,58,68,74,84,90,100,126]) .empty (.node (some [85,94,108,98,106,100,96,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [97,92,70,78,76,74,85,100,80,86,52,88]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [107,78,92,80,100,70,82,50,88,76,86,54,52]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [69,64,84,100,54,86,88,82,76,52,92,56,70,98]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t50 : Trie8 RUPClause := .node (some [5,9]) (.node none .empty (.node (some [100,92,54,84,94,80,88,86,73,96,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [71,77]) .empty (.node (some [122,50,86,58,62,74,32,88,96,104,66,56,106,30,126,82,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [133,139]) .empty (.node (some [50,58,88,100,108,86,70,80,82,96,106]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,18,52,66,70,84,98,102]) .empty (.node (some [50,64,56,52,98,94,54]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,14,48,50,62,74,86,122,134]) .empty (.node (some [53]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [100,92,76,74,86,80,88,78,52,70,50,98,82,85]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [128,86,102,80,58,104,52,66,90,74,76,60]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [74,58,56,92,88,60,84,86,78,72,52]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t51 : Trie8 RUPClause := .node (some [13,19]) (.node none .empty (.node (some [70,66,92,106,60,58,86,88,54,90,64,68,80,50,10,72,82,74,96,76,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [81,83]) .empty (.node (some [50,58,32,86,96,104,56,106,74,84,66,64,62,88,68,82,102,108]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [19]) .empty (.node (some [122,100,52,82,54,70,94,30,88,58,64,33,68]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,34,42,50,86,94,102,138]) .empty (.node (some [89,60,104,98,102,86,52,66,54]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [18,36,54,66,72,84,90,102,120]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [74,86,92,82,98,84,88,70,78,62,56,100]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [126,100,92,80,58,70,72,52,88,82,96,98,74,60,104,64,68,56,76,128,94,86]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [36,100,92,102,58,98,82,33,106,94,54,88,84]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t52 : Trie8 RUPClause := .node (some [23,25]) (.node none .empty (.node (some [100,92,59,54,94,86,80,96,82,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [85,89]) .empty (.node (some [50,58,32,96,86,108,106,74,104,82,88,84,66,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,47]) .empty (.node (some [50,58,108,88,80,86,82,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,36,42,58,88,94,100,130]) .empty (.node (some [50,86,52,102,82,84,106,98,96,108,64,54,90,56,88,92,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [10,30,50,62,70,82,90,102,122]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [50,70,56,88,82,68,126,108,54,104,102,60,62,78,80,72,90]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,98,108,94,80,86,58,52,88,56,50,102,82,104,70,68,72,64,74,60,76,66]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,56,84,88,82,98,86,52,74,54,76,58,72,78]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t53 : Trie8 RUPClause := .node (some [31,37]) (.node none .empty (.node (some [70,100,56,82,94,80,61,58,96,50]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [93,99]) .empty (.node (some [49,94,92,30,108,86,52,50,102,34]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,75]) .empty (.node (some [33,86,92,52,54,64,94,82,68,108,106]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,26,30,52,66,88,92,114,128]) .empty (.node (some [89,58,56,54,52,106,102,86]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,24,30,58,64,70,98,104,122,138]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [126,62,100,84,108,90,80,54,58,74,68,72]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [34,72,98,92,80,74,86,56,70,52,108,88,100,54,82,64,60,68,50,10,94,102]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,54,98,78,63,80,76,72,84]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t54 : Trie8 RUPClause := .node (some [41,43]) (.node none .empty (.node (some [78,58,56,92,94,84,60,96,86,88,52]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [103,105]) .empty (.node (some [86,102,84,50,100,96,62,98,66,104,88]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,99]) .empty (.node (some [70,94,92,108,98,106,58,104,50,90,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,18,22,64,78,82,96,100,114]) .empty (.node (some [37,128,98,94,86,56,74,82,106,54,58,68,66,52,64]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [111,116,101,56,81,48,71,91,121,58,66,68,76,96,131,124,61,88,104,136,78,114,126,62,74,86,122,134]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [72,126,106,100,88,80,90,70,68,54,66,50,86,56,78,102,62,108]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [130,100,92,85,82,104,88,70,50,58,102,98,54,80,52,86,108,72,34,64,68,10,74]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [86,102,106,54,100,84,52,82,80,76,94,56,72,62,90,104,92]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t55 : Trie8 RUPClause := .node (some [45,49]) (.node none .empty (.node (some [73,58,92,54,94,80,108,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [111,117]) .empty (.node (some [70,100,84,80,82,86,98,106,50,102,94,66]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,101,111,127]) .empty (.node (some [58,50]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [18,36,48,54,66,84,102,120,132]) .empty (.node (some [60,86,56,54,106,102,98,88,85,52]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [71,64,92,66,98,80,104,106]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [23,124,108,70,56,106,96,92,68,30,52,128,66]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [10,50,52,106,66,60,86,68,64,54,88,90,70,80,58,76,72,82,74]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [86,82,52,84,100,104,80,72,58,90,54,96,76,50,92]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t56 : Trie8 RUPClause := .node none (.node none .empty (.node (some [86,102,54,84,58,100,108,90,82,72,76,62,92,96,74]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [55,57]) .empty (.node (some [50,58,70,84,102,96,92,104,80,106,108]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [121,125]) .empty (.node (some [67,94,84,96,80,58,108]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,16,24,32,40,58,66]) .empty (.node (some [12,120,64,108,86,56,78,90,102,84,72,54,66]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,38,42,56,76,80,94,128,132]) .empty (.node (some [57]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [76,94,92,106,108,96,58,70,104,61,78]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [125,126,88,106,78,90,100,70,56,86,66,50,76,52,82,68]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [138,134,84,50,92,88,98,58,105,94,86,34]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t57 : Trie8 RUPClause := .node (some [1,5]) (.node none .empty (.node (some [72,58,92,80,54,96,84,78,88,104,56]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [63,67]) .empty (.node (some [50,58,74,92,64,52,88,106,84,68,90,102,66,96,62,104,72,76,86,82,108,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [127,129]) .empty (.node (some [50,58,84,100,102,86,104,108,94,96,90,98,70]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,16,56,64,72,80,98,106]) .empty (.node (some [50,74,82,54,52,86,98,64,88,108,62,90,106,66,102,56,68,32,84,76,72,78]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [12,34,56,66,78,88,90,100,122]) .empty (.node (some [60,94,108,82,106,80,84,58,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [50,100,82,86,96,78,74,98]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [50,58,78,86,100,80,67,52,76,62,82]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [58,100,84,54,82,86,88,70,94,98,76,72,52,64,92,68,56]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t58 : Trie8 RUPClause := .node (some [7,9]) (.node none .empty (.node (some [100,92,76,84,108,94,80,68,62]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [71,79]) .empty (.node (some [50,58,84,88,68,86,96,90,62,76,56,72,74,54,94,66,104,106,82,102,108]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [135,137]) .empty (.node (some [50,58,104,86,106,88,68,82,70,80,64,94,60,102,66,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,12,54,60,76,82,98,104]) .empty (.node (some [99,86,52,60,102,56,88,106]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,16,48,56,64,72,80,120,138]) .empty (.node (some []) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [100,92,86,50,82,80,76,98,56,78,64,52,72]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [136,34,80,58,92,124,70,104,82,56,68]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [36,100,102,66,84,90,82,64,54,72]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t59 : Trie8 RUPClause := .node (some [15,17]) (.node none .empty (.node (some [50,58,37,96,92,100,54,80,82,94,52,74,102,104,122,86]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [81,85]) .empty (.node (some [50,58,32,88,62,56,106,96,108,74,84,82,68,104,66,86,102]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,25]) .empty (.node (some [42,122,70,30,54,34,94,50,102,86,82]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [4,32,46,50,88,92,106,134]) .empty (.node (some [88,66,56,102,84,86,106,52,60,98]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [16,32,58,62,74,88,90,104,120]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [128,100,92,98,74,70,78,84,88,56,86,82]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [34,100,92,82,70,58,88,56,54,96,104,124,80,94,122,52,68]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [86,102,56,84,58,100,82,104,98,62,68,94,54,66,88,36,106,92]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t60 : Trie8 RUPClause := .node (some [23,27]) (.node none .empty (.node (some [100,92,86,50,82,80,88,94,78,54,96]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [87,89]) .empty (.node (some [50,58,102,32,106,86,96,84,80,104,108,63,74]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,49]) .empty (.node (some [50,100,82,96,71,86,98]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [8,38,46,54,84,92,100,130]) .empty (.node (some [50,64,54,95,106,56,52,104,86,102,82,108]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [10,30,50,64,70,84,90,104,124]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [72,70,56,80,88,82,74,54,78,50,100,62,67,92]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,56,58,70,98,60,86,52,74,80,88,72,82,104,108,68,102,76,66,50,64]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [37,62,86,100,74,90,88,76,52,104,58]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t61 : Trie8 RUPClause := .node (some [31,39]) (.node none .empty (.node (some [100,92,56,58,94,86,96,80,82,50,52,90]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [95,97]) .empty (.node (some [50,58,38,102,84,96,108,62,66,36,34,88,30,104,86,33,106,74]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,77]) .empty (.node (some [70,58,102,82,92,94,108,90,104,86,106,52,98,50]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [6,24,30,58,64,82,98,116,122]) .empty (.node (some [99,58,68,86,106,54,52,66,64,102,88,62]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [2,28,30,56,68,70,96,108,124,136]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [62,70,100,88,72,80,74,82,78,58,54,52,92,56,98]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [130,100,52,54,56,92,64,98,60,108,76,124,86,38,32]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,72,98,86,74,78,88,76]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t62 : Trie8 RUPClause := .node (some [41,45]) (.node none .empty (.node (some [50,129,58,96,108,104,84,70,10,90,72,88,62,74]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [103,107]) .empty (.node (some [75,66,102,106,84,98,80,64]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,105]) .empty (.node (some [50,58,34,94,102,68,11,82,64,128,98,122,30,62,56]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [18,36,46,54,64,82,100,128,138]) .empty (.node (some [88,66,106,102,64,68,54,94,82,52,58,76,98,74,72,56,86,84,78,81,71,61,62]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [112,49,76,74,84,66,128,98,82,136,68,58,94,106,134]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [70,62,80,88,54,82,100,76,72,78,56,106,92,98]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [40,32,58,68,54,66,36]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,84,62,90,86,80,82,58,56,96,54,94,76,72]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901_t63 : Trie8 RUPClause := .node (some [47,49]) (.node none .empty (.node (some [70,58,92,84,108,96,94,104,80,54]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [111,119]) .empty (.node (some [50,58,96,102,106,84,66,104]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [11,21,31,41,51,61,71,81,91,101,111,129]) .empty (.node (some [64,94,56,52,98,102,80,84,106,82]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [16,32,46,58,62,88,104,120,134]) .empty (.node (some [60,88,95,54,56,62,106]) .empty .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty) (.node (some [75,60,98,102,108,88,84,96,104]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,56,54,64,52,66,98,62,68,78,70,106,80,74,76,108,88]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [130,100,92,88,86,82,54,34,106,58,52,72,74,70,50,66,60,64,80,76,68,98]) .empty .empty .empty .empty .empty .empty .empty .empty) (.node (some [100,92,58,84,96,78,82,80,54,72,50]) .empty .empty .empty .empty .empty .empty .empty .empty)
def db_K14_d5_901 : Trie8 RUPClause := .node (some [0,2,4,6,8]) (.node none db_K14_d5_901_t0 db_K14_d5_901_t1 db_K14_d5_901_t2 db_K14_d5_901_t3 db_K14_d5_901_t4 db_K14_d5_901_t5 db_K14_d5_901_t6 db_K14_d5_901_t7) (.node (some [10,12,14,16,18]) db_K14_d5_901_t8 db_K14_d5_901_t9 db_K14_d5_901_t10 db_K14_d5_901_t11 db_K14_d5_901_t12 db_K14_d5_901_t13 db_K14_d5_901_t14 db_K14_d5_901_t15) (.node (some [20,22,24,26,28]) db_K14_d5_901_t16 db_K14_d5_901_t17 db_K14_d5_901_t18 db_K14_d5_901_t19 db_K14_d5_901_t20 db_K14_d5_901_t21 db_K14_d5_901_t22 db_K14_d5_901_t23) (.node (some [30,32,34,36,38]) db_K14_d5_901_t24 db_K14_d5_901_t25 db_K14_d5_901_t26 db_K14_d5_901_t27 db_K14_d5_901_t28 db_K14_d5_901_t29 db_K14_d5_901_t30 db_K14_d5_901_t31) (.node (some [40,42,44,46,48]) db_K14_d5_901_t32 db_K14_d5_901_t33 db_K14_d5_901_t34 db_K14_d5_901_t35 db_K14_d5_901_t36 db_K14_d5_901_t37 db_K14_d5_901_t38 db_K14_d5_901_t39) (.node (some [50,52,54,56,58]) db_K14_d5_901_t40 db_K14_d5_901_t41 db_K14_d5_901_t42 db_K14_d5_901_t43 db_K14_d5_901_t44 db_K14_d5_901_t45 db_K14_d5_901_t46 db_K14_d5_901_t47) (.node (some [60,62,64,66,68]) db_K14_d5_901_t48 db_K14_d5_901_t49 db_K14_d5_901_t50 db_K14_d5_901_t51 db_K14_d5_901_t52 db_K14_d5_901_t53 db_K14_d5_901_t54 db_K14_d5_901_t55) (.node (some [70,72,74,76,78]) db_K14_d5_901_t56 db_K14_d5_901_t57 db_K14_d5_901_t58 db_K14_d5_901_t59 db_K14_d5_901_t60 db_K14_d5_901_t61 db_K14_d5_901_t62 db_K14_d5_901_t63)

def boxes_K14_d5_901_c0 : List (BoxNat) := [
  (19,195,1,10,1),
  (19,195,1,10,2),
  (19,195,1,10,3),
  (97,195,1,2,1),
  (4,21,23,120,1),
  (4,21,23,120,2),
  (4,21,23,120,3),
  (4,21,23,120,4),
  (37,210,8,45,1),
  (37,210,8,45,2),
  (37,210,8,45,3),
  (37,210,8,45,4),
  (2,9,47,210,1),
  (2,9,47,210,2),
  (2,9,47,210,3),
  (2,9,47,210,4),
  (79,210,17,45,1),
  (79,210,17,45,2),
  (79,210,17,45,3),
  (79,210,17,45,4),
  (19,45,89,210,1),
  (19,45,89,210,2),
  (19,45,89,210,3),
  (19,45,89,210,4),
  (8,25,53,165,1),
  (8,25,53,165,3),
  (79,165,12,25,2),
  (4,25,29,180,1),
  (4,25,29,180,2),
  (4,25,29,180,3),
  (4,25,29,180,4),
  (43,180,6,25,1),
  (43,180,6,25,2),
  (43,180,6,25,3),
  (43,180,6,25,4),
  (9,25,13,36,1),
  (9,25,13,36,2),
  (9,25,13,36,3),
  (9,25,13,36,4),
  (79,180,11,25,1),
  (79,180,11,25,2),
  (79,180,11,25,3),
  (79,180,11,25,4),
  (11,42,4,15,2),
  (11,42,4,15,3),
  (11,42,4,15,4),
  (97,210,7,15,1),
  (97,210,7,15,3),
  (32,195,1,6,1),
  (7,30,46,195,1),
  (7,30,46,195,3),
  (8,45,7,39,2),
  (4,45,19,210,1),
  (4,45,19,210,3),
  (7,45,11,70,1),
  (7,45,11,70,2),
  (7,45,11,70,3),
  (17,70,11,45,4),
  (13,45,61,210,3),
  (13,42,14,45,3),
  (13,42,14,45,4),
  (16,45,5,14,1),
  (16,45,5,14,2),
  (16,45,5,14,3),
  (16,45,5,14,4),
  (31,70,4,9,1),
  (31,70,4,9,2),
  (31,70,4,9,3),
  (31,70,4,9,4),
  (22,45,103,210,1),
  (22,45,103,210,2),
  (22,45,103,210,3),
  (1,12,14,165,2),
  (7,75,17,180,1),
  (7,75,17,180,2),
  (7,75,17,180,3),
  (7,75,17,180,4),
  (19,180,8,75,1),
  (19,180,8,75,2),
  (19,180,8,75,3),
  (19,180,8,75,4),
  (31,180,13,75,1),
  (31,180,13,75,2),
  (31,180,13,75,4),
  (17,75,41,180,1),
  (22,75,53,180,1),
  (22,75,53,180,2),
  (22,75,53,180,3),
  (22,75,53,180,4),
  (11,36,23,75,1),
  (11,36,23,75,2),
  (11,36,23,75,3),
  (11,36,23,75,4),
  (67,180,28,75,2),
  (67,180,28,75,3),
  (32,75,77,180,2),
  (32,75,77,180,4),
  (37,75,89,180,1),
  (37,75,89,180,2),
  (37,75,89,180,3),
  (37,75,89,180,4),
  (7,20,58,165,4),
  (5,12,23,55,2),
  (27,65,5,12,4),
  (17,120,1,7,2),
  (17,120,1,7,3),
  (9,35,31,120,2),
  (9,35,31,120,3),
  (9,35,31,120,4),
  (41,120,12,35,1),
  (41,120,12,35,2),
  (41,120,12,35,3),
  (41,120,12,35,4)
]
def boxes_K14_d5_901 : List (BoxNat) := [boxes_K14_d5_901_c0].flatten

def hints_K14_d5_901_c0 : List (List ℕ) := [
  [154,157,158,17,220,226,35,37,44,221,199,155],
  [154,156,157,14,17,57,60,62,229,219,44,35,199],
  [154,156,14,278,308],
  [154,157,17,60,309,276,65],
  [154,156,14,311,278,310,66],
  [154,156,157,14,17,217,216,70],
  [154,157,158,15,17,68,69,212,218,74],
  [154,157,158,15,17,85,88,313,74,76,212,214,68],
  [154,156,157,158,14,15,17,87,90,92,314,214,76,79,217,212,72],
  [154,157,158,15,17,218,216,69],
  [154,156,157,14,17,84,87,207,210,71],
  [154,156,157,158,14,15,17,85,88,217,70,72,214,212,79],
  [154,156,157,14,17,68,69,212,213,80],
  [88,92,319,313,103],
  [154,156,157,14,17,212,210,79],
  [154,14,17,262,235,61],
  [154,156,14,217,295,75],
  [154,156,157,158,14,15,17,95,98,102,213,77,82,218,207,88],
  [154,156,157,14,17,74,76,212,210,97],
  [154,156,158,14,15,74,77,326,208,71,94,213],
  [154,157,158,15,17,204,212,78],
  [154,156,158,14,15,74,75,206,204,99],
  [154,14,17,95,101,236,222,59],
  [154,156,157,15,17,75,78,290,269,62,52,233],
  [154,157,158,15,17,204,207,66],
  [154,156,157,158,14,15,17,119,121,123,216,74,76,208,210,72],
  [154,156,14,111,113,333,325,66,71,206,74,79,317,210,118],
  [154,156,158,14,15,206,204,78],
  [154,156,158,14,15,75,77,204,213,66],
  [154,156,158,14,15,214,76,79,81,217,67,204,206,99],
  [154,156,157,14,17,213,207,82],
  [154,156,157,158,14,15,17,119,123,214,76,83,217,203,67],
  [154,156,158,14,15,208,210,79],
  [154,157,158,15,17,101,103,214,212,68],
  [335,334],
  [154,157,158,15,17,207,204,333,111],
  [154,157,158,15,17,203,82,83,207,214,119],
  [154,156,157,158,14,15,16,66,69,73,206,335,79,80,106,111,214,270,205,119,44,24,292],
  [154,156,157,158,14,15,16,206,335,74,79,80,106,111,218,205,119,123,24,214,68,70,270,44,49,293,286,137],
  [154,158,15,74,79,218,214,119],
  [154,157,158,15,17,218,119,121,216,212,111],
  [154,156,157,158,14,15,17,345,346,64,65,347,348,76,77,214,118,119,212,213,111],
  [154,156,157,158,14,15,17,206,64,65,348,76,77,214,118,119,212,213,111],
  [154,157,158,15,16,350,74,78,80,347,218,64,70,119,123,335,211,106,24,283,293,44],
  [154,156,158,14,15,16,94,95,96,97,349,143,351,66,69,71,206,335,78,79,80,106,111,214,268,205,120,46,24,293],
  [154,156,157,158,14,15,17,74,78,79,210,118,214,98,101,204,216,111],
  [154,157,158,15,204,106,268,274,49],
  [154,156,158,14,15,210,214,118],
  [157,158,136,139,143,354,268,121,49,287],
  [154,156,157,158,14,15,66,69,71,73,353,206,99,101,103,355,76,81,83,204,106,356,270,49,268,272,142,123,282],
  [158,272,46,51,281,24,293,294,140],
  [154,158,15,76,81,83,218,204,119,121,123,106,358,139,141,143,268,46,51,294,275,24],
  [154,157,158,15,17,207,218,75],
  [154,156,14,359,210],
  [157,136,139,141,287,44,48,294,275,24],
  [154,156,157,158,14,15,206,99,101,103,360,119,121,123,361,68,72,214,337,76,83,106,362,270,44,48,281,24,293,294,140],
  [154,156,157,158,14,15,17,363,74,78,79,207,119,121,210,68,214,98,101,204,216,111],
  [154,156,157,14,17,78,79,207,210,121],
  [157,158,270,272,49],
  [154,156,157,158,14,17,360,121,123,210,212,76,81,83,106,348,101,366,136,143,287,268,49],
  [154,157,17,102,103,355,76,81,207,119,123,216,337,111],
  [154,156,14,89,91,93,352,357,364,64,65,67,365,368,360,367,121,99,210,348,76],
  [154,156,157,14,17,119,121,210,212,76,83,111,203,216,64],
  [154,157,17,98,99,370,207,81,82,355,203,64],
  [156,158,136,141,284,282,53],
  [156,158,355,101,372,272,53,269,284,135],
  [158,272,46,51,292,24,271,275,138],
  [154,156,157,158,14,17,207,338,75,81,82,105,210,118,122,373,64,203,101,374,139,141,282,46,51,294,271,24],
  [154,156,157,158,14,15,17,371,375,121,123,210,212,83,111,208,67,70,203,333,101],
  [154,156,157,14,17,121,210,83,203,64,333,339,111],
  [154,157,17,376,102,103,377,207,81,82,355,203,64],
  [156,157,136,139,284,274,50],
  [154,156,157,14,100,102,103,206,64,67,355,81,83,213,105,379,270,50,269,284,135],
  [156,157,135,138,284,274,50],
  [154,14,15,39,40,301,303,149],
  [154,156,157,158,14,15,355,98,101,325,334,342,105,67,381,269,47,50,52,274,134,140,382,246,242,132],
  [154,156,157,158,14,15,17,380,218,75,76,77,210,122,383,64,206,203,101],
  [154,156,157,14,17,206,203,101],
  [156,269,280,138],
  [154,156,157,158,14,15,17,378,88,384,119,121,123,210,76,83,385,64,67,208,105,111,212,102,103,386,50,270,283,143],
  [154,156,157,158,14,15,17,387,74,79,80,365,210,88,121,218,102,355,203,64],
  [156,136,139,141,284,331,52,53,145,146,323],
  [156,269,47,52,292,275,24],
  [156,135,138,284,47,52,292,271,24],
  [154,156,157,158,15,17,203,98,101,102,325,105,111,204,75,78,81,389,391,269,390,47,52,118,292,281,24],
  [154,156,157,158,14,15,17,392,77,80,82,207,88,206,218,103],
  [154,158,15,80,82,83,208,214,111,98,204],
  [47,52,281,24,293,294,140],
  [156,269,273,142],
  [154,157,17,388,65,68,72,393,119,121,123,394,203,98,101,102,342,333,88,105,343,75,78,81,396,47,52,395,139,271,294,24],
  [121,333,328,111],
  [154,157,158,15,17,76,81,204,111,208,216,120],
  [154,156,157,158,14,15,17,203,385,98,101,102,88,398,399,210,122,208,105,111,373,204,75],
  [154,156,14,397,66,69,71,73,353,400,83,210,118,122,394],
  [154,156,157,158,14,15,17,206,385,101,103,83,214,344,118,120,71,73,212,208,111],
  [154,157,158,15,17,119,121,123,214,208,102,111,212],
  [154,156,157,158,14,15,17,403,207,360,75,100,102,338,214,111,120,217],
  [154,157,158,15,17,402,65,66,67,404,81,207,121,123,208,111,212,339,102],
  [156,157,273,283,50],
  [154,156,14,289,236,61],
  [154,15,16,47,50,52,407,146,153,299,302,42],
  [154,158,15,407,146,291,233,60],
  [154,158,14,15,291,232,58],
  [154,16,17,142,143,409,45,48,51,410,144,145,228,261,61],
  [154,15,17,48,51,52,410,144,145,263,261,58],
  [154,158,15,291,233,60],
  [154,157,14,17,412,409,135,413,146,147,236,279,63],
  [154,14,15,16,407,146,151,233,60,230,252,46],
  [154,14,16,232,230,58],
  [154,15,16,411,406,105,414,139,141,415,45,48,51,52,416,144,228,263,59],
  [154,15,16,45,48,410,144,228,237,59],
  [154,157,158,15,17,65,66,67,417,106,111,406,137,140,142,143,408,418,407,146,153,291,279,60],
  [154,157,158,15,17,137,142,143,407,146,153,291,279,60],
  [154,15,17,420,406,106,414,141,407,146,153,233,222,60],
  [154,15,16,421,45,48,51,52,416,144,228,237,59],
  [422,105,111,406,411],
  [154,16,17,45,48,51,293,143,410,144,145,228,261,61],
  [154,156,157,14,17,137,142,279,289,62],
  [158,293,268,46],
  [105,111,424,426,143,413,146,147,425]
]
def hints_K14_d5_901_c1 : List (List ℕ) := [
  [154,156,157,14,17,146,147,222,58,60,289,279,135],
  [154,156,14,15,17,413,233,141,60,62,222,289,153],
  [154,158,15,16,17,428,429,106,426,143,410,291,44,49,58,59,228,261,148],
  [154,156,14,16,232,300,55,39,202],
  [154,156,14,15,16,423,72,215,24,427,430,48,52,418,141,431,144,146,237,289,58],
  [154,16,45,52,228,224,61],
  [154,14,16,144,146,147,433,236,330,61,63,111,224,234,50],
  [154,14,15,16,105,111,426,233,137,63,236,149,151,228,250,44],
  [154,14,17,60,63,222,236,153],
  [154,16,17,149,151,153,222,58,59,261,228,46],
  [154,14,15,16,435,436,233,106,426,140,143,437,236,330,59,152,230,252,46],
  [154,157,158,15,17,199,200,38],
  [154,158,15,16,119,121,123,214,98,101,102,419,432,71,73,215,24,434,438,45,48,51,52,439,55,56,224,228,149],
  [154,158,16,17,48,51,52,439,54,55,235,145,151,253,251,135],
  [154,14,16,236,56,61,224,50,53,439],
  [154,15,17,58,59,235,223,49],
  [154,15,16,17,120,122,215,24,442,151,153,443,222,105,111,406,379,233,137,292,63,250,44],
  [154,14,16,230,229,46],
  [158,379,381,292,282,46],
  [154,15,16,444,211,24,446,105,106,233,60,63,230,445,46,148,228],
  [154,157,16,17,405,74,78,79,80,440,207,66,71,73,203,98,101,102,441,447,145,146,147,443,442,118,122,222,211,105,24,446],
  [154,158,16,17,420,442,426,153,105,106,222,436,59,234,247,49],
  [154,157,14,16,17,385,203,74,78,79,101,215,24,449,48,51,52,439,55,232,224,146],
  [154,157,158,15,17,360,119,121,123,450,80,212,208,111],
  [154,156,157,14,17,102,103,203,206,80],
  [154,156,157,14,17,401,90,92,448,64,68,69,70,452,451,98,99,203,206,80],
  [154,157,158,14,17,45,48,51,416,268,145,140,143,288,252,59],
  [154,15,17,118,121,222,58,59,227,223,44],
  [154,157,158,15,17,288,277,141],
  [154,14,16,17,145,146,147,455,456,59,61,249,224,134,47,252],
  [154,14,17,49,53,232,231,61],
  [154,16,17,454,457,458,230,416,59,50,231],
  [154,158,15,214,118,119,120,386,47,295,292,141],
  [154,156,157,158,14,15,16,17,203,77,80,82,83,206,88,92,204,106,111,205,24,460,68,69,70,459],
  [154,157,158,15,17,77,80,83,214,118,119,120,212,218,106,88,386,53,268,282,142],
  [154,156,157,158,14,15,17,213,119,121,123,339,214,106,76,79,386,216,50,53,92,268,287,137],
  [154,157,158,15,17,347,218,212,76,118,214],
  [154,156,158,14,15,118,122,214,217,76],
  [154,156,157,158,14,15,17,463,111,339,464,92,465,212,326,79,217,214,120],
  [88,90,347,350],
  [462,466],
  [154,156,157,158,14,15,17,369,453,94,95,96,97,461,64,65,66,67,467,468,78,81,82,214,118,119,212,213,111],
  [154,156,157,158,14,15,17,218,119,123,216,217,111],
  [158,268,286,137],
  [156,157,471,49,53,270,269,141],
  [154,15,16,46,458,144,147,228,227,61],
  [154,15,56,61,439,227,44],
  [154,157,158,16,144,145,147,474,228,247,44,137,255],
  [154,15,16,473,475,416,230,48,60,233],
  [154,16,17,230,231,59],
  [154,14,15,44,50,477,145,147,229,227,58],
  [157,478,439,416,54,56,145,146,248,255,136],
  [154,14,15,476,123,479,46,458,145,147,229,227,58],
  [157,158,472,105,106,480,121,122,473,478,439,416,54,57,144,146,248,254,136],
  [157,439,54,56,248,255,136],
  [154,14,16,144,145,146,482,44,228,229,59],
  [483,416,477,50],
  [156,157,158,484,105,268,137,284,287,50],
  [154,156,157,14,16,17,470,74,75,76,77,481,118,119,120,485,46,49,53,458,144,228,56,199,202,41],
  [156,157,49,53,287,269,135],
  [154,156,158,14,486,95,365,360,121,123,333,210,105,81,487,272,268,143],
  [154,156,157,14,17,206,335,74,79,80,111,203,216,95,118,210],
  [489,66,67,488],
  [154,156,157,14,17,490,64,69,206,365,80,95,203],
  [154,156,157,158,14,15,17,491,65,68,71,206,335,74,111,218,216,119],
  [154,156,14,65,68,71,72,206,470,74],
  [154,157,17,80,365,203,66],
  [154,156,14,492,94,98,493,494,206,64,66,67,360,470,121,76,210],
  [154,156,14,121,123,210,340,76,111,217],
  [154,156,157,158,14,15,17,496,360,66,203,82,83,204,210,111,122,208],
  [154,156,157,14,17,494,497,67,73,203,360,83,121,210],
  [154,157,158,15,17,495,96,99,101,498,65,71,72,203,360,80,82,123,204,208,111],
  [154,156,157,14,17,469,84,85,86,87,499,97,102,103,452,64,65,66,67,496,207,75,81,210,118,122,216,217,111],
  [154,156,14,210,396,87,53,213,471,82],
  [154,156,157,14,17,501,76,83,216,213,87],
  [154,157,158,15,17,208,120,122,123,502,64,203,77,82,83,204,471,92,49,283,274,140],
  [154,156,14,75,81,217,210,122],
  [154,157,17,118,121,216,336],
  [154,156,157,158,14,15,17,503,86,93,504,204,64,505,326,217,216,120],
  [154,156,158,14,15,506,84,89,90,208,122,123,210,213,83],
  [154,156,14,84,90,213,210,121],
  [154,156,14,507,74,79,80,508,217,122,123,210,213,87],
  [154,156,157,14,17,203,77,80,82,83,217,396,120,53,471],
  [154,158,15,204,504],
  [154,156,157,14,17,511,93,203,510,77,122,217],
  [154,157,158,15,17,509,66,69,512,89,90,203,204,82],
  [154,157,158,15,17,89,90,203,204,82],
  [154,156,157,158,14,15,17,204,75,81,216,210,118],
  [118,122,471,386,53],
  [154,157,158,17,97,100,103,513,67,70,514,515,93,203,77,80,82,83,516,396,53,471,268,120,143,272],
  [154,156,157,158,14,15,17,74,80,203,66,67,218,217,123],
  [154,156,157,14,17,217,75,76,77,203,472,64],
  [154,157,158,15,17,87,92,93,518,212,118,121,122,519,67,73,203,218,77],
  [154,157,158,15,17,67,70,204,75,82,216,203,118,86,328],
  [328,326,64,66,470],
  [86,91,522,118,121,336,317],
  [118,121,122,313,74,336,519,85],
  [154,156,157,158,15,74,75,76,77,326,204,85,64,487,472,268,119,137,284,287,50],
  [154,156,157,14,17,520,521,523,524,525,217,120,123,216,317,320,85],
  [154,156,158,14,15,210,322,76,85,86,218,496],
  [154,156,158,14,15,511,66,527,121,122,217,74,336,208,86],
  [154,157,158,15,17,528,87,92,93,518,212,208,122],
  [154,157,158,15,17,87,92,93,518,203,212,77,121,218],
  [154,156,157,158,14,15,17,526,96,529,67,73,530,204,81,82,210,203,121,86,213],
  [154,158,15,218,336],
  [154,157,17,531,84,88,90,514,64,66,532,119,121,322,326,96,216],
  [154,157,158,15,17,84,88,89,322,118,121,122,317,74,77,208,203,67],
  [154,157,158,15,17,208,203,67],
  [154,158,16,67,73,205,374,24,136,143,286,293,46],
  [157,158,118,121,122,313,74,75,76,77,535,86,91,536,366,136,139,286,274,49],
  [154,156,157,14,17,534,537,322,210,86,76,79,83,203,535,64,120,216],
  [154,157,158,15,17,517,533,94,99,538,87,90,92,93,518,212,122,208,67,73,530],
  [154,156,158,14,15,218,213,77],
  [154,158,15,16,121,122,540,66,69,73,208,74,78,79,80,211,446,24],
  [314,446],
  [154,15,16,49,51,436,233,260,147],
  [154,15,16,439,54,56,230,250,145],
  [154,15,543,544,48,436,233,146,147,330],
  [154,16,205,24,542,119,123,426,137,140,545,69,420,48,51,544],
  [154,158,15,16,546,64,66,218,119,123,406,420,48,51,52,439,54,230,237,144]
]
def hints_K14_d5_901_c2 : List (List ℕ) := [
  [146,147,425],
  [154,157,158,15,16,17,87,90,92,93,541,212,74,78,79,80,547,67,70,73,205,218,24,123,426,137,143,548,413,291,45,60,198,244,124],
  [67,70,515],
  [154,156,158,14,15,515,204,69,75,81,82,210,118,121,317,213,85],
  [154,157,158,15,17,118,122,505,216,86,74,208],
  [154,156,158,14,15,539,95,98,101,102,549,550,551,64,66,552,322,210,85,86,76,333,218],
  [154,157,158,15,17,86,87,204,75,78,216,208,120],
  [154,156,157,14,17,120,123,216,213,92,93,80,82,83,406,396,140,50,274],
  [154,156,158,14,15,16,90,92,93,217,208,102,78,79,80,205,218,24,119,406,137,143,420,548,45,291,198,59,125,245],
  [154,156,157,158,14,15,17,555,556,204,216,82,119,213],
  [154,156,158,14,15,74,75,77,204,213,93,123,208],
  [154,156,158,14,15,554,558,557,121,122,505,213,93,80,208],
  [154,156,158,14,15,558,217,123,213,540,82,92,204],
  [154,157,158,15,17,559,101,103,514,560,86,87,203,204,82],
  [154,157,17,85,86,87,203,470,77],
  [154,156,157,158,14,15,17,204,75,217,216,120],
  [154,156,157,14,17,561,95,96,97,514,562,563,92,93,540,203,123,77,217],
  [154,157,158,15,17,90,92,93,518,203,208,77,123,218],
  [154,156,157,158,14,15,17,216,119,120,218,217,88],
  [157,137,142,287,324,44],
  [157,567,293,44,270,287,136],
  [157,270,274,139],
  [568,121,569,44,293,292,143],
  [154,157,16,17,500,107,112,113,553,65,68,71,72,564,94,98,99,100,565,566,74,75,76,77,203,86,89,91,205,24,570,122,123,569,44,292,295,141],
  [154,156,157,158,14,15,217,74,75,76,214,107,567,293,44,274,287,134],
  [154,16,314,209,24,572,89,90,317,327],
  [89,90,340],
  [154,156,158,14,15,574,217,74,326,208,93],
  [154,156,14,575,71,213,99,100,573,88,91,92,217,327],
  [154,156,157,158,14,15,17,217,75,76,207,214,69],
  [154,158,15,76,326,214,68],
  [157,283,274,140],
  [154,156,14,16,210,215,79,81,24,579,44,295,294,138],
  [154,158,15,16,100,103,580,68,214,209,81,24,579,381,44,295],
  [154,158,15,576,105,112,577,88,89,90,578,581,322,218,71],
  [154,156,158,14,15,582,77,80,83,217,89,90,208,210,112,68,214],
  [154,156,157,158,14,15,17,217,88,90,314,218,216,71,112,212,214,79],
  [154,156,157,158,14,15,17,583,94,96,97,584,74,76,77,212,68,71,214,213,112],
  [60,63,266,264,148],
  [154,14,15,259,225,144],
  [154,156,14,44,48,49,50,284,134,136,587,57,586,202,160],
  [154,157,14,17,54,55,276,258,146],
  [154,156,157,14,16,17,199,35,41,306,202,148,53,304],
  [154,157,15,17,588,287,134,136,137,590,54,56,276,223,151],
  [154,157,158,14,17,287,134,135,136,137,589,439,199,46,35,42,159,240,586,220,128],
  [154,14,17,226,225,149],
  [154,157,158,17,105,112,591,68,69,592,44,49,50,286,134,137,593,60,63,276,257,146],
  [154,158,14,16,44,49,286,593,135,60,256,229,145],
  [593,439,57],
  [154,157,17,57,586,199,159],
  [154,156,14,17,597,226,278,151],
  [154,157,16,17,595,287,134,135,136,137,598,46,439,54,276,256,146],
  [154,14,15,17,54,56,57,225,148,150,223,222,108],
  [154,156,157,14,17,45,46,47,600,439,199,68,41,202],
  [134,136,598],
  [154,157,14,16,17,141,143,589,199,41,42,241,240,128],
  [154,157,14,16,17,603,598,138,140,589,199,41,42,241,240,128],
  [154,157,15,17,138,140,589,199,35,305,307,153],
  [154,157,14,17,601,602,287,104,105,107,585,316,86,604,68,596,51,53,605,598,143,589,199,35,305,306,151],
  [154,156,158,14,15,606,75,217,218,84,108,213],
  [154,156,157,158,14,15,17,607,77,217,218,84,90,108,320,216],
  [154,156,14,15,134,136,597,278,145,148,259,225,51],
  [154,14,16,54,56,229,228,148],
  [154,156,157,14,17,608,69,71,212,84,87,217,75,77,601,609,287,104,105,610,439,199,53,41,202],
  [154,156,157,14,17,217,84,90,584,108,216,320],
  [85,92,585,108,110,315],
  [612,611,74],
  [154,156,14,74,78,217,579,84,104,583],
  [154,156,158,14,15,585,84,86,217,208,75,112,318],
  [154,158,15,614,94,615,616,108,110,208,86,89,577],
  [154,158,15,616,108,110,208,86,89,577],
  [154,158,15,320,214],
  [104,108,110,619,84,86,87,588,68,69,599],
  [154,14,16,68,69,599,593,107,60,62,229,224,151],
  [154,16,17,60,63,222,228,150],
  [154,14,17,618,94,612,75,77,620,585,84,86,87,594,621,588,107,622,593,225,587,71,144,150,139,474,257],
  [154,156,157,14,15,17,613,617,44,48,49,50,623,74,217,612,84,90,94,583,108,216,69,593,60,222,237,150],
  [154,156,157,14,17,624,97,100,618,74,80,217,84,90,583,108,216,213,69],
  [154,156,14,625,96,99,103,618,74,217,84,583,108,110,619],
  [156,273,284,137],
  [157,287,270,136],
  [158,96,99,103,619,84,85,86,87,329,332,78,82,628,49,50,627,68,282,286,135],
  [154,156,157,158,14,15,17,206,85,214,212,68],
  [154,157,158,15,17,85,88,214,207,69],
  [134,135,271,295,24],
  [292,295,141],
  [154,157,17,207,84,90,633,24,271,275,138],
  [154,157,158,15,17,214,216,87],
  [154,157,17,84,85,87,207,335,94],
  [630,74,78,80,635,69,636,619,94,631,579,44,48,634],
  [154,156,158,14,15,214,69,338,213,88,80,206],
  [626,117,571,104,108,110,629,637,97,100,638,85,87,335],
  [154,156,14,84,85,217,117,571,206,110],
  [571,585,117],
  [154,156,158,14,15,217,89,208,94,97,612],
  [154,156,157,158,14,15,17,640,641,108,110,642,117,206,92,216,204,68,100,212],
  [154,156,157,14,17,641,212,108,71,213],
  [154,156,158,14,15,639,76,79,81,83,643,99,103,644,84,87,217,204,117],
  [154,156,14,84,85,87,217,329],
  [154,156,158,14,15,76,79,217,208,89],
  [154,157,158,15,17,208,212,89,71,338],
  [154,156,158,14,15,96,99,103,648,74,78,217,204,90],
  [156,273,280,140],
  [154,156,158,14,15,74,78,79,80,217,88,89,90,204,94,100,569,44,48,50,633,24,650,69,632,285],
  [154,156,158,14,15,645,114,120,571,104,108,110,646,649,651,206,88,91,92,217,208,336,94],
  [154,156,158,14,15,206,91,92,315,208,97],
  [154,15,16,44,49,50,593,60,230,237,144],
  [154,156,157,158,14,15,653,74,79,80,217,321,214,90,335,69,94,100,654,270,283,143],
  [154,156,158,14,15,652,116,119,123,571,104,108,110,646,655,96,99,103,647,214,341,68,74,328,217,90],
  [154,158,15,96,99,577,89,90,208,204,78],
  [293,292,143],
  [154,156,158,14,15,74,78,79,80,217,214,88,90,69,335,94,100,569,44,48,658,24,271,285,134],
  [154,156,14,656,115,118,121,122,571,104,108,110,646,657,659,206,88,92,217,577,336,94],
  [154,156,158,14,15,206,208,91],
  [154,156,158,14,15,16,571,104,108,110,661,74,78,79,80,204,213,90,92,93,69,71,205,446,24],
  [154,156,157,14,16,17,320,213,216,71,90,92,93,209,24,446,104,107,441,442,151,153,443,222],
  [154,157,16,17,74,78,79,80,663,105,108,112,211,24,658,44,47,579,88,91,207,627,69],
  [154,157,17,207,360,75,81,82,91,92,627,47,52,395,658,141,24,275],
  [154,158,15,16,105,108,112,665,88,89,218,75,76,77,211,379,627,24,292,47],
  [154,156,157,158,14,15,17,662,114,115,664,212,68,71,666,213,648,208,77,110,91,218]
]
def hints_K14_d5_901_c3 : List (List ℕ) := [
  [548,413,410,48],
  [154,156,158,14,15,200,202,39],
  [154,14,16,49,50,669,54,230,252,145],
  [154,14,17,222,252,152],
  [154,156,157,14,17,202,199,41],
  [154,14,16,672,54,55,252,224,151],
  [670,673,52,53,671,439,54],
  [154,16,17,406,140,143,668,71,674,44,45,46,439,54,222,230,147],
  [154,158,15,16,17,667,116,119,121,571,104,108,110,661,74,78,79,80,204,90,92,93,205,24,675,68,69,426,548,137,143,410,291,44,60,198,244,124],
  [154,157,158,15,17,208,74,78,204,114,116,317,216,110,69,207],
  [154,156,158,14,676,84,85,86,87,677,105,108,112,571,114,115,116,360,69,71,210,76,79,81,83,579,372,272,49],
  [85,87,335],
  [154,156,158,14,15,204,90,92,93,206,74,79,80,675],
  [154,156,157,14,17,660,95,98,101,102,678,117,120,122,123,571,104,108,110,679,320,680,75,78,216,206,92],
  [154,157,158,15,17,75,78,81,216,635,93,95,208],
  [154,157,158,15,17,216,92,93,579,208,44,79,80,658],
  [154,156,158,14,15,8,325,71,683,74,76,208,210,93],
  [154,157,158,15,17,684,102,214,76,79,216,208,93],
  [44,49,50,610,669],
  [154,156,157,158,14,15,16,17,682,211,24,685,95,97,214,76,79,83,216,213,92,71,686,287,283,137],
  [158,540,88,286,282,135],
  [154,156,157,14,16,17,687,68,69,213,325,77,82,83,211,24,633,46,688,97,574,207],
  [68,69,574,338],
  [157,287,274,134],
  [154,156,158,14,15,689,96,101,103,690,214,76,79,81,83,208,213,89,91,71,691,49,282,272,141],
  [154,158,15,16,214,682,76,211,683,24],
  [154,157,158,15,17,692,94,98,99,100,693,68,69,574,360,207,91,78,208],
  [154,16,17,24,159,161,201,239,54,126,243],
  [154,156,158,14,44,48,49,286,134,136,137,695,586,265,278,151],
  [154,157,158,14,15,17,68,69,340,94,95,97,218,74,75,76,77,696,287,134,137,589,439,199,53,35,305,306,151],
  [154,157,15,17,287,134,136,137,589,672,199,47,52,35,41,597,238,296,128],
  [154,156,14,698,44,48,50,622,284,134,137,278,695,151,265],
  [672,439,53],
  [154,157,158,15,17,697,682,216,74,76,77,208,94,95,97,699,71,686,287,137,700,54,56,276,223,151],
  [681,106,109,111,113,571,114,115,116,117,694,84,85,86,87,701,96,103,360,340,71],
  [154,156,157,158,14,15,17,207,84,213,214,83],
  [154,157,158,15,17,703,116,121,571,109,204,87,214,212,79],
  [154,157,158,15,17,96,99,101,103,704,114,119,571,207,109,90,204],
  [154,156,158,14,15,204,213,92,80,206],
  [154,157,17,114,118,119,120,571,104,109,636,706,94,98,100,207,212,89,90,74,79,650,47,52,632,633,285,24],
  [154,157,158,15,17,94,98,207,84,90,214,216,76],
  [154,156,157,14,17,84,90,213,216,77],
  [154,156,158,14,15,213,214,83],
  [158,286,285,51],
  [154,156,14,16,24,160,161,711,137,589,201,202,52],
  [51,52,669],
  [154,15,586,265,259,146],
  [134,136,137,589,713,714,46,47,669],
  [156,158,104,109,588,712,715,286,284,53],
  [156,158,286,284,53],
  [154,156,14,586,265,278,151],
  [712,717,134,136,137,589,718,46,47,669],
  [669,610,600,45],
  [154,156,14,17,720,46,51,610,622,244,202,226,124,41,151,267],
  [47,52,53,622,593],
  [154,156,157,14,17,708,709,207,95,97,710,85,86,87,216,74,76,77,206,115,117,716,686,719,106,722,720,721,46,715,610,160,202],
  [154,156,158,14,15,16,679,204,90,92,93,206,74,79,80,215,214,24,95,102,426,668,143],
  [635,630,74],
  [154,156,14,705,707,723,116,121,123,571,104,109,724,98,100,725,76,79,321,206],
  [154,157,158,15,17,110,112,218,216,92],
  [154,157,158,15,17,727,726,207,108,88,218],
  [154,157,158,15,17,207,214,84],
  [154,156,157,14,17,728,74,76,729,110,113,571,115,212,210,87],
  [154,158,15,730,75,81,727,635,214,108,85,218],
  [94,98,100,731,116,121,571,108,109,110,725,726,81],
  [154,156,157,14,17,571,108,110,726,75,78,216,206,92],
  [154,156,158,14,15,97,102,214,635,87,108,210],
  [154,158,15,214,635,85,108,218],
  [154,157,158,15,17,108,111,218,212,85],
  [154,156,157,14,17,213,216,87],
  [75,78,81,82,737,112,736,734],
  [156,280,284,134],
  [154,157,16,17,97,102,207,729,84,88,89,76,79,83,209,24,739,47,294,295,138],
  [154,158,15,319,218],
  [316,741,74,76,77,578,84,85,86,719,588],
  [154,157,17,105,108,111,112,740,742,95,207,728,84,90,326],
  [154,156,157,14,17,727,74,76,77,212,686,86,87,210,95,722,717,720,134,136,137,46,51,714,610,160,202],
  [154,156,14,76,77,210,213,87],
  [154,157,158,17,702,72,73,732,733,115,116,117,738,743,709,726,107,110,113,744,97,102,745,737,216,80,83,93,650,53,272,286,136],
  [154,156,14,110,112,113,571,709,117,217],
  [703,635,81],
  [154,156,14,747,748,105,108,111,571,115,117,738,734,217,83,88,89,739,579,50],
  [97,100,102,749,75,76,729,110,112,571,745,115],
  [154,156,157,15,17,107,110,112,113,571,115,117,212,84,85,86,87,340,94,95,686,717,700,136,57,610,45,47,259,144,147,197,196,131],
  [124,125,126,312],
  [154,157,158,15,17,134,135,136,137,257,145,146,147,752,297,298,38],
  [157,158,254,255,148],
  [9,753],
  [154,156,157,17,571,115,117,686,700,56,57,610,46,47,754,134,257,144,147,755,106,197,196,131],
  [154,156,158,16,669,54,256,146,147,195,196,132],
  [154,14,46,49,700,54,55,229,258,145],
  [154,14,16,756,104,717,135,137,758,757,47,50,700,54,229,256,145],
  [154,14,15,47,50,700,55,227,258,147],
  [154,156,158,17,669,56,257,146,147,195,196,132],
  [154,158,14,15,729,214,94,84,85,86,87,759,105,108,717,134,137,760,761,46,49,700,55,227,258,147],
  [154,156,157,14,17,74,75,76,77,751,762,95,98,207,90,709,108,571,210,115],
  [154,156,158,14,15,571,218,115,92,210],
  [154,157,17,737,709,82,207],
  [154,157,158,15,17,95,98,765,108,111,571,218,764,115,85,79,212],
  [108,736,571,115],
  [750,763,727,766,735,79,81,83,767,737,708],
  [154,156,157,158,14,15,17,216,87,90,92,93,217,95,98,102,208,79,80,406,668,143],
  [154,158,15,84,85,86,208,94,95,472],
  [154,157,158,15,17,746,65,66,67,768,116,121,123,571,104,108,109,110,682,769,74,76,77,770,212,214,102],
  [154,158,15,74,329,208,67],
  [154,156,158,14,15,214,84,85,86,87,772,217,650,67,73,53,726,286,78,136,272],
  [116,121,123,571,104,109,110,773,81,647,67,73,726],
  [66,73,702],
  [158,775,774,703,710,75,81,82,84,86,764,104,717,135,282,53,627,739,122],
  [65,72,702],
  [154,157,158,15,17,775,777,771,96,99,101,103,776,774,110,113,571,115,745,218,764,85,79,212],
  [154,156,14,775,647,217,94,84,213],
  [154,156,158,14,15,775,777,76,79,81,83,726,67,779,95,98,208,213,86],
  [154,156,157,14,17,775,777,212,213,80],
  [154,157,158,15,17,775,95,98,101,102,781,84,86,679,207,67,78,208],
  [154,156,158,14,15,775,217,84,89,213,208,80],
  [154,156,158,14,775,777,783,67,726,78,82,213,84,86,679,650,103,53,372,272],
  [154,156,14,784,96,97,781,84,679,217,67],
  [154,156,157,158,14,17,775,777,785,74,75,77,726,213,67,84,85,86,207,96,97,487,628,268,50,137,284],
  [154,157,17,775,777,74,75,212,207,84]
]
def hints_K14_d5_901_c4 : List (List ℕ) := [
  [154,156,157,14,17,775,84,85,217,207,67,78,206],
  [154,157,17,775,777,778,114,118,119,120,571,104,109,110,780,782,786,94,99,100,787,788,212,78,80,726,207,67,88,89,569,650,50],
  [64,70,702],
  [775,790,789,108,111,112,571,114,115,116,117,771,96,101,103,787,741]
]
def hints_K14_d5_901 : List (List ℕ) := [hints_K14_d5_901_c0, hints_K14_d5_901_c1, hints_K14_d5_901_c2, hints_K14_d5_901_c3, hints_K14_d5_901_c4].flatten

theorem orig_K14_d5_901_valid :
    checkStaticOrig 14 (stdBase 14) 5 901 db_K14_d5_901 boxes_K14_d5_901 = true := by
  decide +kernel

theorem steps_K14_d5_901_valid :
    checkRUPRange db_K14_d5_901 308 hints_K14_d5_901 = true := by
  decide +kernel

/-- Exact minimal-`Q₀` `d = 5` diagonal-lift theorem for `k = 15` (`K = 14, N = 15, Q₀ = 901`). -/
theorem diagLift_14_5_ge901 {Q : ℕ} (hQ : 901 ≤ Q) {m : Fin 14 → ℤ}
    (hm : WitnessFreeLift 14 Q 5 m) : DiagLift 14 5 m :=
  diagLift_of_staticRUP (nOrig := 308) (nTotal := 792) (emptyId := 791)
    (by decide) (by decide : Nat.Prime 5) (by decide : 5 ∣ 15)
    orig_K14_d5_901_valid (by decide +kernel)
    (fun m₀ h => by
      have h' := checkRUPRange_sound hints_K14_d5_901 308 h steps_K14_d5_901_valid
      have hlen : 308 + hints_K14_d5_901.length = 792 := by decide +kernel
      rwa [hlen] at h')
    (by decide) (by decide +kernel) hQ hm

/-- Full unconditional `k = 15` (`K = 14, N = 15 = 3 · 5`) tight-orbit theorem at exact minimal
`Q₀ = 901` via pure kernel `by decide +kernel` (zero `native_decide`, strictly standard axioms). -/
theorem hypTightH_14_ge901 : ∀ Q ≥ 901, HypTightH 14 Q := by
  intro Q hQ p hp hp15 m hm
  rcases factor_15 hp hp15 with ⟨rfl, h3⟩ | ⟨rfl, h5⟩
  · rw [h3] at hm ⊢
    exact diagLift_14_3_ge901 hQ hm
  · rw [h5] at hm ⊢
    exact diagLift_14_5_ge901 hQ hm

/-- Every primitive tight lift of `k = 15` (`K = 14, N = 15`) modulo any `Q ≥ 901`
(coprime to `15` or not) satisfies `LonelyRunner.HasLR v`. -/
theorem hasLR_tightLift14_ge901 {Q : ℕ} (hQ : 901 ≤ Q) {v : Fin 14 → ℕ}
    (hgcd : speedGcd v = 1) (hlift : IsTightLift 14 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H_nat (hypTightH_14_ge901 Q hQ) hgcd hlift

end LonelyRunner.CompositeTight
