import LonelyRunner.Sieve.CompositeTightK20
import LonelyRunner.Sieve.CompositeTightK21
import LonelyRunner.Sieve.CompositeTightQ0

namespace LonelyRunner.RoundThree
open CompositeTight

/-- A branch fixes a lift bit. A time rules out every completion of that branch.
    A diagonal leaf supplies the multiplier 1 + jQ. -/
inductive Tree (n : ℕ) where
  | split (i : Fin n) (l r : Tree n)
  | time (t : ℕ)
  | diag (j : ℕ)

variable {n : ℕ}
def put (a : Fin n → ℕ) (i : Fin n) (b : ℕ) : Fin n → ℕ :=
  fun j => if j.val == i.val then b else a j

def passes (n q t x : ℕ) : Bool :=
  decide (2*q ≤ (n+1) * distToIntNat (t*x) (2*q))

def check (q : ℕ) (base : Fin n → ℕ) (a : Fin n → ℕ) : Tree n → Bool
  | .split i l r => check q base (put a i 0) l && check q base (put a i 1) r
  | .time t => allFin n fun i =>
      (a i == 1 || passes n q t (base i)) && (a i == 0 || passes n q t (base i + q))
  | .diag j => allFin n fun i =>
      (a i < 2) && ((base i + q * a i) % (2*q) == ((1+q*j)*base i) % (2*q))

def Grid (n q : ℕ) (x : Fin n → ℤ) : Prop :=
  ∃ t : ℕ, ∀ i, 1 / ((n : ℝ)+1) ≤ distToInt (((t : ℤ) * x i : ℤ) / (↑(2*q : ℕ) : ℝ))

def Matches (q : ℕ) (base a : Fin n → ℕ) (x : Fin n → ℤ) : Prop :=
  ∀ i, ∃ b : ℕ, b < 2 ∧ (a i = 2 ∨ a i = b) ∧
    x i ≡ (↑(base i + q*b) : ℤ) [ZMOD (↑(2*q : ℕ) : ℤ)]

theorem sound {q : ℕ} (hq : 0 < q) (base : Fin n → ℕ) (x : Fin n → ℤ)
    (tr : Tree n) (a : Fin n → ℕ) (m : Matches q base a x)
    (ok : check q base a tr = true) :
    Grid n q x ∨ ∃ j : ℕ, ∀ i, x i ≡ (↑(1+q*j : ℕ) : ℤ) * (base i : ℤ)
        [ZMOD (↑(2*q : ℕ) : ℤ)] := by
  induction tr generalizing a with
  | split i l r il ir =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨b,hb,_,he⟩ := m i
    have mm : Matches q base (put a i b) x := by
      intro u
      by_cases h : u = i
      · subst u
        exact ⟨b,hb,Or.inr (by simp [put]),he⟩
      · have h' : u.val ≠ i.val := fun e => h (Fin.ext e)
        simpa [put,h'] using m u
    interval_cases b
    · exact il _ mm ok.1
    · exact ir _ mm ok.2
  | diag j =>
    right
    refine ⟨j,fun i => ?_⟩
    obtain ⟨b,hb,ha,he⟩ := m i
    rw [check, allFin_eq_true] at ok
    have hi := ok i
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    have : a i = b := by omega
    subst b
    have h : (base i + q*a i) ≡ (1+q*j)*base i [MOD 2*q] := hi.2
    have hh := Int.natCast_modEq_iff.mpr h
    rw [Nat.cast_mul (1+q*j)] at hh
    exact he.trans hh
  | time t =>
    left
    refine ⟨t,fun i => ?_⟩
    obtain ⟨b,hb,ha,he⟩ := m i
    rw [check, allFin_eq_true] at ok
    have hi := ok i
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, passes, decide_eq_true_eq] at hi
    have hp : 2*q ≤ (n+1) * distToIntNat (t*(base i + q*b)) (2*q) := by
      interval_cases b
      · simpa using hi.1.resolve_left (by omega)
      · simpa using hi.2.resolve_left (by omega)
    have hpos : 0 < 2*q := by omega
    have htest := (le_distToInt_nat_div_iff n t (base i + q*b) (2*q) hpos).mpr hp
    have hcon := badAt_congr (K:=n) (w:=fun _ => x i)
      (w':=fun _ => (↑(base i + q*b) : ℤ)) hpos (fun _ => he) (↑t) i
    by_contra h
    have hbad := hcon.mp (lt_of_not_ge h)
    unfold BadAt at hbad
    push_cast at hbad htest
    exact not_lt_of_ge htest hbad

theorem upgrade {q : ℕ} (hq : 0 < q) (he : 2 ∣ q) {base : Fin n → ℕ}
    (tr : Tree n) (ok : check q base (fun _ => 2) tr = true)
    {v : Fin n → ℕ} (ht : IsTightLiftBase n q base (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLiftBase n (2*q) base (fun i => (v i : ℤ)) := by
  obtain ⟨b,c,ε,σ,hbc,hε,hv⟩ := ht
  let x : Fin n → ℤ := fun i => ε (σ.symm i) * (c * (v (σ.symm i) : ℤ))
  have hx (i) : x (σ i) = ε i * (c * (v i : ℤ)) := by simp [x]
  have sq (i) (z : ℤ) : ε i * (ε i * z) = z := by
    rcases hε i with h | h <;> rw [h] <;> ring
  have m : Matches q base (fun _ => 2) x := by
    intro i
    obtain ⟨u,rfl⟩ := σ.surjective i
    have hc := ((hv u).mul_left c).mul_left (ε u)
    rw [show ε u * (c * (b * (ε u * (base (σ u) : ℤ)))) =
        b*c*(ε u * (ε u * (base (σ u) : ℤ))) by ring, sq] at hc
    have h := hc.trans (hbc.mul_right (base (σ u) : ℤ))
    rw [one_mul, ← hx] at h
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h.symm
    refine ⟨(z%2).toNat,by omega,Or.inl rfl,Int.modEq_iff_dvd.mpr ⟨-(z/2),?_⟩⟩
    push_cast
    rw [show x (σ u) = (base (σ u) : ℤ) + q*z by linarith,
      show (↑(z%2).toNat : ℤ) = z - 2*(z/2) by omega]
    ring
  rcases sound hq base x tr _ m ok with ⟨t,h⟩|⟨j,h⟩
  · left
    refine exists_pos_time_of_exists (one_div_pos.mpr (by positivity))
      ⟨(t : ℝ)*c / (↑(2*q : ℕ) : ℝ),fun i => ?_⟩
    have hi := h (σ i)
    rw [hx] at hi
    rcases hε i with h1|h1
    · rw [h1] at hi
      push_cast at hi ⊢
      convert hi using 2
      ring
    · rw [h1] at hi
      push_cast at hi ⊢
      rw [← distToInt_neg]
      convert hi using 2
      ring
  · right
    let M : ℤ := (↑(2*q : ℕ) : ℤ)
    have hs : M ∣ (q : ℤ)^2 := by
      obtain ⟨a,ha⟩ := he
      refine ⟨a,?_⟩
      simp only [M,ha,Nat.cast_mul,Nat.cast_ofNat]
      ring
    let B := b*(2-b*c)
    have iB : B*c ≡ 1 [ZMOD M] := by
      obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hbc
      apply Int.modEq_iff_dvd.mpr
      rw [show 1-B*c = (1-b*c)^2 by unfold B; ring,hz,mul_pow]
      exact dvd_mul_of_dvd_left hs _
    let J := (↑(1+q*j : ℕ) : ℤ)
    have iJ : J*(2-J) ≡ 1 [ZMOD M] := by
      apply Int.modEq_iff_dvd.mpr
      rw [show 1-J*(2-J) = (q : ℤ)^2*j^2 by unfold J; push_cast; ring]
      exact dvd_mul_of_dvd_left hs _
    refine ⟨B*J,c*(2-J),ε,σ,?_,hε,fun i => ?_⟩
    · rw [show B*J*(c*(2-J)) = (B*c)*(J*(2-J)) by ring]
      simpa only [one_mul] using iB.mul iJ
    · have h1 := ((h (σ i)).mul_left (ε i)).mul_left B
      rw [hx,sq,← mul_assoc] at h1
      have h2 := iB.symm.mul_right (v i : ℤ)
      rw [one_mul] at h2
      refine (h2.trans h1).trans ?_
      unfold Int.ModEq J
      congr 1
      ring

theorem standard {q : ℕ} (hq : 0 < q) (he : 2 ∣ q)
    (tr : Tree n) (ok : check q (stdBase n) (fun _ => 2) tr = true)
    {v : Fin n → ℕ} (ht : IsTightLift n q (fun i => (v i : ℤ))) :
    HasLR v ∨ IsTightLift n (2*q) (fun i => (v i : ℤ)) := by
  simp only [IsTightLift] at ht ⊢
  have hh : IsTightLiftBase n q (stdBase n) (fun i => (v i : ℤ)) := by
    simpa only [IsTightLiftBase,stdBase,Nat.cast_add,Nat.cast_one] using ht
  simpa only [IsTightLiftBase,stdBase,Nat.cast_add,Nat.cast_one] using upgrade hq he tr ok hh

end LonelyRunner.RoundThree

-- Generated example for the actual level-7 result.
namespace LonelyRunner.RoundThree
open CompositeTight
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def treeS21_3968 : Tree 20 := (.split 0 (.split 1 (.split 3 (.split 7 (.split 15 (.split 2 (.split 5 (.split 12 (.split 8 (.split 17 (.split 16 (.split 11 (.split 10 (.split 14 (.split 6 (.split 13 (.split 18 (.split 4 (.split 9 (.split 19 (.diag 0) (.time 3571)) (.time 767)) (.time 1521)) (.split 9 (.split 19 (.time 419) (.time 3571)) (.split 4 (.time 767) (.time 1259)))) (.time 2843)) (.split 13 (.time 1105) (.time 3413))) (.split 6 (.split 13 (.time 539) (.time 2843)) (.split 13 (.split 18 (.time 1047) (.split 9 (.split 19 (.time 419) (.time 3571)) (.split 4 (.time 767) (.time 1079)))) (.time 3413)))) (.time 717)) (.time 3321)) (.time 471)) (.time 3089)) (.split 17 (.split 11 (.time 911) (.time 3321)) (.time 3529))) (.split 18 (.time 629) (.split 9 (.split 19 (.split 8 (.split 17 (.time 419) (.time 3089)) (.split 17 (.split 6 (.split 13 (.split 14 (.time 597) (.time 539)) (.time 2843)) (.split 13 (.split 11 (.split 4 (.split 10 (.time 839) (.split 16 (.time 717) (.time 755))) (.split 10 (.split 14 (.time 1105) (.time 1079)) (.split 16 (.time 717) (.time 1215)))) (.time 3321)) (.time 3413))) (.time 3529))) (.time 3571)) (.split 4 (.split 10 (.time 767) (.split 16 (.split 11 (.time 717) (.split 17 (.time 3321) (.split 8 (.time 3089) (.time 3529)))) (.split 8 (.split 17 (.time 471) (.time 3089)) (.split 17 (.split 11 (.time 755) (.time 3321)) (.time 3529))))) (.time 1233))))) (.time 1369)) (.split 5 (.split 18 (.split 12 (.split 8 (.split 17 (.split 16 (.split 11 (.split 10 (.split 14 (.split 6 (.split 13 (.split 4 (.split 9 (.split 19 (.time 2545) (.time 3571)) (.time 767)) (.time 1521)) (.time 2843)) (.split 13 (.time 1105) (.time 3413))) (.split 6 (.split 13 (.time 539) (.time 2843)) (.split 13 (.time 1047) (.time 3413)))) (.time 717)) (.time 3321)) (.time 471)) (.time 3089)) (.split 17 (.split 11 (.time 911) (.time 3321)) (.time 3529))) (.time 629)) (.split 16 (.split 11 (.split 10 (.split 14 (.split 4 (.split 9 (.split 19 (.split 8 (.split 17 (.time 419) (.time 3089)) (.split 17 (.split 13 (.time 839) (.split 6 (.time 2843) (.time 3413))) (.time 3529))) (.time 3571)) (.time 767)) (.split 12 (.split 8 (.split 17 (.split 9 (.split 19 (.time 419) (.time 3571)) (.split 6 (.split 13 (.time 1521) (.time 2843)) (.split 13 (.time 1105) (.time 3413)))) (.time 3089)) (.split 17 (.time 911) (.time 3529))) (.split 9 (.split 19 (.split 8 (.split 17 (.time 419) (.time 3089)) (.split 17 (.split 6 (.split 13 (.time 597) (.time 2843)) (.split 13 (.time 1105) (.time 3413))) (.time 3529))) (.time 3571)) (.split 17 (.split 6 (.split 13 (.split 19 (.time 597) (.time 1561)) (.time 2843)) (.split 13 (.time 1105) (.time 3413))) (.split 8 (.time 3089) (.time 3529)))))) (.split 6 (.split 13 (.time 539) (.time 2843)) (.split 13 (.split 4 (.split 9 (.split 19 (.split 8 (.split 17 (.time 419) (.time 3089)) (.split 17 (.time 839) (.time 3529))) (.time 3571)) (.time 767)) (.time 1079)) (.time 3413)))) (.time 717)) (.split 17 (.time 3321) (.split 8 (.time 3089) (.time 3529)))) (.split 8 (.split 17 (.split 9 (.split 19 (.time 419) (.time 3571)) (.time 471)) (.time 3089)) (.split 17 (.split 11 (.split 12 (.time 911) (.split 6 (.split 13 (.split 14 (.split 19 (.time 597) (.split 9 (.time 3571) (.split 4 (.split 10 (.time 767) (.time 755)) (.time 1561)))) (.time 539)) (.time 2843)) (.split 13 (.split 4 (.split 10 (.split 9 (.split 19 (.time 839) (.time 3571)) (.time 767)) (.time 755)) (.split 10 (.split 14 (.time 1105) (.time 1079)) (.split 9 (.split 19 (.split 14 (.time 1845) (.time 3605)) (.time 3571)) (.time 1561)))) (.time 3413)))) (.time 3321)) (.time 3529))))) (.time 2695))) (.time 3477)) (.time 3011)) (.time 2067)) (.time 3841)) (.split 1 (.split 3 (.split 7 (.split 15 (.split 2 (.split 5 (.split 12 (.split 13 (.split 14 (.time 275) (.time 299)) (.split 6 (.time 2843) (.time 3413))) (.split 18 (.split 19 (.time 199) (.split 9 (.time 3571) (.time 629))) (.split 9 (.split 19 (.split 10 (.split 11 (.time 359) (.time 377)) (.split 8 (.split 17 (.time 419) (.time 3089)) (.split 17 (.split 6 (.split 13 (.split 14 (.time 275) (.time 539)) (.time 2843)) (.split 13 (.split 14 (.time 275) (.split 11 (.split 16 (.time 717) (.split 4 (.time 755) (.time 1215))) (.time 3321))) (.time 3413))) (.time 3529)))) (.time 3571)) (.split 4 (.split 10 (.split 11 (.time 359) (.split 17 (.time 3321) (.split 8 (.time 3089) (.time 3529)))) (.split 16 (.split 11 (.time 717) (.split 17 (.time 3321) (.split 8 (.time 3089) (.time 3529)))) (.split 8 (.split 17 (.time 471) (.time 3089)) (.split 17 (.split 11 (.time 755) (.time 3321)) (.time 3529))))) (.time 1233))))) (.time 1369)) (.split 5 (.split 18 (.split 19 (.time 199) (.split 9 (.time 3571) (.split 12 (.split 13 (.split 14 (.time 275) (.time 299)) (.split 6 (.time 2843) (.time 3413))) (.time 629)))) (.split 16 (.split 11 (.split 12 (.split 13 (.split 14 (.time 275) (.time 299)) (.split 6 (.time 2843) (.time 3413))) (.split 10 (.time 359) (.time 717))) (.split 17 (.time 3321) (.split 8 (.time 3089) (.time 3529)))) (.split 8 (.split 17 (.split 9 (.split 19 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.time 275) (.time 299)) (.split 6 (.time 2843) (.time 3413))) (.time 359)) (.time 377)) (.time 419)) (.time 3571)) (.time 471)) (.time 3089)) (.split 17 (.split 11 (.split 12 (.split 13 (.split 14 (.time 275) (.time 299)) (.split 6 (.time 2843) (.time 3413))) (.split 10 (.time 359) (.split 4 (.time 755) (.split 9 (.split 19 (.split 6 (.split 13 (.split 14 (.time 275) (.time 539)) (.time 2843)) (.split 13 (.split 14 (.time 275) (.diag 1)) (.time 3413))) (.time 3571)) (.time 1561))))) (.time 3321)) (.time 3529))))) (.time 2695))) (.time 3477)) (.time 3011)) (.time 2067)) (.time 179)))
private theorem checkedS21_3968 : check 3968 (stdBase 20) (fun _ => 2) treeS21_3968 = true := by decide +kernel
theorem closeS21_3968 {v : Fin 20 → ℕ} (hg : speedGcd v = 1)
    (h : IsTightLift 20 3968 (fun i => (v i : ℤ))) : HasLR v := by
  rcases standard (by decide : 0 < 3968) (by decide) treeS21_3968 checkedS21_3968 h with good | nextLift
  · exact good
  · exact hasLR_tightLift20_ge7141 (by decide : 7141 ≤ 7936) hg nextLift
#print axioms closeS21_3968

end LonelyRunner.RoundThree
