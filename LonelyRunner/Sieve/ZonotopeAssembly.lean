module

public import LonelyRunner.Sieve.ExtAssembly
public import LonelyRunner.Sieve.ExtAssemblyHigh
public import LonelyRunner.Sieve.ProductBoundExtHigh
public import LonelyRunner.Sieve.ZonotopeL4

@[expose] public section

/-!
# Zonotope & Non-Euclidean Flag Assembly (`DualCap + 2D-Voronoi` + Unconditional `L₄`)

This module glues the proved non-Euclidean flag bounds in `LonelyRunner.Sieve.ZonotopeL4`
into ready-to-use speed-product bounds, prime thresholds, and sharded sieve assemblers,
without modifying any frozen Euclidean file (`ProductBound`, `ProductBoundExt`,
`ProductBoundExtHigh`, `ExtAssembly`, `ExtAssemblyHigh`).

## Contents

1. **Section 1 — Unconditional `DualCap + 2D HKZ Voronoi` (`k = 7..19`, zero `H₀` recertification):**
   * Universal pack/power assembler `posInt_of_primeDivs_pow`.
   * Concrete drop-in bounds `ellipsoid_speed_product_bound_dual_v2_{six..eighteen}`
     using the exact published `H₀` values (`101..1739`) and `flagKDual n`.
   * Tightened prime lists, certified thresholds, and sharded assemblers where `flagKDual n`
     drops the top prime off the Euclidean greedy list:
     - `k = 13` (`n = 12`): `primesTwelveDual` (55 primes, max `283`, **drops `p = 293`**)
     - `k = 17` (`n = 16`): `primesSixteenDual` (105 primes, max `613`, **drops `p = 617`**)
     - `k = 18` (`n = 17`): `primesSeventeenDual` (120 primes, max `709`, **drops `p = 719`**)

2. **Section 2 — `K = 1` High-`S` Ellipsoid Bounds (`n = 14..18`):**
   * `ellipsoid_bound_of_S_ge`: eliminates AM-GM on `S = ∑ shapeW(u_i)` whenever
     `S ≥ S_lo`, giving an elementary `K = 1` lower bound using tiny 8-digit `(Cm0, Cp0)`.

3. **Section 3 — Pure-Kernel 1D Cube-Witness `hpair4` Verifier (zero `rpow`):**
   * `hpair4_of_S_le_cert`: proves the pairwise `Q`-weighted Hölder inequality for ALL `i ≠ j`
     whenever `S ≤ S_hi` from a pure-kernel `by decide` 1D interval certificate, feeding
     directly into `ZonotopeL4.pair4_of_cube_witness`.

4. **Sections 4–5 — Unconditional `L₄` Bounds & Assemblers for ALL `k = 15..19` (`n = 14..18`):**
   * Multi-bucket `S`-split combining `L₄` certificates (`S ≤ S_dc`) with `DualCap + 2D-Voronoi`
     (`S > S_dc`) — note that for `k = 7..14` (`n = 6..13`), `L₄` adds `+0.00` nats over `DualCap+V2`,
     so `ellipsoid_speed_product_bound_dual_v2_{six..thirteen}` are already optimal:
     - `k = 15` (`n = 14`): `log B = 411.05` (`−2.30` nats unconditional over Euclidean `413.35`)
     - `k = 16` (`n = 15`): `log B = 492.50` (`−2.81` nats unconditional over Euclidean `495.30`)
     - `k = 17` (`n = 16`): `log B = 582.44` (`−3.38` nats unconditional over Euclidean `585.83`)
     - `k = 18` (`n = 17`): `log B = 681.12` (`−4.00` nats unconditional over Euclidean `685.12`)
     - `k = 19` (`n = 18`): `log B = 788.84` (`−4.52` nats unconditional over Euclidean `793.36`),
       **unconditionally dropping `p = 827`** (`primesEighteenL4`, 135 primes, max `823`)!
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

namespace LonelyRunner

open scoped BigOperators

/-! ### Section 1: Universal Power Assembler & Unconditional `DualCap + 2D-Voronoi` (`k = 7..19`) -/

/-- Generic contradiction step: `D ∣ speedProd v`, `(speedProd v)^2 * C < 1`, and `1 ≤ D^2 * C`
imply `HasLR v`. Works for any positive rational constant `C` (`(H₀ * flagKDual n)^n`, `effPow17`, etc.). -/
theorem hasLR_of_dvd_speedProd_pow {n D : ℕ} {C : ℚ}
    (hC_nn : 0 ≤ C)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    (hbound : ¬ HasLR v → ((speedProd v : ℚ) ^ 2) * C < 1)
    (hdvd : D ∣ speedProd v)
    (hD : 1 ≤ ((D : ℚ) ^ 2) * C) :
    HasLR v := by
  by_contra hce
  have hlt := hbound hce
  have hprod_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv_pos i
  have hD_leQ : (D : ℚ) ≤ (speedProd v : ℚ) := Nat.cast_le.mpr (Nat.le_of_dvd hprod_pos hdvd)
  have hsq_le : (D : ℚ) ^ 2 ≤ (speedProd v : ℚ) ^ 2 := by
    have hnn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    nlinarith
  have hmul_le : ((D : ℚ) ^ 2) * C ≤ ((speedProd v : ℚ) ^ 2) * C :=
    mul_le_mul_of_nonneg_right hsq_le hC_nn
  linarith

/-- **Universal Heterogeneous Sieve Assembly for Arbitrary Product Constant `C ≥ 0`:**
generalizes `ExtAssembly.posInt_of_primeDivs` to any non-Euclidean bound
`((speedProd v : ℚ) ^ 2) * C < 1` (e.g., `DualCap + 2D-Voronoi` or unconditional `L₄`). -/
theorem posInt_of_primeDivs_pow {n : ℕ} {C : ℚ} (hn : 1 ≤ n)
    (hC_nn : 0 ≤ C)
    (ms : List ℕ)
    (hdiv : ∀ m ∈ ms, ∀ v : Fin n → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → m ∣ speedProd v)
    (hbound : ∀ {v : Fin n → ℕ}, (∀ i, 0 < v i) → speedGcd v = 1 →
      ¬ HasLR v → ((speedProd v : ℚ) ^ 2) * C < 1)
    (hthresh : 1 ≤ ((extSieveLcm n ms : ℚ) ^ 2) * C) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  rw [lonelyRunnerPosInt_iff_hasLR]
  intro v hinj hpos
  have hdpos : 0 < speedGcd v := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / speedGcd v
  have hveq : v = fun i => speedGcd v * v' i :=
    funext fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  rw [hveq, hasLR_mul_iff hdpos]
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hdpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hdpos
  by_cases hLR : HasLR v'
  · exact hLR
  · have hbase : baseLcm n ∣ speedProd v' :=
      baseLcm_dvd_speedProd_of_not_hasLR hLR
    have hms : ∀ m ∈ ms, m ∣ speedProd v' := fun m hm =>
      hdiv m hm v' hinj' hpos' hLR
    have hdvd : extSieveLcm n ms ∣ speedProd v' := extSieveLcm_dvd hbase hms
    exact hasLR_of_dvd_speedProd_pow hC_nn hpos'
      (fun hce => hbound hpos' hprim hce) hdvd hthresh

/-- Kernel-computable `QPair` version of `flagCDual n r`. -/
def flagCDualQP (n r : ℕ) : QPair :=
  if r = n - 2 then QPair.mkQ 1 3
  else if r = n - 3 then
    QPair.sub (QPair.sub (QPair.flagBQP n (n - 1)) (QPair.mkQ 1 3)) (QPair.flagBQP n (n - 3))
  else QPair.flagCQP n r

theorem flagCDualQP_valid {n r : ℕ} (hn : 4 ≤ n) (hr : r < n - 1) :
    (flagCDualQP n r).valid := by
  unfold flagCDualQP
  split_ifs
  · decide
  · exact QPair.sub_valid (QPair.sub_valid (QPair.flagBQP_valid (by omega)) (by decide))
      (QPair.flagBQP_valid (by omega))
  · exact QPair.flagCQP_valid (by omega)

theorem toRat_flagCDualQP {n r : ℕ} (hn : 4 ≤ n) (hr : r < n - 1) :
    (flagCDualQP n r).toRat = flagCDual n r := by
  unfold flagCDualQP flagCDual
  split_ifs
  · simp [QPair.toRat, QPair.mkQ]
  · rw [QPair.toRat_sub (QPair.sub_valid (QPair.flagBQP_valid (by omega)) (by decide))
        (QPair.flagBQP_valid (by omega)),
      QPair.toRat_sub (QPair.flagBQP_valid (by omega)) (by decide),
      QPair.toRat_flagBQP (by omega), QPair.toRat_flagBQP (by omega)]
    simp [QPair.toRat, QPair.mkQ]
  · exact QPair.toRat_flagCQP (by omega)

/-- Reduced `QPair` multiplication using `Nat.gcd` to keep exact threshold fractions compact. -/
def QPair.reduce (q : QPair) : QPair :=
  let g := Nat.gcd q.num.natAbs q.den
  if g = 0 then q else ⟨q.num / (g : ℤ), q.den / g⟩

theorem QPair.reduce_valid {q : QPair} (hq : q.valid) : q.reduce.valid := by
  unfold QPair.reduce QPair.valid at *; dsimp only
  split_ifs with hg
  · exact hq
  · have hgdvd : Nat.gcd q.num.natAbs q.den ∣ q.den := Nat.gcd_dvd_right _ _
    have hg_pos : 0 < Nat.gcd q.num.natAbs q.den := Nat.pos_of_ne_zero hg
    have hle : Nat.gcd q.num.natAbs q.den ≤ q.den := Nat.le_of_dvd hq hgdvd
    exact Nat.div_pos hle hg_pos

theorem QPair.toRat_reduce {q : QPair} (hq : q.valid) : q.reduce.toRat = q.toRat := by
  unfold QPair.reduce QPair.toRat QPair.valid at *; dsimp only
  split_ifs with hg
  · rfl
  · set g := Nat.gcd q.num.natAbs q.den
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hg
    have hg_dvd_den : g ∣ q.den := Nat.gcd_dvd_right _ _
    have hg_dvd_num : (g : ℤ) ∣ q.num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hq_den0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
    have hdiv_pos : 0 < q.den / g := Nat.div_pos (Nat.le_of_dvd hq hg_dvd_den) hg_pos
    have hdiv0 : ((q.den / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hdiv_pos)
    have hgQ0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
    rw [div_eq_div_iff hdiv0 hq_den0]
    have hnum_eq : ((q.num / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (q.num : ℚ) := by
      have := Int.ediv_mul_cancel hg_dvd_num
      exact_mod_cast this
    have hden_eq : ((q.den / g : ℕ) : ℚ) * (g : ℚ) = (q.den : ℚ) := by
      have := Nat.div_mul_cancel hg_dvd_den
      exact_mod_cast this
    apply mul_right_cancel₀ hgQ0
    calc ((q.num / (g : ℤ) : ℤ) : ℚ) * (q.den : ℚ) * (g : ℚ)
        = (((q.num / (g : ℤ) : ℤ) : ℚ) * (g : ℚ)) * (q.den : ℚ) := by ring
      _ = (q.num : ℚ) * (q.den : ℚ) := by rw [hnum_eq]
      _ = (q.num : ℚ) * (((q.den / g : ℕ) : ℚ) * (g : ℚ)) := by rw [hden_eq]
      _ = (q.num : ℚ) * ((q.den / g : ℕ) : ℚ) * (g : ℚ) := by ring

/-- Exact reduced `QPair` value of `flagKDual n`. -/
def flagKDualQP (n : ℕ) : QPair :=
  let rec go (k : ℕ) (acc : QPair) : QPair :=
    match k with
    | 0 => acc
    | m + 1 => go m (QPair.reduce (QPair.mul acc (flagCDualQP n m)))
  go (n - 1) (QPair.ofNat 1)

theorem flagKDualQP_go_valid {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk : k ≤ n - 1)
    {acc : QPair} (hacc : acc.valid) :
    (flagKDualQP.go n k acc).valid := by
  induction k generalizing acc with
  | zero => exact hacc
  | succ m ih =>
    unfold flagKDualQP.go
    exact ih (by omega) (QPair.reduce_valid (QPair.mul_valid hacc (flagCDualQP_valid hn (by omega))))

theorem toRat_flagKDualQP_go {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk : k ≤ n - 1)
    {acc : QPair} (hacc : acc.valid) :
    (flagKDualQP.go n k acc).toRat = acc.toRat * ∏ i : Fin k, flagCDual n i.1 := by
  induction k generalizing acc with
  | zero => simp [flagKDualQP.go]
  | succ m ih =>
    unfold flagKDualQP.go
    have hstep := QPair.mul_valid hacc (flagCDualQP_valid (r := m) hn (by omega))
    rw [ih (by omega) (QPair.reduce_valid hstep), QPair.toRat_reduce hstep,
      QPair.toRat_mul, toRat_flagCDualQP (r := m) hn (by omega), Fin.prod_univ_castSucc]
    simp [mul_assoc, mul_comm, mul_left_comm]

theorem flagKDualQP_valid {n : ℕ} (hn : 4 ≤ n) : (flagKDualQP n).valid :=
  flagKDualQP_go_valid hn (n - 1) le_rfl (QPair.ofNat_valid 1)

theorem toRat_flagKDualQP {n : ℕ} (hn : 4 ≤ n) : (flagKDualQP n).toRat = flagKDual n := by
  unfold flagKDualQP flagKDual
  rw [toRat_flagKDualQP_go hn (n - 1) le_rfl (QPair.ofNat_valid 1), QPair.toRat_ofNat]; simp

/-- Fast kernel `QPair` power `(q.num ^ k, q.den ^ k)` for exact threshold certificates. -/
def QPair.powNat (q : QPair) (k : ℕ) : QPair := ⟨q.num ^ k, q.den ^ k⟩

theorem QPair.powNat_valid {q : QPair} (hq : q.valid) (k : ℕ) : (q.powNat k).valid :=
  pow_pos hq k

theorem QPair.toRat_powNat (q : QPair) (k : ℕ) : (q.powNat k).toRat = q.toRat ^ k := by
  unfold QPair.powNat QPair.toRat; rw [div_pow]; push_cast; rfl

theorem threshold_of_qpair {D : ℕ} {C : ℚ} {cQP : QPair}
    (hc_v : cQP.valid) (hc_eq : cQP.toRat = C)
    (hchk : QPair.leB (QPair.ofNat 1) (QPair.mul (QPair.sq (QPair.ofNat D)) cQP) = true) :
    1 ≤ ((D : ℚ) ^ 2) * C := by
  have hv := QPair.mul_valid (QPair.sq_valid (QPair.ofNat_valid D)) hc_v
  have hle := (QPair.leB_iff (QPair.ofNat_valid 1) hv).mp hchk
  rw [QPair.toRat_ofNat, QPair.toRat_mul, QPair.toRat_sq, QPair.toRat_ofNat, hc_eq] at hle
  simpa using hle

/-! #### Shared `H₀` Bernstein Factors for `n = 17` and `n = 18` (reused in `DualCap+V2` and `L₄`) -/

theorem hmid_seventeen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((1149652945331041548834299576318 : ℚ) : ℝ) * x ^ (2 * 10 - 2 * 1) ≤
      (shapeQ x) ^ (17 * 10 - 1) := by
  -- Middle factor: `A = 169`, `B = 18`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 169) (B := 18) (r₁l := (14 / 219)) (r₁h := (25 / 391))
      (r₂l := (183 / 208)) (r₂h := (205 / 233)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (14 / 219 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (14 / 219 : ℝ) ^ 2 := by norm_num
        suffices h : (14 / 219 : ℝ) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (14 / 219 : ℝ) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((18 : ℝ) * ((14 / 219 : ℝ) - x) ^2 +
              (3656 / 219 : ℝ) * ((14 / 219 : ℝ) - x) * x +
              (86 / 47961 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (18 : ℝ) * ((14 / 219 : ℝ) - x) ^2 +
              (3656 / 219 : ℝ) * ((14 / 219 : ℝ) - x) * x +
              (86 / 47961 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (25 / 391 : ℝ) := by linarith
        have hb : 0 ≤ (183 / 208 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((183 / 208 : ℝ) - (25 / 391 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((183 / 208 : ℝ) - (25 / 391 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((183 / 208 : ℝ) - (25 / 391 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            (192 / 152881 : ℝ) * ((183 / 208 : ℝ) - x) ^2 +
              (8661799 / 40664 : ℝ) * ((183 / 208 : ℝ) - x) * (x - (25 / 391 : ℝ)) +
              (3 / 1352 : ℝ) * (x - (25 / 391 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (205 / 233 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (205 / 233 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (205 / 233 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (205 / 233 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((172 / 54289 : ℝ) * ((1 : ℝ) - x) ^2 +
              (7312 / 233 : ℝ) * ((1 : ℝ) - x) * (x - (205 / 233 : ℝ)) +
              (36 : ℝ) * (x - (205 / 233 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (172 / 54289 : ℝ) * ((1 : ℝ) - x) ^2 +
              (7312 / 233 : ℝ) * ((1 : ℝ) - x) * (x - (205 / 233 : ℝ)) +
              (36 : ℝ) * (x - (205 / 233 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

theorem hpair_seventeen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((4428803573224240697880918971843438674702040887928905083734048564124027 : ℚ) : ℝ) *
        x ^ (4 * 10 - 2 * 4) * ((17 : ℝ) - 2 * x) ^ (2 * 10 * (17 - 1)) ≤
      (shapeQ x) ^ (17 * 10 - 4) * ((17 : ℝ) ^ 2 - 2 * (17 : ℝ) * x - x ^ 2) ^ (17 * 10) := by
  -- Pair factor: `M = 170`, `Ap = 166`, `Bp = 32`, `Cp = 320`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 17) (M := 170) (Ap := 166) (Bp := 32) (Cp := 320)
      (z₁l := (39 / 307)) (z₁h := (31 / 244)) (z₂l := (87 / 97)) (z₂h := (235 / 262))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (39 / 307 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (39 / 307 : ℝ) ^ 5 := by norm_num
        suffices h : (39 / 307 : ℝ) ^ 5 * pairDerivPoly 17 170 166 32 320 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (39 / 307 : ℝ) ^ 5 * pairDerivPoly 17 170 166 32 320 x =
            -((157216 : ℝ) * ((39 / 307 : ℝ) - x) ^5 +
              (185151896 / 307 : ℝ) * ((39 / 307 : ℝ) - x) ^4 * x +
              (81668086768 / 94249 : ℝ) * ((39 / 307 : ℝ) - x) ^3 * x ^2 +
              (15989253158488 / 28934443 : ℝ) * ((39 / 307 : ℝ) - x) ^2 * x ^3 +
              (1172410241610032 / 8882874001 : ℝ) * ((39 / 307 : ℝ) - x) * x ^4 +
              (33204391879312 / 2727042318307 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (157216 : ℝ) * ((39 / 307 : ℝ) - x) ^5 +
              (185151896 / 307 : ℝ) * ((39 / 307 : ℝ) - x) ^4 * x +
              (81668086768 / 94249 : ℝ) * ((39 / 307 : ℝ) - x) ^3 * x ^2 +
              (15989253158488 / 28934443 : ℝ) * ((39 / 307 : ℝ) - x) ^2 * x ^3 +
              (1172410241610032 / 8882874001 : ℝ) * ((39 / 307 : ℝ) - x) * x ^4 +
              (33204391879312 / 2727042318307 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (31 / 244 : ℝ) := by linarith
        have hb : 0 ≤ (87 / 97 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((87 / 97 : ℝ) - (31 / 244 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((87 / 97 : ℝ) - (31 / 244 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((87 / 97 : ℝ) - (31 / 244 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x =
            (22800090265 / 13513540816 : ℝ) * ((87 / 97 : ℝ) - x) ^5 +
              (17179425665076261 / 21488745232 : ℝ) * ((87 / 97 : ℝ) - x) ^4 * (x - (31 / 244 : ℝ)) +
              (39085676712760121 / 17085313832 : ℝ) * ((87 / 97 : ℝ) - x) ^3 * (x - (31 / 244 : ℝ)) ^2 +
              (14785428844748061 / 6792112466 : ℝ) * ((87 / 97 : ℝ) - x) ^2 * (x - (31 / 244 : ℝ)) ^3 +
              (3719853438588416 / 5400286141 : ℝ) * ((87 / 97 : ℝ) - x) * (x - (31 / 244 : ℝ)) ^4 +
              (140591849840 / 8587340257 : ℝ) * (x - (31 / 244 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (235 / 262 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (235 / 262 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (235 / 262 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (235 / 262 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x =
            -((726530561836 / 38579489651 : ℝ) * ((1 : ℝ) - x) ^5 +
              (27181599456139 / 294499921 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (235 / 262 : ℝ)) +
              (852843266551 / 2248091 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (235 / 262 : ℝ)) ^2 +
              (10025959970 / 17161 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (235 / 262 : ℝ)) ^3 +
              (52329872 / 131 : ℝ) * ((1 : ℝ) - x) * (x - (235 / 262 : ℝ)) ^4 +
              (102320 : ℝ) * (x - (235 / 262 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (726530561836 / 38579489651 : ℝ) * ((1 : ℝ) - x) ^5 +
              (27181599456139 / 294499921 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (235 / 262 : ℝ)) +
              (852843266551 / 2248091 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (235 / 262 : ℝ)) ^2 +
              (10025959970 / 17161 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (235 / 262 : ℝ)) ^3 +
              (52329872 / 131 : ℝ) * ((1 : ℝ) - x) * (x - (235 / 262 : ℝ)) ^4 +
              (102320 : ℝ) * (x - (235 / 262 : ℝ)) ^5 by positivity])
      (pair_hbox_of_nat 17 170 166 32 320
        4428803573224240697880918971843438674702040887928905083734048564124027
        39 307 31 244 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (pair_hbox_of_nat 17 170 166 32 320
        4428803573224240697880918971843438674702040887928905083734048564124027
        87 97 235 262 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (pair_hat1_of_nat (n := 17) (by omega) (by decide))

theorem hmid_eighteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((3561345109903368910473506112174 : ℚ) : ℝ) * x ^ (2 * 10 - 2 * 1) ≤
      (shapeQ x) ^ (18 * 10 - 1) := by
  -- Middle factor: `A = 179`, `B = 18`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 179) (B := 18) (r₁l := (17 / 285)) (r₁h := (21 / 352))
      (r₂l := (197 / 222)) (r₂h := (134 / 151)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (17 / 285 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (17 / 285 : ℝ) ^ 2 := by norm_num
        suffices h : (17 / 285 : ℝ) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (17 / 285 : ℝ) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((18 : ℝ) * ((17 / 285 : ℝ) - x) ^2 +
              (4786 / 285 : ℝ) * ((17 / 285 : ℝ) - x) * x +
              (44 / 16245 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (18 : ℝ) * ((17 / 285 : ℝ) - x) ^2 +
              (4786 / 285 : ℝ) * ((17 / 285 : ℝ) - x) * x +
              (44 / 16245 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (21 / 352 : ℝ) := by linarith
        have hb : 0 ≤ (197 / 222 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((197 / 222 : ℝ) - (21 / 352 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((197 / 222 : ℝ) - (21 / 352 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((197 / 222 : ℝ) - (21 / 352 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            (3 / 30976 : ℝ) * ((197 / 222 : ℝ) - x) ^2 +
              (4550897 / 19536 : ℝ) * ((197 / 222 : ℝ) - x) * (x - (21 / 352 : ℝ)) +
              (44 / 12321 : ℝ) * (x - (21 / 352 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (134 / 151 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (134 / 151 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (134 / 151 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (134 / 151 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((110 / 22801 : ℝ) * ((1 : ℝ) - x) ^2 +
              (4786 / 151 : ℝ) * ((1 : ℝ) - x) * (x - (134 / 151 : ℝ)) +
              (36 : ℝ) * (x - (134 / 151 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (110 / 22801 : ℝ) * ((1 : ℝ) - x) ^2 +
              (4786 / 151 : ℝ) * ((1 : ℝ) - x) * (x - (134 / 151 : ℝ)) +
              (36 : ℝ) * (x - (134 / 151 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

theorem hpair_eighteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((107011264384096327318489881511242064342466764335255251990498810068309815 : ℚ) : ℝ) *
        x ^ (4 * 10 - 2 * 4) * ((18 : ℝ) - 2 * x) ^ (2 * 10 * (18 - 1)) ≤
      (shapeQ x) ^ (18 * 10 - 4) * ((18 : ℝ) ^ 2 - 2 * (18 : ℝ) * x - x ^ 2) ^ (18 * 10) := by
  -- Pair factor: `M = 180`, `Ap = 176`, `Bp = 32`, `Cp = 340`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 18) (M := 180) (Ap := 176) (Bp := 32) (Cp := 340)
      (z₁l := (47 / 400)) (z₁h := (2 / 17)) (z₂l := (353 / 390)) (z₂h := (229 / 253))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (47 / 400 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (47 / 400 : ℝ) ^ 5 := by norm_num
        suffices h : (47 / 400 : ℝ) ^ 5 * pairDerivPoly 18 180 176 32 340 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (47 / 400 : ℝ) ^ 5 * pairDerivPoly 18 180 176 32 340 x =
            -((186624 : ℝ) * ((47 / 400 : ℝ) - x) ^5 +
              (17967744 / 25 : ℝ) * ((47 / 400 : ℝ) - x) ^4 * x +
              (10369274769 / 10000 : ℝ) * ((47 / 400 : ℝ) - x) ^3 * x ^2 +
              (5314340010417 / 8000000 : ℝ) * ((47 / 400 : ℝ) - x) ^2 * x ^3 +
              (127617079697117 / 800000000 : ℝ) * ((47 / 400 : ℝ) - x) * x ^4 +
              (18068594998559 / 256000000000 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (186624 : ℝ) * ((47 / 400 : ℝ) - x) ^5 +
              (17967744 / 25 : ℝ) * ((47 / 400 : ℝ) - x) ^4 * x +
              (10369274769 / 10000 : ℝ) * ((47 / 400 : ℝ) - x) ^3 * x ^2 +
              (5314340010417 / 8000000 : ℝ) * ((47 / 400 : ℝ) - x) ^2 * x ^3 +
              (127617079697117 / 800000000 : ℝ) * ((47 / 400 : ℝ) - x) * x ^4 +
              (18068594998559 / 256000000000 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 17 : ℝ) := by linarith
        have hb : 0 ≤ (353 / 390 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((353 / 390 : ℝ) - (2 / 17 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((353 / 390 : ℝ) - (2 / 17 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((353 / 390 : ℝ) - (2 / 17 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x =
            (10739712 / 83521 : ℝ) * ((353 / 390 : ℝ) - x) ^5 +
              (17376708526096 / 16286595 : ℝ) * ((353 / 390 : ℝ) - x) ^4 * (x - (2 / 17 : ℝ)) +
              (571229157286952 / 186816825 : ℝ) * ((353 / 390 : ℝ) - x) ^3 * (x - (2 / 17 : ℝ)) ^2 +
              (231349111808151 / 79366625 : ℝ) * ((353 / 390 : ℝ) - x) ^2 * (x - (2 / 17 : ℝ)) ^3 +
              (22718587836557747 / 24580310625 : ℝ) * ((353 / 390 : ℝ) - x) * (x - (2 / 17 : ℝ)) ^4 +
              (160817480671 / 45112099500 : ℝ) * (x - (2 / 17 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (229 / 253 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (229 / 253 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (229 / 253 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (229 / 253 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x =
            -((8634887903376 / 1036579476493 : ℝ) * ((1 : ℝ) - x) ^5 +
              (1803722007504 / 16194277 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (229 / 253 : ℝ)) +
              (7397319796896 / 16194277 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (229 / 253 : ℝ)) ^2 +
              (44928726048 / 64009 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (229 / 253 : ℝ)) ^3 +
              (121173456 / 253 : ℝ) * ((1 : ℝ) - x) * (x - (229 / 253 : ℝ)) ^4 +
              (122448 : ℝ) * (x - (229 / 253 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (8634887903376 / 1036579476493 : ℝ) * ((1 : ℝ) - x) ^5 +
              (1803722007504 / 16194277 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (229 / 253 : ℝ)) +
              (7397319796896 / 16194277 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (229 / 253 : ℝ)) ^2 +
              (44928726048 / 64009 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (229 / 253 : ℝ)) ^3 +
              (121173456 / 253 : ℝ) * ((1 : ℝ) - x) * (x - (229 / 253 : ℝ)) ^4 +
              (122448 : ℝ) * (x - (229 / 253 : ℝ)) ^5 by positivity])
      (pair_hbox_of_nat 18 180 176 32 340
        107011264384096327318489881511242064342466764335255251990498810068309815
        47 400 2 17 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (pair_hbox_of_nat 18 180 176 32 340
        107011264384096327318489881511242064342466764335255251990498810068309815
        353 390 229 253 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (pair_hat1_of_nat (n := 18) (by omega) (by decide))

/-! #### Unconditional `DualCap + 2D HKZ Voronoi` Speed-Product Bounds (`k = 7..19`, `n = 6..18`) -/

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 6` (`k = 7`, `H₀ = 101`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_six
    (hprev : ∀ m < 6, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 6 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((101 : ℚ) * flagKDual 6) ^ 6) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 3) (p₁ := 12) (p₂ := 3) (pm := 1)
    (Cm := 116423) (Cp := 77007253800) (H₀ := 101)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev hv_pos hprim hce
  · -- Middle factor: `A = 17`, `B = 4`, exact roots `1/5` and `2/3`
    exact mid_bound_of_brackets (A := 17) (B := 4) (r₁l := 1 / 5) (r₁h := 1 / 5)
      (r₂l := 2 / 3) (r₂h := 2 / 3) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 18`, `Ap = 15`, `Bp = 6`, `Cp = 30`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 6) (M := 18) (Ap := 15) (Bp := 6) (Cp := 30)
      (z₁l := 39 / 100) (z₁h := 2 / 5) (z₂l := 3 / 4) (z₂h := 19 / 25)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (39 / 100 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (39 / 100 : ℝ) ^ 5 := by norm_num
        suffices h : (39 / 100 : ℝ) ^ 5 * pairDerivPoly 6 18 15 6 30 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (39 / 100 : ℝ) ^ 5 * pairDerivPoly 6 18 15 6 30 x =
            -((1296 : ℝ) * ((39 / 100 : ℝ) - x) ^ 5 +
              (107244 / 25 : ℝ) * x * ((39 / 100 : ℝ) - x) ^ 4 +
              (2606013 / 500 : ℝ) * x ^ 2 * ((39 / 100 : ℝ) - x) ^ 3 +
              (686084337 / 250000 : ℝ) * x ^ 3 * ((39 / 100 : ℝ) - x) ^ 2 +
              (13214573847 / 25000000 : ℝ) * x ^ 4 * ((39 / 100 : ℝ) - x) +
              (1526475537 / 500000000 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (1296 : ℝ) * ((39 / 100 : ℝ) - x) ^ 5 +
          (107244 / 25 : ℝ) * x * ((39 / 100 : ℝ) - x) ^ 4 +
          (2606013 / 500 : ℝ) * x ^ 2 * ((39 / 100 : ℝ) - x) ^ 3 +
          (686084337 / 250000 : ℝ) * x ^ 3 * ((39 / 100 : ℝ) - x) ^ 2 +
          (13214573847 / 25000000 : ℝ) * x ^ 4 * ((39 / 100 : ℝ) - x) +
          (1526475537 / 500000000 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 5 : ℝ) := by linarith
        have hb : 0 ≤ (3 / 4 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((3 / 4 : ℝ) - (2 / 5 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((3 / 4 : ℝ) - (2 / 5 : ℝ)) ^ 5 * pairDerivPoly 6 18 15 6 30 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((3 / 4 : ℝ) - (2 / 5 : ℝ)) ^ 5 * pairDerivPoly 6 18 15 6 30 x =
            (6048 / 625 : ℝ) * ((3 / 4 : ℝ) - x) ^ 5 +
            (299292 / 625 : ℝ) * (x - (2 / 5 : ℝ)) * ((3 / 4 : ℝ) - x) ^ 4 +
            (647073 / 500 : ℝ) * (x - (2 / 5 : ℝ)) ^ 2 * ((3 / 4 : ℝ) - x) ^ 3 +
            (477099 / 400 : ℝ) * (x - (2 / 5 : ℝ)) ^ 3 * ((3 / 4 : ℝ) - x) ^ 2 +
            (118503 / 320 : ℝ) * (x - (2 / 5 : ℝ)) ^ 4 * ((3 / 4 : ℝ) - x) +
            (567 / 256 : ℝ) * (x - (2 / 5 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (19 / 25 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (19 / 25 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (19 / 25 : ℝ)) ^ 5 * pairDerivPoly 6 18 15 6 30 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (19 / 25 : ℝ)) ^ 5 * pairDerivPoly 6 18 15 6 30 x =
            -((16142328 / 1953125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (116391528 / 390625 : ℝ) * (x - (19 / 25 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (19235376 / 15625 : ℝ) * (x - (19 / 25 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (1225584 / 625 : ℝ) * (x - (19 / 25 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (34488 / 25 : ℝ) * (x - (19 / 25 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (360 : ℝ) * (x - (19 / 25 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16142328 / 1953125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
          (116391528 / 390625 : ℝ) * (x - (19 / 25 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
          (19235376 / 15625 : ℝ) * (x - (19 / 25 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
          (1225584 / 625 : ℝ) * (x - (19 / 25 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
          (34488 / 25 : ℝ) * (x - (19 / 25 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
          (360 : ℝ) * (x - (19 / 25 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 7` (`k = 8`, `H₀ = 157`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_seven
    (hprev : ∀ m < 7, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 7 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((157 : ℚ) * flagKDual 7) ^ 7) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 5) (p₁ := 27) (p₂ := 4) (pm := 1)
    (Cm := 13554481815) (Cp := 921118332029731733327) (H₀ := 157)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev hv_pos hprim hce
  · -- Middle factor: `A = 34`, `B = 8`, exact roots `1/5` and `2/3`
    exact mid_bound_of_brackets (A := 34) (B := 8) (r₁l := 1 / 5) (r₁h := 1 / 5)
      (r₂l := 2 / 3) (r₂h := 2 / 3) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (fun x hx0 hx1 => by push_cast; nlinarith)
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 35`, `Ap = 31`, `Bp = 12`, `Cp = 60`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 7) (M := 35) (Ap := 31) (Bp := 12) (Cp := 60)
      (z₁l := 39 / 100) (z₁h := 2 / 5) (z₂l := 7 / 10) (z₂h := 71 / 100)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (39 / 100 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (39 / 100 : ℝ) ^ 5 := by norm_num
        suffices h : (39 / 100 : ℝ) ^ 5 * pairDerivPoly 7 35 31 12 60 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (39 / 100 : ℝ) ^ 5 * pairDerivPoly 7 35 31 12 60 x =
            -((4116 : ℝ) * ((39 / 100 : ℝ) - x) ^ 5 +
              (340599 / 25 : ℝ) * x * ((39 / 100 : ℝ) - x) ^ 4 +
              (8275617 / 500 : ℝ) * x ^ 2 * ((39 / 100 : ℝ) - x) ^ 3 +
              (2182006821 / 250000 : ℝ) * x ^ 3 * ((39 / 100 : ℝ) - x) ^ 2 +
              (5350844247 / 3125000 : ℝ) * x ^ 4 * ((39 / 100 : ℝ) - x) +
              (7149891357 / 250000000 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (4116 : ℝ) * ((39 / 100 : ℝ) - x) ^ 5 +
          (340599 / 25 : ℝ) * x * ((39 / 100 : ℝ) - x) ^ 4 +
          (8275617 / 500 : ℝ) * x ^ 2 * ((39 / 100 : ℝ) - x) ^ 3 +
          (2182006821 / 250000 : ℝ) * x ^ 3 * ((39 / 100 : ℝ) - x) ^ 2 +
          (5350844247 / 3125000 : ℝ) * x ^ 4 * ((39 / 100 : ℝ) - x) +
          (7149891357 / 250000000 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 5 : ℝ) := by linarith
        have hb : 0 ≤ (7 / 10 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((7 / 10 : ℝ) - (2 / 5 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((7 / 10 : ℝ) - (2 / 5 : ℝ)) ^ 5 * pairDerivPoly 7 35 31 12 60 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((7 / 10 : ℝ) - (2 / 5 : ℝ)) ^ 5 * pairDerivPoly 7 35 31 12 60 x =
            (6388 / 625 : ℝ) * ((7 / 10 : ℝ) - x) ^ 5 +
            (733358 / 625 : ℝ) * (x - (2 / 5 : ℝ)) * ((7 / 10 : ℝ) - x) ^ 4 +
            (2079001 / 625 : ℝ) * (x - (2 / 5 : ℝ)) ^ 2 * ((7 / 10 : ℝ) - x) ^ 3 +
            (4003349 / 1250 : ℝ) * (x - (2 / 5 : ℝ)) ^ 3 * ((7 / 10 : ℝ) - x) ^ 2 +
            (667919 / 625 : ℝ) * (x - (2 / 5 : ℝ)) ^ 4 * ((7 / 10 : ℝ) - x) +
            (72373 / 2500 : ℝ) * (x - (2 / 5 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (71 / 100 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (71 / 100 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (71 / 100 : ℝ)) ^ 5 * pairDerivPoly 7 35 31 12 60 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (71 / 100 : ℝ)) ^ 5 * pairDerivPoly 7 35 31 12 60 x =
            -((677961213 / 250000000 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (11957526383 / 12500000 : ℝ) * (x - (71 / 100 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (1128910833 / 250000 : ℝ) * (x - (71 / 100 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (9613599 / 1250 : ℝ) * (x - (71 / 100 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (141222 / 25 : ℝ) * (x - (71 / 100 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (1520 : ℝ) * (x - (71 / 100 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (677961213 / 250000000 : ℝ) * ((1 : ℝ) - x) ^ 5 +
          (11957526383 / 12500000 : ℝ) * (x - (71 / 100 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
          (1128910833 / 250000 : ℝ) * (x - (71 / 100 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
          (9613599 / 1250 : ℝ) * (x - (71 / 100 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
          (141222 / 25 : ℝ) * (x - (71 / 100 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
          (1520 : ℝ) * (x - (71 / 100 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 8` (`k = 9`, `H₀ = 228`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_eight
    (hprev : ∀ m < 8, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 8 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((228 : ℚ) * flagKDual 8) ^ 8) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 5) (p₁ := 31) (p₂ := 4) (pm := 1)
    (Cm := 52178495930) (Cp := 39898707439965704629625) (H₀ := 228)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev hv_pos hprim hce
  · -- Middle factor: `A = 39`, `B = 8`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 39) (B := 8) (r₁l := 5 / 32) (r₁h := 11 / 70)
      (r₂l := 7 / 10) (r₂h := 3 / 4) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (5 / 32 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (5 / 32 : ℝ) ^ 2 := by norm_num
        suffices h : (5 / 32 : ℝ) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (5 / 32 : ℝ) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            -((8 : ℝ) * ((5 / 32 : ℝ) - x) ^ 2 +
              (101 / 16 : ℝ) * x * ((5 / 32 : ℝ) - x) +
              (11 / 512 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (8 : ℝ) * ((5 / 32 : ℝ) - x) ^ 2 +
          (101 / 16 : ℝ) * x * ((5 / 32 : ℝ) - x) + (11 / 512 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (11 / 70 : ℝ) := by linarith
        have hb : 0 ≤ (7 / 10 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((7 / 10 : ℝ) - (11 / 70 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((7 / 10 : ℝ) - (11 / 70 : ℝ)) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((7 / 10 : ℝ) - (11 / 70 : ℝ)) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            (1 / 70 : ℝ) * ((7 / 10 : ℝ) - x) ^ 2 +
            (761 / 35 : ℝ) * (x - (11 / 70 : ℝ)) * ((7 / 10 : ℝ) - x) +
            (11 / 10 : ℝ) * (x - (11 / 70 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (3 / 4 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (3 / 4 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (3 / 4 : ℝ)) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (3 / 4 : ℝ)) ^ 2 *
            (-(2 * (39 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((39 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            -((7 / 8 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (25 / 2 : ℝ) * (x - (3 / 4 : ℝ)) * ((1 : ℝ) - x) +
              (16 : ℝ) * (x - (3 / 4 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (7 / 8 : ℝ) * ((1 : ℝ) - x) ^ 2 +
          (25 / 2 : ℝ) * (x - (3 / 4 : ℝ)) * ((1 : ℝ) - x) +
          (16 : ℝ) * (x - (3 / 4 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 40`, `Ap = 36`, `Bp = 12`, `Cp = 70`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 8) (M := 40) (Ap := 36) (Bp := 12) (Cp := 70)
      (z₁l := 7 / 25) (z₁h := 2 / 7) (z₂l := 4 / 5) (z₂h := 5 / 6)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (7 / 25 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (7 / 25 : ℝ) ^ 5 := by norm_num
        suffices h : (7 / 25 : ℝ) ^ 5 * pairDerivPoly 8 40 36 12 70 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (7 / 25 : ℝ) ^ 5 * pairDerivPoly 8 40 36 12 70 x =
            -((6144 : ℝ) * ((7 / 25 : ℝ) - x) ^ 5 +
              (547584 / 25 : ℝ) * x * ((7 / 25 : ℝ) - x) ^ 4 +
              (18181984 / 625 : ℝ) * x ^ 2 * ((7 / 25 : ℝ) - x) ^ 3 +
              (266961276 / 15625 : ℝ) * x ^ 3 * ((7 / 25 : ℝ) - x) ^ 2 +
              (1480133104 / 390625 : ℝ) * x ^ 4 * ((7 / 25 : ℝ) - x) +
              (69676616 / 1953125 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (6144 : ℝ) * ((7 / 25 : ℝ) - x) ^ 5 +
          (547584 / 25 : ℝ) * x * ((7 / 25 : ℝ) - x) ^ 4 +
          (18181984 / 625 : ℝ) * x ^ 2 * ((7 / 25 : ℝ) - x) ^ 3 +
          (266961276 / 15625 : ℝ) * x ^ 3 * ((7 / 25 : ℝ) - x) ^ 2 +
          (1480133104 / 390625 : ℝ) * x ^ 4 * ((7 / 25 : ℝ) - x) +
          (69676616 / 1953125 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 7 : ℝ) := by linarith
        have hb : 0 ≤ (4 / 5 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((4 / 5 : ℝ) - (2 / 7 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((4 / 5 : ℝ) - (2 / 7 : ℝ)) ^ 5 * pairDerivPoly 8 40 36 12 70 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((4 / 5 : ℝ) - (2 / 7 : ℝ)) ^ 5 * pairDerivPoly 8 40 36 12 70 x =
            (88992 / 2401 : ℝ) * ((4 / 5 : ℝ) - x) ^ 5 +
            (79790976 / 12005 : ℝ) * (x - (2 / 7 : ℝ)) * ((4 / 5 : ℝ) - x) ^ 4 +
            (159050592 / 8575 : ℝ) * (x - (2 / 7 : ℝ)) ^ 2 * ((4 / 5 : ℝ) - x) ^ 3 +
            (106909632 / 6125 : ℝ) * (x - (2 / 7 : ℝ)) ^ 3 * ((4 / 5 : ℝ) - x) ^ 2 +
            (24815232 / 4375 : ℝ) * (x - (2 / 7 : ℝ)) ^ 4 * ((4 / 5 : ℝ) - x) +
            (94464 / 625 : ℝ) * (x - (2 / 7 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (5 / 6 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (5 / 6 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (5 / 6 : ℝ)) ^ 5 * pairDerivPoly 8 40 36 12 70 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (5 / 6 : ℝ)) ^ 5 * pairDerivPoly 8 40 36 12 70 x =
            -((355351 / 1944 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (861293 / 324 : ℝ) * (x - (5 / 6 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (55019 / 6 : ℝ) * (x - (5 / 6 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (40031 / 3 : ℝ) * (x - (5 / 6 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (26692 / 3 : ℝ) * (x - (5 / 6 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (2248 : ℝ) * (x - (5 / 6 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (355351 / 1944 : ℝ) * ((1 : ℝ) - x) ^ 5 +
          (861293 / 324 : ℝ) * (x - (5 / 6 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
          (55019 / 6 : ℝ) * (x - (5 / 6 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
          (40031 / 3 : ℝ) * (x - (5 / 6 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
          (26692 / 3 : ℝ) * (x - (5 / 6 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
          (2248 : ℝ) * (x - (5 / 6 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)


/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 9` (`k = 10`, `H₀ = 316`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_nine
    (hprev : ∀ m < 9, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 9 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((316 : ℚ) * flagKDual 9) ^ 9) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 5) (p₁ := 36) (p₂ := 3) (pm := 1)
    (Cm := 175414543670) (Cp := 25135868799348572611125782) (H₀ := 316)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev hv_pos hprim hce
  · -- Middle factor: `A = 44`, `B = 8`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 44) (B := 8) (r₁l := (17 / 131)) (r₁h := (10 / 77))
      (r₂l := (10 / 13)) (r₂h := (37 / 48)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (17 / 131 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (17 / 131 : ℝ) ^ 2 := by norm_num
        suffices h : (17 / 131 : ℝ) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (17 / 131 : ℝ) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            -((8 : ℝ) * ((17 / 131 : ℝ) - x) ^ 2 +
              (872 / 131 : ℝ) * x * ((17 / 131 : ℝ) - x) +
              (64 / 17161 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (8 : ℝ) * ((17 / 131 : ℝ) - x) ^ 2 +
              (872 / 131 : ℝ) * x * ((17 / 131 : ℝ) - x) +
              (64 / 17161 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (10 / 77 : ℝ) := by linarith
        have hb : 0 ≤ (10 / 13 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((10 / 13 : ℝ) - (10 / 77 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((10 / 13 : ℝ) - (10 / 77 : ℝ)) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((10 / 13 : ℝ) - (10 / 77 : ℝ)) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            (8 / 5929 : ℝ) * ((10 / 13 : ℝ) - x) ^ 2 +
              (32784 / 1001 : ℝ) * (x - (10 / 77 : ℝ)) * ((10 / 13 : ℝ) - x) +
              (8 / 169 : ℝ) * (x - (10 / 77 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (37 / 48 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (37 / 48 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (37 / 48 : ℝ)) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (37 / 48 : ℝ)) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            -((5 / 144 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (71 / 6 : ℝ) * (x - (37 / 48 : ℝ)) * ((1 : ℝ) - x) +
              (16 : ℝ) * (x - (37 / 48 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (5 / 144 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (71 / 6 : ℝ) * (x - (37 / 48 : ℝ)) * ((1 : ℝ) - x) +
              (16 : ℝ) * (x - (37 / 48 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 45`, `Ap = 42`, `Bp = 14`, `Cp = 80`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 9) (M := 45) (Ap := 42) (Bp := 14) (Cp := 80)
      (z₁l := (8 / 27)) (z₁h := (59 / 199)) (z₂l := (33 / 43)) (z₂h := (10 / 13))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (8 / 27 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (8 / 27 : ℝ) ^ 5 := by norm_num
        suffices h : (8 / 27 : ℝ) ^ 5 * pairDerivPoly 9 45 42 14 80 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (8 / 27 : ℝ) ^ 5 * pairDerivPoly 9 45 42 14 80 x =
            -((10206 : ℝ) * ((8 / 27 : ℝ) - x) ^ 5 +
              (35910 : ℝ) * x * ((8 / 27 : ℝ) - x) ^ 4 +
              (3796652 / 81 : ℝ) * x ^ 2 * ((8 / 27 : ℝ) - x) ^ 3 +
              (528347620 / 19683 : ℝ) * x ^ 3 * ((8 / 27 : ℝ) - x) ^ 2 +
              (3016661302 / 531441 : ℝ) * x ^ 4 * ((8 / 27 : ℝ) - x) +
              (30889370 / 14348907 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (10206 : ℝ) * ((8 / 27 : ℝ) - x) ^ 5 +
              (35910 : ℝ) * x * ((8 / 27 : ℝ) - x) ^ 4 +
              (3796652 / 81 : ℝ) * x ^ 2 * ((8 / 27 : ℝ) - x) ^ 3 +
              (528347620 / 19683 : ℝ) * x ^ 3 * ((8 / 27 : ℝ) - x) ^ 2 +
              (3016661302 / 531441 : ℝ) * x ^ 4 * ((8 / 27 : ℝ) - x) +
              (30889370 / 14348907 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (59 / 199 : ℝ) := by linarith
        have hb : 0 ≤ (33 / 43 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((33 / 43 : ℝ) - (59 / 199 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((33 / 43 : ℝ) - (59 / 199 : ℝ)) ^ 5 * pairDerivPoly 9 45 42 14 80 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((33 / 43 : ℝ) - (59 / 199 : ℝ)) ^ 5 * pairDerivPoly 9 45 42 14 80 x =
            (438294073472 / 312079600999 : ℝ) * ((33 / 43 : ℝ) - x) ^ 5 +
              (607188353751240 / 67434285643 : ℝ) * (x - (59 / 199 : ℝ)) * ((33 / 43 : ℝ) - x) ^ 4 +
              (371524832056640 / 14571227551 : ℝ) * (x - (59 / 199 : ℝ)) ^ 2 * ((33 / 43 : ℝ) - x) ^ 3 +
              (75592311099840 / 3148556707 : ℝ) * (x - (59 / 199 : ℝ)) ^ 3 * ((33 / 43 : ℝ) - x) ^ 2 +
              (5129703021600 / 680341399 : ℝ) * (x - (59 / 199 : ℝ)) ^ 4 * ((33 / 43 : ℝ) - x) +
              (3239803224 / 147008443 : ℝ) * (x - (59 / 199 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (10 / 13 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (10 / 13 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (10 / 13 : ℝ)) ^ 5 * pairDerivPoly 9 45 42 14 80 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (10 / 13 : ℝ)) ^ 5 * pairDerivPoly 9 45 42 14 80 x =
            -((2327458 / 371293 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (8115560 / 2197 : ℝ) * (x - (10 / 13 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (35443834 / 2197 : ℝ) * (x - (10 / 13 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (4414288 / 169 : ℝ) * (x - (10 / 13 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (241628 / 13 : ℝ) * (x - (10 / 13 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (4912 : ℝ) * (x - (10 / 13 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2327458 / 371293 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (8115560 / 2197 : ℝ) * (x - (10 / 13 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (35443834 / 2197 : ℝ) * (x - (10 / 13 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (4414288 / 169 : ℝ) * (x - (10 / 13 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (241628 / 13 : ℝ) * (x - (10 / 13 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (4912 : ℝ) * (x - (10 / 13 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 10` (`k = 11`, `H₀ = 416`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_ten
    (hprev : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 10 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((416 : ℚ) * flagKDual 10) ^ 10) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 6) (p₁ := 49) (p₂ := 4) (pm := 1)
    (Cm := 261390836140674) (Cp := 30259953549100625316467060568011) (H₀ := 416)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev hv_pos hprim hce
  · -- Middle factor: `A = 59`, `B = 10`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 59) (B := 10) (r₁l := (13 / 111)) (r₁h := (15 / 128))
      (r₂l := (15 / 19)) (r₂h := (34 / 43)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (13 / 111 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (13 / 111 : ℝ) ^ 2 := by norm_num
        suffices h : (13 / 111 : ℝ) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (13 / 111 : ℝ) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            -((10 : ℝ) * ((13 / 111 : ℝ) - x) ^ 2 +
              (946 / 111 : ℝ) * x * ((13 / 111 : ℝ) - x) +
              (16 / 4107 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (10 : ℝ) * ((13 / 111 : ℝ) - x) ^ 2 +
              (946 / 111 : ℝ) * x * ((13 / 111 : ℝ) - x) +
              (16 / 4107 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (15 / 128 : ℝ) := by linarith
        have hb : 0 ≤ (15 / 19 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((15 / 19 : ℝ) - (15 / 128 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((15 / 19 : ℝ) - (15 / 128 : ℝ)) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((15 / 19 : ℝ) - (15 / 128 : ℝ)) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            (5 / 4096 : ℝ) * ((15 / 19 : ℝ) - x) ^ 2 +
              (59425 / 1216 : ℝ) * (x - (15 / 128 : ℝ)) * ((15 / 19 : ℝ) - x) +
              (20 / 361 : ℝ) * (x - (15 / 128 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (34 / 43 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (34 / 43 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (34 / 43 : ℝ)) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (34 / 43 : ℝ)) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            -((62 / 1849 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (658 / 43 : ℝ) * (x - (34 / 43 : ℝ)) * ((1 : ℝ) - x) +
              (20 : ℝ) * (x - (34 / 43 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (62 / 1849 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (658 / 43 : ℝ) * (x - (34 / 43 : ℝ)) * ((1 : ℝ) - x) +
              (20 : ℝ) * (x - (34 / 43 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 60`, `Ap = 56`, `Bp = 16`, `Cp = 108`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 10) (M := 60) (Ap := 56) (Bp := 16) (Cp := 108)
      (z₁l := (21 / 95)) (z₁h := (44 / 199)) (z₂l := (11 / 13)) (z₂h := (39 / 46))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (21 / 95 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (21 / 95 : ℝ) ^ 5 := by norm_num
        suffices h : (21 / 95 : ℝ) ^ 5 * pairDerivPoly 10 60 56 16 108 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (21 / 95 : ℝ) ^ 5 * pairDerivPoly 10 60 56 16 108 x =
            -((16000 : ℝ) * ((21 / 95 : ℝ) - x) ^ 5 +
              (1116800 / 19 : ℝ) * x * ((21 / 95 : ℝ) - x) ^ 4 +
              (29099536 / 361 : ℝ) * x ^ 2 * ((21 / 95 : ℝ) - x) ^ 3 +
              (41909513528 / 857375 : ℝ) * x ^ 3 * ((21 / 95 : ℝ) - x) ^ 2 +
              (900250012832 / 81450625 : ℝ) * x ^ 4 * ((21 / 95 : ℝ) - x) +
              (6300744656 / 7737809375 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16000 : ℝ) * ((21 / 95 : ℝ) - x) ^ 5 +
              (1116800 / 19 : ℝ) * x * ((21 / 95 : ℝ) - x) ^ 4 +
              (29099536 / 361 : ℝ) * x ^ 2 * ((21 / 95 : ℝ) - x) ^ 3 +
              (41909513528 / 857375 : ℝ) * x ^ 3 * ((21 / 95 : ℝ) - x) ^ 2 +
              (900250012832 / 81450625 : ℝ) * x ^ 4 * ((21 / 95 : ℝ) - x) +
              (6300744656 / 7737809375 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (44 / 199 : ℝ) := by linarith
        have hb : 0 ≤ (11 / 13 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((11 / 13 : ℝ) - (44 / 199 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((11 / 13 : ℝ) - (44 / 199 : ℝ)) ^ 5 * pairDerivPoly 10 60 56 16 108 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((11 / 13 : ℝ) - (44 / 199 : ℝ)) ^ 5 * pairDerivPoly 10 60 56 16 108 x =
            (570886920576 / 312079600999 : ℝ) * ((11 / 13 : ℝ) - x) ^ 5 +
              (636973558833024 / 20387109613 : ℝ) * (x - (44 / 199 : ℝ)) * ((11 / 13 : ℝ) - x) ^ 4 +
              (116604805501296 / 1331821231 : ℝ) * (x - (44 / 199 : ℝ)) ^ 2 * ((11 / 13 : ℝ) - x) ^ 3 +
              (7080122476728 / 87003397 : ℝ) * (x - (44 / 199 : ℝ)) ^ 3 * ((11 / 13 : ℝ) - x) ^ 2 +
              (142630498080 / 5683639 : ℝ) * (x - (44 / 199 : ℝ)) ^ 4 * ((11 / 13 : ℝ) - x) +
              (2809296 / 371293 : ℝ) * (x - (44 / 199 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (39 / 46 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (39 / 46 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (39 / 46 : ℝ)) ^ 5 * pairDerivPoly 10 60 56 16 108 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (39 / 46 : ℝ)) ^ 5 * pairDerivPoly 10 60 56 16 108 x =
            -((1534586681 / 25745372 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (3594860599 / 559682 : ℝ) * (x - (39 / 46 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (318958245 / 12167 : ℝ) * (x - (39 / 46 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (21485382 / 529 : ℝ) * (x - (39 / 46 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (643528 / 23 : ℝ) * (x - (39 / 46 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (7216 : ℝ) * (x - (39 / 46 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (1534586681 / 25745372 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (3594860599 / 559682 : ℝ) * (x - (39 / 46 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (318958245 / 12167 : ℝ) * (x - (39 / 46 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (21485382 / 529 : ℝ) * (x - (39 / 46 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (643528 / 23 : ℝ) * (x - (39 / 46 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (7216 : ℝ) * (x - (39 / 46 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 11` (`k = 12`, `H₀ = 530`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_eleven
    (hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 11 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((530 : ℚ) * flagKDual 11) ^ 11) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 6) (p₁ := 55) (p₂ := 3) (pm := 1)
    (Cm := 805215363890811) (Cp := 20736362762714914415117895230746116) (H₀ := 530)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev hv_pos hprim hce
  · -- Middle factor: `A = 65`, `B = 10`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 65) (B := 10) (r₁l := (9 / 88)) (r₁h := (13 / 127))
      (r₂l := (35 / 43)) (r₂h := (22 / 27)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (9 / 88 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (9 / 88 : ℝ) ^ 2 := by norm_num
        suffices h : (9 / 88 : ℝ) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (9 / 88 : ℝ) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            -((10 : ℝ) * ((9 / 88 : ℝ) - x) ^ 2 +
              (35 / 4 : ℝ) * x * ((9 / 88 : ℝ) - x) +
              (5 / 968 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (10 : ℝ) * ((9 / 88 : ℝ) - x) ^ 2 +
              (35 / 4 : ℝ) * x * ((9 / 88 : ℝ) - x) +
              (5 / 968 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (13 / 127 : ℝ) := by linarith
        have hb : 0 ≤ (35 / 43 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((35 / 43 : ℝ) - (13 / 127 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((35 / 43 : ℝ) - (13 / 127 : ℝ)) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((35 / 43 : ℝ) - (13 / 127 : ℝ)) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            (40 / 16129 : ℝ) * ((35 / 43 : ℝ) - x) ^ 2 +
              (332020 / 5461 : ℝ) * (x - (13 / 127 : ℝ)) * ((35 / 43 : ℝ) - x) +
              (60 / 1849 : ℝ) * (x - (13 / 127 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (22 / 27 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (22 / 27 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (22 / 27 : ℝ)) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (22 / 27 : ℝ)) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            -((10 / 243 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (430 / 27 : ℝ) * (x - (22 / 27 : ℝ)) * ((1 : ℝ) - x) +
              (20 : ℝ) * (x - (22 / 27 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (10 / 243 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (430 / 27 : ℝ) * (x - (22 / 27 : ℝ)) * ((1 : ℝ) - x) +
              (20 : ℝ) * (x - (22 / 27 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 66`, `Ap = 63`, `Bp = 18`, `Cp = 120`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 11) (M := 66) (Ap := 63) (Bp := 18) (Cp := 120)
      (z₁l := (31 / 137)) (z₁h := (43 / 190)) (z₂l := (9 / 11)) (z₂h := (41 / 50))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (31 / 137 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (31 / 137 : ℝ) ^ 5 := by norm_num
        suffices h : (31 / 137 : ℝ) ^ 5 * pairDerivPoly 11 66 63 18 120 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (31 / 137 : ℝ) ^ 5 * pairDerivPoly 11 66 63 18 120 x =
            -((23958 : ℝ) * ((31 / 137 : ℝ) - x) ^ 5 +
              (12022560 / 137 : ℝ) * x * ((31 / 137 : ℝ) - x) ^ 4 +
              (2250821694 / 18769 : ℝ) * x ^ 2 * ((31 / 137 : ℝ) - x) ^ 3 +
              (186195927888 / 2571353 : ℝ) * x ^ 3 * ((31 / 137 : ℝ) - x) ^ 2 +
              (5738130145452 / 352275361 : ℝ) * x ^ 4 * ((31 / 137 : ℝ) - x) +
              (79176121920 / 48261724457 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (23958 : ℝ) * ((31 / 137 : ℝ) - x) ^ 5 +
              (12022560 / 137 : ℝ) * x * ((31 / 137 : ℝ) - x) ^ 4 +
              (2250821694 / 18769 : ℝ) * x ^ 2 * ((31 / 137 : ℝ) - x) ^ 3 +
              (186195927888 / 2571353 : ℝ) * x ^ 3 * ((31 / 137 : ℝ) - x) ^ 2 +
              (5738130145452 / 352275361 : ℝ) * x ^ 4 * ((31 / 137 : ℝ) - x) +
              (79176121920 / 48261724457 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (43 / 190 : ℝ) := by linarith
        have hb : 0 ≤ (9 / 11 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((9 / 11 : ℝ) - (43 / 190 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((9 / 11 : ℝ) - (43 / 190 : ℝ)) ^ 5 * pairDerivPoly 11 66 63 18 120 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((9 / 11 : ℝ) - (43 / 190 : ℝ)) ^ 5 * pairDerivPoly 11 66 63 18 120 x =
            (1738430646 / 1547561875 : ℝ) * ((9 / 11 : ℝ) - x) ^ 5 +
              (152612516628183 / 3583827500 : ℝ) * (x - (43 / 190 : ℝ)) * ((9 / 11 : ℝ) - x) ^ 4 +
              (50030819630973 / 414969500 : ℝ) * (x - (43 / 190 : ℝ)) ^ 2 * ((9 / 11 : ℝ) - x) ^ 3 +
              (272499683226 / 2402455 : ℝ) * (x - (43 / 190 : ℝ)) ^ 3 * ((9 / 11 : ℝ) - x) ^ 2 +
              (49393409562 / 1390895 : ℝ) * (x - (43 / 190 : ℝ)) ^ 4 * ((9 / 11 : ℝ) - x) +
              (8298864 / 161051 : ℝ) * (x - (43 / 190 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (41 / 50 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (41 / 50 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (41 / 50 : ℝ)) ^ 5 * pairDerivPoly 11 66 63 18 120 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (41 / 50 : ℝ)) ^ 5 * pairDerivPoly 11 66 63 18 120 x =
            -((111396579 / 1953125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (17280117447 / 1562500 : ℝ) * (x - (41 / 50 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (2891268273 / 62500 : ℝ) * (x - (41 / 50 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (45496461 / 625 : ℝ) * (x - (41 / 50 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (1269006 / 25 : ℝ) * (x - (41 / 50 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (13224 : ℝ) * (x - (41 / 50 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (111396579 / 1953125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (17280117447 / 1562500 : ℝ) * (x - (41 / 50 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (2891268273 / 62500 : ℝ) * (x - (41 / 50 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (45496461 / 625 : ℝ) * (x - (41 / 50 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (1269006 / 25 : ℝ) * (x - (41 / 50 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (13224 : ℝ) * (x - (41 / 50 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 12` (`k = 13`, `H₀ = 659`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_twelve
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 12 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((659 : ℚ) * flagKDual 12) ^ 12) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 7) (p₁ := 71) (p₂ := 4) (pm := 1)
    (Cm := 1809479559609218286) (Cp := 58090504171036274652029867816479001659815) (H₀ := 659)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev hv_pos hprim hce
  · -- Middle factor: `A = 83`, `B = 12`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 83) (B := 12) (r₁l := (11 / 117)) (r₁h := (8 / 85))
      (r₂l := (24 / 29)) (r₂h := (29 / 35)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (11 / 117 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (11 / 117 : ℝ) ^ 2 := by norm_num
        suffices h : (11 / 117 : ℝ) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (11 / 117 : ℝ) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((12 : ℝ) * ((11 / 117 : ℝ) - x) ^ 2 +
              (1246 / 117 : ℝ) * x * ((11 / 117 : ℝ) - x) +
              (148 / 13689 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (12 : ℝ) * ((11 / 117 : ℝ) - x) ^ 2 +
              (1246 / 117 : ℝ) * x * ((11 / 117 : ℝ) - x) +
              (148 / 13689 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (8 / 85 : ℝ) := by linarith
        have hb : 0 ≤ (24 / 29 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((24 / 29 : ℝ) - (8 / 85 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((24 / 29 : ℝ) - (8 / 85 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((24 / 29 : ℝ) - (8 / 85 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            (4 / 7225 : ℝ) * ((24 / 29 : ℝ) - x) ^ 2 +
              (204328 / 2465 : ℝ) * (x - (8 / 85 : ℝ)) * ((24 / 29 : ℝ) - x) +
              (36 / 841 : ℝ) * (x - (8 / 85 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (29 / 35 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (29 / 35 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (29 / 35 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (29 / 35 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((12 / 175 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (684 / 35 : ℝ) * (x - (29 / 35 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (29 / 35 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (12 / 175 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (684 / 35 : ℝ) * (x - (29 / 35 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (29 / 35 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 84`, `Ap = 80`, `Bp = 20`, `Cp = 154`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 12) (M := 84) (Ap := 80) (Bp := 20) (Cp := 154)
      (z₁l := (31 / 171)) (z₁h := (33 / 182)) (z₂l := (13 / 15)) (z₂h := (33 / 38))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (31 / 171 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (31 / 171 : ℝ) ^ 5 := by norm_num
        suffices h : (31 / 171 : ℝ) ^ 5 * pairDerivPoly 12 84 80 20 154 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (31 / 171 : ℝ) ^ 5 * pairDerivPoly 12 84 80 20 154 x =
            -((34560 : ℝ) * ((31 / 171 : ℝ) - x) ^ 5 +
              (2459840 / 19 : ℝ) * x * ((31 / 171 : ℝ) - x) ^ 4 +
              (1767701872 / 9747 : ℝ) * x ^ 2 * ((31 / 171 : ℝ) - x) ^ 3 +
              (3291429932 / 29241 : ℝ) * x ^ 3 * ((31 / 171 : ℝ) - x) ^ 2 +
              (22324137813424 / 855036081 : ℝ) * x ^ 4 * ((31 / 171 : ℝ) - x) +
              (29716110536 / 146211169851 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (34560 : ℝ) * ((31 / 171 : ℝ) - x) ^ 5 +
              (2459840 / 19 : ℝ) * x * ((31 / 171 : ℝ) - x) ^ 4 +
              (1767701872 / 9747 : ℝ) * x ^ 2 * ((31 / 171 : ℝ) - x) ^ 3 +
              (3291429932 / 29241 : ℝ) * x ^ 3 * ((31 / 171 : ℝ) - x) ^ 2 +
              (22324137813424 / 855036081 : ℝ) * x ^ 4 * ((31 / 171 : ℝ) - x) +
              (29716110536 / 146211169851 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (33 / 182 : ℝ) := by linarith
        have hb : 0 ≤ (13 / 15 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((13 / 15 : ℝ) - (33 / 182 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((13 / 15 : ℝ) - (33 / 182 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((13 / 15 : ℝ) - (33 / 182 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x =
            (4507231851 / 1018827992 : ℝ) * ((13 / 15 : ℝ) - x) ^ 5 +
              (135382917640983 / 1371499220 : ℝ) * (x - (33 / 182 : ℝ)) * ((13 / 15 : ℝ) - x) ^ 4 +
              (31495942740193 / 113035650 : ℝ) * (x - (33 / 182 : ℝ)) ^ 2 * ((13 / 15 : ℝ) - x) ^ 3 +
              (2433333489107 / 9316125 : ℝ) * (x - (33 / 182 : ℝ)) ^ 3 * ((13 / 15 : ℝ) - x) ^ 2 +
              (53559675956 / 658125 : ℝ) * (x - (33 / 182 : ℝ)) ^ 4 * ((13 / 15 : ℝ) - x) +
              (53019736 / 759375 : ℝ) * (x - (33 / 182 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (33 / 38 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (33 / 38 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (33 / 38 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (33 / 38 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x =
            -((2734184997 / 19808792 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (8502171435 / 521284 : ℝ) * (x - (33 / 38 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (908139525 / 13718 : ℝ) * (x - (33 / 38 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (36821595 / 361 : ℝ) * (x - (33 / 38 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (1328980 / 19 : ℝ) * (x - (33 / 38 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (17976 : ℝ) * (x - (33 / 38 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2734184997 / 19808792 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (8502171435 / 521284 : ℝ) * (x - (33 / 38 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (908139525 / 13718 : ℝ) * (x - (33 / 38 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (36821595 / 361 : ℝ) * (x - (33 / 38 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (1328980 / 19 : ℝ) * (x - (33 / 38 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (17976 : ℝ) * (x - (33 / 38 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 13` (`k = 14`, `H₀ = 802`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_thirteen
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((802 : ℚ) * flagKDual 13) ^ 13) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 7) (p₁ := 78) (p₂ := 3) (pm := 1)
    (Cm := 5483296813179954606) (Cp := 54232392848202301334818096811495115956887216) (H₀ := 802)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev hv_pos hprim hce
  · -- Middle factor: `A = 90`, `B = 12`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 90) (B := 12) (r₁l := (11 / 130)) (r₁h := (16 / 189))
      (r₂l := (27 / 32)) (r₂h := (38 / 45)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (11 / 130 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (11 / 130 : ℝ) ^ 2 := by norm_num
        suffices h : (11 / 130 : ℝ) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (11 / 130 : ℝ) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((12 : ℝ) * ((11 / 130 : ℝ) - x) ^ 2 +
              (54 / 5 : ℝ) * x * ((11 / 130 : ℝ) - x) +
              (12 / 4225 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (12 : ℝ) * ((11 / 130 : ℝ) - x) ^ 2 +
              (54 / 5 : ℝ) * x * ((11 / 130 : ℝ) - x) +
              (12 / 4225 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (16 / 189 : ℝ) := by linarith
        have hb : 0 ≤ (27 / 32 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((27 / 32 : ℝ) - (16 / 189 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((27 / 32 : ℝ) - (16 / 189 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((27 / 32 : ℝ) - (16 / 189 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            (4 / 1701 : ℝ) * ((27 / 32 : ℝ) - x) ^ 2 +
              (48803 / 504 : ℝ) * (x - (16 / 189 : ℝ)) * ((27 / 32 : ℝ) - x) +
              (3 / 128 : ℝ) * (x - (16 / 189 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (38 / 45 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (38 / 45 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (38 / 45 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (38 / 45 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((44 / 675 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (20 : ℝ) * (x - (38 / 45 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (38 / 45 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (44 / 675 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (20 : ℝ) * (x - (38 / 45 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (38 / 45 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 91`, `Ap = 88`, `Bp = 22`, `Cp = 168`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 13) (M := 91) (Ap := 88) (Bp := 22) (Cp := 168)
      (z₁l := (25 / 136)) (z₁h := (16 / 87)) (z₂l := (28 / 33)) (z₂h := (17 / 20))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (25 / 136 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (25 / 136 : ℝ) ^ 5 := by norm_num
        suffices h : (25 / 136 : ℝ) ^ 5 * pairDerivPoly 13 91 88 22 168 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (25 / 136 : ℝ) ^ 5 * pairDerivPoly 13 91 88 22 168 x =
            -((48334 : ℝ) * ((25 / 136 : ℝ) - x) ^ 5 +
              (12297285 / 68 : ℝ) * x * ((25 / 136 : ℝ) - x) ^ 4 +
              (2339402845 / 9248 : ℝ) * x ^ 2 * ((25 / 136 : ℝ) - x) ^ 3 +
              (197132565245 / 1257728 : ℝ) * x ^ 3 * ((25 / 136 : ℝ) - x) ^ 2 +
              (3103179667005 / 85525504 : ℝ) * x ^ 4 * ((25 / 136 : ℝ) - x) +
              (4039691999 / 2907867136 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (48334 : ℝ) * ((25 / 136 : ℝ) - x) ^ 5 +
              (12297285 / 68 : ℝ) * x * ((25 / 136 : ℝ) - x) ^ 4 +
              (2339402845 / 9248 : ℝ) * x ^ 2 * ((25 / 136 : ℝ) - x) ^ 3 +
              (197132565245 / 1257728 : ℝ) * x ^ 3 * ((25 / 136 : ℝ) - x) ^ 2 +
              (3103179667005 / 85525504 : ℝ) * x ^ 4 * ((25 / 136 : ℝ) - x) +
              (4039691999 / 2907867136 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (16 / 87 : ℝ) := by linarith
        have hb : 0 ≤ (28 / 33 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((28 / 33 : ℝ) - (16 / 87 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((28 / 33 : ℝ) - (16 / 87 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((28 / 33 : ℝ) - (16 / 87 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x =
            (25398320906 / 1661403069 : ℝ) * ((28 / 33 : ℝ) - x) ^ 5 +
              (82673652066934 / 630187371 : ℝ) * (x - (16 / 87 : ℝ)) * ((28 / 33 : ℝ) - x) ^ 4 +
              (89108669487524 / 239036589 : ℝ) * (x - (16 / 87 : ℝ)) ^ 2 * ((28 / 33 : ℝ) - x) ^ 3 +
              (31930475589740 / 90669051 : ℝ) * (x - (16 / 87 : ℝ)) ^ 3 * ((28 / 33 : ℝ) - x) ^ 2 +
              (3808375417138 / 34391709 : ℝ) * (x - (16 / 87 : ℝ)) ^ 4 * ((28 / 33 : ℝ) - x) +
              (1767015230 / 13045131 : ℝ) * (x - (16 / 87 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (17 / 20 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (17 / 20 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (17 / 20 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (17 / 20 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x =
            -((362278 / 3125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (1020500989 / 40000 : ℝ) * (x - (17 / 20 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (421756361 / 4000 : ℝ) * (x - (17 / 20 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (4104098 / 25 : ℝ) * (x - (17 / 20 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (567407 / 5 : ℝ) * (x - (17 / 20 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (29360 : ℝ) * (x - (17 / 20 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (362278 / 3125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (1020500989 / 40000 : ℝ) * (x - (17 / 20 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (421756361 / 4000 : ℝ) * (x - (17 / 20 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (4104098 / 25 : ℝ) * (x - (17 / 20 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (567407 / 5 : ℝ) * (x - (17 / 20 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (29360 : ℝ) * (x - (17 / 20 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 14` (`k = 15`, `H₀ = 961`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_fourteen
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((961 : ℚ) * flagKDual 14) ^ 14) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 8) (p₁ := 97) (p₂ := 4) (pm := 1)
    (Cm := 17489277510041964508320) (Cp := 311435653638956381476654015410674192105462334221693) (H₀ := 961)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev hv_pos hprim hce
  · -- Middle factor: `A = 111`, `B = 14`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 111) (B := 14) (r₁l := (16 / 203)) (r₁h := (19 / 241))
      (r₂l := (111 / 130)) (r₂h := (187 / 219)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (16 / 203 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (16 / 203 : ℝ) ^ 2 := by norm_num
        suffices h : (16 / 203 : ℝ) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (16 / 203 : ℝ) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            -((14 : ℝ) * ((16 / 203 : ℝ) - x) ^2 +
              (2580 / 203 : ℝ) * ((16 / 203 : ℝ) - x) * x +
              (62 / 41209 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (14 : ℝ) * ((16 / 203 : ℝ) - x) ^2 +
              (2580 / 203 : ℝ) * ((16 / 203 : ℝ) - x) * x +
              (62 / 41209 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (19 / 241 : ℝ) := by linarith
        have hb : 0 ≤ (111 / 130 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            (104 / 58081 : ℝ) * ((111 / 130 : ℝ) - x) ^2 +
              (391429 / 3133 : ℝ) * ((111 / 130 : ℝ) - x) * (x - (19 / 241 : ℝ)) +
              (1 / 325 : ℝ) * (x - (19 / 241 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (187 / 219 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            -((124 / 47961 : ℝ) * ((1 : ℝ) - x) ^2 +
              (1720 / 73 : ℝ) * ((1 : ℝ) - x) * (x - (187 / 219 : ℝ)) +
              (28 : ℝ) * (x - (187 / 219 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (124 / 47961 : ℝ) * ((1 : ℝ) - x) ^2 +
              (1720 / 73 : ℝ) * ((1 : ℝ) - x) * (x - (187 / 219 : ℝ)) +
              (28 : ℝ) * (x - (187 / 219 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 112`, `Ap = 108`, `Bp = 24`, `Cp = 208`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 14) (M := 112) (Ap := 108) (Bp := 24) (Cp := 208)
      (z₁l := (41 / 267)) (z₁h := (43 / 280)) (z₂l := (98 / 111)) (z₂h := (181 / 205))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (41 / 267 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (41 / 267 : ℝ) ^ 5 := by norm_num
        suffices h : (41 / 267 : ℝ) ^ 5 * pairDerivPoly 14 112 108 24 208 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (41 / 267 : ℝ) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            -((65856 : ℝ) * ((41 / 267 : ℝ) - x) ^5 +
              (22234240 / 89 : ℝ) * ((41 / 267 : ℝ) - x) ^4 * x +
              (25286944816 / 71289 : ℝ) * ((41 / 267 : ℝ) - x) ^3 * x ^2 +
              (1417289049488 / 6344721 : ℝ) * ((41 / 267 : ℝ) - x) ^2 * x ^3 +
              (267532439729536 / 5082121521 : ℝ) * ((41 / 267 : ℝ) - x) * x ^4 +
              (6101070450112 / 1356926446107 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (65856 : ℝ) * ((41 / 267 : ℝ) - x) ^5 +
              (22234240 / 89 : ℝ) * ((41 / 267 : ℝ) - x) ^4 * x +
              (25286944816 / 71289 : ℝ) * ((41 / 267 : ℝ) - x) ^3 * x ^2 +
              (1417289049488 / 6344721 : ℝ) * ((41 / 267 : ℝ) - x) ^2 * x ^3 +
              (267532439729536 / 5082121521 : ℝ) * ((41 / 267 : ℝ) - x) * x ^4 +
              (6101070450112 / 1356926446107 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (43 / 280 : ℝ) := by linarith
        have hb : 0 ≤ (98 / 111 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            (4691510461 / 53782400000 : ℝ) * ((98 / 111 : ℝ) - x) ^5 +
              (10656233419038343 / 42641760000 : ℝ) * ((98 / 111 : ℝ) - x) ^4 * (x - (43 / 280 : ℝ)) +
              (41648428235777 / 58695875 : ℝ) * ((98 / 111 : ℝ) - x) ^3 * (x - (43 / 280 : ℝ)) ^2 +
              (71201489489477 / 106371300 : ℝ) * ((98 / 111 : ℝ) - x) ^2 * (x - (43 / 280 : ℝ)) ^3 +
              (4303937068928 / 20514465 : ℝ) * ((98 / 111 : ℝ) - x) * (x - (43 / 280 : ℝ)) ^4 +
              (145786788224 / 16850581551 : ℝ) * (x - (43 / 280 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (181 / 205 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            -((1443957477376 / 362050628125 : ℝ) * ((1 : ℝ) - x) ^5 +
              (59508007227392 / 1766100625 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (181 / 205 : ℝ)) +
              (1198470132736 / 8615125 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (181 / 205 : ℝ)) ^2 +
              (9037253632 / 42025 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (181 / 205 : ℝ)) ^3 +
              (30239744 / 205 : ℝ) * ((1 : ℝ) - x) * (x - (181 / 205 : ℝ)) ^4 +
              (37888 : ℝ) * (x - (181 / 205 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (1443957477376 / 362050628125 : ℝ) * ((1 : ℝ) - x) ^5 +
              (59508007227392 / 1766100625 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (181 / 205 : ℝ)) +
              (1198470132736 / 8615125 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (181 / 205 : ℝ)) ^2 +
              (9037253632 / 42025 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (181 / 205 : ℝ)) ^3 +
              (30239744 / 205 : ℝ) * ((1 : ℝ) - x) * (x - (181 / 205 : ℝ)) ^4 +
              (37888 : ℝ) * (x - (181 / 205 : ℝ)) ^5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 15` (`k = 16`, `H₀ = 1133`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_fifteen
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((1133 : ℚ) * flagKDual 15) ^ 15) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 9) (p₁ := 119) (p₂ := 4) (pm := 1)
    (Cm := 70031722633168980542037331) (Cp := 154307806531156616568690494074802067540112106731255770572774) (H₀ := 1133)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev hv_pos hprim hce
  · -- Middle factor: `A = 134`, `B = 16`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 134) (B := 16) (r₁l := (27 / 367)) (r₁h := (22 / 299))
      (r₂l := (277 / 321)) (r₂h := (170 / 197)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (27 / 367 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (27 / 367 : ℝ) ^ 2 := by norm_num
        suffices h : (27 / 367 : ℝ) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (27 / 367 : ℝ) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((16 : ℝ) * ((27 / 367 : ℝ) - x) ^2 +
              (5372 / 367 : ℝ) * ((27 / 367 : ℝ) - x) * x +
              (208 / 134689 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16 : ℝ) * ((27 / 367 : ℝ) - x) ^2 +
              (5372 / 367 : ℝ) * ((27 / 367 : ℝ) - x) * x +
              (208 / 134689 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (22 / 299 : ℝ) := by linarith
        have hb : 0 ≤ (277 / 321 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            (24 / 89401 : ℝ) * ((277 / 321 : ℝ) - x) ^2 +
              (15070156 / 95979 : ℝ) * ((277 / 321 : ℝ) - x) * (x - (22 / 299 : ℝ)) +
              (16 / 34347 : ℝ) * (x - (22 / 299 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (170 / 197 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((104 / 38809 : ℝ) * ((1 : ℝ) - x) ^2 +
              (5372 / 197 : ℝ) * ((1 : ℝ) - x) * (x - (170 / 197 : ℝ)) +
              (32 : ℝ) * (x - (170 / 197 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (104 / 38809 : ℝ) * ((1 : ℝ) - x) ^2 +
              (5372 / 197 : ℝ) * ((1 : ℝ) - x) * (x - (170 / 197 : ℝ)) +
              (32 : ℝ) * (x - (170 / 197 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 135`, `Ap = 131`, `Bp = 28`, `Cp = 252`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 15) (M := 135) (Ap := 131) (Bp := 28) (Cp := 252)
      (z₁l := (27 / 185)) (z₁h := (47 / 322)) (z₂l := (84 / 95)) (z₂h := (275 / 311))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (27 / 185 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (27 / 185 : ℝ) ^ 5 := by norm_num
        suffices h : (27 / 185 : ℝ) ^ 5 * pairDerivPoly 15 135 131 28 252 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (27 / 185 : ℝ) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            -((94500 : ℝ) * ((27 / 185 : ℝ) - x) ^5 +
              (13307760 / 37 : ℝ) * ((27 / 185 : ℝ) - x) ^4 * x +
              (3507839244 / 6845 : ℝ) * ((27 / 185 : ℝ) - x) ^3 * x ^2 +
              (410208346224 / 1266325 : ℝ) * ((27 / 185 : ℝ) - x) ^2 * x ^3 +
              (89779672317816 / 1171350625 : ℝ) * ((27 / 185 : ℝ) - x) * x ^4 +
              (1828964333088 / 216699865625 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (94500 : ℝ) * ((27 / 185 : ℝ) - x) ^5 +
              (13307760 / 37 : ℝ) * ((27 / 185 : ℝ) - x) ^4 * x +
              (3507839244 / 6845 : ℝ) * ((27 / 185 : ℝ) - x) ^3 * x ^2 +
              (410208346224 / 1266325 : ℝ) * ((27 / 185 : ℝ) - x) ^2 * x ^3 +
              (89779672317816 / 1171350625 : ℝ) * ((27 / 185 : ℝ) - x) * x ^4 +
              (1828964333088 / 216699865625 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (47 / 322 : ℝ) := by linarith
        have hb : 0 ≤ (84 / 95 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            (22922871975 / 61814638172 : ℝ) * ((84 / 95 : ℝ) - x) ^5 +
              (24732526876482454 / 63830332895 : ℝ) * ((84 / 95 : ℝ) - x) ^4 * (x - (47 / 322 : ℝ)) +
              (83144718261377273 / 75327722050 : ℝ) * ((84 / 95 : ℝ) - x) ^3 * (x - (47 / 322 : ℝ)) ^2 +
              (23225167688459949 / 22224017375 : ℝ) * ((84 / 95 : ℝ) - x) ^2 * (x - (47 / 322 : ℝ)) ^3 +
              (4312542882998214 / 13113550625 : ℝ) * ((84 / 95 : ℝ) - x) * (x - (47 / 322 : ℝ)) ^4 +
              (27256588884 / 7737809375 : ℝ) * (x - (47 / 322 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (275 / 311 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            -((33617009042000 / 2909390022551 : ℝ) * ((1 : ℝ) - x) ^5 +
              (482936933704400 / 9354951841 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (275 / 311 : ℝ)) +
              (6407869851680 / 30080231 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (275 / 311 : ℝ)) ^2 +
              (31843154080 / 96721 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (275 / 311 : ℝ)) ^3 +
              (70227856 / 311 : ℝ) * ((1 : ℝ) - x) * (x - (275 / 311 : ℝ)) ^4 +
              (58000 : ℝ) * (x - (275 / 311 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (33617009042000 / 2909390022551 : ℝ) * ((1 : ℝ) - x) ^5 +
              (482936933704400 / 9354951841 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (275 / 311 : ℝ)) +
              (6407869851680 / 30080231 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (275 / 311 : ℝ)) ^2 +
              (31843154080 / 96721 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (275 / 311 : ℝ)) ^3 +
              (70227856 / 311 : ℝ) * ((1 : ℝ) - x) * (x - (275 / 311 : ℝ)) ^4 +
              (58000 : ℝ) * (x - (275 / 311 : ℝ)) ^5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 16` (`k = 17`, `H₀ = 1320`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_sixteen
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((1320 : ℚ) * flagKDual 16) ^ 16) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 9) (p₁ := 127) (p₂ := 4) (pm := 1)
    (Cm := 220798552032138245004479671) (Cp := 3871327305132546708101277280948640813810843034618190713463998) (H₀ := 1320)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev hv_pos hprim hce
  · -- Middle factor: `A = 143`, `B = 16`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 143) (B := 16) (r₁l := (26 / 383)) (r₁h := (11 / 162))
      (r₂l := (151 / 173)) (r₂h := (254 / 291)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (26 / 383 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (26 / 383 : ℝ) ^ 2 := by norm_num
        suffices h : (26 / 383 : ℝ) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (26 / 383 : ℝ) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((16 : ℝ) * ((26 / 383 : ℝ) - x) ^2 +
              (5652 / 383 : ℝ) * ((26 / 383 : ℝ) - x) * x +
              (212 / 146689 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16 : ℝ) * ((26 / 383 : ℝ) - x) ^2 +
              (5652 / 383 : ℝ) * ((26 / 383 : ℝ) - x) * x +
              (212 / 146689 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (11 / 162 : ℝ) := by linarith
        have hb : 0 ≤ (151 / 173 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            (1 / 486 : ℝ) * ((151 / 173 : ℝ) - x) ^2 +
              (2451469 / 14013 : ℝ) * ((151 / 173 : ℝ) - x) * (x - (11 / 162 : ℝ)) +
              (108 / 29929 : ℝ) * (x - (11 / 162 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (254 / 291 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((20 / 28227 : ℝ) * ((1 : ℝ) - x) ^2 +
              (8042 / 291 : ℝ) * ((1 : ℝ) - x) * (x - (254 / 291 : ℝ)) +
              (32 : ℝ) * (x - (254 / 291 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (20 / 28227 : ℝ) * ((1 : ℝ) - x) ^2 +
              (8042 / 291 : ℝ) * ((1 : ℝ) - x) * (x - (254 / 291 : ℝ)) +
              (32 : ℝ) * (x - (254 / 291 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 144`, `Ap = 140`, `Bp = 28`, `Cp = 270`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 16) (M := 144) (Ap := 140) (Bp := 28) (Cp := 270)
      (z₁l := (53 / 398)) (z₁h := (2 / 15)) (z₂l := (205 / 229)) (z₂h := (299 / 334))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (53 / 398 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (53 / 398 : ℝ) ^ 5 := by norm_num
        suffices h : (53 / 398 : ℝ) ^ 5 * pairDerivPoly 16 144 140 28 270 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (53 / 398 : ℝ) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            -((114688 : ℝ) * ((53 / 398 : ℝ) - x) ^5 +
              (87331328 / 199 : ℝ) * ((53 / 398 : ℝ) - x) ^4 * x +
              (24903313968 / 39601 : ℝ) * ((53 / 398 : ℝ) - x) ^3 * x ^2 +
              (6303205181409 / 15761198 : ℝ) * ((53 / 398 : ℝ) - x) ^2 * x ^3 +
              (298700996525173 / 3136478402 : ℝ) * ((53 / 398 : ℝ) - x) * x ^4 +
              (20371232847755 / 2496636807992 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (114688 : ℝ) * ((53 / 398 : ℝ) - x) ^5 +
              (87331328 / 199 : ℝ) * ((53 / 398 : ℝ) - x) ^4 * x +
              (24903313968 / 39601 : ℝ) * ((53 / 398 : ℝ) - x) ^3 * x ^2 +
              (6303205181409 / 15761198 : ℝ) * ((53 / 398 : ℝ) - x) ^2 * x ^3 +
              (298700996525173 / 3136478402 : ℝ) * ((53 / 398 : ℝ) - x) * x ^4 +
              (20371232847755 / 2496636807992 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 15 : ℝ) := by linarith
        have hb : 0 ≤ (205 / 229 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            (5647264 / 50625 : ℝ) * ((205 / 229 : ℝ) - x) ^5 +
              (6317116959184 / 11593125 : ℝ) * ((205 / 229 : ℝ) - x) ^4 * (x - (2 / 15 : ℝ)) +
              (275144414525512 / 176988375 : ℝ) * ((205 / 229 : ℝ) - x) ^3 * (x - (2 / 15 : ℝ)) ^2 +
              (796995557528204 / 540404505 : ℝ) * ((205 / 229 : ℝ) - x) ^2 * (x - (2 / 15 : ℝ)) ^3 +
              (6395991370821552 / 13750292405 : ℝ) * ((205 / 229 : ℝ) - x) * (x - (2 / 15 : ℝ)) ^4 +
              (909984372728 / 629763392149 : ℝ) * (x - (2 / 15 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (299 / 334 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            -((6793342510365 / 1039135884856 : ℝ) * ((1 : ℝ) - x) ^5 +
              (199156207943985 / 3111185284 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (299 / 334 : ℝ)) +
              (2452479752585 / 9314926 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (299 / 334 : ℝ)) ^2 +
              (11312809185 / 27889 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (299 / 334 : ℝ)) ^3 +
              (46332220 / 167 : ℝ) * ((1 : ℝ) - x) * (x - (299 / 334 : ℝ)) ^4 +
              (71080 : ℝ) * (x - (299 / 334 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (6793342510365 / 1039135884856 : ℝ) * ((1 : ℝ) - x) ^5 +
              (199156207943985 / 3111185284 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (299 / 334 : ℝ)) +
              (2452479752585 / 9314926 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (299 / 334 : ℝ)) ^2 +
              (11312809185 / 27889 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (299 / 334 : ℝ)) ^3 +
              (46332220 / 167 : ℝ) * ((1 : ℝ) - x) * (x - (299 / 334 : ℝ)) ^4 +
              (71080 : ℝ) * (x - (299 / 334 : ℝ)) ^5 by positivity])
      (pair_hbox_of_nat 16 144 140 28 270
        3871327305132546708101277280948640813810843034618190713463998
        53 398 2 15 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (pair_hbox_of_nat 16 144 140 28 270
        3871327305132546708101277280948640813810843034618190713463998
        205 229 299 334 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (pair_hat1_of_nat (n := 16) (by omega) (by decide))

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 17` (`k = 18`, `H₀ = 1522`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_seventeen
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((1522 : ℚ) * flagKDual 17) ^ 17) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 10) (p₁ := 152) (p₂ := 4) (pm := 1)
    (Cm := 1149652945331041548834299576318) (Cp := 4428803573224240697880918971843438674702040887928905083734048564124027) (H₀ := 1522)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hmid_seventeen hpair_seventeen (by norm_num)
    hprev hv_pos hprim hce

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 18` (`k = 19`, `H₀ = 1739`):** -/
theorem ellipsoid_speed_product_bound_dual_v2_eighteen
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((1739 : ℚ) * flagKDual 18) ^ 18) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 10) (p₁ := 161) (p₂ := 4) (pm := 1)
    (Cm := 3561345109903368910473506112174) (Cp := 107011264384096327318489881511242064342466764335255251990498810068309815) (H₀ := 1739)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hmid_eighteen hpair_eighteen (by norm_num)
    hprev hv_pos hprim hce

/-! #### Tightened `DualCap + 2D-Voronoi` Prime Lists, Thresholds & Sharded Assemblers
(`k = 13` drops `293`; `k = 17` drops `617`; `k = 18` drops `719`) -/

/-- Tightened 55-prime greedy list for `k = 13` (`n = 12`, `H₀ = 659`, `flagKDual 12`):
**drops `p = 293`** (`log B: 274.37 → 272.57`, margin `+1.26` nats). -/
def primesTwelveDual : List ℕ :=
  [
    17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
    83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
    167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
    257, 263, 269, 271, 277, 281, 283]

def modulusTwelveDual : ℕ :=
    360360 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 *
    73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 *
    151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 *
    233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283

theorem extSieveLcm_primesTwelveDual :
    extSieveLcm 12 primesTwelveDual = modulusTwelveDual := by
  unfold extSieveLcm primesTwelveDual modulusTwelveDual
  rw [baseLcm_twelve]
  decide

theorem flag_dual_v2_threshold_twelve :
    1 ≤ ((extSieveLcm 12 primesTwelveDual : ℚ) ^ 2) * (((659 : ℚ) * flagKDual 12) ^ 12) := by
  rw [extSieveLcm_primesTwelveDual]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat 659) (flagKDualQP 12))) 12)
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 659) (flagKDualQP_valid (by omega)))) 12)
    ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 659) (flagKDualQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKDualQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = 13` (`n = 12`) sharded assembler for `primesTwelveDual` (55 primes, drops `293`). -/
theorem posInt_twelve_dual_v2_of_primeDivs
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesTwelveDual, ∀ v : Fin 12 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / ((12 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 12) (C := ((659 : ℚ) * flagKDual 12) ^ 12) (by omega)
    (pow_nonneg (mul_nonneg (by norm_num) (le_of_lt (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone 12 (by omega) (by omega))))) 12)
    primesTwelveDual hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_dual_v2_twelve hprev hv_pos hprim hce)
    flag_dual_v2_threshold_twelve

/-- Tightened 105-prime greedy list for `k = 17` (`n = 16`, `H₀ = 1320`, `flagKDual 16`):
**drops `p = 617`** (`log B: 585.83 → 583.45`, margin `+1.93` nats). -/
def primesSixteenDual : List ℕ :=
  [
    19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
    173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
    263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
    359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
    457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
    569, 571, 577, 587, 593, 599, 601, 607, 613]

def modulusSixteenDual : ℕ :=
    12252240 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 *
    79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 *
    157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 *
    239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 * 317 *
    331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 * 419 *
    421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 * 491 * 499 * 503 *
    509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 * 593 * 599 * 601 * 607 *
    613

theorem extSieveLcm_primesSixteenDual :
    extSieveLcm 16 primesSixteenDual = modulusSixteenDual := by
  unfold extSieveLcm primesSixteenDual modulusSixteenDual
  rw [baseLcm_sixteen]
  decide

theorem flag_dual_v2_threshold_sixteen :
    1 ≤ ((extSieveLcm 16 primesSixteenDual : ℚ) ^ 2) * (((1320 : ℚ) * flagKDual 16) ^ 16) := by
  rw [extSieveLcm_primesSixteenDual]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat 1320) (flagKDualQP 16))) 16)
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 1320) (flagKDualQP_valid (by omega)))) 16)
    ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 1320) (flagKDualQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKDualQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = 17` (`n = 16`) sharded assembler for `primesSixteenDual` (105 primes, drops `617`). -/
theorem posInt_sixteen_dual_v2_of_primeDivs
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesSixteenDual, ∀ v : Fin 16 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / ((16 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 16) (C := ((1320 : ℚ) * flagKDual 16) ^ 16) (by omega)
    (pow_nonneg (mul_nonneg (by norm_num) (le_of_lt (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone 16 (by omega) (by omega))))) 16)
    primesSixteenDual hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_dual_v2_sixteen hprev hv_pos hprim hce)
    flag_dual_v2_threshold_sixteen

/-- Tightened 120-prime greedy list for `k = 18` (`n = 17`, `H₀ = 1522`, `flagKDual 17`):
**drops the heaviest prime `p = 719`** (`log B: 685.12 → 682.61`, margin `+0.16` nats;
under unconditional `L₄` below, margin rises to `+1.64` nats). -/
def primesSeventeenDual : List ℕ :=
  [
    19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
    173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
    263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
    359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
    457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
    569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
    659, 661, 673, 677, 683, 691, 701, 709]

def modulusSeventeenDual : ℕ :=
    12252240 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 *
    79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 *
    157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 *
    239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 * 317 *
    331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 * 419 *
    421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 * 491 * 499 * 503 *
    509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 * 593 * 599 * 601 * 607 *
    613 * 617 * 619 * 631 * 641 * 643 * 647 * 653 * 659 * 661 * 673 * 677 * 683 * 691 * 701 *
    709

theorem extSieveLcm_primesSeventeenDual :
    extSieveLcm 17 primesSeventeenDual = modulusSeventeenDual := by
  unfold extSieveLcm primesSeventeenDual modulusSeventeenDual
  rw [baseLcm_seventeen]
  decide

theorem flag_dual_v2_threshold_seventeen :
    1 ≤ ((extSieveLcm 17 primesSeventeenDual : ℚ) ^ 2) * (((1522 : ℚ) * flagKDual 17) ^ 17) := by
  rw [extSieveLcm_primesSeventeenDual]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat 1522) (flagKDualQP 17))) 17)
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 1522) (flagKDualQP_valid (by omega)))) 17)
    ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 1522) (flagKDualQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKDualQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = 18` (`n = 17`) sharded assembler for `primesSeventeenDual` (120 primes, drops `719`). -/
theorem posInt_seventeen_dual_v2_of_primeDivs
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesSeventeenDual, ∀ v : Fin 17 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / ((17 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 17) (C := ((1522 : ℚ) * flagKDual 17) ^ 17) (by omega)
    (pow_nonneg (mul_nonneg (by norm_num) (le_of_lt (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone 17 (by omega) (by omega))))) 17)
    primesSeventeenDual hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_dual_v2_seventeen hprev hv_pos hprim hce)
    flag_dual_v2_threshold_seventeen

/-! ### Section 2: `K = 1` High-`S` Ellipsoid Bounds (No AM-GM on `S`) -/

/-- **Fixed-`i₁` `K = 1` High-`S` Speed-Product Bound:**
given `i₁, i₂, iₙ` from `counterexample_interval_cut`, if `S_lo ≤ ∑ shapeW (u i)` and
`q i = shapeQ (u i)` obeys the packing bound `(∏ q_i) * (∑ v_i²/q_i) * PackK < 1`, then
`(speedProd v)² * ((2 * S_lo)^n * Cm0^(n - 3) * Cp0 * PackK^n) < 1`. -/
theorem ellipsoid_bound_of_S_ge {n : ℕ} (hn : 3 ≤ n)
    {Cm0 Cp0 S_lo PackK : ℚ}
    (hCm0_pos : 0 < Cm0) (hCp0_pos : 0 < Cp0) (hSlo_pos : 0 < S_lo) (hPack_pos : 0 < PackK)
    (hmid0 : ∀ x : ℝ, 0 < x → x ≤ 1 → (Cm0 : ℝ) * x ^ 2 ≤ (shapeQ x) ^ n)
    (hpair0 : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cp0 : ℝ) * x ^ 4 * ((n : ℝ) - 2 * x) ^ (2 * (n - 1)) ≤
        (shapeQ x) ^ n * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    {i₁ i₂ iₙ : Fin n} (h12 : i₁ ≠ i₂) (h1n : i₁ ≠ iₙ) (h2n : i₂ ≠ iₙ)
    (hall_max : ∀ j : Fin n, v j ≤ v i₁)
    (hC1 : ((v iₙ : ℝ) / (v i₁ : ℝ)) <
      ((v i₂ : ℝ) / (v i₁ : ℝ)) / ((n : ℝ) - 2 * ((v i₂ : ℝ) / (v i₁ : ℝ))))
    (hS_ge : (S_lo : ℝ) ≤ ∑ i : Fin n, shapeW ((v i : ℝ) / (v i₁ : ℝ)))
    (hwf : (∏ i : Fin n, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin n, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) * (PackK : ℝ) < 1) :
    ((speedProd v : ℚ) ^ 2) *
      (((2 * S_lo) ^ n * Cm0 ^ (n - 3) * Cp0) * PackK ^ n) < 1 := by
  have hv1_pos : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v i₁ : ℝ)
  have hu_pos : ∀ i, 0 < u i := fun i => div_pos (Nat.cast_pos.mpr (hv_pos i)) hv1_pos
  have hu_le1 : ∀ i, u i ≤ 1 := fun i => (div_le_one hv1_pos).mpr (by exact_mod_cast hall_max i)
  have hu1 : u i₁ = 1 := div_self (ne_of_gt hv1_pos)
  let q : Fin n → ℝ := fun i => shapeQ (u i)
  have hq_ge1 : ∀ i, (1 : ℝ) ≤ q i := fun i => by
    dsimp only [q, shapeQ]; exact dualShapeQ_ge_one (le_of_lt (hu_pos i)) (hu_le1 i)
  have hq_pos : ∀ i, 0 < q i := fun i => lt_of_lt_of_le zero_lt_one (hq_ge1 i)
  have hw_pos : ∀ i, 0 < shapeW (u i) := fun i => div_pos (sq_pos_of_pos (hu_pos i)) (hq_pos i)
  have hsum_scale : (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) =
      (v i₁ : ℝ) ^ 2 * (∑ i : Fin n, shapeW (u i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [shapeW, q, u]; field_simp [ne_of_gt hv1_pos, ne_of_gt (hq_pos i)]
  have hwf' : (∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) * (PackK : ℝ) < 1 := by
    simpa [u, q, hsum_scale] using hwf
  let s : Finset (Fin n) := Finset.univ.erase iₙ
  have hi1_s : i₁ ∈ s := Finset.mem_erase.mpr ⟨h1n, Finset.mem_univ _⟩
  have hi2_s : i₂ ∈ s := Finset.mem_erase.mpr ⟨h2n, Finset.mem_univ _⟩
  have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
  let smid : Finset (Fin n) := (s.erase i₁).erase i₂
  have hsmid_card : smid.card = n - 3 := by
    have h1 : (s.erase i₁).card = n - 2 := by
      rw [Finset.card_erase_of_mem hi1_s, Finset.card_erase_of_mem (Finset.mem_univ iₙ),
        Finset.card_univ, Fintype.card_fin]; omega
    rw [Finset.card_erase_of_mem hi2_s', h1]; omega
  have hprod_q : (∏ i : Fin n, q i) ^ n =
      (2 : ℝ) ^ n * (q i₂) ^ n * (∏ i ∈ smid, (q i) ^ n) * (q iₙ) ^ n := by
    rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s q hi1_s, ← Finset.mul_prod_erase (s.erase i₁) q hi2_s']
    have hq1 : q i₁ = 2 := by dsimp only [q]; rw [hu1, shapeQ_one]
    rw [hq1, mul_pow, mul_pow, mul_pow, Finset.prod_pow]; ring
  have hprod_u : (∏ i : Fin n, u i) ^ 2 =
      (u i₂) ^ 2 * (∏ i ∈ smid, (u i) ^ 2) * (u iₙ) ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s u hi1_s, ← Finset.mul_prod_erase (s.erase i₁) u hi2_s',
      hu1, one_mul, mul_pow, mul_pow, Finset.prod_pow]; ring
  have hmid_prod : (Cm0 : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ 2) ≤ ∏ i ∈ smid, (q i) ^ n := by
    have hconst : (Cm0 : ℝ) ^ (n - 3) = ∏ _i ∈ smid, (Cm0 : ℝ) := by rw [Finset.prod_const, hsmid_card]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine prod_le_prod_nonneg smid (fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (le_of_lt hCm0_pos))
      (sq_nonneg _)) fun i _ => hmid0 (u i) (hu_pos i) (hu_le1 i)
  have hpair_prod : (Cp0 : ℝ) * (u i₂) ^ 2 * (u iₙ) ^ 2 ≤ (q i₂) ^ n * (q iₙ) ^ n := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden2_pos : 0 < (n : ℝ) - 2 * u i₂ := by linarith [hu_le1 i₂]
    let y₂ : ℝ := u i₂ / ((n : ℝ) - 2 * u i₂)
    have hy2_pos : 0 < y₂ := div_pos (hu_pos i₂) hden2_pos
    have hy2_le : y₂ ≤ 1 / ((n : ℝ) - 2) := by
      dsimp only [y₂]; rw [div_le_div_iff₀ hden2_pos (by linarith)]; nlinarith [hu_le1 i₂]
    have hanti := shapeA_antitoneOn hn
      ⟨hu_pos iₙ, le_trans (le_of_lt hC1) hy2_le⟩ ⟨hy2_pos, hy2_le⟩ (le_of_lt hC1)
    have hLHS_y2 : (shapeQ y₂) ^ n / y₂ ^ 2 =
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ n /
          ((u i₂) ^ 2 * ((n : ℝ) - 2 * u i₂) ^ (2 * (n - 1))) := by
      have h1 := shapeQ_C1_pow_eq (K := 1) hn (hu_pos i₂) (hu_le1 i₂)
      simpa using h1
    dsimp only at hanti; rw [hLHS_y2] at hanti
    have hp := hpair0 (u i₂) (hu_pos i₂) (hu_le1 i₂)
    have hden_all : 0 < (u i₂) ^ 2 * ((n : ℝ) - 2 * u i₂) ^ (2 * (n - 1)) :=
      mul_pos (sq_pos_of_pos (hu_pos i₂)) (pow_pos hden2_pos _)
    have h1 : (Cp0 : ℝ) * (u i₂) ^ 2 ≤
        (q i₂) ^ n * (((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ n /
          ((u i₂) ^ 2 * ((n : ℝ) - 2 * u i₂) ^ (2 * (n - 1)))) := by
      rw [mul_div_assoc', le_div_iff₀ hden_all]
      calc (Cp0 : ℝ) * (u i₂) ^ 2 * ((u i₂) ^ 2 * ((n : ℝ) - 2 * u i₂) ^ (2 * (n - 1)))
          = (Cp0 : ℝ) * (u i₂) ^ 4 * ((n : ℝ) - 2 * u i₂) ^ (2 * (n - 1)) := by ring
        _ ≤ (q i₂) ^ n * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ n := hp
    have h2 : (Cp0 : ℝ) * (u i₂) ^ 2 ≤ (q i₂) ^ n * ((q iₙ) ^ n / (u iₙ) ^ 2) :=
      le_trans h1 (mul_le_mul_of_nonneg_left hanti (pow_nonneg (le_of_lt (hq_pos i₂)) n))
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos (hu_pos iₙ))] at h2
    linarith
  have hS_pow : (S_lo : ℝ) ^ n ≤ (∑ i : Fin n, shapeW (u i)) ^ n :=
    pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_of_lt hSlo_pos)) hS_ge n
  have hbig_n : ((2 * (S_lo : ℝ)) ^ n * (Cm0 : ℝ) ^ (n - 3) * (Cp0 : ℝ)) * (∏ i : Fin n, u i) ^ 2 ≤
      ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n := by
    rw [mul_pow (∑ i : Fin n, shapeW (u i)), hprod_q, hprod_u]
    have hcomb : ((Cm0 : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ 2)) *
        ((Cp0 : ℝ) * (u i₂) ^ 2 * (u iₙ) ^ 2) ≤
        (∏ i ∈ smid, (q i) ^ n) * ((q i₂) ^ n * (q iₙ) ^ n) :=
      mul_le_mul hmid_prod hpair_prod
        (mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (le_of_lt hCp0_pos)) (sq_nonneg _)) (sq_nonneg _))
        (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hq_pos i)) n)
    have hcomb2 := mul_le_mul hS_pow hcomb
      (mul_nonneg (mul_nonneg (pow_nonneg (Rat.cast_nonneg.mpr (le_of_lt hCm0_pos)) _)
        (Finset.prod_nonneg fun i _ => sq_nonneg _))
        (mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (le_of_lt hCp0_pos)) (sq_nonneg _)) (sq_nonneg _)))
      (pow_nonneg (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i)) n)
    have hcomb3 := mul_le_mul_of_nonneg_left hcomb2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
    have hL : (2 : ℝ) ^ n * ((S_lo : ℝ) ^ n * (((Cm0 : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ 2)) *
        ((Cp0 : ℝ) * (u i₂) ^ 2 * (u iₙ) ^ 2))) =
        ((2 * (S_lo : ℝ)) ^ n * (Cm0 : ℝ) ^ (n - 3) * (Cp0 : ℝ)) *
          ((u i₂) ^ 2 * (∏ i ∈ smid, (u i) ^ 2) * (u iₙ) ^ 2) := by
      rw [mul_pow]; ring
    have hR : (2 : ℝ) ^ n * ((∑ i : Fin n, shapeW (u i)) ^ n *
        ((∏ i ∈ smid, (q i) ^ n) * ((q i₂) ^ n * (q iₙ) ^ n))) =
        (∑ i : Fin n, shapeW (u i)) ^ n *
          ((2 : ℝ) ^ n * (q i₂) ^ n * (∏ i ∈ smid, (q i) ^ n) * (q iₙ) ^ n) := by ring
    linarith
  have hprod_v_eq : ((speedProd v : ℕ) : ℝ) = (v i₁ : ℝ) ^ n * (∏ i : Fin n, u i) := by
    unfold speedProd; rw [Nat.cast_prod]
    have h1 : (v i₁ : ℝ) ^ n = ∏ _i : Fin n, (v i₁ : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [u]; field_simp [ne_of_gt hv1_pos]
  have hK_pos_R : (0 : ℝ) < (PackK : ℝ) := Rat.cast_pos.mpr hPack_pos
  have hwf_nn : 0 ≤ (∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) * (PackK : ℝ) :=
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (hq_pos i))
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i))))
      (le_of_lt hK_pos_R)
  have hfinal_R : (((speedProd v : ℕ) : ℝ) ^ 2) *
      (((2 * (S_lo : ℝ)) ^ n * (Cm0 : ℝ) ^ (n - 3) * (Cp0 : ℝ)) * (PackK : ℝ) ^ n) < 1 := by
    calc (((speedProd v : ℕ) : ℝ) ^ 2) *
          (((2 * (S_lo : ℝ)) ^ n * (Cm0 : ℝ) ^ (n - 3) * (Cp0 : ℝ)) * (PackK : ℝ) ^ n)
        = (v i₁ : ℝ) ^ (2 * n) * (PackK : ℝ) ^ n *
            (((2 * (S_lo : ℝ)) ^ n * (Cm0 : ℝ) ^ (n - 3) * (Cp0 : ℝ)) * (∏ i : Fin n, u i) ^ 2) := by
          rw [hprod_v_eq, mul_pow, ← pow_mul, mul_comm n 2]; ring
      _ ≤ (v i₁ : ℝ) ^ (2 * n) * (PackK : ℝ) ^ n *
            ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n :=
          mul_le_mul_of_nonneg_left hbig_n
            (mul_nonneg (pow_nonneg (le_of_lt hv1_pos) _) (pow_nonneg (le_of_lt hK_pos_R) _))
      _ = ((∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) * (PackK : ℝ)) ^ n := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
      _ < 1 := pow_lt_one₀ hwf_nn hwf' (by omega)
  exact_mod_cast hfinal_R

/-- Same fixed-`i₁` packing bridge for the published `H₀` (`b0` bucket `S ≤ S₁`), avoiding
re-running `counterexample_interval_cut` so all `S` buckets share the exact same `i₁` and `S`! -/
theorem ellipsoid_bound_of_fixed_H0 {n K p₁ p₂ pm : ℕ} (hn : 3 ≤ n)
    (hK : 1 ≤ K) (hp1 : 0 < p₁) (hp2 : 0 < p₂) (hpm : 0 < pm)
    (hpm_le : pm ≤ K) (hp2_le : p₂ ≤ 2 * K)
    (hsum_p : p₁ + p₂ + (n - 3) * pm = n * K)
    {Cm Cp H₀ PackK : ℚ} (hCm_pos : 0 < Cm) (hCp_pos : 0 < Cp) (_hH₀_pos : 0 < H₀) (hPack_pos : 0 < PackK)
    (hmid : ∀ x : ℝ, 0 < x → x ≤ 1 → (Cm : ℝ) * x ^ (2 * K - 2 * pm) ≤ (shapeQ x) ^ (n * K - pm))
    (hpair : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cp : ℝ) * x ^ (4 * K - 2 * p₂) * ((n : ℝ) - 2 * x) ^ (2 * K * (n - 1)) ≤
        (shapeQ x) ^ (n * K - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n * K))
    (hH : H₀ ^ (n * K) * ((p₁ : ℚ) ^ p₁ * (p₂ : ℚ) ^ p₂ * (pm : ℚ) ^ ((n - 3) * pm)) ≤
      ((n * K : ℕ) : ℚ) ^ (n * K) * 2 ^ (n * K - p₁) * Cm ^ (n - 3) * Cp)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    {i₁ i₂ iₙ : Fin n} (h12 : i₁ ≠ i₂) (h1n : i₁ ≠ iₙ) (h2n : i₂ ≠ iₙ)
    (hall_max : ∀ j : Fin n, v j ≤ v i₁)
    (hC1 : ((v iₙ : ℝ) / (v i₁ : ℝ)) <
      ((v i₂ : ℝ) / (v i₁ : ℝ)) / ((n : ℝ) - 2 * ((v i₂ : ℝ) / (v i₁ : ℝ))))
    (hwf : (∏ i : Fin n, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin n, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) * (PackK : ℝ) < 1) :
    ((speedProd v : ℚ) ^ 2) * ((H₀ * PackK) ^ n) < 1 := by
  let M : ℕ := n * K
  have hM_pos : 0 < M := Nat.mul_pos (by omega) hK
  have hp1_le_M : p₁ ≤ M := by omega
  have hp2_le_M : p₂ ≤ M := by omega
  have hpm_le_M : pm ≤ M :=
    calc pm ≤ K := hpm_le
      _ = 1 * K := (one_mul K).symm
      _ ≤ n * K := Nat.mul_le_mul_right K (by omega)
  have hv1_pos : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v i₁ : ℝ)
  have hu_pos : ∀ i, 0 < u i := fun i => div_pos (Nat.cast_pos.mpr (hv_pos i)) hv1_pos
  have hu_le1 : ∀ i, u i ≤ 1 := fun i => (div_le_one hv1_pos).mpr (by exact_mod_cast hall_max i)
  have hu1 : u i₁ = 1 := div_self (ne_of_gt hv1_pos)
  let q : Fin n → ℝ := fun i => shapeQ (u i)
  have hq_ge1 : ∀ i, (1 : ℝ) ≤ q i := fun i => by
    dsimp only [q, shapeQ]; exact dualShapeQ_ge_one (le_of_lt (hu_pos i)) (hu_le1 i)
  have hq_pos : ∀ i, 0 < q i := fun i => lt_of_lt_of_le zero_lt_one (hq_ge1 i)
  have hsum_scale : (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) =
      (v i₁ : ℝ) ^ 2 * (∑ i : Fin n, shapeW (u i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [shapeW, q, u]; field_simp [ne_of_gt hv1_pos, ne_of_gt (hq_pos i)]
  have hwf' : (∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) * (PackK : ℝ) < 1 := by
    simpa [u, q, hsum_scale] using hwf
  let s : Finset (Fin n) := Finset.univ.erase iₙ
  have hi1_s : i₁ ∈ s := Finset.mem_erase.mpr ⟨h1n, Finset.mem_univ _⟩
  have hi2_s : i₂ ∈ s := Finset.mem_erase.mpr ⟨h2n, Finset.mem_univ _⟩
  let smid : Finset (Fin n) := (s.erase i₁).erase i₂
  have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
  have hsmid_card : smid.card = n - 3 := by
    have h1 : (s.erase i₁).card = n - 2 := by
      rw [Finset.card_erase_of_mem hi1_s, Finset.card_erase_of_mem (Finset.mem_univ iₙ),
        Finset.card_univ, Fintype.card_fin]; omega
    rw [Finset.card_erase_of_mem hi2_s', h1]; omega
  let p : Fin n → ℕ := fun i => if i = i₁ then p₁ else if i = i₂ then p₂ else pm
  have hp_pos : ∀ i ∈ s, 0 < p i := fun i _ => by dsimp only [p]; split_ifs <;> assumption
  have hw_pos : ∀ i, 0 < shapeW (u i) := fun i => div_pos (sq_pos_of_pos (hu_pos i)) (hq_pos i)
  have hp_sum : ∑ i ∈ s, p i = M := by
    rw [← Finset.add_sum_erase s p hi1_s, ← Finset.add_sum_erase (s.erase i₁) p hi2_s']
    have hp1_eq : p i₁ = p₁ := by simp [p]
    have hp2_eq : p i₂ = p₂ := by simp [p, h12.symm]
    have hmid_eq : ∑ i ∈ smid, p i = (n - 3) * pm := by
      have hcongr : ∀ i ∈ smid, p i = pm := fun i hi => by
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [p, hne1, hne2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hsmid_card, smul_eq_mul]
    rw [hp1_eq, hp2_eq, hmid_eq]; omega
  have hp_sumR : (∑ i ∈ s, (p i : ℝ)) = (M : ℝ) := by rw [← Nat.cast_sum, hp_sum]
  have hamgm := weighted_amgm_finset s p (fun i => shapeW (u i)) hp_pos (fun i _ => hw_pos i) ⟨i₁, hi1_s⟩
  rw [hp_sum, hp_sumR] at hamgm
  have hsum_le_univ : ∑ i ∈ s, shapeW (u i) ≤ ∑ i : Fin n, shapeW (u i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i _ _ => le_of_lt (hw_pos i))
  have hamgm_univ : (M : ℝ) ^ M * (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) ≤
      (∑ i : Fin n, shapeW (u i)) ^ M :=
    le_trans hamgm (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i)) hsum_le_univ M)
  have hprod_w : (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
      ((1 / 2) ^ p₁ * (shapeW (u i₂)) ^ p₂ * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) := by
    rw [← Finset.mul_prod_erase s _ hi1_s, ← Finset.mul_prod_erase (s.erase i₁) _ hi2_s']
    have h1 : (shapeW (u i₁) / (p i₁ : ℝ)) ^ (p i₁) = (1 / 2) ^ p₁ / (p₁ : ℝ) ^ p₁ := by
      simp [p, hu1, shapeW_one, div_pow]
    have h2 : (shapeW (u i₂) / (p i₂ : ℝ)) ^ (p i₂) = (shapeW (u i₂)) ^ p₂ / (p₂ : ℝ) ^ p₂ := by
      simp [p, h12.symm, div_pow]
    have h3 : (∏ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
        (∏ i ∈ smid, (shapeW (u i)) ^ pm) / (pm : ℝ) ^ ((n - 3) * pm) := by
      have hc : ∀ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i) =
          (shapeW (u i)) ^ pm / (pm : ℝ) ^ pm := fun i hi => by
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [p, hne1, hne2, div_pow]
      rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib, Finset.prod_const, hsmid_card, ← pow_mul, mul_comm]
    rw [h1, h2, h3]; ring
  have hprod_q : (∏ i : Fin n, q i) ^ M =
      (2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M := by
    rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s q hi1_s, ← Finset.mul_prod_erase (s.erase i₁) q hi2_s']
    have hq1 : q i₁ = 2 := by dsimp only [q]; rw [hu1, shapeQ_one]
    rw [hq1, mul_pow, mul_pow, mul_pow, Finset.prod_pow]; ring
  have hprod_u : (∏ i : Fin n, u i) ^ (2 * K) =
      (u i₂) ^ (2 * K) * (∏ i ∈ smid, (u i) ^ (2 * K)) * (u iₙ) ^ (2 * K) := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s u hi1_s, ← Finset.mul_prod_erase (s.erase i₁) u hi2_s',
      hu1, one_mul, mul_pow, mul_pow, Finset.prod_pow]; ring
  have hmid_prod : (Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K)) ≤
      (∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M) := by
    rw [← Finset.prod_mul_distrib]
    have hconst : (Cm : ℝ) ^ (n - 3) = ∏ _i ∈ smid, (Cm : ℝ) := by rw [Finset.prod_const, hsmid_card]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine prod_le_prod_nonneg smid (fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (le_of_lt hCm_pos))
        (pow_nonneg (le_of_lt (hu_pos i)) _)) fun i _ => ?_
    have h1 := hmid (u i) (hu_pos i) (hu_le1 i)
    have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt (hu_pos i)) (2 * pm))
    have hL : (Cm : ℝ) * (u i) ^ (2 * K - 2 * pm) * (u i) ^ (2 * pm) = (Cm : ℝ) * (u i) ^ (2 * K) := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hR : (shapeQ (u i)) ^ (M - pm) * (u i) ^ (2 * pm) = (shapeW (u i)) ^ pm * (q i) ^ M :=
      shapeW_mul_shapeQ_pow (hu_pos i) (hu_le1 i) hpm_le_M
    linarith
  have hpair_prod : (Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K) ≤
      (shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden2_pos : 0 < (n : ℝ) - 2 * u i₂ := by linarith [hu_le1 i₂]
    let y₂ : ℝ := u i₂ / ((n : ℝ) - 2 * u i₂)
    have hy2_pos : 0 < y₂ := div_pos (hu_pos i₂) hden2_pos
    have hy2_le : y₂ ≤ 1 / ((n : ℝ) - 2) := by
      dsimp only [y₂]; rw [div_le_div_iff₀ hden2_pos (by linarith)]; nlinarith [hu_le1 i₂]
    have hanti := shapeA_antitoneOn hn
      ⟨hu_pos iₙ, le_trans (le_of_lt hC1) hy2_le⟩ ⟨hy2_pos, hy2_le⟩ (le_of_lt hC1)
    have hanti_K : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K ≤ ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K :=
      pow_le_pow_left₀ (by
        have hy2_le1 : y₂ ≤ 1 := le_trans hy2_le (by rw [div_le_one (by linarith)]; linarith)
        exact div_nonneg (pow_nonneg (le_of_lt (shapeQ_pos hy2_pos hy2_le1)) n) (sq_nonneg _))
        hanti K
    have hLHS_y2 : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K =
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1))) :=
      shapeQ_C1_pow_eq hn (hu_pos i₂) (hu_le1 i₂)
    have hRHS_un : ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K = (q iₙ) ^ M / (u iₙ) ^ (2 * K) := by
      dsimp only [q, M]; rw [div_pow, ← pow_mul, ← pow_mul]
    rw [hLHS_y2, hRHS_un] at hanti_K
    have hp_ineq := hpair (u i₂) (hu_pos i₂) (hu_le1 i₂)
    have hstep1 : (Cp : ℝ) * (u i₂) ^ (2 * K) ≤
        ((shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂)) *
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))) := by
      have hden_all : 0 < (u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) :=
        mul_pos (pow_pos (hu_pos i₂) _) (pow_pos hden2_pos _)
      rw [mul_div_assoc', le_div_iff₀ hden_all]
      have hpow_u : (u i₂) ^ (4 * K - 2 * p₂) * (u i₂) ^ (2 * p₂) =
          (u i₂) ^ (2 * K) * (u i₂) ^ (2 * K) := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]; congr 1; omega
      calc (Cp : ℝ) * (u i₂) ^ (2 * K) * ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))
          = (Cp : ℝ) * ((u i₂) ^ (2 * K) * (u i₂) ^ (2 * K)) *
              ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) := by ring
        _ = (Cp : ℝ) * (u i₂) ^ (4 * K - 2 * p₂) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) *
              (u i₂) ^ (2 * p₂) := by rw [← hpow_u]; ring
        _ ≤ (shapeQ (u i₂)) ^ (M - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M *
              (u i₂) ^ (2 * p₂) :=
            mul_le_mul_of_nonneg_right hp_ineq (pow_nonneg (le_of_lt (hu_pos i₂)) _)
        _ = (shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂) *
              ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M := by ring
    have hstep2 : (shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂) =
        (shapeW (u i₂)) ^ p₂ * (q i₂) ^ M :=
      shapeW_mul_shapeQ_pow (hu_pos i₂) (hu_le1 i₂) hp2_le_M
    have hstep3 : (Cp : ℝ) * (u i₂) ^ (2 * K) ≤
        ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) * ((q iₙ) ^ M / (u iₙ) ^ (2 * K)) := by
      calc (Cp : ℝ) * (u i₂) ^ (2 * K)
          ≤ ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) *
            (((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
              ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))) := by
            rw [← hstep2]; exact hstep1
        _ ≤ ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) * ((q iₙ) ^ M / (u iₙ) ^ (2 * K)) :=
            mul_le_mul_of_nonneg_left hanti_K (mul_nonneg (pow_nonneg (le_of_lt (hw_pos i₂)) _)
              (pow_nonneg (le_of_lt (hq_pos i₂)) _))
    rw [mul_div_assoc', le_div_iff₀ (pow_pos (hu_pos iₙ) _)] at hstep3
    linarith
  have hH_R : (H₀ : ℝ) ^ M * ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) ≤
      (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hH; simpa [M] using h
  have hden_p_pos : (0 : ℝ) < (p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm) := by
    have h1 : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp1
    have h2 : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp2
    have h3 : (0 : ℝ) < (pm : ℝ) := Nat.cast_pos.mpr hpm
    positivity
  have hpow2 : ((1 / 2 : ℝ) ^ p₁) * (2 : ℝ) ^ M = (2 : ℝ) ^ (M - p₁) := by
    have h2eq : (2 : ℝ) ^ M = (2 : ℝ) ^ p₁ * (2 : ℝ) ^ (M - p₁) := by
      rw [← pow_add, Nat.add_sub_of_le hp1_le_M]
    rw [h2eq, one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero p₁ (by norm_num)), one_mul]
  have hbig_M : (H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K) ≤
      (∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M := by
    have h1 : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) *
        (∏ i : Fin n, u i) ^ (2 * K) ≤
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by
      have hmul_q := mul_le_mul_of_nonneg_right hamgm_univ
        (pow_nonneg (Finset.prod_nonneg (s := Finset.univ) fun i _ => le_of_lt (hq_pos i)) M)
      rw [hprod_w, hprod_q] at hmul_q
      have hmul_den := mul_le_mul_of_nonneg_left hmul_q (le_of_lt hden_p_pos)
      have hL_simp : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((M : ℝ) ^ M *
            (((1 / 2 : ℝ) ^ p₁ * (shapeW (u i₂)) ^ p₂ * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
              ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm))) *
            ((2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M)) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
            ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) := by
        field_simp [ne_of_gt hden_p_pos]; rw [← hpow2]; ring
      rw [hL_simp] at hmul_den
      have hcomb := mul_le_mul hmid_prod hpair_prod
        (mul_nonneg (mul_nonneg (by exact_mod_cast le_of_lt hCp_pos)
          (pow_nonneg (le_of_lt (hu_pos i₂)) _)) (pow_nonneg (le_of_lt (hu_pos iₙ)) _))
        (mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hw_pos i)) _)
          (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hq_pos i)) _))
      have hcomb2 := mul_le_mul_of_nonneg_left hcomb
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg M) M)
          (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (M - p₁)))
      have hL_eq : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) *
          (∏ i : Fin n, u i) ^ (2 * K) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            (((Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K))) *
              ((Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K))) := by rw [hprod_u]; ring
      have hR_eq : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            (((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
              ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M)) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
            ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) := by ring
      have hq_back : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((∑ i : Fin n, shapeW (u i)) ^ M *
            ((2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M)) =
          ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by rw [← hprod_q]
      linarith
    have h2 : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K)) ≤
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by
      have h3 := mul_le_mul_of_nonneg_right hH_R
        (pow_nonneg (Finset.prod_nonneg (s := Finset.univ) fun i _ => le_of_lt (hu_pos i)) (2 * K))
      linarith
    exact le_of_mul_le_mul_left h2 hden_p_pos
  have hbig_n : (H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2 ≤
      ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n := by
    refine le_of_pow_le_pow_left₀ (by omega : K ≠ 0)
      (pow_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i))
        (Finset.prod_nonneg fun i _ => le_of_lt (hq_pos i))) n) ?_
    calc ((H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2) ^ K
        = (H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K) := by
          dsimp only [M]; rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M := hbig_M
      _ = (((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n) ^ K := by
          dsimp only [M]; rw [← pow_mul, mul_pow]
  have hprod_v_eq : ((speedProd v : ℕ) : ℝ) = (v i₁ : ℝ) ^ n * (∏ i : Fin n, u i) := by
    unfold speedProd; rw [Nat.cast_prod]
    have h1 : (v i₁ : ℝ) ^ n = ∏ _i : Fin n, (v i₁ : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [u]; field_simp [ne_of_gt hv1_pos]
  have hK_pos_R : (0 : ℝ) < (PackK : ℝ) := Rat.cast_pos.mpr hPack_pos
  have hwf_nn : 0 ≤ (∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) * (PackK : ℝ) :=
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (hq_pos i))
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i))))
      (le_of_lt hK_pos_R)
  have hfinal_R : (((speedProd v : ℕ) : ℝ) ^ 2) * (((H₀ : ℝ) * (PackK : ℝ)) ^ n) < 1 := by
    calc (((speedProd v : ℕ) : ℝ) ^ 2) * (((H₀ : ℝ) * (PackK : ℝ)) ^ n)
        = (v i₁ : ℝ) ^ (2 * n) * (PackK : ℝ) ^ n * ((H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2) := by
          rw [hprod_v_eq, mul_pow, mul_pow, ← pow_mul, mul_comm n 2]; ring
      _ ≤ (v i₁ : ℝ) ^ (2 * n) * (PackK : ℝ) ^ n *
          ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n :=
          mul_le_mul_of_nonneg_left hbig_n
            (mul_nonneg (pow_nonneg (le_of_lt hv1_pos) _) (pow_nonneg (le_of_lt hK_pos_R) _))
      _ = ((∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) * (PackK : ℝ)) ^ n := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
      _ < 1 := pow_lt_one₀ hwf_nn hwf' (by omega)
  exact_mod_cast hfinal_R

/-! #### Certified `K = 1` `(Cm0, Cp0)` Factors for `n = 17` and `n = 18` (pure kernel `decide`, zero `native_decide`) -/

theorem hmid_k1_seventeen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((1757 : ℚ) : ℝ) * x ^ 2 ≤ (shapeQ x) ^ 17 := by
  simpa using (show ∀ x : ℝ, 0 < x → x ≤ 1 → (1757 : ℝ) * x ^ 2 ≤ (shapeQ x) ^ 17 by
    exact mid_bound_of_brackets (A := 17) (B := 2) (r₁l := (13 / 180)) (r₁h := (19 / 263))
      (r₂l := (122 / 141)) (r₂h := (167 / 193)) (C := 1757) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (13 / 180 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (13 / 180 : ℝ) ^ 2 := by norm_num
        suffices h : (13 / 180 : ℝ) ^ 2 *
            (-(2 * (17 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((17 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (13 / 180 : ℝ) ^ 2 *
            (-(2 * (17 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((17 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            -((2 : ℝ) * ((13 / 180 : ℝ) - x) ^ 2 + (11 / 6 : ℝ) * ((13 / 180 : ℝ) - x) * x + (1 / 4050 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2 : ℝ) * ((13 / 180 : ℝ) - x) ^ 2 + (11 / 6 : ℝ) * ((13 / 180 : ℝ) - x) * x + (1 / 4050 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (19 / 263 : ℝ) := by linarith
        have hb : 0 ≤ (122 / 141 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((122 / 141 : ℝ) - (19 / 263 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((122 / 141 : ℝ) - (19 / 263 : ℝ)) ^ 2 *
            (-(2 * (17 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((17 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((122 / 141 : ℝ) - (19 / 263 : ℝ)) ^ 2 *
            (-(2 * (17 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((17 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            (20 / 69169 : ℝ) * ((122 / 141 : ℝ) - x) ^ 2 + (15878 / 789 : ℝ) * ((122 / 141 : ℝ) - x) * (x - (19 / 263 : ℝ)) + (10 / 19881 : ℝ) * (x - (19 / 263 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (167 / 193 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (167 / 193 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (167 / 193 : ℝ)) ^ 2 *
            (-(2 * (17 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((17 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (167 / 193 : ℝ)) ^ 2 *
            (-(2 * (17 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((17 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            -((16 / 37249 : ℝ) * ((1 : ℝ) - x) ^ 2 + (660 / 193 : ℝ) * ((1 : ℝ) - x) * (x - (167 / 193 : ℝ)) + (4 : ℝ) * (x - (167 / 193 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16 / 37249 : ℝ) * ((1 : ℝ) - x) ^ 2 + (660 / 193 : ℝ) * ((1 : ℝ) - x) * (x - (167 / 193 : ℝ)) + (4 : ℝ) * (x - (167 / 193 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num))

theorem hpair_k1_seventeen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((46704403 : ℚ) : ℝ) * x ^ 4 * ((17 : ℝ) - 2 * x) ^ (2 * (17 - 1)) ≤
      (shapeQ x) ^ 17 * ((17 : ℝ) ^ 2 - 2 * (17 : ℝ) * x - x ^ 2) ^ 17 := by
  simpa using (show ∀ x : ℝ, 0 < x → x ≤ 1 →
      (46704403 : ℝ) * x ^ 4 * ((17 : ℝ) - 2 * x) ^ 32 ≤
        (shapeQ x) ^ 17 * ((17 : ℝ) ^ 2 - 2 * (17 : ℝ) * x - x ^ 2) ^ 17 by
    exact pair_bound_of_brackets (n := 17) (M := 17) (Ap := 17) (Bp := 4) (Cp := 32)
      (z₁l := (62 / 359)) (z₁h := (19 / 110)) (z₂l := (19 / 23)) (z₂h := (328 / 397)) (C := 46704403)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (62 / 359 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (62 / 359 : ℝ) ^ 5 := by norm_num
        suffices h : (62 / 359 : ℝ) ^ 5 * pairDerivPoly 17 17 17 4 32 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (62 / 359 : ℝ) ^ 5 * pairDerivPoly 17 17 17 4 32 x =
            -((19652 : ℝ) * ((62 / 359 : ℝ) - x) ^ 5 +
              (26531356 / 359 : ℝ) * ((62 / 359 : ℝ) - x) ^ 4 * x +
              (13393707448 / 128881 : ℝ) * ((62 / 359 : ℝ) - x) ^ 3 * x ^ 2 +
              (2995586670152 / 46268279 : ℝ) * ((62 / 359 : ℝ) - x) ^ 2 * x ^ 3 +
              (250357562666500 / 16610312161 : ℝ) * ((62 / 359 : ℝ) - x) * x ^ 4 +
              (787624818460 / 5963102065799 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (19652 : ℝ) * ((62 / 359 : ℝ) - x) ^ 5 +
              (26531356 / 359 : ℝ) * ((62 / 359 : ℝ) - x) ^ 4 * x +
              (13393707448 / 128881 : ℝ) * ((62 / 359 : ℝ) - x) ^ 3 * x ^ 2 +
              (2995586670152 / 46268279 : ℝ) * ((62 / 359 : ℝ) - x) ^ 2 * x ^ 3 +
              (250357562666500 / 16610312161 : ℝ) * ((62 / 359 : ℝ) - x) * x ^ 4 +
              (787624818460 / 5963102065799 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (19 / 110 : ℝ) := by linarith
        have hb : 0 ≤ (19 / 23 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((19 / 23 : ℝ) - (19 / 110 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((19 / 23 : ℝ) - (19 / 110 : ℝ)) ^ 5 * pairDerivPoly 17 17 17 4 32 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((19 / 23 : ℝ) - (19 / 110 : ℝ)) ^ 5 * pairDerivPoly 17 17 17 4 32 x =
            (1045702242 / 503284375 : ℝ) * ((19 / 23 : ℝ) - x) ^ 5 +
              (12001597368219 / 210464375 : ℝ) * ((19 / 23 : ℝ) - x) ^ 4 * (x - (19 / 110 : ℝ)) +
              (14461212591234 / 88012375 : ℝ) * ((19 / 23 : ℝ) - x) ^ 3 * (x - (19 / 110 : ℝ)) ^ 2 +
              (5798734618959 / 36805175 : ℝ) * ((19 / 23 : ℝ) - x) ^ 2 * (x - (19 / 110 : ℝ)) ^ 3 +
              (154768511844 / 3078251 : ℝ) * ((19 / 23 : ℝ) - x) * (x - (19 / 110 : ℝ)) ^ 4 +
              (31288680 / 6436343 : ℝ) * (x - (19 / 110 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (328 / 397 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (328 / 397 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (328 / 397 : ℝ)) ^ 5 * pairDerivPoly 17 17 17 4 32 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (328 / 397 : ℝ)) ^ 5 * pairDerivPoly 17 17 17 4 32 x =
            -((35142962756852 / 9861716961757 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (332614505229292 / 24840596881 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (328 / 397 : ℝ)) +
              (3541693385900 / 62570773 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (328 / 397 : ℝ)) ^ 2 +
              (14086816364 / 157609 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (328 / 397 : ℝ)) ^ 3 +
              (24808384 / 397 : ℝ) * ((1 : ℝ) - x) * (x - (328 / 397 : ℝ)) ^ 4 +
              (16328 : ℝ) * (x - (328 / 397 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (35142962756852 / 9861716961757 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (332614505229292 / 24840596881 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (328 / 397 : ℝ)) +
              (3541693385900 / 62570773 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (328 / 397 : ℝ)) ^ 2 +
              (14086816364 / 157609 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (328 / 397 : ℝ)) ^ 3 +
              (24808384 / 397 : ℝ) * ((1 : ℝ) - x) * (x - (328 / 397 : ℝ)) ^ 4 +
              (16328 : ℝ) * (x - (328 / 397 : ℝ)) ^ 5 by positivity])
      (pair_hbox_of_nat 17 17 17 4 32 46704403 62 359 19 110
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (pair_hbox_of_nat 17 17 17 4 32 46704403 19 23 328 397
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (pair_hat1_of_nat (n := 17) (by omega) (by decide)))

theorem hmid_k1_eighteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((1992 : ℚ) : ℝ) * x ^ 2 ≤ (shapeQ x) ^ 18 := by
  simpa using (show ∀ x : ℝ, 0 < x → x ≤ 1 → (1992 : ℝ) * x ^ 2 ≤ (shapeQ x) ^ 18 by
    exact mid_bound_of_brackets (A := 18) (B := 2) (r₁l := (7 / 104)) (r₁h := (20 / 297))
      (r₂l := (187 / 214)) (r₂h := (97 / 111)) (C := 1992) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (7 / 104 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (7 / 104 : ℝ) ^ 2 := by norm_num
        suffices h : (7 / 104 : ℝ) ^ 2 *
            (-(2 * (18 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((18 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (7 / 104 : ℝ) ^ 2 *
            (-(2 * (18 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((18 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            -((2 : ℝ) * ((7 / 104 : ℝ) - x) ^ 2 + (24 / 13 : ℝ) * ((7 / 104 : ℝ) - x) * x + (1 / 5408 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2 : ℝ) * ((7 / 104 : ℝ) - x) ^ 2 + (24 / 13 : ℝ) * ((7 / 104 : ℝ) - x) * x + (1 / 5408 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (20 / 297 : ℝ) := by linarith
        have hb : 0 ≤ (187 / 214 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((187 / 214 : ℝ) - (20 / 297 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((187 / 214 : ℝ) - (20 / 297 : ℝ)) ^ 2 *
            (-(2 * (18 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((18 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((187 / 214 : ℝ) - (20 / 297 : ℝ)) ^ 2 *
            (-(2 * (18 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((18 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            (62 / 88209 : ℝ) * ((187 / 214 : ℝ) - x) ^ 2 + (78092 / 3531 : ℝ) * ((187 / 214 : ℝ) - x) * (x - (20 / 297 : ℝ)) + (19 / 22898 : ℝ) * (x - (20 / 297 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (97 / 111 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (97 / 111 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (97 / 111 : ℝ)) ^ 2 *
            (-(2 * (18 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((18 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (97 / 111 : ℝ)) ^ 2 *
            (-(2 * (18 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((18 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            -((4 / 12321 : ℝ) * ((1 : ℝ) - x) ^ 2 + (128 / 37 : ℝ) * ((1 : ℝ) - x) * (x - (97 / 111 : ℝ)) + (4 : ℝ) * (x - (97 / 111 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (4 / 12321 : ℝ) * ((1 : ℝ) - x) ^ 2 + (128 / 37 : ℝ) * ((1 : ℝ) - x) * (x - (97 / 111 : ℝ)) + (4 : ℝ) * (x - (97 / 111 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num))

theorem hpair_k1_eighteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((68396398 : ℚ) : ℝ) * x ^ 4 * ((18 : ℝ) - 2 * x) ^ (2 * (18 - 1)) ≤
      (shapeQ x) ^ 18 * ((18 : ℝ) ^ 2 - 2 * (18 : ℝ) * x - x ^ 2) ^ 18 := by
  simpa using (show ∀ x : ℝ, 0 < x → x ≤ 1 →
      (68396398 : ℝ) * x ^ 4 * ((18 : ℝ) - 2 * x) ^ 34 ≤
        (shapeQ x) ^ 18 * ((18 : ℝ) ^ 2 - 2 * (18 : ℝ) * x - x ^ 2) ^ 18 by
    exact pair_bound_of_brackets (n := 18) (M := 18) (Ap := 18) (Bp := 4) (Cp := 34)
      (z₁l := (45 / 284)) (z₁h := (29 / 183)) (z₂l := (58 / 69)) (z₂h := (327 / 389)) (C := 68396398)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (45 / 284 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (45 / 284 : ℝ) ^ 5 := by norm_num
        suffices h : (45 / 284 : ℝ) ^ 5 * pairDerivPoly 18 18 18 4 34 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (45 / 284 : ℝ) ^ 5 * pairDerivPoly 18 18 18 4 34 x =
            -((23328 : ℝ) * ((45 / 284 : ℝ) - x) ^ 5 +
              (6269400 / 71 : ℝ) * ((45 / 284 : ℝ) - x) ^ 4 * x +
              (630388170 / 5041 : ℝ) * ((45 / 284 : ℝ) - x) ^ 3 * x ^ 2 +
              (449609244615 / 5726576 : ℝ) * ((45 / 284 : ℝ) - x) ^ 2 * x ^ 3 +
              (14990399819235 / 813173792 : ℝ) * ((45 / 284 : ℝ) - x) * x ^ 4 +
              (225017045253 / 461882713856 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (23328 : ℝ) * ((45 / 284 : ℝ) - x) ^ 5 +
              (6269400 / 71 : ℝ) * ((45 / 284 : ℝ) - x) ^ 4 * x +
              (630388170 / 5041 : ℝ) * ((45 / 284 : ℝ) - x) ^ 3 * x ^ 2 +
              (449609244615 / 5726576 : ℝ) * ((45 / 284 : ℝ) - x) ^ 2 * x ^ 3 +
              (14990399819235 / 813173792 : ℝ) * ((45 / 284 : ℝ) - x) * x ^ 4 +
              (225017045253 / 461882713856 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (29 / 183 : ℝ) := by linarith
        have hb : 0 ≤ (58 / 69 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((58 / 69 : ℝ) - (29 / 183 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((58 / 69 : ℝ) - (29 / 183 : ℝ)) ^ 5 * pairDerivPoly 18 18 18 4 34 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((58 / 69 : ℝ) - (29 / 183 : ℝ)) ^ 5 * pairDerivPoly 18 18 18 4 34 x =
            (359371307912 / 205236901143 : ℝ) * ((58 / 69 : ℝ) - x) ^ 5 +
              (6140539964289488 / 77384405349 : ℝ) * ((58 / 69 : ℝ) - x) ^ 4 * (x - (29 / 183 : ℝ)) +
              (6676080902996996 / 29177726607 : ℝ) * ((58 / 69 : ℝ) - x) ^ 3 * (x - (29 / 183 : ℝ)) ^ 2 +
              (2415502813316728 / 11001437901 : ℝ) * ((58 / 69 : ℝ) - x) ^ 2 * (x - (29 / 183 : ℝ)) ^ 3 +
              (290847623320048 / 4148083143 : ℝ) * ((58 / 69 : ℝ) - x) * (x - (29 / 183 : ℝ)) ^ 4 +
              (2668853824 / 1564031349 : ℝ) * (x - (29 / 183 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (327 / 389 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (327 / 389 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (327 / 389 : ℝ)) ^ 5 * pairDerivPoly 18 18 18 4 34 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (327 / 389 : ℝ)) ^ 5 * pairDerivPoly 18 18 18 4 34 x =
            -((18910501496424 / 8907339520949 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (375382433345976 / 22898045041 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (327 / 389 : ℝ)) +
              (4054394046816 / 58863869 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (327 / 389 : ℝ)) ^ 2 +
              (16369055488 / 151321 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (327 / 389 : ℝ)) ^ 3 +
              (29284088 / 389 : ℝ) * ((1 : ℝ) - x) * (x - (327 / 389 : ℝ)) ^ 4 +
              (19592 : ℝ) * (x - (327 / 389 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (18910501496424 / 8907339520949 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (375382433345976 / 22898045041 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (327 / 389 : ℝ)) +
              (4054394046816 / 58863869 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (327 / 389 : ℝ)) ^ 2 +
              (16369055488 / 151321 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (327 / 389 : ℝ)) ^ 3 +
              (29284088 / 389 : ℝ) * ((1 : ℝ) - x) * (x - (327 / 389 : ℝ)) ^ 4 +
              (19592 : ℝ) * (x - (327 / 389 : ℝ)) ^ 5 by positivity])
      (pair_hbox_of_nat 18 18 18 4 34 68396398 45 284 29 183
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (pair_hbox_of_nat 18 18 18 4 34 68396398 58 69 327 389
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (pair_hat1_of_nat (n := 18) (by omega) (by decide)))

/-! ### Section 3: Pure-Kernel 1D Cube-Witness `hpair4` Verifier (Zero `rpow`) -/

/-- Strictly increasing monotonicity of `shapeW x = x^2 / (1 + 2x - x^2)` on `[0, 1]`. -/
theorem shapeW_strictMono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    shapeW a < shapeW b := by
  unfold shapeW shapeQ
  have hqa : 0 < 1 + 2 * a - a ^ 2 := by nlinarith
  have hqb : 0 < 1 + 2 * b - b ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ hqa hqb]
  have hid : b ^ 2 * (1 + 2 * a - a ^ 2) - a ^ 2 * (1 + 2 * b - b ^ 2) =
      (b - a) * (a + b + 2 * a * b) := by ring
  have hpos : 0 < (b - a) * (a + b + 2 * a * b) := mul_pos (by linarith) (by nlinarith)
  linarith

theorem shapeW_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    shapeW a ≤ shapeW b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (shapeW_strictMono ha0 hlt hb1)

/-- `gPoly S_hi t = shapeQ t * (shapeQ t - t^2 / S_hi) = (shapeQ t)^2 * (1 - shapeW t / S_hi)`. -/
noncomputable def gPoly (S_hi t : ℝ) : ℝ := shapeQ t * (shapeQ t - t ^ 2 / S_hi)

theorem gPoly_eq_shapeQ_sq_mul {S_hi t : ℝ} (hS : 0 < S_hi) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gPoly S_hi t = (shapeQ t) ^ 2 * (1 - shapeW t / S_hi) := by
  unfold gPoly shapeW
  have hq : 0 < shapeQ t := by unfold shapeQ; nlinarith
  field_simp [ne_of_gt hS, ne_of_gt hq]

/-- `gPoly S_hi t / (1 + t)^4` is antitone on `[0, 1]` whenever `shapeW t ≤ S_hi` (i.e. `t ≤ y_max`). -/
theorem gPoly_div_pow4_anti {S_hi a b : ℝ} (hS : 0 < S_hi)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hbS : shapeW b ≤ S_hi) :
    gPoly S_hi b / (1 + b) ^ 4 ≤ gPoly S_hi a / (1 + a) ^ 4 := by
  rw [gPoly_eq_shapeQ_sq_mul hS ha0 (le_trans hab hb1),
    gPoly_eq_shapeQ_sq_mul hS (le_trans ha0 hab) hb1]
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have hqa : 0 ≤ shapeQ a / (1 + a) ^ 2 := by
    unfold shapeQ; exact div_nonneg (by nlinarith) (sq_nonneg _)
  have hqb : 0 ≤ shapeQ b / (1 + b) ^ 2 := by
    unfold shapeQ; exact div_nonneg (by nlinarith) (sq_nonneg _)
  have hq_anti : shapeQ b / (1 + b) ^ 2 ≤ shapeQ a / (1 + a) ^ 2 := by
    unfold shapeQ
    rw [div_le_div_iff₀ (sq_pos_of_pos h1b) (sq_pos_of_pos h1a)]
    have hid : (1 + 2 * a - a ^ 2) * (1 + b) ^ 2 - (1 + 2 * b - b ^ 2) * (1 + a) ^ 2 =
        2 * (b - a) * (b + a + 2 * a * b) := by ring
    have hnn : 0 ≤ 2 * (b - a) * (b + a + 2 * a * b) := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by nlinarith)
    linarith
  have hqsq : (shapeQ b / (1 + b) ^ 2) ^ 2 ≤ (shapeQ a / (1 + a) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hqb hq_anti 2
  have hw_le : shapeW a ≤ shapeW b := shapeW_mono ha0 hab hb1
  have hp_anti : 1 - shapeW b / S_hi ≤ 1 - shapeW a / S_hi := by
    have := div_le_div_of_nonneg_right hw_le (le_of_lt hS); linarith
  have hpb_nn : 0 ≤ 1 - shapeW b / S_hi := by
    have : shapeW b / S_hi ≤ 1 := (div_le_one hS).mpr hbS
    linarith
  have hmul := mul_le_mul hqsq hp_anti hpb_nn (sq_nonneg _)
  have hL : (shapeQ b / (1 + b) ^ 2) ^ 2 * (1 - shapeW b / S_hi) =
      (shapeQ b) ^ 2 * (1 - shapeW b / S_hi) / (1 + b) ^ 4 := by field_simp [ne_of_gt h1b]
  have hR : (shapeQ a / (1 + a) ^ 2) ^ 2 * (1 - shapeW a / S_hi) =
      (shapeQ a) ^ 2 * (1 - shapeW a / S_hi) / (1 + a) ^ 4 := by field_simp [ne_of_gt h1a]
  linarith

/-- Universal monotonicity of `gPoly S_hi` on `[0, 1/2]` for ALL `S_hi ≥ 3/5`
via the exact degree-3 positive Bernstein identity on `s = 1 - 2t, u = 2t`. -/
theorem gPoly_mono_half {S_hi a b : ℝ} (hS : (3 : ℝ) / 5 ≤ S_hi)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    gPoly S_hi a ≤ gPoly S_hi b := by
  have hS_pos : 0 < S_hi := by linarith
  have hc_le : 1 / S_hi ≤ 5 / 3 := by
    rw [div_le_div_iff₀ hS_pos (by norm_num)]; linarith
  have hderiv : ∀ t : ℝ, HasDerivAt (gPoly S_hi)
      (4 + (4 - 2 / S_hi) * t - (12 + 6 / S_hi) * t ^ 2 + (4 + 4 / S_hi) * t ^ 3) t := by
    intro t
    have hq := hasDerivAt_shapeQ t
    have ht2 : HasDerivAt (fun x : ℝ => x ^ 2 / S_hi) (2 * t / S_hi) t := by
      have h := (hasDerivAt_pow 2 t).div_const S_hi
      simpa using h
    have hmul := hq.mul (hq.sub ht2)
    have hfun : gPoly S_hi = shapeQ * (shapeQ - fun x : ℝ => x ^ 2 / S_hi) := by
      funext x; rfl
    rw [hfun]
    convert hmul using 1
    dsimp only [Pi.sub_apply, shapeQ]
    field_simp [ne_of_gt hS_pos]
    ring
  have hmono : MonotoneOn (gPoly S_hi) (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).hasDerivWithinAt)
      (fun t ht => by
        have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
        set s : ℝ := 1 - 2 * t
        set u : ℝ := 2 * t
        have hs0 : 0 ≤ s := by dsimp only [s]; linarith [ht_mem.2]
        have hu0 : 0 ≤ u := by dsimp only [u]; linarith [ht_mem.1]
        set c : ℝ := 1 / S_hi
        have hid : 4 + (4 - 2 / S_hi) * t - (12 + 6 / S_hi) * t ^ 2 + (4 + 4 / S_hi) * t ^ 3 =
            4 * s ^ 3 + (14 - c) * s ^ 2 * u + (13 - 7 / 2 * c) * s * u ^ 2 + (7 / 2 - 2 * c) * u ^ 3 := by
          dsimp only [s, u, c]; field_simp [ne_of_gt hS_pos]; ring
        rw [hid]
        have hc1 : 0 ≤ 14 - c := by dsimp only [c]; linarith
        have hc2 : 0 ≤ 13 - 7 / 2 * c := by dsimp only [c]; linarith
        have hc3 : 0 ≤ 7 / 2 - 2 * c := by dsimp only [c]; linarith
        positivity)
  exact hmono ⟨ha0, le_trans hab hb⟩ ⟨le_trans ha0 hab, hb⟩ hab

/-- Helper: prove `∀ t ∈ [0, 1], gPoly S_hi t ≤ Gp` from `gPoly S_hi (1/2) ≤ Gp` and
two subinterval bounds on `[1/2, 5/8]` and `[5/8, 1]`. -/
theorem gPoly_le_of_split {S_hi Gp : ℝ} (hS : (3 : ℝ) / 5 ≤ S_hi)
    (hhalf : gPoly S_hi (1 / 2) ≤ Gp)
    (hseg1 : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 5 / 8 → gPoly S_hi t ≤ Gp)
    (hseg2 : ∀ t : ℝ, 5 / 8 ≤ t → t ≤ 1 → gPoly S_hi t ≤ Gp) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly S_hi t ≤ Gp := by
  intro t ht0 ht1
  by_cases h1 : t ≤ 1 / 2
  · exact le_trans (gPoly_mono_half hS ht0 h1 le_rfl) hhalf
  · by_cases h2 : t ≤ 5 / 8
    · exact hseg1 t (by linarith) h2
    · exact hseg2 t (by linarith) ht1

/-- `QPair` helpers for 1D `hpair4` verification. -/
def QPair.pow4 (a : QPair) : QPair := QPair.sq (QPair.sq a)
def QPair.pow12 (a : QPair) : QPair := QPair.cube (QPair.pow4 a)
def QPair.shapeQQP (t : QPair) : QPair :=
  QPair.sub (QPair.add (QPair.ofNat 1) (QPair.mul (QPair.ofNat 2) t)) (QPair.sq t)
def QPair.shapeWQP (t : QPair) : QPair := QPair.divPos (QPair.sq t) (QPair.shapeQQP t)
def QPair.gPolyQP (Shi t : QPair) : QPair :=
  QPair.mul (QPair.shapeQQP t) (QPair.sub (QPair.shapeQQP t) (QPair.divPos (QPair.sq t) Shi))
def QPair.gUbQP (Shi Gp T : QPair) : QPair :=
  if QPair.leB T (QPair.mkQ 1 2) then QPair.gPolyQP Shi T else Gp

theorem QPair.pow4_valid {a : QPair} (ha : a.valid) : (QPair.pow4 a).valid :=
  QPair.sq_valid (QPair.sq_valid ha)
theorem QPair.pow12_valid {a : QPair} (ha : a.valid) : (QPair.pow12 a).valid :=
  QPair.cube_valid (QPair.pow4_valid ha)
theorem QPair.toRat_pow4 (a : QPair) : (QPair.pow4 a).toRat = a.toRat ^ 4 := by
  unfold QPair.pow4; rw [QPair.toRat_sq, QPair.toRat_sq]; ring
theorem QPair.toRat_pow12 (a : QPair) : (QPair.pow12 a).toRat = a.toRat ^ 12 := by
  unfold QPair.pow12; rw [QPair.toRat_cube, QPair.toRat_pow4]; ring

theorem QPair.shapeQQP_valid {t : QPair} (ht : t.valid) : (QPair.shapeQQP t).valid :=
  QPair.sub_valid (QPair.add_valid (QPair.ofNat_valid 1) (QPair.mul_valid (QPair.ofNat_valid 2) ht))
    (QPair.sq_valid ht)

theorem QPair.toRat_shapeQQP {t : QPair} (ht : t.valid) :
    (QPair.shapeQQP t).toRat = 1 + 2 * t.toRat - t.toRat ^ 2 := by
  unfold QPair.shapeQQP
  rw [QPair.toRat_sub (QPair.add_valid (QPair.ofNat_valid 1) (QPair.mul_valid (QPair.ofNat_valid 2) ht))
        (QPair.sq_valid ht),
      QPair.toRat_add (QPair.ofNat_valid 1) (QPair.mul_valid (QPair.ofNat_valid 2) ht),
      QPair.toRat_mul, QPair.toRat_sq, QPair.toRat_ofNat, QPair.toRat_ofNat]; push_cast; rfl

theorem QPair.shapeQQP_num_pos {t : QPair} (ht : t.valid) (ht0 : 0 ≤ t.toRat) (ht1 : t.toRat ≤ 1) :
    0 < (QPair.shapeQQP t).num := by
  apply QPair.pos_num_of_lt_zero (QPair.shapeQQP_valid ht)
  rw [QPair.toRat_shapeQQP ht]; nlinarith

theorem QPair.shapeWQP_valid {t : QPair} (ht : t.valid) (ht0 : 0 ≤ t.toRat) (ht1 : t.toRat ≤ 1) :
    (QPair.shapeWQP t).valid :=
  QPair.divPos_valid (QPair.sq_valid ht) (QPair.shapeQQP_num_pos ht ht0 ht1)

theorem QPair.toRat_shapeWQP {t : QPair} (ht : t.valid) (ht0 : 0 ≤ t.toRat) (ht1 : t.toRat ≤ 1) :
    (QPair.shapeWQP t).toRat = t.toRat ^ 2 / (1 + 2 * t.toRat - t.toRat ^ 2) := by
  unfold QPair.shapeWQP
  rw [QPair.toRat_divPos (QPair.sq_valid ht) (QPair.shapeQQP_valid ht) (QPair.shapeQQP_num_pos ht ht0 ht1),
    QPair.toRat_sq, QPair.toRat_shapeQQP ht]

theorem QPair.gPolyQP_valid {Shi t : QPair} (hS_pos : 0 < Shi.num) (ht : t.valid) :
    (QPair.gPolyQP Shi t).valid :=
  QPair.mul_valid (QPair.shapeQQP_valid ht)
    (QPair.sub_valid (QPair.shapeQQP_valid ht) (QPair.divPos_valid (QPair.sq_valid ht) hS_pos))

theorem QPair.toRat_gPolyQP {Shi t : QPair} (hSv : Shi.valid) (hS_pos : 0 < Shi.num) (ht : t.valid) :
    (QPair.gPolyQP Shi t).toRat =
      (1 + 2 * t.toRat - t.toRat ^ 2) * ((1 + 2 * t.toRat - t.toRat ^ 2) - t.toRat ^ 2 / Shi.toRat) := by
  unfold QPair.gPolyQP
  rw [QPair.toRat_mul,
    QPair.toRat_sub (QPair.shapeQQP_valid ht) (QPair.divPos_valid (QPair.sq_valid ht) hS_pos),
    QPair.toRat_divPos (QPair.sq_valid ht) hSv hS_pos, QPair.toRat_sq, QPair.toRat_shapeQQP ht]

/-- Single `pair(1, y)` 1D cube-witness check on `[lo, hi]`. -/
def checkPair1StepQP (Shi M4 lo hi a b : QPair) : Bool :=
  let onePlusLo := QPair.add (QPair.ofNat 1) lo
  let onePlusHi := QPair.add (QPair.ofNat 1) hi
  let A4 := QPair.divPos (QPair.gPolyQP Shi lo) (QPair.pow4 onePlusLo)
  let p1 := QPair.sub (QPair.ofNat 1) (QPair.divPos (QPair.mkQ 1 2) Shi)
  let B4 := QPair.mul (QPair.mul (QPair.ofNat 4) p1) (QPair.pow4 (QPair.divPos hi onePlusHi))
  let lhsM := QPair.cube (QPair.add (QPair.pow4 a) (QPair.pow4 b))
  decide lo.valid && decide hi.valid && decide a.valid && decide b.valid &&
  QPair.leB (QPair.ofNat 0) lo && QPair.ltB lo hi && QPair.leB hi (QPair.ofNat 1) &&
  QPair.leB (QPair.ofNat 0) a && QPair.leB (QPair.ofNat 0) b &&
  QPair.leB A4 (QPair.pow12 a) && QPair.leB B4 (QPair.pow12 b) && QPair.leB lhsM M4

def checkPair1ChainQP (Shi M4 : QPair) (cur : QPair) : List (QPair × QPair × QPair) → QPair → Bool
  | [], ymax => QPair.leB ymax cur
  | (hi, a, b) :: rest, ymax =>
      checkPair1StepQP Shi M4 cur hi a b && checkPair1ChainQP Shi M4 hi rest ymax

/-- Single `non-i1 (x, y)` 1D cube-witness check on `r = y / x ∈ [rlo, rhi]`. -/
def checkNon1StepQP (Shi M4 Gp rlo rhi xm a b : QPair) : Bool :=
  let rem := QPair.sub Shi (QPair.mkQ 1 2)
  let rloXm := QPair.mul rlo xm
  let xmOk := QPair.leB (QPair.ofNat 1) xm ||
    QPair.leB rem (QPair.add (QPair.shapeWQP xm) (QPair.shapeWQP rloXm))
  let yUb := QPair.minQ (QPair.ofNat 1) (QPair.mul rhi xm)
  let onePlusLo := QPair.add (QPair.ofNat 1) rlo
  let onePlusHi := QPair.add (QPair.ofNat 1) rhi
  let A4 := QPair.divPos (QPair.gUbQP Shi Gp yUb) (QPair.pow4 onePlusLo)
  let B4 := QPair.mul (QPair.gUbQP Shi Gp xm) (QPair.pow4 (QPair.divPos rhi onePlusHi))
  let lhsM := QPair.cube (QPair.add (QPair.pow4 a) (QPair.pow4 b))
  decide rlo.valid && decide rhi.valid && decide xm.valid && decide a.valid && decide b.valid &&
  QPair.leB (QPair.ofNat 0) rlo && QPair.ltB rlo rhi && QPair.leB rhi (QPair.ofNat 1) &&
  QPair.ltB (QPair.ofNat 0) xm && QPair.leB xm (QPair.ofNat 1) &&
  QPair.leB (QPair.ofNat 0) a && QPair.leB (QPair.ofNat 0) b &&
  xmOk && QPair.leB A4 (QPair.pow12 a) && QPair.leB B4 (QPair.pow12 b) && QPair.leB lhsM M4

def checkNon1ChainQP (Shi M4 Gp : QPair) (cur : QPair) :
    List (QPair × QPair × QPair × QPair) → Bool
  | [] => QPair.leB (QPair.ofNat 1) cur
  | (rhi, xm, a, b) :: rest =>
      checkNon1StepQP Shi M4 Gp cur rhi xm a b && checkNon1ChainQP Shi M4 Gp rhi rest

/-- Full sound `hpair4` certificate checker for `S ≤ Shi`. -/
def checkHpair4QP (Shi M4 Gp ymax : QPair)
    (p1List : List (QPair × QPair × QPair))
    (n1List : List (QPair × QPair × QPair × QPair)) : Bool :=
  decide Shi.valid && decide M4.valid && decide Gp.valid && decide ymax.valid &&
  QPair.leB (QPair.mkQ 3 5) Shi && QPair.leB Shi (QPair.ofNat 1) &&
  QPair.ltB (QPair.ofNat 0) ymax && QPair.leB ymax (QPair.ofNat 1) &&
  QPair.leB (QPair.sub Shi (QPair.mkQ 1 2)) (QPair.shapeWQP ymax) &&
  checkPair1ChainQP Shi M4 (QPair.ofNat 0) p1List ymax &&
  checkNon1ChainQP Shi M4 Gp (QPair.ofNat 0) n1List

private theorem le_cube_of_pow4_le_pow12 {A a : ℝ} (_hA0 : 0 ≤ A) (ha0 : 0 ≤ a)
    (h : A ^ 4 ≤ a ^ 12) : A ≤ a ^ 3 := by
  have h1 : A ^ 4 ≤ (a ^ 3) ^ 4 := by
    have : (a ^ 3) ^ 4 = a ^ 12 := by ring
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (pow_nonneg ha0 3) h1

private theorem checkPair1StepQP_sound {Shi M4 lo hi a b : QPair}
    (hSv : Shi.valid) (hMv : M4.valid) (hS_pos : 0 < Shi.num) (hS_gt : (1 : ℝ) / 2 < (Shi.toRat : ℝ))
    (hchk : checkPair1StepQP Shi M4 lo hi a b = true)
    {y : ℝ} (hlo_le : (lo.toRat : ℝ) ≤ y) (hy_le : y ≤ (hi.toRat : ℝ))
    (hyS : shapeW y ≤ (Shi.toRat : ℝ))
    {p1 pj : ℝ} (hp1_pos : 0 < p1) (hpj_pos : 0 < pj)
    (hp1_le : p1 ≤ 1 - (1 / 2 : ℝ) / (Shi.toRat : ℝ))
    (hpj_le : pj ≤ 1 - shapeW y / (Shi.toRat : ℝ))
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ((1 : ℝ) * Real.sqrt (shapeQ y) * X + y * Real.sqrt 2 * Y) ^ 4 ≤
      (M4.toRat : ℝ) * (1 + y) ^ 4 * (X ^ 4 / pj + Y ^ 4 / p1) := by
  unfold checkPair1StepQP at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo_v, hhi_v⟩, ha_v⟩, hb_v⟩, hlo0_b⟩, hlohi_b⟩, hhi1_b⟩, ha0_b⟩, hb0_b⟩, hA_b⟩, hB_b⟩, hM_b⟩
  have hlo0Q : 0 ≤ lo.toRat := by simpa [QPair.toRat_ofNat] using (QPair.leB_iff (QPair.ofNat_valid 0) hlo_v).mp hlo0_b
  have hlohiQ : lo.toRat < hi.toRat := (QPair.ltB_iff hlo_v hhi_v).mp hlohi_b
  have hhi1Q : hi.toRat ≤ 1 := by simpa [QPair.toRat_ofNat] using (QPair.leB_iff hhi_v (QPair.ofNat_valid 1)).mp hhi1_b
  have ha0Q : 0 ≤ a.toRat := by simpa [QPair.toRat_ofNat] using (QPair.leB_iff (QPair.ofNat_valid 0) ha_v).mp ha0_b
  have hb0Q : 0 ≤ b.toRat := by simpa [QPair.toRat_ofNat] using (QPair.leB_iff (QPair.ofNat_valid 0) hb_v).mp hb0_b
  have hlo0R : (0 : ℝ) ≤ (lo.toRat : ℝ) := by exact_mod_cast hlo0Q
  have hhi1R : (hi.toRat : ℝ) ≤ 1 := by exact_mod_cast hhi1Q
  have hy0 : 0 ≤ y := le_trans hlo0R hlo_le
  have hy1 : y ≤ 1 := le_trans hy_le hhi1R
  have ha0R : (0 : ℝ) ≤ (a.toRat : ℝ) := by exact_mod_cast ha0Q
  have hb0R : (0 : ℝ) ≤ (b.toRat : ℝ) := by exact_mod_cast hb0Q
  have h1lo_v : (QPair.add (QPair.ofNat 1) lo).valid := QPair.add_valid (QPair.ofNat_valid 1) hlo_v
  have h1hi_v : (QPair.add (QPair.ofNat 1) hi).valid := QPair.add_valid (QPair.ofNat_valid 1) hhi_v
  have h1lo_pos : 0 < (QPair.pow4 (QPair.add (QPair.ofNat 1) lo)).num := by
    apply QPair.pos_num_of_lt_zero (QPair.pow4_valid h1lo_v)
    rw [QPair.toRat_pow4, QPair.toRat_add (QPair.ofNat_valid 1) hlo_v, QPair.toRat_ofNat]
    positivity
  have h1hi_pos : 0 < (QPair.add (QPair.ofNat 1) hi).num := by
    apply QPair.pos_num_of_lt_zero h1hi_v
    rw [QPair.toRat_add (QPair.ofNat_valid 1) hhi_v, QPair.toRat_ofNat]; linarith
  have hA4_v : (QPair.divPos (QPair.gPolyQP Shi lo) (QPair.pow4 (QPair.add (QPair.ofNat 1) lo))).valid :=
    QPair.divPos_valid (QPair.gPolyQP_valid hS_pos hlo_v) h1lo_pos
  have hp1_v : (QPair.sub (QPair.ofNat 1) (QPair.divPos (QPair.mkQ 1 2) Shi)).valid :=
    QPair.sub_valid (QPair.ofNat_valid 1) (QPair.divPos_valid (by decide) hS_pos)
  have hB4_v : (QPair.mul (QPair.mul (QPair.ofNat 4) (QPair.sub (QPair.ofNat 1) (QPair.divPos (QPair.mkQ 1 2) Shi)))
      (QPair.pow4 (QPair.divPos hi (QPair.add (QPair.ofNat 1) hi)))).valid :=
    QPair.mul_valid (QPair.mul_valid (QPair.ofNat_valid 4) hp1_v)
      (QPair.pow4_valid (QPair.divPos_valid hhi_v h1hi_pos))
  have hM_v : (QPair.cube (QPair.add (QPair.pow4 a) (QPair.pow4 b))).valid :=
    QPair.cube_valid (QPair.add_valid (QPair.pow4_valid ha_v) (QPair.pow4_valid hb_v))
  have hA_R : gPoly (Shi.toRat : ℝ) (lo.toRat : ℝ) / (1 + (lo.toRat : ℝ)) ^ 4 ≤ (a.toRat : ℝ) ^ 12 := by
    have hq := (QPair.leB_iff hA4_v (QPair.pow12_valid ha_v)).mp hA_b
    rw [QPair.toRat_divPos (QPair.gPolyQP_valid hS_pos hlo_v) (QPair.pow4_valid h1lo_v) h1lo_pos,
      QPair.toRat_gPolyQP hSv hS_pos hlo_v, QPair.toRat_pow4, QPair.toRat_add (QPair.ofNat_valid 1) hlo_v,
      QPair.toRat_ofNat, QPair.toRat_pow12] at hq
    have hR := Rat.cast_le (K := ℝ).mpr hq
    simpa [gPoly, shapeQ] using hR
  have hB_R : 4 * (1 - (1 / 2 : ℝ) / (Shi.toRat : ℝ)) * ((hi.toRat : ℝ) / (1 + (hi.toRat : ℝ))) ^ 4 ≤
      (b.toRat : ℝ) ^ 12 := by
    have hq := (QPair.leB_iff hB4_v (QPair.pow12_valid hb_v)).mp hB_b
    rw [QPair.toRat_mul, QPair.toRat_mul, QPair.toRat_ofNat,
      QPair.toRat_sub (QPair.ofNat_valid 1) (QPair.divPos_valid (by decide) hS_pos),
      QPair.toRat_ofNat, QPair.toRat_divPos (by decide) hSv hS_pos, QPair.toRat_mkQ,
      QPair.toRat_pow4, QPair.toRat_divPos hhi_v h1hi_v h1hi_pos,
      QPair.toRat_add (QPair.ofNat_valid 1) hhi_v, QPair.toRat_ofNat, QPair.toRat_pow12] at hq
    have hR := Rat.cast_le (K := ℝ).mpr hq
    simpa using hR
  have hM_R : ((a.toRat : ℝ) ^ 4 + (b.toRat : ℝ) ^ 4) ^ 3 ≤ (M4.toRat : ℝ) := by
    have hq := (QPair.leB_iff hM_v hMv).mp hM_b
    rw [QPair.toRat_cube, QPair.toRat_add (QPair.pow4_valid ha_v) (QPair.pow4_valid hb_v),
      QPair.toRat_pow4, QPair.toRat_pow4] at hq
    exact_mod_cast hq
  -- Apply `pair4_of_cube_witness` to scaled `(1/(1+y), y/(1+y))`!
  have h1y_pos : 0 < 1 + y := by linarith
  have hS_posR : (0 : ℝ) < (Shi.toRat : ℝ) := by linarith
  have hq_nn : 0 ≤ shapeQ y := by unfold shapeQ; nlinarith
  have hA_pow4 : ((1 / (1 + y)) * Real.sqrt (shapeQ y) * Real.sqrt (Real.sqrt pj)) ^ 4 ≤ (a.toRat : ℝ) ^ 12 := by
    have hsqrt : (Real.sqrt (shapeQ y)) ^ 4 = (shapeQ y) ^ 2 := by
      calc (Real.sqrt (shapeQ y)) ^ 4 = ((Real.sqrt (shapeQ y)) ^ 2) ^ 2 := by ring
        _ = (shapeQ y) ^ 2 := by rw [Real.sq_sqrt hq_nn]
    have hrr : (Real.sqrt (Real.sqrt pj)) ^ 4 = pj := by
      calc (Real.sqrt (Real.sqrt pj)) ^ 4 = ((Real.sqrt (Real.sqrt pj)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt pj) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg pj)]
        _ = pj := Real.sq_sqrt (le_of_lt hpj_pos)
    calc ((1 / (1 + y)) * Real.sqrt (shapeQ y) * Real.sqrt (Real.sqrt pj)) ^ 4
        = (shapeQ y) ^ 2 * pj / (1 + y) ^ 4 := by
          rw [mul_pow, mul_pow, hsqrt, hrr, one_div, inv_pow]; ring
      _ ≤ (shapeQ y) ^ 2 * (1 - shapeW y / (Shi.toRat : ℝ)) / (1 + y) ^ 4 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpj_le (sq_nonneg _)) (by positivity)
      _ = gPoly (Shi.toRat : ℝ) y / (1 + y) ^ 4 := by rw [gPoly_eq_shapeQ_sq_mul hS_posR hy0 hy1]
      _ ≤ gPoly (Shi.toRat : ℝ) (lo.toRat : ℝ) / (1 + (lo.toRat : ℝ)) ^ 4 :=
          gPoly_div_pow4_anti hS_posR hlo0R hlo_le hy1 hyS
      _ ≤ (a.toRat : ℝ) ^ 12 := hA_R
  have hB_pow4 : ((y / (1 + y)) * Real.sqrt 2 * Real.sqrt (Real.sqrt p1)) ^ 4 ≤ (b.toRat : ℝ) ^ 12 := by
    have hsqrt2 : (Real.sqrt 2) ^ 4 = 4 := by
      calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 4 := by norm_num
    have hrr : (Real.sqrt (Real.sqrt p1)) ^ 4 = p1 := by
      calc (Real.sqrt (Real.sqrt p1)) ^ 4 = ((Real.sqrt (Real.sqrt p1)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt p1) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg p1)]
        _ = p1 := Real.sq_sqrt (le_of_lt hp1_pos)
    have hrat_mono : y / (1 + y) ≤ (hi.toRat : ℝ) / (1 + (hi.toRat : ℝ)) := by
      rw [div_le_div_iff₀ h1y_pos (by linarith)]; nlinarith
    have hrat4 : (y / (1 + y)) ^ 4 ≤ ((hi.toRat : ℝ) / (1 + (hi.toRat : ℝ))) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg hy0 (le_of_lt h1y_pos)) hrat_mono 4
    have hp1_ub_nn : 0 ≤ 1 - (1 / 2 : ℝ) / (Shi.toRat : ℝ) := le_trans (le_of_lt hp1_pos) hp1_le
    calc ((y / (1 + y)) * Real.sqrt 2 * Real.sqrt (Real.sqrt p1)) ^ 4
        = 4 * p1 * (y / (1 + y)) ^ 4 := by rw [mul_pow, mul_pow, hsqrt2, hrr]; ring
      _ ≤ 4 * (1 - (1 / 2 : ℝ) / (Shi.toRat : ℝ)) * ((hi.toRat : ℝ) / (1 + (hi.toRat : ℝ))) ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp1_le (by norm_num)) hrat4
            (pow_nonneg (div_nonneg hy0 (le_of_lt h1y_pos)) 4) (by positivity)
      _ ≤ (b.toRat : ℝ) ^ 12 := hB_R
  have hA := le_cube_of_pow4_le_pow12 (by positivity) ha0R hA_pow4
  have hB := le_cube_of_pow4_le_pow12 (by positivity) hb0R hB_pow4
  have hsum1 : (1 : ℝ) / (1 + y) + y / (1 + y) = 1 := by field_simp [ne_of_gt h1y_pos]
  have hpw := pair4_of_cube_witness (vi := 1 / (1 + y)) (vj := y / (1 + y))
    (qi := 2) (qj := shapeQ y) (pi := p1) (pj := pj) (M4 := (M4.toRat : ℝ))
    (a := (a.toRat : ℝ)) (b := (b.toRat : ℝ)) (x := X) (y := Y)
    (by positivity) (by positivity) hp1_pos hpj_pos ha0R hb0R hX hY hA hB
    (by rw [hsum1, one_pow, mul_one]; exact hM_R)
  rw [hsum1, one_pow, mul_one] at hpw
  have hmul := mul_le_mul_of_nonneg_left hpw (pow_nonneg (le_of_lt h1y_pos) 4)
  have hL : (1 + y) ^ 4 * (1 / (1 + y) * Real.sqrt (shapeQ y) * X + y / (1 + y) * Real.sqrt 2 * Y) ^ 4 =
      ((1 : ℝ) * Real.sqrt (shapeQ y) * X + y * Real.sqrt 2 * Y) ^ 4 := by
    rw [← mul_pow]; congr 1; field_simp [ne_of_gt h1y_pos]
  linarith

private theorem checkPair1ChainQP_sound {Shi M4 : QPair}
    (hSv : Shi.valid) (hMv : M4.valid) (hS_pos : 0 < Shi.num) (hS_gt : (1 : ℝ) / 2 < (Shi.toRat : ℝ))
    (cur ymax : QPair) (hcur_v : cur.valid) (hym_v : ymax.valid)
    (list : List (QPair × QPair × QPair))
    (hchk : checkPair1ChainQP Shi M4 cur list ymax = true)
    {y : ℝ} (hlo : (cur.toRat : ℝ) < y) (hhi : y ≤ (ymax.toRat : ℝ))
    (hyS : shapeW y ≤ (Shi.toRat : ℝ))
    {p1 pj : ℝ} (hp1_pos : 0 < p1) (hpj_pos : 0 < pj)
    (hp1_le : p1 ≤ 1 - (1 / 2 : ℝ) / (Shi.toRat : ℝ))
    (hpj_le : pj ≤ 1 - shapeW y / (Shi.toRat : ℝ))
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ((1 : ℝ) * Real.sqrt (shapeQ y) * X + y * Real.sqrt 2 * Y) ^ 4 ≤
      (M4.toRat : ℝ) * (1 + y) ^ 4 * (X ^ 4 / pj + Y ^ 4 / p1) := by
  induction list generalizing cur with
  | nil =>
    unfold checkPair1ChainQP at hchk
    have hle : ymax.toRat ≤ cur.toRat := (QPair.leB_iff hym_v hcur_v).mp hchk
    have hleR : (ymax.toRat : ℝ) ≤ (cur.toRat : ℝ) := by exact_mod_cast hle
    linarith
  | cons hd rest ih =>
    rcases hd with ⟨hi, a, b⟩
    unfold checkPair1ChainQP at hchk
    simp only [Bool.and_eq_true] at hchk
    have hhi_v : hi.valid := by
      have h1 := hchk.1; unfold checkPair1StepQP at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.1.1.1.1.1.1.1.1.1.2
    by_cases hy : y ≤ (hi.toRat : ℝ)
    · exact checkPair1StepQP_sound hSv hMv hS_pos hS_gt hchk.1 (le_of_lt hlo) hy hyS hp1_pos hpj_pos hp1_le hpj_le hX hY
    · exact ih hi hhi_v hchk.2 (lt_of_not_ge hy)

private theorem gPoly_le_gUbQP {Shi Gp T : QPair}
    (hSv : Shi.valid) (_hGv : Gp.valid) (hTv : T.valid)
    (hS_pos : 0 < Shi.num) (hS35 : (3 : ℝ) / 5 ≤ (Shi.toRat : ℝ))
    (hGp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly (Shi.toRat : ℝ) t ≤ (Gp.toRat : ℝ))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ (T.toRat : ℝ)) (ht1 : t ≤ 1) :
    gPoly (Shi.toRat : ℝ) t ≤ ((QPair.gUbQP Shi Gp T).toRat : ℝ) := by
  unfold QPair.gUbQP
  by_cases h : QPair.leB T (QPair.mkQ 1 2) = true
  · simp only [h, ↓reduceIte]
    have hTle : T.toRat ≤ (1 / 2 : ℚ) := by
      simpa [QPair.toRat_mkQ] using (QPair.leB_iff hTv (by decide)).mp h
    have hTleR : (T.toRat : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr hTle
    have hmono := gPoly_mono_half hS35 ht0 htT hTleR
    rw [QPair.toRat_gPolyQP hSv hS_pos hTv]
    have heq : (((1 + 2 * T.toRat - T.toRat ^ 2) *
        ((1 + 2 * T.toRat - T.toRat ^ 2) - T.toRat ^ 2 / Shi.toRat) : ℚ) : ℝ) =
        gPoly (Shi.toRat : ℝ) (T.toRat : ℝ) := by
      unfold gPoly shapeQ; push_cast; rfl
    linarith
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact hGp_all t ht0 ht1

private theorem gUbQP_valid {Shi Gp T : QPair} (hGv : Gp.valid) (hTv : T.valid) (hS_pos : 0 < Shi.num) :
    (QPair.gUbQP Shi Gp T).valid := by
  unfold QPair.gUbQP; split_ifs
  · exact QPair.gPolyQP_valid hS_pos hTv
  · exact hGv

private theorem checkNon1StepQP_sound {Shi M4 Gp rlo rhi xm a b : QPair}
    (hSv : Shi.valid) (hMv : M4.valid) (hGv : Gp.valid)
    (hS_pos : 0 < Shi.num) (hS35 : (3 : ℝ) / 5 ≤ (Shi.toRat : ℝ))
    (hGp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly (Shi.toRat : ℝ) t ≤ (Gp.toRat : ℝ))
    (hchk : checkNon1StepQP Shi M4 Gp rlo rhi xm a b = true)
    {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hsumW : shapeW x + shapeW y ≤ (Shi.toRat : ℝ) - 1 / 2)
    (hrlo_le : (rlo.toRat : ℝ) ≤ y / x) (hr_le : y / x ≤ (rhi.toRat : ℝ))
    {px py : ℝ} (hpx_pos : 0 < px) (hpy_pos : 0 < py)
    (hpx_le : px ≤ 1 - shapeW x / (Shi.toRat : ℝ))
    (hpy_le : py ≤ 1 - shapeW y / (Shi.toRat : ℝ))
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (x * Real.sqrt (shapeQ y) * X + y * Real.sqrt (shapeQ x) * Y) ^ 4 ≤
      (M4.toRat : ℝ) * (x + y) ^ 4 * (X ^ 4 / py + Y ^ 4 / px) := by
  unfold checkNon1StepQP at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrlo_v, hrhi_v⟩, hxm_v⟩, ha_v⟩, hb_v⟩, hrlo0_b⟩, hrlohi_b⟩, hrhi1_b⟩, hxm0_b⟩, hxm1_b⟩, ha0_b⟩, hb0_b⟩, hxmOk_b⟩, hA_b⟩, hB_b⟩, hM_b⟩
  have hrlo0Q : 0 ≤ rlo.toRat := by simpa [QPair.toRat_ofNat] using (QPair.leB_iff (QPair.ofNat_valid 0) hrlo_v).mp hrlo0_b
  have hrlohiQ : rlo.toRat < rhi.toRat := (QPair.ltB_iff hrlo_v hrhi_v).mp hrlohi_b
  have hrhi1Q : rhi.toRat ≤ 1 := by simpa [QPair.toRat_ofNat] using (QPair.leB_iff hrhi_v (QPair.ofNat_valid 1)).mp hrhi1_b
  have hxm0Q : 0 < xm.toRat := by simpa [QPair.toRat_ofNat] using (QPair.ltB_iff (QPair.ofNat_valid 0) hxm_v).mp hxm0_b
  have hxm1Q : xm.toRat ≤ 1 := by simpa [QPair.toRat_ofNat] using (QPair.leB_iff hxm_v (QPair.ofNat_valid 1)).mp hxm1_b
  have ha0Q : 0 ≤ a.toRat := by simpa [QPair.toRat_ofNat] using (QPair.leB_iff (QPair.ofNat_valid 0) ha_v).mp ha0_b
  have hb0Q : 0 ≤ b.toRat := by simpa [QPair.toRat_ofNat] using (QPair.leB_iff (QPair.ofNat_valid 0) hb_v).mp hb0_b
  have hrlo0R : (0 : ℝ) ≤ (rlo.toRat : ℝ) := by exact_mod_cast hrlo0Q
  have hrhi1R : (rhi.toRat : ℝ) ≤ 1 := by exact_mod_cast hrhi1Q
  have hxm0R : (0 : ℝ) < (xm.toRat : ℝ) := by exact_mod_cast hxm0Q
  have hxm1R : (xm.toRat : ℝ) ≤ 1 := by exact_mod_cast hxm1Q
  have ha0R : (0 : ℝ) ≤ (a.toRat : ℝ) := by exact_mod_cast ha0Q
  have hb0R : (0 : ℝ) ≤ (b.toRat : ℝ) := by exact_mod_cast hb0Q
  -- Deduce `x ≤ xm` from `xmOk`:
  have hx_le_xm : x ≤ (xm.toRat : ℝ) := by
    rcases Bool.or_eq_true_iff.mp hxmOk_b with h1le | hwle
    · have h1 : (1 : ℚ) ≤ xm.toRat := by simpa [QPair.toRat_ofNat] using (QPair.leB_iff (QPair.ofNat_valid 1) hxm_v).mp h1le
      have h1R : (1 : ℝ) ≤ (xm.toRat : ℝ) := by exact_mod_cast h1
      linarith
    · have hrloXm_v : (QPair.mul rlo xm).valid := QPair.mul_valid hrlo_v hxm_v
      have hrloXm0 : 0 ≤ (QPair.mul rlo xm).toRat := by
        rw [QPair.toRat_mul]; exact mul_nonneg hrlo0Q (le_of_lt hxm0Q)
      have hrloXm1 : (QPair.mul rlo xm).toRat ≤ 1 := by
        rw [QPair.toRat_mul]; nlinarith
      have hrem_v : (QPair.sub Shi (QPair.mkQ 1 2)).valid := QPair.sub_valid hSv (by decide)
      have hwadd_v : (QPair.add (QPair.shapeWQP xm) (QPair.shapeWQP (QPair.mul rlo xm))).valid :=
        QPair.add_valid (QPair.shapeWQP_valid hxm_v (le_of_lt hxm0Q) hxm1Q)
          (QPair.shapeWQP_valid hrloXm_v hrloXm0 hrloXm1)
      have hwQ := (QPair.leB_iff hrem_v hwadd_v).mp hwle
      rw [QPair.toRat_sub hSv (by decide), QPair.toRat_mkQ,
        QPair.toRat_add (QPair.shapeWQP_valid hxm_v (le_of_lt hxm0Q) hxm1Q)
          (QPair.shapeWQP_valid hrloXm_v hrloXm0 hrloXm1),
        QPair.toRat_shapeWQP hxm_v (le_of_lt hxm0Q) hxm1Q,
        QPair.toRat_shapeWQP hrloXm_v hrloXm0 hrloXm1, QPair.toRat_mul] at hwQ
      have hwR : (Shi.toRat : ℝ) - 1 / 2 ≤
          shapeW (xm.toRat : ℝ) + shapeW ((rlo.toRat : ℝ) * (xm.toRat : ℝ)) := by
        have h := Rat.cast_le (K := ℝ).mpr hwQ
        simpa [shapeW, shapeQ] using h
      by_contra hgt
      have hlt : (xm.toRat : ℝ) < x := lt_of_not_ge hgt
      have hwx : shapeW (xm.toRat : ℝ) < shapeW x := shapeW_strictMono (le_of_lt hxm0R) hlt hx1
      have hrlox_le_y : (rlo.toRat : ℝ) * (xm.toRat : ℝ) ≤ y := by
        have h1 : (rlo.toRat : ℝ) * x ≤ y := (le_div_iff₀ hx0).mp hrlo_le
        have h2 : (rlo.toRat : ℝ) * (xm.toRat : ℝ) ≤ (rlo.toRat : ℝ) * x :=
          mul_le_mul_of_nonneg_left (le_of_lt hlt) hrlo0R
        linarith
      have hwy : shapeW ((rlo.toRat : ℝ) * (xm.toRat : ℝ)) ≤ shapeW y :=
        shapeW_mono (mul_nonneg hrlo0R (le_of_lt hxm0R)) hrlox_le_y (le_trans hyx hx1)
      linarith
  -- Deduce `y ≤ yUb`:
  let r : ℝ := y / x
  have hr0 : 0 < r := div_pos hy0 hx0
  have hr1 : r ≤ 1 := (div_le_one hx0).mpr hyx
  have hy_le_yUb : y ≤ ((QPair.minQ (QPair.ofNat 1) (QPair.mul rhi xm)).toRat : ℝ) := by
    rw [QPair.toRat_minQ (QPair.ofNat_valid 1) (QPair.mul_valid hrhi_v hxm_v),
      QPair.toRat_ofNat, QPair.toRat_mul]
    push_cast
    refine le_min (le_trans hyx hx1) ?_
    have h1 : y ≤ (rhi.toRat : ℝ) * x := (div_le_iff₀ hx0).mp hr_le
    have h2 : (rhi.toRat : ℝ) * x ≤ (rhi.toRat : ℝ) * (xm.toRat : ℝ) :=
      mul_le_mul_of_nonneg_left hx_le_xm (by linarith)
    linarith
  -- Unpack `A4 ≤ a^12`, `B4 ≤ b^12`, `(a^4+b^4)^3 ≤ M4`:
  have hyUb_v : (QPair.minQ (QPair.ofNat 1) (QPair.mul rhi xm)).valid :=
    QPair.minQ_valid (QPair.ofNat_valid 1) (QPair.mul_valid hrhi_v hxm_v)
  have h1lo_v : (QPair.add (QPair.ofNat 1) rlo).valid := QPair.add_valid (QPair.ofNat_valid 1) hrlo_v
  have h1hi_v : (QPair.add (QPair.ofNat 1) rhi).valid := QPair.add_valid (QPair.ofNat_valid 1) hrhi_v
  have h1lo_pos : 0 < (QPair.pow4 (QPair.add (QPair.ofNat 1) rlo)).num := by
    apply QPair.pos_num_of_lt_zero (QPair.pow4_valid h1lo_v)
    rw [QPair.toRat_pow4, QPair.toRat_add (QPair.ofNat_valid 1) hrlo_v, QPair.toRat_ofNat]; positivity
  have h1hi_pos : 0 < (QPair.add (QPair.ofNat 1) rhi).num := by
    apply QPair.pos_num_of_lt_zero h1hi_v
    rw [QPair.toRat_add (QPair.ofNat_valid 1) hrhi_v, QPair.toRat_ofNat]; linarith
  have hA4_v : (QPair.divPos (QPair.gUbQP Shi Gp (QPair.minQ (QPair.ofNat 1) (QPair.mul rhi xm)))
      (QPair.pow4 (QPair.add (QPair.ofNat 1) rlo))).valid :=
    QPair.divPos_valid (gUbQP_valid hGv hyUb_v hS_pos) h1lo_pos
  have hB4_v : (QPair.mul (QPair.gUbQP Shi Gp xm)
      (QPair.pow4 (QPair.divPos rhi (QPair.add (QPair.ofNat 1) rhi)))).valid :=
    QPair.mul_valid (gUbQP_valid hGv hxm_v hS_pos) (QPair.pow4_valid (QPair.divPos_valid hrhi_v h1hi_pos))
  have hM_v : (QPair.cube (QPair.add (QPair.pow4 a) (QPair.pow4 b))).valid :=
    QPair.cube_valid (QPair.add_valid (QPair.pow4_valid ha_v) (QPair.pow4_valid hb_v))
  have hA_R : ((QPair.gUbQP Shi Gp (QPair.minQ (QPair.ofNat 1) (QPair.mul rhi xm))).toRat : ℝ) /
      (1 + (rlo.toRat : ℝ)) ^ 4 ≤ (a.toRat : ℝ) ^ 12 := by
    have hq := (QPair.leB_iff hA4_v (QPair.pow12_valid ha_v)).mp hA_b
    rw [QPair.toRat_divPos (gUbQP_valid hGv hyUb_v hS_pos) (QPair.pow4_valid h1lo_v) h1lo_pos,
      QPair.toRat_pow4, QPair.toRat_add (QPair.ofNat_valid 1) hrlo_v, QPair.toRat_ofNat,
      QPair.toRat_pow12] at hq
    exact_mod_cast hq
  have hB_R : ((QPair.gUbQP Shi Gp xm).toRat : ℝ) *
      ((rhi.toRat : ℝ) / (1 + (rhi.toRat : ℝ))) ^ 4 ≤ (b.toRat : ℝ) ^ 12 := by
    have hq := (QPair.leB_iff hB4_v (QPair.pow12_valid hb_v)).mp hB_b
    rw [QPair.toRat_mul, QPair.toRat_pow4, QPair.toRat_divPos hrhi_v h1hi_v h1hi_pos,
      QPair.toRat_add (QPair.ofNat_valid 1) hrhi_v, QPair.toRat_ofNat, QPair.toRat_pow12] at hq
    exact_mod_cast hq
  have hM_R : ((a.toRat : ℝ) ^ 4 + (b.toRat : ℝ) ^ 4) ^ 3 ≤ (M4.toRat : ℝ) := by
    have hq := (QPair.leB_iff hM_v hMv).mp hM_b
    rw [QPair.toRat_cube, QPair.toRat_add (QPair.pow4_valid ha_v) (QPair.pow4_valid hb_v),
      QPair.toRat_pow4, QPair.toRat_pow4] at hq
    exact_mod_cast hq
  have hS_posR : (0 : ℝ) < (Shi.toRat : ℝ) := by linarith
  have hgy : gPoly (Shi.toRat : ℝ) y ≤
      ((QPair.gUbQP Shi Gp (QPair.minQ (QPair.ofNat 1) (QPair.mul rhi xm))).toRat : ℝ) :=
    gPoly_le_gUbQP hSv hGv hyUb_v hS_pos hS35 hGp_all (le_of_lt hy0) hy_le_yUb (le_trans hyx hx1)
  have hgx : gPoly (Shi.toRat : ℝ) x ≤ ((QPair.gUbQP Shi Gp xm).toRat : ℝ) :=
    gPoly_le_gUbQP hSv hGv hxm_v hS_pos hS35 hGp_all (le_of_lt hx0) hx_le_xm hx1
  have h1r_pos : 0 < 1 + r := by linarith
  have hqy_nn : 0 ≤ shapeQ y := by unfold shapeQ; nlinarith
  have hqx_nn : 0 ≤ shapeQ x := by unfold shapeQ; nlinarith
  have hA_pow4 : ((1 / (1 + r)) * Real.sqrt (shapeQ y) * Real.sqrt (Real.sqrt py)) ^ 4 ≤ (a.toRat : ℝ) ^ 12 := by
    have hsqrt : (Real.sqrt (shapeQ y)) ^ 4 = (shapeQ y) ^ 2 := by
      calc (Real.sqrt (shapeQ y)) ^ 4 = ((Real.sqrt (shapeQ y)) ^ 2) ^ 2 := by ring
        _ = (shapeQ y) ^ 2 := by rw [Real.sq_sqrt hqy_nn]
    have hrr : (Real.sqrt (Real.sqrt py)) ^ 4 = py := by
      calc (Real.sqrt (Real.sqrt py)) ^ 4 = ((Real.sqrt (Real.sqrt py)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt py) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg py)]
        _ = py := Real.sq_sqrt (le_of_lt hpy_pos)
    have hgy_nn : 0 ≤ gPoly (Shi.toRat : ℝ) y := by
      rw [gPoly_eq_shapeQ_sq_mul hS_posR (le_of_lt hy0) (le_trans hyx hx1)]
      exact mul_nonneg (sq_nonneg _) (le_trans (le_of_lt hpy_pos) hpy_le)
    have hden_le : (1 + (rlo.toRat : ℝ)) ^ 4 ≤ (1 + r) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    calc ((1 / (1 + r)) * Real.sqrt (shapeQ y) * Real.sqrt (Real.sqrt py)) ^ 4
        = (shapeQ y) ^ 2 * py / (1 + r) ^ 4 := by
          rw [mul_pow, mul_pow, hsqrt, hrr, one_div, inv_pow]; ring
      _ ≤ (shapeQ y) ^ 2 * (1 - shapeW y / (Shi.toRat : ℝ)) / (1 + r) ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpy_le (sq_nonneg _)) (by positivity)
      _ = gPoly (Shi.toRat : ℝ) y / (1 + r) ^ 4 := by
          rw [gPoly_eq_shapeQ_sq_mul hS_posR (le_of_lt hy0) (le_trans hyx hx1)]
      _ ≤ gPoly (Shi.toRat : ℝ) y / (1 + (rlo.toRat : ℝ)) ^ 4 :=
          div_le_div_of_nonneg_left hgy_nn (by positivity) hden_le
      _ ≤ ((QPair.gUbQP Shi Gp (QPair.minQ (QPair.ofNat 1) (QPair.mul rhi xm))).toRat : ℝ) /
            (1 + (rlo.toRat : ℝ)) ^ 4 := div_le_div_of_nonneg_right hgy (by positivity)
      _ ≤ (a.toRat : ℝ) ^ 12 := hA_R
  have hB_pow4 : ((r / (1 + r)) * Real.sqrt (shapeQ x) * Real.sqrt (Real.sqrt px)) ^ 4 ≤ (b.toRat : ℝ) ^ 12 := by
    have hsqrt : (Real.sqrt (shapeQ x)) ^ 4 = (shapeQ x) ^ 2 := by
      calc (Real.sqrt (shapeQ x)) ^ 4 = ((Real.sqrt (shapeQ x)) ^ 2) ^ 2 := by ring
        _ = (shapeQ x) ^ 2 := by rw [Real.sq_sqrt hqx_nn]
    have hrr : (Real.sqrt (Real.sqrt px)) ^ 4 = px := by
      calc (Real.sqrt (Real.sqrt px)) ^ 4 = ((Real.sqrt (Real.sqrt px)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt px) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg px)]
        _ = px := Real.sq_sqrt (le_of_lt hpx_pos)
    have hgx_nn : 0 ≤ gPoly (Shi.toRat : ℝ) x := by
      rw [gPoly_eq_shapeQ_sq_mul hS_posR (le_of_lt hx0) hx1]
      exact mul_nonneg (sq_nonneg _) (le_trans (le_of_lt hpx_pos) hpx_le)
    have hrat_mono : r / (1 + r) ≤ (rhi.toRat : ℝ) / (1 + (rhi.toRat : ℝ)) := by
      rw [div_le_div_iff₀ h1r_pos (by linarith)]; nlinarith
    have hrat4 : (r / (1 + r)) ^ 4 ≤ ((rhi.toRat : ℝ) / (1 + (rhi.toRat : ℝ))) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg (le_of_lt hr0) (le_of_lt h1r_pos)) hrat_mono 4
    calc ((r / (1 + r)) * Real.sqrt (shapeQ x) * Real.sqrt (Real.sqrt px)) ^ 4
        = (shapeQ x) ^ 2 * px * (r / (1 + r)) ^ 4 := by rw [mul_pow, mul_pow, hsqrt, hrr]; ring
      _ ≤ (shapeQ x) ^ 2 * (1 - shapeW x / (Shi.toRat : ℝ)) * (r / (1 + r)) ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpx_le (sq_nonneg _)) (by positivity)
      _ = gPoly (Shi.toRat : ℝ) x * (r / (1 + r)) ^ 4 := by
          rw [gPoly_eq_shapeQ_sq_mul hS_posR (le_of_lt hx0) hx1]
      _ ≤ ((QPair.gUbQP Shi Gp xm).toRat : ℝ) * ((rhi.toRat : ℝ) / (1 + (rhi.toRat : ℝ))) ^ 4 :=
          mul_le_mul hgx hrat4 (by positivity) (le_trans hgx_nn hgx)
      _ ≤ (b.toRat : ℝ) ^ 12 := hB_R
  have hA := le_cube_of_pow4_le_pow12 (by positivity) ha0R hA_pow4
  have hB := le_cube_of_pow4_le_pow12 (by positivity) hb0R hB_pow4
  have hsum1 : (1 : ℝ) / (1 + r) + r / (1 + r) = 1 := by field_simp [ne_of_gt h1r_pos]
  have hpw := pair4_of_cube_witness (vi := 1 / (1 + r)) (vj := r / (1 + r))
    (qi := shapeQ x) (qj := shapeQ y) (pi := px) (pj := py) (M4 := (M4.toRat : ℝ))
    (a := (a.toRat : ℝ)) (b := (b.toRat : ℝ)) (x := X) (y := Y)
    (by positivity) (by positivity) hpx_pos hpy_pos ha0R hb0R hX hY hA hB
    (by rw [hsum1, one_pow, mul_one]; exact hM_R)
  rw [hsum1, one_pow, mul_one] at hpw
  have hxy_pos : 0 < x + y := by linarith
  have hmul := mul_le_mul_of_nonneg_left hpw (pow_nonneg (le_of_lt hxy_pos) 4)
  have hL : (x + y) ^ 4 * (1 / (1 + r) * Real.sqrt (shapeQ y) * X + r / (1 + r) * Real.sqrt (shapeQ x) * Y) ^ 4 =
      (x * Real.sqrt (shapeQ y) * X + y * Real.sqrt (shapeQ x) * Y) ^ 4 := by
    rw [← mul_pow]; congr 1; dsimp only [r]; field_simp [ne_of_gt hx0, ne_of_gt hxy_pos]
  linarith

private theorem checkNon1ChainQP_sound {Shi M4 Gp : QPair}
    (hSv : Shi.valid) (hMv : M4.valid) (hGv : Gp.valid)
    (hS_pos : 0 < Shi.num) (hS35 : (3 : ℝ) / 5 ≤ (Shi.toRat : ℝ))
    (hGp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly (Shi.toRat : ℝ) t ≤ (Gp.toRat : ℝ))
    (cur : QPair) (hcur_v : cur.valid)
    (list : List (QPair × QPair × QPair × QPair))
    (hchk : checkNon1ChainQP Shi M4 Gp cur list = true)
    {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hsumW : shapeW x + shapeW y ≤ (Shi.toRat : ℝ) - 1 / 2)
    (hlo : (cur.toRat : ℝ) < y / x)
    {px py : ℝ} (hpx_pos : 0 < px) (hpy_pos : 0 < py)
    (hpx_le : px ≤ 1 - shapeW x / (Shi.toRat : ℝ))
    (hpy_le : py ≤ 1 - shapeW y / (Shi.toRat : ℝ))
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (x * Real.sqrt (shapeQ y) * X + y * Real.sqrt (shapeQ x) * Y) ^ 4 ≤
      (M4.toRat : ℝ) * (x + y) ^ 4 * (X ^ 4 / py + Y ^ 4 / px) := by
  induction list generalizing cur with
  | nil =>
    unfold checkNon1ChainQP at hchk
    have hle : (1 : ℚ) ≤ cur.toRat := by
      simpa [QPair.toRat_ofNat] using (QPair.leB_iff (QPair.ofNat_valid 1) hcur_v).mp hchk
    have hleR : (1 : ℝ) ≤ (cur.toRat : ℝ) := by exact_mod_cast hle
    have hr1 : y / x ≤ 1 := (div_le_one hx0).mpr hyx
    linarith
  | cons hd rest ih =>
    rcases hd with ⟨rhi, xm, a, b⟩
    unfold checkNon1ChainQP at hchk
    simp only [Bool.and_eq_true] at hchk
    have hrhi_v : rhi.valid := by
      have h1 := hchk.1; unfold checkNon1StepQP at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    by_cases hr : y / x ≤ (rhi.toRat : ℝ)
    · exact checkNon1StepQP_sound hSv hMv hGv hS_pos hS35 hGp_all hchk.1 hx0 hy0 hyx hx1 hsumW
        (le_of_lt hlo) hr hpx_pos hpy_pos hpx_le hpy_le hX hY
    · exact ih rhi hrhi_v hchk.2 (lt_of_not_ge hr)

/-- **Master Sound Pure-Kernel `hpair4` Certificate Theorem:**
if `S = ∑ shapeW (u k) ≤ Shi` and `checkHpair4QP` returns `true` (with `Gp` bounding `gPoly` on `[0, 1]`),
then EVERY pair `(i, j)` (`i ≠ j`) satisfies the `M4`-weighted Hölder inequality required by
`ZonotopeL4.weighted_flag_bound_l4_of_cert`! -/
theorem hpair4_of_S_le_cert {n : ℕ} (hn : 3 ≤ n)
    {Shi M4 Gp ymax : QPair}
    {p1List : List (QPair × QPair × QPair)}
    {n1List : List (QPair × QPair × QPair × QPair)}
    (hchk : checkHpair4QP Shi M4 Gp ymax p1List n1List = true)
    (hGp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly (Shi.toRat : ℝ) t ≤ (Gp.toRat : ℝ))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    {i₁ : Fin n} (hall_max : ∀ j : Fin n, v j ≤ v i₁)
    (hS_le : ∑ k : Fin n, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (Shi.toRat : ℝ)) :
    let q : Fin n → ℝ := fun i => shapeQ ((v i : ℝ) / (v i₁ : ℝ))
    let normV := ∑ k : Fin n, (v k : ℝ) ^ 2 / q k
    let p : Fin n → ℝ := fun i => 1 - ((v i : ℝ) ^ 2 / q i) / normV
    ∀ i j : Fin n, i ≠ j → ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      ((v i : ℝ) * Real.sqrt (q j) * X + (v j : ℝ) * Real.sqrt (q i) * Y) ^ 4 ≤
        (M4.toRat : ℝ) * ((v i : ℝ) + (v j : ℝ)) ^ 4 * (X ^ 4 / p j + Y ^ 4 / p i) := by
  unfold checkHpair4QP at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSv, hMv⟩, hGv⟩, hym_v⟩, hS35_b⟩, hS1_b⟩, hym0_b⟩, hym1_b⟩, hrem_b⟩, hp1_chk⟩, hn1_chk⟩
  have hS35Q : (3 / 5 : ℚ) ≤ Shi.toRat := by
    simpa [QPair.toRat_mkQ] using (QPair.leB_iff (by decide) hSv).mp hS35_b
  have hS35R : (3 : ℝ) / 5 ≤ (Shi.toRat : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hS35Q
  have hS_pos : 0 < Shi.num := QPair.pos_num_of_lt_zero hSv (by linarith)
  have hS_gt_half : (1 : ℝ) / 2 < (Shi.toRat : ℝ) := by linarith
  have hym0Q : 0 < ymax.toRat := by simpa [QPair.toRat_ofNat] using (QPair.ltB_iff (QPair.ofNat_valid 0) hym_v).mp hym0_b
  have hym1Q : ymax.toRat ≤ 1 := by simpa [QPair.toRat_ofNat] using (QPair.leB_iff hym_v (QPair.ofNat_valid 1)).mp hym1_b
  have hym0R : (0 : ℝ) < (ymax.toRat : ℝ) := by exact_mod_cast hym0Q
  have hym1R : (ymax.toRat : ℝ) ≤ 1 := by exact_mod_cast hym1Q
  have hremR : (Shi.toRat : ℝ) - 1 / 2 ≤ shapeW (ymax.toRat : ℝ) := by
    have hq := (QPair.leB_iff (QPair.sub_valid hSv (by decide))
      (QPair.shapeWQP_valid hym_v (le_of_lt hym0Q) hym1Q)).mp hrem_b
    rw [QPair.toRat_sub hSv (by decide), QPair.toRat_mkQ,
      QPair.toRat_shapeWQP hym_v (le_of_lt hym0Q) hym1Q] at hq
    have h := Rat.cast_le (K := ℝ).mpr hq
    simpa [shapeW, shapeQ] using h
  intro q normV p i j hij X Y hX hY
  have hv1_pos : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / (v i₁ : ℝ)
  have hu_pos : ∀ k, 0 < u k := fun k => div_pos (Nat.cast_pos.mpr (hv_pos k)) hv1_pos
  have hu_le1 : ∀ k, u k ≤ 1 := fun k => (div_le_one hv1_pos).mpr (by exact_mod_cast hall_max k)
  have hu1 : u i₁ = 1 := div_self (ne_of_gt hv1_pos)
  have hq_pos : ∀ k, 0 < q k := fun k => by
    dsimp only [q, shapeQ]; have := dualShapeQ_ge_one (le_of_lt (hu_pos k)) (hu_le1 k); linarith
  have hw_pos : ∀ k, 0 < shapeW (u k) := fun k => div_pos (sq_pos_of_pos (hu_pos k)) (hq_pos k)
  let S : ℝ := ∑ k : Fin n, shapeW (u k)
  have hS_posR : 0 < S := Finset.sum_pos (fun k _ => hw_pos k) ⟨i₁, Finset.mem_univ _⟩
  have hnorm_eq : normV = (v i₁ : ℝ) ^ 2 * S := by
    dsimp only [normV, S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [shapeW, q, u]; field_simp [ne_of_gt hv1_pos, ne_of_gt (hq_pos k)]
  have hp_eq : ∀ k, p k = 1 - shapeW (u k) / S := fun k => by
    dsimp only [p]; rw [hnorm_eq]
    have hwk : (v k : ℝ) ^ 2 / q k = (v i₁ : ℝ) ^ 2 * shapeW (u k) := by
      dsimp only [shapeW, q, u]; field_simp [ne_of_gt hv1_pos, ne_of_gt (hq_pos k)]
    rw [hwk]; congr 1
    field_simp [ne_of_gt hv1_pos, ne_of_gt hS_posR]
  have hp_pos : ∀ k, 0 < p k := fun k => by
    rw [hp_eq k]
    obtain ⟨m, hm⟩ : ∃ m : Fin n, m ≠ k := by
      by_cases hk0 : k.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    have hlt : shapeW (u k) < S := by
      dsimp only [S]
      have hsub : ({k, m} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => le_of_lt (hw_pos r))
      rw [Finset.sum_pair hm.symm] at hle
      linarith [hw_pos m]
    have hdiv : shapeW (u k) / S < 1 := (div_lt_one hS_posR).mpr hlt
    linarith
  have hp_le_Shi : ∀ k, p k ≤ 1 - shapeW (u k) / (Shi.toRat : ℝ) := fun k => by
    rw [hp_eq k]
    have hdiv := div_le_div_of_nonneg_left (le_of_lt (hw_pos k)) hS_posR hS_le
    linarith
  -- Scale out `(v i₁)^4`:
  suffices hsc : (u i * Real.sqrt (shapeQ (u j)) * X + u j * Real.sqrt (shapeQ (u i)) * Y) ^ 4 ≤
      (M4.toRat : ℝ) * (u i + u j) ^ 4 * (X ^ 4 / p j + Y ^ 4 / p i) by
    have hmul := mul_le_mul_of_nonneg_left hsc (pow_nonneg (le_of_lt hv1_pos) 4)
    have hvi : (v i₁ : ℝ) * u i = (v i : ℝ) := mul_div_cancel₀ _ (ne_of_gt hv1_pos)
    have hvj : (v i₁ : ℝ) * u j = (v j : ℝ) := mul_div_cancel₀ _ (ne_of_gt hv1_pos)
    have hL : (v i₁ : ℝ) ^ 4 * (u i * Real.sqrt (shapeQ (u j)) * X + u j * Real.sqrt (shapeQ (u i)) * Y) ^ 4 =
        ((v i : ℝ) * Real.sqrt (q j) * X + (v j : ℝ) * Real.sqrt (q i) * Y) ^ 4 := by
      rw [← mul_pow]; congr 1; dsimp only [q, u]
      calc (v i₁ : ℝ) * ((v i : ℝ) / (v i₁ : ℝ) * Real.sqrt (shapeQ ((v j : ℝ) / (v i₁ : ℝ))) * X +
              (v j : ℝ) / (v i₁ : ℝ) * Real.sqrt (shapeQ ((v i : ℝ) / (v i₁ : ℝ))) * Y)
          = ((v i₁ : ℝ) * ((v i : ℝ) / (v i₁ : ℝ))) * Real.sqrt (shapeQ ((v j : ℝ) / (v i₁ : ℝ))) * X +
            ((v i₁ : ℝ) * ((v j : ℝ) / (v i₁ : ℝ))) * Real.sqrt (shapeQ ((v i : ℝ) / (v i₁ : ℝ))) * Y := by ring
        _ = (v i : ℝ) * Real.sqrt (shapeQ ((v j : ℝ) / (v i₁ : ℝ))) * X +
            (v j : ℝ) * Real.sqrt (shapeQ ((v i : ℝ) / (v i₁ : ℝ))) * Y := by
              rw [mul_div_cancel₀ _ (ne_of_gt hv1_pos), mul_div_cancel₀ _ (ne_of_gt hv1_pos)]
    have hR : (v i₁ : ℝ) ^ 4 * ((M4.toRat : ℝ) * (u i + u j) ^ 4 * (X ^ 4 / p j + Y ^ 4 / p i)) =
        (M4.toRat : ℝ) * ((v i : ℝ) + (v j : ℝ)) ^ 4 * (X ^ 4 / p j + Y ^ 4 / p i) := by
      have hadd : (v i₁ : ℝ) ^ 4 * (u i + u j) ^ 4 = ((v i : ℝ) + (v j : ℝ)) ^ 4 := by
        rw [← mul_pow, mul_add, hvi, hvj]
      calc (v i₁ : ℝ) ^ 4 * ((M4.toRat : ℝ) * (u i + u j) ^ 4 * (X ^ 4 / p j + Y ^ 4 / p i))
          = (M4.toRat : ℝ) * ((v i₁ : ℝ) ^ 4 * (u i + u j) ^ 4) * (X ^ 4 / p j + Y ^ 4 / p i) := by ring
        _ = (M4.toRat : ℝ) * ((v i : ℝ) + (v j : ℝ)) ^ 4 * (X ^ 4 / p j + Y ^ 4 / p i) := by rw [hadd]
    linarith
  -- Helper for Case A (k ≠ i₁):
  have hcaseA : ∀ k : Fin n, k ≠ i₁ → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (u i₁ * Real.sqrt (shapeQ (u k)) * A + u k * Real.sqrt (shapeQ (u i₁)) * B) ^ 4 ≤
        (M4.toRat : ℝ) * (u i₁ + u k) ^ 4 * (A ^ 4 / p k + B ^ 4 / p i₁) := by
    intro k hk A B hA hB
    rw [hu1, shapeQ_one]
    have hsum2 : shapeW (u i₁) + shapeW (u k) ≤ S := by
      dsimp only [S]
      have hsub : ({i₁, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => le_of_lt (hw_pos r))
      rw [Finset.sum_pair hk.symm] at hle; exact hle
    rw [hu1, shapeW_one] at hsum2
    have hwk_le : shapeW (u k) ≤ (Shi.toRat : ℝ) - 1 / 2 := by linarith
    have huk_le_ym : u k ≤ (ymax.toRat : ℝ) := by
      by_contra hgt
      have hlt := shapeW_strictMono (le_of_lt hym0R) (lt_of_not_ge hgt) (hu_le1 k)
      linarith
    have hp1_le' : p i₁ ≤ 1 - (1 / 2 : ℝ) / (Shi.toRat : ℝ) := by
      have := hp_le_Shi i₁; rwa [hu1, shapeW_one] at this
    exact checkPair1ChainQP_sound hSv hMv hS_pos hS_gt_half (QPair.ofNat 0) ymax
      (QPair.ofNat_valid 0) hym_v p1List hp1_chk (by simpa [QPair.toRat_ofNat] using hu_pos k)
      huk_le_ym (by linarith) (hp_pos i₁) (hp_pos k) hp1_le' (hp_le_Shi k) hA hB
  by_cases hi1 : i = i₁
  · subst hi1; exact hcaseA j hij.symm X Y hX hY
  · by_cases hj1 : j = i₁
    · subst hj1
      have h := hcaseA i hij Y X hY hX
      simpa [add_comm] using h
    · -- Case B: neither `i` nor `j` is `i₁`!
      have hsum3 : shapeW (u i₁) + shapeW (u i) + shapeW (u j) ≤ S := by
        dsimp only [S]
        have hmem1 : i₁ ∉ ({i, j} : Finset (Fin n)) := by simp [Finset.mem_insert, Finset.mem_singleton, Ne.symm hi1, Ne.symm hj1]
        have hsub : ({i₁, i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => le_of_lt (hw_pos r))
        rw [Finset.sum_insert hmem1, Finset.sum_pair hij] at hle
        linarith
      rw [hu1, shapeW_one] at hsum3
      have hwij : shapeW (u i) + shapeW (u j) ≤ (Shi.toRat : ℝ) - 1 / 2 := by linarith
      by_cases hij_le : u j ≤ u i
      · exact checkNon1ChainQP_sound hSv hMv hGv hS_pos hS35R hGp_all (QPair.ofNat 0)
          (QPair.ofNat_valid 0) n1List hn1_chk (hu_pos i) (hu_pos j) hij_le (hu_le1 i) hwij
          (by simpa [QPair.toRat_ofNat] using div_pos (hu_pos j) (hu_pos i))
          (hp_pos i) (hp_pos j) (hp_le_Shi i) (hp_le_Shi j) hX hY
      · have hji_le : u i ≤ u j := le_of_lt (lt_of_not_ge hij_le)
        have h := checkNon1ChainQP_sound hSv hMv hGv hS_pos hS35R hGp_all (QPair.ofNat 0)
          (QPair.ofNat_valid 0) n1List hn1_chk (hu_pos j) (hu_pos i) hji_le (hu_le1 j) (by linarith)
          (by simpa [QPair.toRat_ofNat] using div_pos (hu_pos i) (hu_pos j))
          (hp_pos j) (hp_pos i) (hp_le_Shi j) (hp_le_Shi i) hY hX
        simpa [add_comm] using h

/-- Positivity of `flagKL4 n Bp_list` directly from `checkDualV2QP`. -/
theorem flagKL4_pos_of_check {n : ℕ} {Bp_list : List QPair}
    (hBp_val : ∀ j < n - 1, (Bp_list.getD j (QPair.ofNat 0)).valid)
    (hdual_chk : checkDualV2QP n (cOfBpQP Bp_list) = true) :
    0 < flagKL4 n Bp_list := by
  have hc_val : 4 ≤ n → ∀ r < n - 1, (cOfBpQP Bp_list r).valid := by
    intro _ r hr; unfold cOfBpQP; split_ifs
    · exact hBp_val 0 (by omega)
    · exact QPair.sub_valid (hBp_val r hr) (hBp_val (r - 1) (by omega))
  obtain ⟨hn4, hc_pos, _, hU_lt, _⟩ := dualV2QP_of_check hc_val hdual_chk
  unfold flagKL4
  have hprod : 0 < ∏ i : Fin (n - 1), if i.1 < n - 1 - 2 then (cOfBpQP Bp_list i.1).toRat else 1 := by
    refine Finset.prod_pos fun i _ => ?_
    split_ifs
    · exact hc_pos i
    · norm_num
  have hpen : 0 < (cOfBpQP Bp_list (n - 1 - 2)).toRat + (cOfBpQP Bp_list (n - 1 - 1)).toRat - (1 / 3 : ℚ) := by
    have h1 := hc_pos ⟨n - 1 - 2, by omega⟩
    have h2 : (1 / 3 : ℚ) < (cOfBpQP Bp_list (n - 1 - 1)).toRat := by
      simpa [Nat.sub_sub] using hU_lt
    linarith
  positivity

/-! ### Section 4: Unconditional 5-Bucket `L₄ + 2D-Voronoi + DualCap` Certificates & Bounds (`k = 18` & `k = 19`) -/

/-- Shared helper: `1 ≤ shapeQ (v i / v i₁)` for all `i` when `v i₁` is max. -/
theorem shapeQ_ge1_of_max {n : ℕ} {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    {i₁ : Fin n} (hall_max : ∀ j : Fin n, v j ≤ v i₁) :
    ∀ i : Fin n, (1 : ℝ) ≤ shapeQ ((v i : ℝ) / (v i₁ : ℝ)) := by
  intro i
  have hv1 : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  unfold shapeQ
  exact dualShapeQ_ge_one (div_nonneg (Nat.cast_nonneg _) (le_of_lt hv1))
    ((div_le_one hv1).mpr (by exact_mod_cast hall_max i))

/-- Shared helper: pairwise condition `shapeQ (u i) v_j² + shapeQ (u j) v_i² ≤ (v_i + v_j)²`. -/
theorem shapeQ_pw_of_max {n : ℕ} {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    {i₁ : Fin n} (hall_max : ∀ j : Fin n, v j ≤ v i₁) :
    ∀ i j : Fin n, i ≠ j →
      shapeQ ((v i : ℝ) / (v i₁ : ℝ)) * (v j : ℝ) ^ 2 +
        shapeQ ((v j : ℝ) / (v i₁ : ℝ)) * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2 := by
  intro i j _
  have hv1 : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  have hui0 : 0 ≤ (v i : ℝ) / (v i₁ : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hv1)
  have huj0 : 0 ≤ (v j : ℝ) / (v i₁ : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hv1)
  have hui1 : (v i : ℝ) / (v i₁ : ℝ) ≤ 1 := (div_le_one hv1).mpr (by exact_mod_cast hall_max i)
  have huj1 : (v j : ℝ) / (v i₁ : ℝ) ≤ 1 := (div_le_one hv1).mpr (by exact_mod_cast hall_max j)
  have h1 := shapeQ_pairwise hui0 hui1 huj0 huj1
  have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (v i₁ : ℝ))
  have hvi : ((v i : ℝ) / (v i₁ : ℝ)) * (v i₁ : ℝ) = (v i : ℝ) := div_mul_cancel₀ _ (ne_of_gt hv1)
  have hvj : ((v j : ℝ) / (v i₁ : ℝ)) * (v i₁ : ℝ) = (v j : ℝ) := div_mul_cancel₀ _ (ne_of_gt hv1)
  have hL : (shapeQ ((v i : ℝ) / (v i₁ : ℝ)) * ((v j : ℝ) / (v i₁ : ℝ)) ^ 2 +
      shapeQ ((v j : ℝ) / (v i₁ : ℝ)) * ((v i : ℝ) / (v i₁ : ℝ)) ^ 2) * (v i₁ : ℝ) ^ 2 =
      shapeQ ((v i : ℝ) / (v i₁ : ℝ)) * (v j : ℝ) ^ 2 +
        shapeQ ((v j : ℝ) / (v i₁ : ℝ)) * (v i : ℝ) ^ 2 := by
    calc _ = shapeQ ((v i : ℝ) / (v i₁ : ℝ)) * (((v j : ℝ) / (v i₁ : ℝ)) * (v i₁ : ℝ)) ^ 2 +
            shapeQ ((v j : ℝ) / (v i₁ : ℝ)) * (((v i : ℝ) / (v i₁ : ℝ)) * (v i₁ : ℝ)) ^ 2 := by ring
      _ = _ := by rw [hvi, hvj]
  have hR : (((v i : ℝ) / (v i₁ : ℝ)) + ((v j : ℝ) / (v i₁ : ℝ))) ^ 2 * (v i₁ : ℝ) ^ 2 =
      ((v i : ℝ) + (v j : ℝ)) ^ 2 := by
    calc _ = (((v i : ℝ) / (v i₁ : ℝ)) * (v i₁ : ℝ) + ((v j : ℝ) / (v i₁ : ℝ)) * (v i₁ : ℝ)) ^ 2 := by ring
      _ = _ := by rw [hvi, hvj]
  linarith

/-- Exact reduced `QPair` evaluator for `flagKL4 n Bp_list` (pure kernel `decide`, zero `native_decide`). -/
def flagKL4QP (n : ℕ) (Bp_list : List QPair) : QPair :=
  let d := n - 1
  let rec go (k : ℕ) (acc : QPair) : QPair :=
    match k with
    | 0 => acc
    | m + 1 => go m (QPair.reduce (QPair.mul acc (cOfBpQP Bp_list m)))
  let pref := go (d - 2) (QPair.ofNat 1)
  let pen := QPair.sub (QPair.add (cOfBpQP Bp_list (d - 2)) (cOfBpQP Bp_list (d - 1))) (QPair.mkQ 1 3)
  QPair.reduce (QPair.mul (QPair.reduce (QPair.mul pref pen)) (QPair.mkQ 1 3))

theorem cOfBpQP_valid_all {n : ℕ} {Bp_list : List QPair}
    (hBp_val : ∀ j < n - 1, (Bp_list.getD j (QPair.ofNat 0)).valid)
    {r : ℕ} (hr : r < n - 1) : (cOfBpQP Bp_list r).valid := by
  unfold cOfBpQP; split_ifs
  · exact hBp_val 0 (by omega)
  · exact QPair.sub_valid (hBp_val r hr) (hBp_val (r - 1) (by omega))

theorem flagKL4QP_go_valid {n : ℕ} {Bp_list : List QPair}
    (hBp_val : ∀ j < n - 1, (Bp_list.getD j (QPair.ofNat 0)).valid)
    (k : ℕ) (hk : k ≤ n - 1) {acc : QPair} (hacc : acc.valid) :
    (flagKL4QP.go Bp_list k acc).valid := by
  induction k generalizing acc with
  | zero => exact hacc
  | succ m ih =>
    unfold flagKL4QP.go
    exact ih (by omega) (QPair.reduce_valid (QPair.mul_valid hacc (cOfBpQP_valid_all hBp_val (by omega))))

theorem toRat_flagKL4QP_go {n : ℕ} {Bp_list : List QPair}
    (hBp_val : ∀ j < n - 1, (Bp_list.getD j (QPair.ofNat 0)).valid)
    (k : ℕ) (hk : k ≤ n - 1) {acc : QPair} (hacc : acc.valid) :
    (flagKL4QP.go Bp_list k acc).toRat = acc.toRat * ∏ i : Fin k, (cOfBpQP Bp_list i.1).toRat := by
  induction k generalizing acc with
  | zero => simp [flagKL4QP.go]
  | succ m ih =>
    unfold flagKL4QP.go
    have hstep := QPair.mul_valid hacc (cOfBpQP_valid_all hBp_val (r := m) (by omega))
    rw [ih (by omega) (QPair.reduce_valid hstep), QPair.toRat_reduce hstep,
      QPair.toRat_mul, Fin.prod_univ_castSucc]
    simp [mul_assoc, mul_comm]

theorem flagKL4QP_valid {n : ℕ} (hn : 4 ≤ n) {Bp_list : List QPair}
    (hBp_val : ∀ j < n - 1, (Bp_list.getD j (QPair.ofNat 0)).valid) :
    (flagKL4QP n Bp_list).valid := by
  unfold flagKL4QP; dsimp only
  have hpref := flagKL4QP_go_valid hBp_val (n - 1 - 2) (by omega) (QPair.ofNat_valid 1)
  have hpen := QPair.sub_valid (QPair.add_valid (cOfBpQP_valid_all hBp_val (r := n - 1 - 2) (by omega))
    (cOfBpQP_valid_all hBp_val (r := n - 1 - 1) (by omega))) (by decide : (QPair.mkQ 1 3).valid)
  exact QPair.reduce_valid (QPair.mul_valid (QPair.reduce_valid (QPair.mul_valid hpref hpen)) (by decide : (QPair.mkQ 1 3).valid))

theorem toRat_flagKL4QP {n : ℕ} (hn : 4 ≤ n) {Bp_list : List QPair}
    (hBp_val : ∀ j < n - 1, (Bp_list.getD j (QPair.ofNat 0)).valid) :
    (flagKL4QP n Bp_list).toRat = flagKL4 n Bp_list := by
  unfold flagKL4QP flagKL4; dsimp only
  have hpref_v := flagKL4QP_go_valid hBp_val (n - 1 - 2) (by omega) (QPair.ofNat_valid 1)
  have hc1_v := cOfBpQP_valid_all hBp_val (r := n - 1 - 2) (by omega)
  have hc2_v := cOfBpQP_valid_all hBp_val (r := n - 1 - 1) (by omega)
  have hpen_v := QPair.sub_valid (QPair.add_valid hc1_v hc2_v) (by decide : (QPair.mkQ 1 3).valid)
  have hm1_v := QPair.mul_valid hpref_v hpen_v
  have hm2_v := QPair.mul_valid (QPair.reduce_valid hm1_v) (by decide : (QPair.mkQ 1 3).valid)
  rw [QPair.toRat_reduce hm2_v, QPair.toRat_mul, QPair.toRat_reduce hm1_v, QPair.toRat_mul,
    toRat_flagKL4QP_go hBp_val (n - 1 - 2) (by omega) (QPair.ofNat_valid 1), QPair.toRat_ofNat,
    QPair.toRat_sub (QPair.add_valid hc1_v hc2_v) (by decide : (QPair.mkQ 1 3).valid), QPair.toRat_add hc1_v hc2_v, QPair.toRat_mkQ]
  have hprod_eq : (∏ i : Fin (n - 1 - 2), (cOfBpQP Bp_list i.1).toRat) =
      ∏ i : Fin (n - 1), if i.1 < n - 1 - 2 then (cOfBpQP Bp_list i.1).toRat else 1 := by
    rw [← Finset.prod_filter]
    refine Finset.prod_bij (fun (j : Fin (n - 1 - 2)) _ => (⟨j.1, by omega⟩ : Fin (n - 1)))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hprod_eq]; push_cast; ring

theorem bound_mono_const {n : ℕ} {v : Fin n → ℕ} {C₁ C₂ : ℚ}
    (hle : C₁ ≤ C₂) (hlt : ((speedProd v : ℚ) ^ 2) * C₂ < 1) :
    ((speedProd v : ℚ) ^ 2) * C₁ < 1 := by
  have hsq : (0 : ℚ) ≤ (speedProd v : ℚ) ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left hle hsq
  linarith

theorem le_of_qpair_le {C₁ C₂ : ℚ} {q1 q2 : QPair}
    (hq1 : q1.valid) (hq2 : q2.valid) (heq1 : q1.toRat = C₁) (heq2 : q2.toRat = C₂)
    (hchk : QPair.leB q1 q2 = true) : C₁ ≤ C₂ := by
  rw [← heq1, ← heq2]; exact (QPair.leB_iff hq1 hq2).mp hchk

section UnconditionalL4Instances
set_option maxRecDepth 16384

/-! #### `cert17_b0` (`n = 17`, `S ≤ 153/250`, `M₄ = 219/200`, `Gp = 471/200`, gain `+4.0081` nats) -/

def cert17_b0_Bp : List QPair := [⟨1, 23409⟩, ⟨1, 5184⟩, ⟨1, 2025⟩, ⟨4, 3969⟩, ⟨25, 13689⟩, ⟨1, 324⟩, ⟨329, 65536⟩, ⟨263, 32768⟩, ⟨827, 65536⟩, ⟨649, 32768⟩, ⟨257, 8192⟩, ⟨3331, 65536⟩, ⟨5599, 65536⟩, ⟨2499, 16384⟩, ⟨25, 81⟩, ⟨64, 81⟩]
def cert17_b0_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨61, 131072⟩, [(⟨501, 1048576⟩, ⟨18, 5⟩, false)]), (⟨299, 524288⟩, [(⟨233, 524288⟩, ⟨77, 20⟩, false), (⟨299, 524288⟩, ⟨37, 10⟩, false), (⟨611, 1048576⟩, ⟨15, 4⟩, true)]), (⟨653, 1048576⟩, [(⟨333, 524288⟩, ⟨73, 20⟩, false)]), (⟨177, 262144⟩, [(⟨259, 524288⟩, ⟨37, 10⟩, false), (⟨613, 1048576⟩, ⟨39, 10⟩, false), (⟨165, 262144⟩, ⟨15, 4⟩, false), (⟨177, 262144⟩, ⟨37, 10⟩, false), (⟨721, 1048576⟩, ⟨73, 20⟩, true)]), (⟨29, 32768⟩, [(⟨155, 262144⟩, ⟨15, 4⟩, false), (⟨387, 524288⟩, ⟨37, 10⟩, false), (⟨29, 32768⟩, ⟨37, 10⟩, false), (⟨941, 1048576⟩, ⟨15, 4⟩, false)]), (⟨287, 262144⟩, [(⟨127, 262144⟩, ⟨39, 10⟩, false), (⟨361, 524288⟩, ⟨15, 4⟩, false), (⟨935, 1048576⟩, ⟨15, 4⟩, false), (⟨287, 262144⟩, ⟨77, 20⟩, false), (⟨1161, 1048576⟩, ⟨81, 20⟩, false)]), (⟨171, 131072⟩, [(⟨103, 131072⟩, ⟨15, 4⟩, false), (⟨137, 131072⟩, ⟨39, 10⟩, false), (⟨171, 131072⟩, ⟨15, 4⟩, false), (⟨1381, 1048576⟩, ⟨39, 10⟩, false)]), (⟨397, 262144⟩, [(⟨297, 524288⟩, ⟨79, 20⟩, false), (⟨463, 524288⟩, ⟨15, 4⟩, false), (⟨1257, 1048576⟩, ⟨39, 10⟩, false), (⟨397, 262144⟩, ⟨15, 4⟩, false), (⟨1601, 1048576⟩, ⟨89, 20⟩, true)]), (⟨113, 65536⟩, [(⟨313, 524288⟩, ⟨79, 20⟩, false), (⟨251, 262144⟩, ⟨4, 1⟩, false), (⟨1383, 1048576⟩, ⟨77, 20⟩, false), (⟨881, 524288⟩, ⟨39, 10⟩, false)]), (⟨507, 262144⟩, [(⟨111, 131072⟩, ⟨15, 4⟩, false), (⟨771, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨331, 524288⟩, [(⟨263, 524288⟩, ⟨37, 10⟩, false), (⟨331, 524288⟩, ⟨18, 5⟩, false), (⟨741, 1048576⟩, ⟨73, 20⟩, true)]), (⟨105, 131072⟩, [(⟨611, 1048576⟩, ⟨37, 10⟩, false), (⟨363, 524288⟩, ⟨15, 4⟩, false), (⟨105, 131072⟩, ⟨18, 5⟩, false), (⟨919, 1048576⟩, ⟨73, 20⟩, true)]), (⟨929, 1048576⟩, [(⟨653, 1048576⟩, ⟨15, 4⟩, false), (⟨929, 1048576⟩, ⟨73, 20⟩, false), (⟨63, 65536⟩, ⟨15, 4⟩, true)]), (⟨509, 524288⟩, [(⟨87, 131072⟩, ⟨15, 4⟩, false), (⟨509, 524288⟩, ⟨37, 10⟩, false), (⟨529, 524288⟩, ⟨37, 10⟩, true), (⟨1097, 1048576⟩, ⟨73, 20⟩, true)]), (⟨299, 262144⟩, [(⟨195, 262144⟩, ⟨73, 20⟩, false), (⟨247, 262144⟩, ⟨77, 20⟩, false), (⟨65, 65536⟩, ⟨15, 4⟩, false), (⟨273, 262144⟩, ⟨37, 10⟩, false), (⟨299, 262144⟩, ⟨37, 10⟩, false), (⟨1275, 1048576⟩, ⟨37, 10⟩, true)]), (⟨687, 524288⟩, [(⟨27, 32768⟩, ⟨37, 10⟩, false), (⟨687, 524288⟩, ⟨37, 10⟩, false), (⟨1453, 1048576⟩, ⟨15, 4⟩, false)]), (⟨865, 524288⟩, [(⟨1033, 1048576⟩, ⟨37, 10⟩, false), (⟨691, 524288⟩, ⟨77, 20⟩, false), (⟨865, 524288⟩, ⟨15, 4⟩, false), (⟨1809, 1048576⟩, ⟨4, 1⟩, false)]), (⟨1043, 524288⟩, [(⟨601, 524288⟩, ⟨73, 20⟩, false), (⟨411, 262144⟩, ⟨77, 20⟩, false), (⟨1043, 524288⟩, ⟨15, 4⟩, false), (⟨2165, 1048576⟩, ⟨39, 10⟩, false)]), (⟨2441, 1048576⟩, [(⟨685, 524288⟩, ⟨37, 10⟩, false), (⟨953, 524288⟩, ⟨39, 10⟩, false), (⟨2441, 1048576⟩, ⟨15, 4⟩, false), (⟨315, 131072⟩, ⟨89, 20⟩, true)]), (⟨699, 262144⟩, [(⟨7, 8192⟩, ⟨4, 1⟩, false), (⟨755, 524288⟩, ⟨79, 20⟩, false), (⟨531, 262144⟩, ⟨39, 10⟩, false), (⟨2739, 1048576⟩, ⟨39, 10⟩, false)]), (⟨197, 65536⟩, [(⟨1327, 1048576⟩, ⟨15, 4⟩, false), (⟨149, 65536⟩, ⟨15, 4⟩, false)])],
  [(⟨629, 1048576⟩, [(⟨801, 1048576⟩, ⟨18, 5⟩, false)]), (⟨227, 262144⟩, [(⟨227, 262144⟩, ⟨18, 5⟩, false), (⟨135, 131072⟩, ⟨73, 20⟩, true)]), (⟨733, 524288⟩, [(⟨473, 524288⟩, ⟨18, 5⟩, false), (⟨603, 524288⟩, ⟨73, 20⟩, false), (⟨733, 524288⟩, ⟨18, 5⟩, false), (⟨819, 524288⟩, ⟨73, 20⟩, true)]), (⟨253, 131072⟩, [(⟨607, 524288⟩, ⟨18, 5⟩, false), (⟨1619, 1048576⟩, ⟨37, 10⟩, false), (⟨253, 131072⟩, ⟨73, 20⟩, false), (⟨549, 262144⟩, ⟨15, 4⟩, false)]), (⟨2583, 1048576⟩, [(⟨371, 262144⟩, ⟨37, 10⟩, false), (⟨1017, 524288⟩, ⟨77, 20⟩, false), (⟨2171, 1048576⟩, ⟨77, 20⟩, false), (⟨577, 262144⟩, ⟨15, 4⟩, false), (⟨2583, 1048576⟩, ⟨77, 20⟩, false), (⟨2755, 1048576⟩, ⟨79, 20⟩, false)]), (⟨925, 262144⟩, [(⟨591, 524288⟩, ⟨15, 4⟩, false), (⟨2021, 1048576⟩, ⟨77, 20⟩, false), (⟨715, 262144⟩, ⟨77, 20⟩, false), (⟨205, 65536⟩, ⟨15, 4⟩, false), (⟨925, 262144⟩, ⟨15, 4⟩, false), (⟨121, 32768⟩, ⟨77, 20⟩, false)]), (⟨2129, 524288⟩, [(⟨653, 524288⟩, ⟨81, 20⟩, false), (⟨1145, 524288⟩, ⟨39, 10⟩, false), (⟨1637, 524288⟩, ⟨39, 10⟩, false), (⟨2129, 524288⟩, ⟨39, 10⟩, false), (⟨1067, 262144⟩, ⟨23, 4⟩, true)]), (⟨301, 65536⟩, [(⟨2011, 1048576⟩, ⟨77, 20⟩, false), (⟨1855, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨53, 65536⟩, [(⟨53, 65536⟩, ⟨73, 20⟩, false), (⟨1131, 1048576⟩, ⟨18, 5⟩, true)]), (⟨647, 524288⟩, [(⟨647, 524288⟩, ⟨18, 5⟩, false), (⟨1619, 1048576⟩, ⟨18, 5⟩, true)]), (⟨435, 262144⟩, [(⟨35, 32768⟩, ⟨37, 10⟩, false), (⟨435, 262144⟩, ⟨73, 20⟩, false), (⟨951, 524288⟩, ⟨18, 5⟩, true), (⟨2065, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1093, 524288⟩, [(⟨1337, 1048576⟩, ⟨15, 4⟩, false), (⟨881, 524288⟩, ⟨15, 4⟩, false), (⟨1093, 524288⟩, ⟨73, 20⟩, false), (⟨2511, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1539, 524288⟩, [(⟨1771, 1048576⟩, ⟨37, 10⟩, false), (⟨303, 131072⟩, ⟨15, 4⟩, false), (⟨647, 262144⟩, ⟨73, 20⟩, false), (⟨2751, 1048576⟩, ⟨37, 10⟩, false), (⟨1539, 524288⟩, ⟨37, 10⟩, false), (⟨3403, 1048576⟩, ⟨73, 20⟩, true)]), (⟨3969, 1048576⟩, [(⟨551, 262144⟩, ⟨73, 20⟩, false), (⟨1543, 524288⟩, ⟨15, 4⟩, false), (⟨441, 131072⟩, ⟨15, 4⟩, false), (⟨3969, 1048576⟩, ⟨77, 20⟩, false), (⟨2147, 524288⟩, ⟨79, 20⟩, false)]), (⟨719, 131072⟩, [(⟨433, 262144⟩, ⟨77, 20⟩, false), (⟨3, 1024⟩, ⟨15, 4⟩, false), (⟨1103, 262144⟩, ⟨77, 20⟩, false), (⟨2541, 524288⟩, ⟨15, 4⟩, false), (⟨719, 131072⟩, ⟨37, 10⟩, false), (⟨6077, 1048576⟩, ⟨15, 4⟩, false)]), (⟨1661, 262144⟩, [(⟨963, 524288⟩, ⟨81, 20⟩, false), (⟨871, 262144⟩, ⟨39, 10⟩, false), (⟨2521, 524288⟩, ⟨39, 10⟩, false), (⟨825, 131072⟩, ⟨39, 10⟩, false)]), (⟨471, 65536⟩, [(⟨3033, 1048576⟩, ⟨39, 10⟩, false), (⟨1427, 262144⟩, ⟨15, 4⟩, false)])],
  [(⟨599, 524288⟩, [(⟨799, 524288⟩, ⟨18, 5⟩, false)]), (⟨963, 524288⟩, [(⟨963, 524288⟩, ⟨18, 5⟩, false), (⟨2205, 1048576⟩, ⟨18, 5⟩, true), (⟨621, 262144⟩, ⟨73, 20⟩, true)]), (⟨2655, 1048576⟩, [(⟨1619, 1048576⟩, ⟨73, 20⟩, false), (⟨2655, 1048576⟩, ⟨18, 5⟩, false), (⟨1467, 524288⟩, ⟨73, 20⟩, true), (⟨3213, 1048576⟩, ⟨73, 20⟩, true)]), (⟨423, 131072⟩, [(⟨247, 131072⟩, ⟨15, 4⟩, false), (⟨335, 131072⟩, ⟨15, 4⟩, false), (⟨423, 131072⟩, ⟨73, 20⟩, false), (⟨1971, 524288⟩, ⟨37, 10⟩, true)]), (⟨4841, 1048576⟩, [(⟨1345, 524288⟩, ⟨73, 20⟩, false), (⟨1883, 524288⟩, ⟨15, 4⟩, false), (⟨4035, 1048576⟩, ⟨37, 10⟩, false), (⟨269, 65536⟩, ⟨37, 10⟩, false), (⟨4841, 1048576⟩, ⟨37, 10⟩, false), (⟨5399, 1048576⟩, ⟨15, 4⟩, false)]), (⟨3149, 524288⟩, [(⟨851, 262144⟩, ⟨73, 20⟩, false), (⟨4851, 1048576⟩, ⟨15, 4⟩, false), (⟨2787, 524288⟩, ⟨15, 4⟩, false), (⟨3149, 524288⟩, ⟨77, 20⟩, false), (⟨857, 131072⟩, ⟨79, 20⟩, false)]), (⟨9213, 1048576⟩, [(⟨1321, 524288⟩, ⟨39, 10⟩, false), (⟨151, 32768⟩, ⟨15, 4⟩, false), (⟨3511, 524288⟩, ⟨77, 20⟩, false), (⟨4059, 524288⟩, ⟨15, 4⟩, false), (⟨9213, 1048576⟩, ⟨37, 10⟩, false), (⟨9771, 1048576⟩, ⟨15, 4⟩, false)]), (⟨5335, 524288⟩, [(⟨1465, 524288⟩, ⟨81, 20⟩, false), (⟨5437, 1048576⟩, ⟨39, 10⟩, false), (⟨993, 131072⟩, ⟨39, 10⟩, false), (⟨10451, 1048576⟩, ⟨79, 20⟩, false)]), (⟨379, 32768⟩, [(⟨147, 32768⟩, ⟨39, 10⟩, false), (⟨4497, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨451, 262144⟩, [(⟨1203, 524288⟩, ⟨18, 5⟩, false)]), (⟨761, 262144⟩, [(⟨761, 262144⟩, ⟨18, 5⟩, false), (⟨1749, 524288⟩, ⟨73, 20⟩, true), (⟨3953, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1071, 262144⟩, [(⟨2491, 1048576⟩, ⟨15, 4⟩, false), (⟨1071, 262144⟩, ⟨18, 5⟩, false), (⟨2369, 524288⟩, ⟨73, 20⟩, true), (⟨5193, 1048576⟩, ⟨73, 20⟩, true)]), (⟨5523, 1048576⟩, [(⟨3101, 1048576⟩, ⟨37, 10⟩, false), (⟨539, 131072⟩, ⟨15, 4⟩, false), (⟨5523, 1048576⟩, ⟨73, 20⟩, false), (⟨201, 32768⟩, ⟨73, 20⟩, true)]), (⟨4001, 524288⟩, [(⟨2161, 524288⟩, ⟨73, 20⟩, false), (⟨3081, 524288⟩, ⟨15, 4⟩, false), (⟨3311, 524288⟩, ⟨73, 20⟩, false), (⟨3541, 524288⟩, ⟨37, 10⟩, false), (⟨4001, 524288⟩, ⟨15, 4⟩, false), (⟨8911, 1048576⟩, ⟨37, 10⟩, false)]), (⟨5241, 524288⟩, [(⟨693, 131072⟩, ⟨73, 20⟩, false), (⟨8013, 1048576⟩, ⟨77, 20⟩, false), (⟨4315, 524288⟩, ⟨39, 10⟩, false), (⟨289, 32768⟩, ⟨15, 4⟩, false), (⟨5241, 524288⟩, ⟨39, 10⟩, false), (⟨11391, 1048576⟩, ⟨4, 1⟩, false)]), (⟨6481, 524288⟩, [(⟨917, 262144⟩, ⟨4, 1⟩, false), (⟨3383, 524288⟩, ⟨77, 20⟩, false), (⟨1233, 131072⟩, ⟨77, 20⟩, false), (⟨6481, 524288⟩, ⟨15, 4⟩, false), (⟨13871, 1048576⟩, ⟨77, 20⟩, false)]), (⟨15441, 1048576⟩, [(⟨1997, 262144⟩, ⟨37, 10⟩, false), (⟨5857, 524288⟩, ⟨39, 10⟩, false), (⟨15441, 1048576⟩, ⟨37, 10⟩, false), (⟨8175, 524288⟩, ⟨91, 20⟩, true)]), (⟨2085, 131072⟩, [(⟨4299, 524288⟩, ⟨37, 10⟩, false), (⟨12639, 1048576⟩, ⟨39, 10⟩, false), (⟨2085, 131072⟩, ⟨79, 20⟩, false), (⟨17087, 1048576⟩, ⟨117, 20⟩, true)]), (⟨35, 2048⟩, [(⟨2043, 262144⟩, ⟨15, 4⟩, false), (⟨6005, 524288⟩, ⟨4, 1⟩, false), (⟨1981, 131072⟩, ⟨81, 20⟩, false)]), (⟨1275, 65536⟩, [(⟨3773, 524288⟩, ⟨79, 20⟩, false), (⟨11077, 1048576⟩, ⟨83, 20⟩, false), (⟨913, 65536⟩, ⟨83, 20⟩, false)])],
  [(⟨1289, 262144⟩, [(⟨3027, 1048576⟩, ⟨37, 10⟩, false), (⟨1289, 262144⟩, ⟨18, 5⟩, false), (⟨2889, 524288⟩, ⟨73, 20⟩, true), (⟨25, 4096⟩, ⟨18, 5⟩, true)]), (⟨2401, 262144⟩, [(⟨2613, 524288⟩, ⟨73, 20⟩, false), (⟨7415, 1048576⟩, ⟨37, 10⟩, false), (⟨3981, 524288⟩, ⟨37, 10⟩, false), (⟨4255, 524288⟩, ⟨73, 20⟩, false), (⟨2401, 262144⟩, ⟨73, 20⟩, false), (⟨339, 32768⟩, ⟨73, 20⟩, true)]), (⟨14051, 1048576⟩, [(⟨3713, 524288⟩, ⟨37, 10⟩, false), (⟨5369, 524288⟩, ⟨15, 4⟩, false), (⟨14051, 1048576⟩, ⟨37, 10⟩, false), (⟨15295, 1048576⟩, ⟨37, 10⟩, false)]), (⟨9249, 524288⟩, [(⟨9625, 1048576⟩, ⟨37, 10⟩, false), (⟨7031, 524288⟩, ⟨39, 10⟩, false), (⟨9249, 524288⟩, ⟨15, 4⟩, false), (⟨9871, 524288⟩, ⟨4, 1⟩, false)]), (⟨11473, 524288⟩, [(⟨783, 131072⟩, ⟨81, 20⟩, false), (⟨11825, 1048576⟩, ⟨39, 10⟩, false), (⟨8693, 524288⟩, ⟨77, 20⟩, false), (⟨10083, 524288⟩, ⟨79, 20⟩, false), (⟨11473, 524288⟩, ⟨15, 4⟩, false), (⟨12095, 524288⟩, ⟨77, 20⟩, false)]), (⟨27393, 1048576⟩, [(⟨1753, 131072⟩, ⟨15, 4⟩, false), (⟨5177, 262144⟩, ⟨77, 20⟩, false), (⟨27393, 1048576⟩, ⟨37, 10⟩, false), (⟨28637, 1048576⟩, ⟨19, 4⟩, true)]), (⟨3563, 131072⟩, [(⟨7287, 524288⟩, ⟨37, 10⟩, false), (⟨21539, 1048576⟩, ⟨39, 10⟩, false), (⟨3563, 131072⟩, ⟨4, 1⟩, false), (⟨29295, 1048576⟩, ⟨6, 1⟩, true)]), (⟨1851, 65536⟩, [(⟨1801, 131072⟩, ⟨15, 4⟩, false), (⟨1331, 65536⟩, ⟨79, 20⟩, false), (⟨3523, 131072⟩, ⟨4, 1⟩, false)]), (⟨995, 32768⟩, [(⟨865, 65536⟩, ⟨77, 20⟩, false), (⟨2557, 131072⟩, ⟨81, 20⟩, false), (⟨423, 16384⟩, ⟨81, 20⟩, false)]), (⟨567, 16384⟩, [(⟨6357, 524288⟩, ⟨79, 20⟩, false), (⟨18781, 1048576⟩, ⟨21, 5⟩, false), (⟨1553, 65536⟩, ⟨83, 20⟩, false)])],
  [(⟨301, 32768⟩, [(⟨5223, 524288⟩, ⟨18, 5⟩, false)]), (⟨9153, 524288⟩, [(⟨4861, 524288⟩, ⟨15, 4⟩, false), (⟨7007, 524288⟩, ⟨77, 20⟩, false), (⟨9153, 524288⟩, ⟨37, 10⟩, false), (⟨1195, 65536⟩, ⟨77, 20⟩, true)]), (⟨6745, 262144⟩, [(⟨1753, 131072⟩, ⟨77, 20⟩, false), (⟨10251, 524288⟩, ⟨37, 10⟩, false), (⟨6745, 262144⟩, ⟨15, 4⟩, false), (⟨13897, 524288⟩, ⟨15, 4⟩, false)]), (⟨35655, 1048576⟩, [(⟨9163, 524288⟩, ⟨77, 20⟩, false), (⟨13495, 524288⟩, ⟨77, 20⟩, false), (⟨35655, 1048576⟩, ⟨39, 10⟩, false), (⟨36469, 1048576⟩, ⟨81, 20⟩, false)]), (⟨22165, 524288⟩, [(⟨5657, 262144⟩, ⟨37, 10⟩, false), (⟨33479, 1048576⟩, ⟨79, 20⟩, false), (⟨4863, 131072⟩, ⟨39, 10⟩, false), (⟨22165, 524288⟩, ⟨15, 4⟩, false), (⟨5643, 131072⟩, ⟨39, 10⟩, false)]), (⟨13251, 262144⟩, [(⟨13465, 524288⟩, ⟨73, 20⟩, false), (⟨4181, 131072⟩, ⟨83, 20⟩, false), (⟨39967, 1048576⟩, ⟨39, 10⟩, false), (⟨23243, 524288⟩, ⟨39, 10⟩, false), (⟨13251, 262144⟩, ⟨79, 20⟩, false), (⟨26909, 524288⟩, ⟨103, 20⟩, true)]), (⟨6761, 131072⟩, [(⟨13621, 524288⟩, ⟨37, 10⟩, false), (⟨40439, 1048576⟩, ⟨79, 20⟩, false), (⟨13409, 262144⟩, ⟨79, 20⟩, false)]), (⟨13793, 262144⟩, [(⟨26695, 1048576⟩, ⟨15, 4⟩, false), (⟨4953, 131072⟩, ⟨4, 1⟩, false), (⟨6569, 131072⟩, ⟨79, 20⟩, false)]), (⟨57341, 1048576⟩, [(⟨817, 32768⟩, ⟨15, 4⟩, false), (⟨19403, 524288⟩, ⟨4, 1⟩, false), (⟨12867, 262144⟩, ⟨4, 1⟩, false)]), (⟨30839, 524288⟩, [(⟨12521, 524288⟩, ⟨39, 10⟩, false), (⟨18585, 524288⟩, ⟨81, 20⟩, false), (⟨49299, 1048576⟩, ⟨4, 1⟩, false)]), (⟨4397, 65536⟩, [(⟨5711, 262144⟩, ⟨81, 20⟩, false), (⟨22481, 524288⟩, ⟨77, 20⟩, false)])],
  [],
  [],
]

-- Gp Bernstein [1/2,5/8]: ['451/61200', '29/61200', '29423/489600', '49663/326400', '77893/921600']

-- Gp Bernstein [5/8,1]:   ['77893/921600', '438607/489600', '129629/40800', '30913/7650', '49663/30600']

def cert17_b0_ymax : QPair := ⟨445, 1024⟩

def cert17_b0_Gp : QPair := ⟨471, 200⟩

def cert17_b0_pair1 : List (QPair × QPair × QPair) := [(⟨445, 8192⟩, ⟨1, 1⟩, ⟨23761, 65536⟩), (⟨1335, 16384⟩, ⟨65455, 65536⟩, ⟨13485, 32768⟩), (⟨445, 4096⟩, ⟨65361, 65536⟩, ⟨115, 256⟩), (⟨4005, 32768⟩, ⟨65237, 65536⟩, ⟨30495, 65536⟩), (⟨2225, 16384⟩, ⟨32583, 32768⟩, ⟨15729, 32768⟩), (⟨9345, 65536⟩, ⟨1017, 1024⟩, ⟨15955, 32768⟩), (⟨4895, 32768⟩, ⟨65047, 65536⟩, ⟨32345, 65536⟩), (⟨10235, 65536⟩, ⟨65005, 65536⟩, ⟨8191, 16384⟩), (⟨20915, 131072⟩, ⟨64961, 65536⟩, ⟨32967, 65536⟩), (⟨1335, 8192⟩, ⟨64939, 65536⟩, ⟨33167, 65536⟩), (⟨21805, 131072⟩, ⟨16229, 16384⟩, ⟨33363, 65536⟩), (⟨11125, 65536⟩, ⟨64893, 65536⟩, ⟨8389, 16384⟩), (⟨22695, 131072⟩, ⟨32435, 32768⟩, ⟨16873, 32768⟩), (⟨5785, 32768⟩, ⟨32423, 32768⟩, ⟨8483, 16384⟩), (⟨23585, 131072⟩, ⟨64823, 65536⟩, ⟨8529, 16384⟩), (⟨12015, 65536⟩, ⟨32399, 32768⟩, ⟨4287, 8192⟩), (⟨48505, 262144⟩, ⟨32387, 32768⟩, ⟨34385, 65536⟩), (⟨24475, 131072⟩, ⟨64761, 65536⟩, ⟨34473, 65536⟩), (⟨49395, 262144⟩, ⟨64749, 65536⟩, ⟨34561, 65536⟩), (⟨3115, 16384⟩, ⟨64737, 65536⟩, ⟨4331, 8192⟩), (⟨50285, 262144⟩, ⟨16181, 16384⟩, ⟨17367, 32768⟩), (⟨25365, 131072⟩, ⟨64711, 65536⟩, ⟨8705, 16384⟩), (⟨51175, 262144⟩, ⟨64699, 65536⟩, ⟨34905, 65536⟩), (⟨12905, 65536⟩, ⟨32343, 32768⟩, ⟨34989, 65536⟩), (⟨52065, 262144⟩, ⟨64673, 65536⟩, ⟨35073, 65536⟩), (⟨26255, 131072⟩, ⟨16165, 16384⟩, ⟨8789, 16384⟩), (⟨52955, 262144⟩, ⟨64647, 65536⟩, ⟨17619, 32768⟩), (⟨6675, 32768⟩, ⟨32317, 32768⟩, ⟨4415, 8192⟩), (⟨53845, 262144⟩, ⟨64621, 65536⟩, ⟨35401, 65536⟩), (⟨27145, 131072⟩, ⟨64607, 65536⟩, ⟨17741, 32768⟩), (⟨54735, 262144⟩, ⟨32297, 32768⟩, ⟨17781, 32768⟩), (⟨13795, 65536⟩, ⟨64581, 65536⟩, ⟨17821, 32768⟩), (⟨55625, 262144⟩, ⟨64567, 65536⟩, ⟨4465, 8192⟩), (⟨28035, 131072⟩, ⟨32277, 32768⟩, ⟨35799, 65536⟩), (⟨56515, 262144⟩, ⟨16135, 16384⟩, ⟨8969, 16384⟩), (⟨445, 2048⟩, ⟨64527, 65536⟩, ⟨17977, 32768⟩), (⟨57405, 262144⟩, ⟨64513, 65536⟩, ⟨18015, 32768⟩), (⟨28925, 131072⟩, ⟨64499, 65536⟩, ⟨18053, 32768⟩), (⟨58295, 262144⟩, ⟨64485, 65536⟩, ⟨18091, 32768⟩), (⟨14685, 65536⟩, ⟨64471, 65536⟩, ⟨36257, 65536⟩), (⟨59185, 262144⟩, ⟨64457, 65536⟩, ⟨9083, 16384⟩), (⟨29815, 131072⟩, ⟨64443, 65536⟩, ⟨18203, 32768⟩), (⟨60075, 262144⟩, ⟨64429, 65536⟩, ⟨36479, 65536⟩), (⟨7565, 32768⟩, ⟨64415, 65536⟩, ⟨4569, 8192⟩), (⟨60965, 262144⟩, ⟨64401, 65536⟩, ⟨36625, 65536⟩), (⟨30705, 131072⟩, ⟨64387, 65536⟩, ⟨36697, 65536⟩), (⟨15575, 65536⟩, ⟨16093, 16384⟩, ⟨36839, 65536⟩), (⟨31595, 131072⟩, ⟨64343, 65536⟩, ⟨9245, 16384⟩), (⟨4005, 16384⟩, ⟨32157, 32768⟩, ⟨37119, 65536⟩), (⟨32485, 131072⟩, ⟨64285, 65536⟩, ⟨4657, 8192⟩), (⟨16465, 65536⟩, ⟨64255, 65536⟩, ⟨2337, 4096⟩), (⟨33375, 131072⟩, ⟨64225, 65536⟩, ⟨18763, 32768⟩), (⟨8455, 32768⟩, ⟨64195, 65536⟩, ⟨18829, 32768⟩), (⟨34265, 131072⟩, ⟨64165, 65536⟩, ⟨9447, 16384⟩), (⟨17355, 65536⟩, ⟨32067, 32768⟩, ⟨37917, 65536⟩), (⟨2225, 8192⟩, ⟨8013, 8192⟩, ⟨19085, 32768⟩), (⟨18245, 65536⟩, ⟨64041, 65536⟩, ⟨38417, 65536⟩), (⟨9345, 32768⟩, ⟨31989, 32768⟩, ⟨38659, 65536⟩), (⟨19135, 65536⟩, ⟨31957, 32768⟩, ⟨38895, 65536⟩), (⟨4895, 16384⟩, ⟨63849, 65536⟩, ⟨19563, 32768⟩), (⟨10235, 32768⟩, ⟨63783, 65536⟩, ⟨9893, 16384⟩), (⟨1335, 4096⟩, ⟨63649, 65536⟩, ⟨625, 1024⟩), (⟨11125, 32768⟩, ⟨63511, 65536⟩, ⟨40411, 65536⟩), (⟨5785, 16384⟩, ⟨31685, 32768⟩, ⟨40805, 65536⟩), (⟨3115, 8192⟩, ⟨31613, 32768⟩, ⟨20775, 32768⟩), (⟨6675, 16384⟩, ⟨3933, 4096⟩, ⟨42241, 65536⟩), (⟨445, 1024⟩, ⟨31309, 32768⟩, ⟨42885, 65536⟩)]

def cert17_b0_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨445, 1024⟩, ⟨32913, 32768⟩, ⟨21905, 65536⟩), (⟨1, 16⟩, ⟨111, 256⟩, ⟨65427, 65536⟩, ⟨6831, 16384⟩), (⟨3, 32⟩, ⟨443, 1024⟩, ⟨16259, 16384⟩, ⟨121, 256⟩), (⟨1, 8⟩, ⟨441, 1024⟩, ⟨32325, 32768⟩, ⟨8443, 16384⟩), (⟨5, 32⟩, ⟨439, 1024⟩, ⟨32135, 32768⟩, ⟨18023, 32768⟩), (⟨3, 16⟩, ⟨435, 1024⟩, ⟨63891, 65536⟩, ⟨4745, 8192⟩), (⟨7, 32⟩, ⟨27, 64⟩, ⟨1985, 2048⟩, ⟨9903, 16384⟩), (⟨1, 4⟩, ⟨107, 256⟩, ⟨63151, 65536⟩, ⟨41059, 65536⟩), (⟨9, 32⟩, ⟨53, 128⟩, ⟨62787, 65536⟩, ⟨42345, 65536⟩), (⟨5, 16⟩, ⟨419, 1024⟩, ⟨7803, 8192⟩, ⟨21749, 32768⟩), (⟨11, 32⟩, ⟨207, 512⟩, ⟨62065, 65536⟩, ⟨11135, 16384⟩), (⟨3, 8⟩, ⟨409, 1024⟩, ⟨61711, 65536⟩, ⟨45489, 65536⟩), (⟨13, 32⟩, ⟨101, 256⟩, ⟨61361, 65536⟩, ⟨46357, 65536⟩), (⟨7, 16⟩, ⟨199, 512⟩, ⟨61011, 65536⟩, ⟨23577, 32768⟩), (⟨15, 32⟩, ⟨393, 1024⟩, ⟨60671, 65536⟩, ⟨11973, 16384⟩), (⟨1, 2⟩, ⟨387, 1024⟩, ⟨30165, 32768⟩, ⟨48573, 65536⟩), (⟨17, 32⟩, ⟨381, 1024⟩, ⟨59993, 65536⟩, ⟨24603, 32768⟩), (⟨9, 16⟩, ⟨47, 128⟩, ⟨59665, 65536⟩, ⟨49799, 65536⟩), (⟨19, 32⟩, ⟨185, 512⟩, ⟨59337, 65536⟩, ⟨25175, 32768⟩), (⟨5, 8⟩, ⟨91, 256⟩, ⟨59013, 65536⟩, ⟨25433, 32768⟩), (⟨21, 32⟩, ⟨359, 1024⟩, ⟨58699, 65536⟩, ⟨51353, 65536⟩), (⟨11, 16⟩, ⟨353, 1024⟩, ⟨3649, 4096⟩, ⟨1619, 2048⟩), (⟨23, 32⟩, ⟨87, 256⟩, ⟨29039, 32768⟩, ⟨3265, 4096⟩), (⟨3, 4⟩, ⟨171, 512⟩, ⟨57771, 65536⟩, ⟨52643, 65536⟩), (⟨25, 32⟩, ⟨337, 1024⟩, ⟨57473, 65536⟩, ⟨13257, 16384⟩), (⟨13, 16⟩, ⟨331, 1024⟩, ⟨28587, 32768⟩, ⟨53387, 65536⟩), (⟨27, 32⟩, ⟨163, 512⟩, ⟨56885, 65536⟩, ⟨53731, 65536⟩), (⟨7, 8⟩, ⟨321, 1024⟩, ⟨7075, 8192⟩, ⟨27029, 32768⟩), (⟨29, 32⟩, ⟨79, 256⟩, ⟨28159, 32768⟩, ⟨54367, 65536⟩), (⟨15, 16⟩, ⟨311, 1024⟩, ⟨56041, 65536⟩, ⟨54661, 65536⟩), (⟨31, 32⟩, ⟨153, 512⟩, ⟨55767, 65536⟩, ⟨54941, 65536⟩), (⟨1, 1⟩, ⟨301, 1024⟩, ⟨55497, 65536⟩, ⟨27603, 32768⟩)]

/-! #### `cert17_b1` (`n = 17`, `S ≤ 321/500`, `M₄ = 1117/1000`, `Gp = 1197/500`, gain `+3.9958` nats) -/

def cert17_b1_Bp : List QPair := [⟨1, 23409⟩, ⟨1, 5184⟩, ⟨1, 2025⟩, ⟨4, 3969⟩, ⟨25, 13689⟩, ⟨1, 324⟩, ⟨49, 9801⟩, ⟨261, 32768⟩, ⟨821, 65536⟩, ⟨161, 8192⟩, ⟨2041, 65536⟩, ⟨3301, 65536⟩, ⟨5563, 65536⟩, ⟨49, 324⟩, ⟨25, 81⟩, ⟨64, 81⟩]
def cert17_b1_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨329, 524288⟩, [(⟨131, 262144⟩, ⟨37, 10⟩, false), (⟨279, 524288⟩, ⟨37, 10⟩, false), (⟨591, 1048576⟩, ⟨18, 5⟩, false), (⟨329, 524288⟩, ⟨18, 5⟩, false), (⟨699, 1048576⟩, ⟨73, 20⟩, true)]), (⟨63, 65536⟩, [(⟨345, 524288⟩, ⟨73, 20⟩, false), (⟨385, 524288⟩, ⟨73, 20⟩, false), (⟨849, 1048576⟩, ⟨73, 20⟩, false), (⟨63, 65536⟩, ⟨73, 20⟩, false), (⟨1049, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1183, 1048576⟩, [(⟨387, 524288⟩, ⟨73, 20⟩, false), (⟨489, 524288⟩, ⟨15, 4⟩, false), (⟨1029, 1048576⟩, ⟨37, 10⟩, false), (⟨135, 131072⟩, ⟨73, 20⟩, false), (⟨1183, 1048576⟩, ⟨37, 10⟩, false), (⟨153, 131072⟩, ⟨73, 20⟩, true)]), (⟨679, 524288⟩, [(⟨107, 131072⟩, ⟨37, 10⟩, false), (⟨679, 524288⟩, ⟨73, 20⟩, false), (⟨1399, 1048576⟩, ⟨15, 4⟩, false)]), (⟨427, 262144⟩, [(⟨511, 524288⟩, ⟨37, 10⟩, false), (⟨1365, 1048576⟩, ⟨77, 20⟩, false), (⟨427, 262144⟩, ⟨15, 4⟩, false), (⟨1749, 1048576⟩, ⟨4, 1⟩, false)]), (⟨1029, 524288⟩, [(⟨297, 262144⟩, ⟨73, 20⟩, false), (⟨1623, 1048576⟩, ⟨77, 20⟩, false), (⟨1029, 524288⟩, ⟨15, 4⟩, false), (⟨2099, 1048576⟩, ⟨39, 10⟩, false)]), (⟨2409, 1048576⟩, [(⟨1355, 1048576⟩, ⟨37, 10⟩, false), (⟨941, 524288⟩, ⟨39, 10⟩, false), (⟨2409, 1048576⟩, ⟨15, 4⟩, false), (⟨1225, 524288⟩, ⟨87, 20⟩, true)]), (⟨345, 131072⟩, [(⟨889, 1048576⟩, ⟨4, 1⟩, false), (⟨1495, 1048576⟩, ⟨39, 10⟩, false), (⟨2101, 1048576⟩, ⟨77, 20⟩, false), (⟨2707, 1048576⟩, ⟨39, 10⟩, false)]), (⟨1555, 524288⟩, [(⟨41, 32768⟩, ⟨15, 4⟩, false), (⟨589, 262144⟩, ⟨15, 4⟩, false)])],
  [(⟨627, 1048576⟩, [(⟨371, 524288⟩, ⟨18, 5⟩, false)]), (⟨113, 131072⟩, [(⟨675, 1048576⟩, ⟨73, 20⟩, false), (⟨395, 524288⟩, ⟨37, 10⟩, false), (⟨113, 131072⟩, ⟨18, 5⟩, false), (⟨1019, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1181, 1048576⟩, [(⟨101, 131072⟩, ⟨15, 4⟩, false), (⟨1181, 1048576⟩, ⟨73, 20⟩, false), (⟨605, 524288⟩, ⟨18, 5⟩, true), (⟨619, 524288⟩, ⟨18, 5⟩, true), (⟨81, 65536⟩, ⟨73, 20⟩, true)]), (⟨729, 524288⟩, [(⟨471, 524288⟩, ⟨73, 20⟩, false), (⟨75, 65536⟩, ⟨73, 20⟩, false), (⟨729, 524288⟩, ⟨37, 10⟩, false), (⟨1573, 1048576⟩, ⟨37, 10⟩, true)]), (⟨503, 262144⟩, [(⟨403, 524288⟩, ⟨39, 10⟩, false), (⟨151, 131072⟩, ⟨73, 20⟩, false), (⟨805, 524288⟩, ⟨73, 20⟩, false), (⟨503, 262144⟩, ⟨73, 20⟩, false), (⟨2127, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2567, 1048576⟩, [(⟨369, 262144⟩, ⟨37, 10⟩, false), (⟨1011, 524288⟩, ⟨77, 20⟩, false), (⟨1079, 524288⟩, ⟨77, 20⟩, false), (⟨1147, 524288⟩, ⟨15, 4⟩, false), (⟨2567, 1048576⟩, ⟨77, 20⟩, false), (⟨1341, 524288⟩, ⟨79, 20⟩, false)]), (⟨919, 262144⟩, [(⟨147, 131072⟩, ⟨15, 4⟩, false), (⟨1005, 524288⟩, ⟨15, 4⟩, false), (⟨2843, 1048576⟩, ⟨77, 20⟩, false), (⟨815, 262144⟩, ⟨15, 4⟩, false), (⟨919, 262144⟩, ⟨37, 10⟩, false), (⟨3791, 1048576⟩, ⟨77, 20⟩, false)]), (⟨2115, 524288⟩, [(⟨81, 65536⟩, ⟨81, 20⟩, false), (⟨1135, 524288⟩, ⟨39, 10⟩, false), (⟨811, 262144⟩, ⟨77, 20⟩, false), (⟨2109, 524288⟩, ⟨39, 10⟩, false)]), (⟨299, 65536⟩, [(⟨993, 524288⟩, ⟨77, 20⟩, false), (⟨229, 65536⟩, ⟨15, 4⟩, false)])],
  [(⟨211, 262144⟩, [(⟨211, 262144⟩, ⟨73, 20⟩, false), (⟨1073, 1048576⟩, ⟨18, 5⟩, true)]), (⟨643, 524288⟩, [(⟨643, 524288⟩, ⟨18, 5⟩, false), (⟨1515, 1048576⟩, ⟨18, 5⟩, true)]), (⟨27, 16384⟩, [(⟨557, 524288⟩, ⟨73, 20⟩, false), (⟨27, 16384⟩, ⟨73, 20⟩, false), (⟨921, 524288⟩, ⟨73, 20⟩, true), (⟨1957, 1048576⟩, ⟨18, 5⟩, true)]), (⟨1085, 524288⟩, [(⟨1329, 1048576⟩, ⟨37, 10⟩, false), (⟨875, 524288⟩, ⟨15, 4⟩, false), (⟨1085, 524288⟩, ⟨73, 20⟩, false), (⟨2399, 1048576⟩, ⟨15, 4⟩, true)]), (⟨2391, 1048576⟩, [(⟨359, 262144⟩, ⟨37, 10⟩, false), (⟨2391, 1048576⟩, ⟨73, 20⟩, false), (⟨1253, 524288⟩, ⟨37, 10⟩, true), (⟨655, 262144⟩, ⟨37, 10⟩, true)]), (⟨653, 262144⟩, [(⟨193, 131072⟩, ⟨37, 10⟩, false), (⟨1039, 524288⟩, ⟨15, 4⟩, false), (⟨2345, 1048576⟩, ⟨77, 20⟩, false), (⟨653, 262144⟩, ⟨73, 20⟩, false), (⟨2841, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1527, 524288⟩, [(⟨1759, 1048576⟩, ⟨15, 4⟩, false), (⟨1203, 524288⟩, ⟨15, 4⟩, false), (⟨1527, 524288⟩, ⟨15, 4⟩, false), (⟨3283, 1048576⟩, ⟨37, 10⟩, true)]), (⟨3937, 1048576⟩, [(⟨547, 262144⟩, ⟨73, 20⟩, false), (⟨1531, 524288⟩, ⟨15, 4⟩, false), (⟨875, 262144⟩, ⟨15, 4⟩, false), (⟨3937, 1048576⟩, ⟨77, 20⟩, false), (⟨2083, 524288⟩, ⟨79, 20⟩, false)]), (⟨713, 131072⟩, [(⟨215, 131072⟩, ⟨15, 4⟩, false), (⟨381, 131072⟩, ⟨15, 4⟩, false), (⟨547, 131072⟩, ⟨77, 20⟩, false), (⟨315, 65536⟩, ⟨15, 4⟩, false), (⟨713, 131072⟩, ⟨37, 10⟩, false), (⟨5933, 1048576⟩, ⟨15, 4⟩, false)]), (⟨1647, 262144⟩, [(⟨957, 524288⟩, ⟨81, 20⟩, false), (⟨865, 262144⟩, ⟨39, 10⟩, false), (⟨2503, 524288⟩, ⟨39, 10⟩, false), (⟨819, 131072⟩, ⟨39, 10⟩, false)]), (⟨467, 65536⟩, [(⟨753, 262144⟩, ⟨39, 10⟩, false), (⟨1417, 262144⟩, ⟨15, 4⟩, false)])],
  [(⟨149, 131072⟩, [(⟨795, 524288⟩, ⟨18, 5⟩, false)]), (⟨479, 262144⟩, [(⟨479, 262144⟩, ⟨71, 20⟩, false), (⟨2123, 1048576⟩, ⟨73, 20⟩, true), (⟨1165, 524288⟩, ⟨18, 5⟩, true)]), (⟨165, 65536⟩, [(⟨403, 262144⟩, ⟨73, 20⟩, false), (⟨165, 65536⟩, ⟨18, 5⟩, false), (⟨2847, 1048576⟩, ⟨37, 10⟩, true), (⟨1475, 524288⟩, ⟨73, 20⟩, true), (⟨1527, 524288⟩, ⟨73, 20⟩, true)]), (⟨841, 262144⟩, [(⟨983, 524288⟩, ⟨37, 10⟩, false), (⟨2665, 1048576⟩, ⟨15, 4⟩, false), (⟨841, 262144⟩, ⟨73, 20⟩, false), (⟨1889, 524288⟩, ⟨37, 10⟩, true)]), (⟨4811, 1048576⟩, [(⟨669, 262144⟩, ⟨73, 20⟩, false), (⟨117, 32768⟩, ⟨15, 4⟩, false), (⟨4011, 1048576⟩, ⟨73, 20⟩, false), (⟨2139, 524288⟩, ⟨73, 20⟩, false), (⟨4811, 1048576⟩, ⟨37, 10⟩, false), (⟨5225, 1048576⟩, ⟨73, 20⟩, true)]), (⟨3129, 524288⟩, [(⟨423, 131072⟩, ⟨73, 20⟩, false), (⟨4821, 1048576⟩, ⟨15, 4⟩, false), (⟨1385, 262144⟩, ⟨15, 4⟩, false), (⟨3129, 524288⟩, ⟨77, 20⟩, false), (⟨417, 65536⟩, ⟨79, 20⟩, false)]), (⟨3853, 524288⟩, [(⟨143, 65536⟩, ⟨79, 20⟩, false), (⟨2047, 524288⟩, ⟨77, 20⟩, false), (⟨1475, 262144⟩, ⟨15, 4⟩, false), (⟨3853, 524288⟩, ⟨77, 20⟩, false), (⟨1015, 131072⟩, ⟨39, 10⟩, false)]), (⟨9153, 1048576⟩, [(⟨4803, 1048576⟩, ⟨37, 10⟩, false), (⟨3489, 524288⟩, ⟨79, 20⟩, false), (⟨9153, 1048576⟩, ⟨15, 4⟩, false), (⟨9567, 1048576⟩, ⟨89, 20⟩, true)]), (⟨1325, 131072⟩, [(⟨1455, 524288⟩, ⟨81, 20⟩, false), (⟨1349, 262144⟩, ⟨39, 10⟩, false), (⟨3941, 524288⟩, ⟨39, 10⟩, false), (⟨10367, 1048576⟩, ⟨39, 10⟩, false)]), (⟨753, 65536⟩, [(⟨583, 131072⟩, ⟨39, 10⟩, false), (⟨1115, 131072⟩, ⟨15, 4⟩, false)])],
  [(⟨1789, 1048576⟩, [(⟨1193, 524288⟩, ⟨18, 5⟩, false)]), (⟨1507, 524288⟩, [(⟨1865, 1048576⟩, ⟨15, 4⟩, false), (⟨1507, 524288⟩, ⟨73, 20⟩, false), (⟨831, 262144⟩, ⟨37, 10⟩, true), (⟨3635, 1048576⟩, ⟨18, 5⟩, true)]), (⟨2119, 524288⟩, [(⟨617, 262144⟩, ⟨15, 4⟩, false), (⟨2119, 524288⟩, ⟨18, 5⟩, false), (⟨1137, 262144⟩, ⟨15, 4⟩, true), (⟨4859, 1048576⟩, ⟨18, 5⟩, true)]), (⟨5463, 1048576⟩, [(⟨3, 1024⟩, ⟨37, 10⟩, false), (⟨1067, 262144⟩, ⟨15, 4⟩, false), (⟨5463, 1048576⟩, ⟨73, 20⟩, false), (⟨1521, 262144⟩, ⟨15, 4⟩, true)]), (⟨209, 32768⟩, [(⟨3675, 1048576⟩, ⟨73, 20⟩, false), (⟨2591, 524288⟩, ⟨37, 10⟩, false), (⟨5935, 1048576⟩, ⟨77, 20⟩, false), (⟨789, 131072⟩, ⟨15, 4⟩, false), (⟨209, 32768⟩, ⟨73, 20⟩, false), (⟨7309, 1048576⟩, ⟨73, 20⟩, true)]), (⟨989, 131072⟩, [(⟨2139, 524288⟩, ⟨15, 4⟩, false), (⟨6095, 1048576⟩, ⟨15, 4⟩, false), (⟨989, 131072⟩, ⟨15, 4⟩, false), (⟨8533, 1048576⟩, ⟨73, 20⟩, true)]), (⟨5181, 524288⟩, [(⟨5485, 1048576⟩, ⟨73, 20⟩, false), (⟨1981, 262144⟩, ⟨77, 20⟩, false), (⟨4267, 524288⟩, ⟨77, 20⟩, false), (⟨9143, 1048576⟩, ⟨15, 4⟩, false), (⟨5181, 524288⟩, ⟨77, 20⟩, false), (⟨10983, 1048576⟩, ⟨4, 1⟩, false)]), (⟨3203, 262144⟩, [(⟨227, 65536⟩, ⟨4, 1⟩, false), (⟨1673, 262144⟩, ⟨77, 20⟩, false), (⟨1219, 131072⟩, ⟨77, 20⟩, false), (⟨3203, 262144⟩, ⟨15, 4⟩, false), (⟨13433, 1048576⟩, ⟨39, 10⟩, false)]), (⟨15261, 1048576⟩, [(⟨3949, 524288⟩, ⟨37, 10⟩, false), (⟨2895, 262144⟩, ⟨39, 10⟩, false), (⟨15261, 1048576⟩, ⟨37, 10⟩, false), (⟨7941, 524288⟩, ⟨9, 2⟩, true)]), (⟨8243, 524288⟩, [(⟨4251, 524288⟩, ⟨37, 10⟩, false), (⟨6247, 524288⟩, ⟨39, 10⟩, false), (⟨8243, 524288⟩, ⟨79, 20⟩, false), (⟨16947, 1048576⟩, ⟨29, 5⟩, true)]), (⟨8855, 524288⟩, [(⟨8111, 1048576⟩, ⟨15, 4⟩, false), (⟨2979, 262144⟩, ⟨4, 1⟩, false), (⟨7861, 524288⟩, ⟨81, 20⟩, false)]), (⟨315, 16384⟩, [(⟨7489, 1048576⟩, ⟨79, 20⟩, false), (⟨5497, 524288⟩, ⟨83, 20⟩, false), (⟨7249, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨643, 131072⟩, [(⟨3021, 1048576⟩, ⟨37, 10⟩, false), (⟨643, 131072⟩, ⟨18, 5⟩, false), (⟨6043, 1048576⟩, ⟨71, 20⟩, true)]), (⟨3681, 524288⟩, [(⟨2059, 524288⟩, ⟨15, 4⟩, false), (⟨3681, 524288⟩, ⟨73, 20⟩, false), (⟨1953, 262144⟩, ⟨37, 10⟩, true), (⟨8261, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2395, 262144⟩, [(⟨2607, 524288⟩, ⟨15, 4⟩, false), (⟨7397, 1048576⟩, ⟨15, 4⟩, false), (⟨2395, 262144⟩, ⟨37, 10⟩, false), (⟨10479, 1048576⟩, ⟨15, 4⟩, true)]), (⟨14015, 1048576⟩, [(⟨463, 65536⟩, ⟨37, 10⟩, false), (⟨1339, 131072⟩, ⟨37, 10⟩, false), (⟨14015, 1048576⟩, ⟨37, 10⟩, false), (⟨7457, 524288⟩, ⟨37, 10⟩, false)]), (⟨9225, 524288⟩, [(⟨4801, 524288⟩, ⟨37, 10⟩, false), (⟨7013, 524288⟩, ⟨77, 20⟩, false), (⟨9225, 524288⟩, ⟨15, 4⟩, false), (⟨19349, 1048576⟩, ⟨4, 1⟩, false)]), (⟨11443, 524288⟩, [(⟨3125, 524288⟩, ⟨4, 1⟩, false), (⟨11795, 1048576⟩, ⟨77, 20⟩, false), (⟨4335, 262144⟩, ⟨77, 20⟩, false), (⟨20113, 1048576⟩, ⟨39, 10⟩, false), (⟨11443, 524288⟩, ⟨15, 4⟩, false), (⟨23785, 1048576⟩, ⟨77, 20⟩, false)]), (⟨27321, 1048576⟩, [(⟨3497, 262144⟩, ⟨37, 10⟩, false), (⟨10327, 524288⟩, ⟨77, 20⟩, false), (⟨5997, 262144⟩, ⟨77, 20⟩, false), (⟨27321, 1048576⟩, ⟨39, 10⟩, false), (⟨7055, 262144⟩, ⟨19, 4⟩, true)]), (⟨14215, 524288⟩, [(⟨14537, 1048576⟩, ⟨37, 10⟩, false), (⟨5371, 262144⟩, ⟨39, 10⟩, false), (⟨14215, 524288⟩, ⟨79, 20⟩, false), (⟨29031, 1048576⟩, ⟨6, 1⟩, true)]), (⟨14769, 524288⟩, [(⟨14277, 1048576⟩, ⟨15, 4⟩, false), (⟨5275, 262144⟩, ⟨79, 20⟩, false), (⟨13961, 524288⟩, ⟨4, 1⟩, false)]), (⟨7939, 262144⟩, [(⟨6855, 524288⟩, ⟨15, 4⟩, false), (⟨10131, 524288⟩, ⟨4, 1⟩, false), (⟨13407, 524288⟩, ⟨4, 1⟩, false)]), (⟨1131, 32768⟩, [(⟨6293, 524288⟩, ⟨79, 20⟩, false), (⟨18591, 1048576⟩, ⟨83, 20⟩, false), (⟨6149, 262144⟩, ⟨83, 20⟩, false)])],
  [],
  [],
  [],
]

-- Gp Bernstein [1/2,5/8]: ['8323/642000', '2417/642000', '171629/5136000', '381099/3424000', '11186063/164352000']

-- Gp Bernstein [5/8,1]:   ['11186063/164352000', '1939043/2568000', '302573/107000', '148487/40125', '242237/160500']

def cert17_b1_ymax : QPair := ⟨511, 1024⟩

def cert17_b1_Gp : QPair := ⟨1197, 500⟩

def cert17_b1_pair1 : List (QPair × QPair × QPair) := [(⟨511, 8192⟩, ⟨1, 1⟩, ⟨12607, 32768⟩), (⟨1533, 16384⟩, ⟨65431, 65536⟩, ⟨14293, 32768⟩), (⟨511, 4096⟩, ⟨2041, 2048⟩, ⟨31169, 65536⟩), (⟨4599, 32768⟩, ⟨65157, 65536⟩, ⟨32269, 65536⟩), (⟨9709, 65536⟩, ⟨16267, 16384⟩, ⟨32781, 65536⟩), (⟨2555, 16384⟩, ⟨16255, 16384⟩, ⟨33271, 65536⟩), (⟨10731, 65536⟩, ⟨64971, 65536⟩, ⟨33741, 65536⟩), (⟨5621, 32768⟩, ⟨8115, 8192⟩, ⟨2137, 4096⟩), (⟨22995, 131072⟩, ⟨64867, 65536⟩, ⟨34411, 65536⟩), (⟨11753, 65536⟩, ⟨8105, 8192⟩, ⟨17313, 32768⟩), (⟨24017, 131072⟩, ⟨64813, 65536⟩, ⟨8709, 16384⟩), (⟨1533, 8192⟩, ⟨64785, 65536⟩, ⟨35043, 65536⟩), (⟨25039, 131072⟩, ⟨64757, 65536⟩, ⟨17623, 32768⟩), (⟨12775, 65536⟩, ⟨64729, 65536⟩, ⟨17723, 32768⟩), (⟨26061, 131072⟩, ⟨16175, 16384⟩, ⟨17821, 32768⟩), (⟨52633, 262144⟩, ⟨64671, 65536⟩, ⟨35739, 65536⟩), (⟨6643, 32768⟩, ⟨4041, 4096⟩, ⟨35835, 65536⟩), (⟨53655, 262144⟩, ⟨64641, 65536⟩, ⟨17965, 32768⟩), (⟨27083, 131072⟩, ⟨32313, 32768⟩, ⟨4503, 8192⟩), (⟨54677, 262144⟩, ⟨64611, 65536⟩, ⟨36117, 65536⟩), (⟨13797, 65536⟩, ⟨16149, 16384⟩, ⟨18105, 32768⟩), (⟨55699, 262144⟩, ⟨64581, 65536⟩, ⟨18151, 32768⟩), (⟨28105, 131072⟩, ⟨32283, 32768⟩, ⟨36393, 65536⟩), (⟨56721, 262144⟩, ⟨32275, 32768⟩, ⟨9121, 16384⟩), (⟨3577, 16384⟩, ⟨64535, 65536⟩, ⟨36573, 65536⟩), (⟨57743, 262144⟩, ⟨64519, 65536⟩, ⟨18331, 32768⟩), (⟨29127, 131072⟩, ⟨8063, 8192⟩, ⟨36751, 65536⟩), (⟨58765, 262144⟩, ⟨8061, 8192⟩, ⟨18419, 32768⟩), (⟨14819, 65536⟩, ⟨8059, 8192⟩, ⟨36925, 65536⟩), (⟨59787, 262144⟩, ⟨8057, 8192⟩, ⟨37011, 65536⟩), (⟨30149, 131072⟩, ⟨8055, 8192⟩, ⟨37097, 65536⟩), (⟨60809, 262144⟩, ⟨8053, 8192⟩, ⟨18591, 32768⟩), (⟨7665, 32768⟩, ⟨8051, 8192⟩, ⟨18633, 32768⟩), (⟨61831, 262144⟩, ⟨8049, 8192⟩, ⟨18675, 32768⟩), (⟨31171, 131072⟩, ⟨8047, 8192⟩, ⟨4679, 8192⟩), (⟨62853, 262144⟩, ⟨8045, 8192⟩, ⟨37515, 65536⟩), (⟨15841, 65536⟩, ⟨64343, 65536⟩, ⟨9399, 16384⟩), (⟨63875, 262144⟩, ⟨64327, 65536⟩, ⟨18839, 32768⟩), (⟨32193, 131072⟩, ⟨32155, 32768⟩, ⟨18879, 32768⟩), (⟨64897, 262144⟩, ⟨64293, 65536⟩, ⟨18919, 32768⟩), (⟨511, 2048⟩, ⟨64277, 65536⟩, ⟨37917, 65536⟩), (⟨65919, 262144⟩, ⟨16065, 16384⟩, ⟨9499, 16384⟩), (⟨33215, 131072⟩, ⟨64243, 65536⟩, ⟨19037, 32768⟩), (⟨66941, 262144⟩, ⟨32113, 32768⟩, ⟨4769, 8192⟩), (⟨16863, 65536⟩, ⟨64209, 65536⟩, ⟨38229, 65536⟩), (⟨67963, 262144⟩, ⟨1003, 1024⟩, ⟨38305, 65536⟩), (⟨34237, 131072⟩, ⟨32087, 32768⟩, ⟨38381, 65536⟩), (⟨68985, 262144⟩, ⟨64157, 65536⟩, ⟨38457, 65536⟩), (⟨8687, 32768⟩, ⟨16035, 16384⟩, ⟨9633, 16384⟩), (⟨70007, 262144⟩, ⟨32061, 32768⟩, ⟨19303, 32768⟩), (⟨35259, 131072⟩, ⟨64105, 65536⟩, ⟨4835, 8192⟩), (⟨71029, 262144⟩, ⟨64087, 65536⟩, ⟨38753, 65536⟩), (⟨17885, 65536⟩, ⟨64069, 65536⟩, ⟨19413, 32768⟩), (⟨36281, 131072⟩, ⟨16013, 16384⟩, ⟨19485, 32768⟩), (⟨4599, 16384⟩, ⟨4001, 4096⟩, ⟨39113, 65536⟩), (⟨37303, 131072⟩, ⟨15995, 16384⟩, ⟨39253, 65536⟩), (⟨18907, 65536⟩, ⟨7993, 8192⟩, ⟨1231, 2048⟩), (⟨38325, 131072⟩, ⟨63907, 65536⟩, ⟨39529, 65536⟩), (⟨9709, 32768⟩, ⟨31935, 32768⟩, ⟨2479, 4096⟩), (⟨39347, 131072⟩, ⟨63833, 65536⟩, ⟨39797, 65536⟩), (⟨19929, 65536⟩, ⟨15949, 16384⟩, ⟨39929, 65536⟩), (⟨2555, 8192⟩, ⟨31879, 32768⟩, ⟨40187, 65536⟩), (⟨20951, 65536⟩, ⟨31841, 32768⟩, ⟨40439, 65536⟩), (⟨10731, 32768⟩, ⟨63605, 65536⟩, ⟨20343, 32768⟩), (⟨21973, 65536⟩, ⟨63527, 65536⟩, ⟨20463, 32768⟩), (⟨5621, 16384⟩, ⟨63447, 65536⟩, ⟨41161, 65536⟩), (⟨11753, 32768⟩, ⟨63367, 65536⟩, ⟨41615, 65536⟩), (⟨1533, 4096⟩, ⟨63203, 65536⟩, ⟨42049, 65536⟩), (⟨12775, 32768⟩, ⟨15759, 16384⟩, ⟨42465, 65536⟩), (⟨6643, 16384⟩, ⟨3929, 4096⟩, ⟨2679, 4096⟩), (⟨3577, 8192⟩, ⟨1959, 2048⟩, ⟨1363, 2048⟩), (⟨7665, 16384⟩, ⟨31163, 32768⟩, ⟨5539, 8192⟩), (⟨511, 1024⟩, ⟨61949, 65536⟩, ⟨1405, 2048⟩)]

def cert17_b1_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨511, 1024⟩, ⟨16467, 16384⟩, ⟨5491, 16384⟩), (⟨1, 16⟩, ⟨255, 512⟩, ⟨32753, 32768⟩, ⟨13699, 32768⟩), (⟨3, 32⟩, ⟨509, 1024⟩, ⟨16287, 16384⟩, ⟨31061, 65536⟩), (⟨1, 8⟩, ⟨507, 1024⟩, ⟨64791, 65536⟩, ⟨33867, 65536⟩), (⟨5, 32⟩, ⟨63, 128⟩, ⟨64435, 65536⟩, ⟨9037, 16384⟩), (⟨3, 16⟩, ⟨125, 256⟩, ⟨64079, 65536⟩, ⟨38071, 65536⟩), (⟨7, 32⟩, ⟨31, 64⟩, ⟨63725, 65536⟩, ⟨39729, 65536⟩), (⟨1, 4⟩, ⟨491, 1024⟩, ⟨63371, 65536⟩, ⟨1287, 2048⟩), (⟨9, 32⟩, ⟨243, 512⟩, ⟨63019, 65536⟩, ⟨42477, 65536⟩), (⟨5, 16⟩, ⟨481, 1024⟩, ⟨62669, 65536⟩, ⟨21819, 32768⟩), (⟨11, 32⟩, ⟨475, 1024⟩, ⟨62319, 65536⟩, ⟨44687, 65536⟩), (⟨3, 8⟩, ⟨469, 1024⟩, ⟨61971, 65536⟩, ⟨45643, 65536⟩), (⟨13, 32⟩, ⟨463, 1024⟩, ⟨30813, 32768⟩, ⟨23259, 32768⟩), (⟨7, 16⟩, ⟨457, 1024⟩, ⟨61285, 65536⟩, ⟨11831, 16384⟩), (⟨15, 32⟩, ⟨451, 1024⟩, ⟨60947, 65536⟩, ⟨12017, 16384⟩), (⟨31, 64⟩, ⟨111, 256⟩, ⟨60545, 65536⟩, ⟨48411, 65536⟩), (⟨1, 2⟩, ⟨441, 1024⟩, ⟨60381, 65536⟩, ⟨48749, 65536⟩), (⟨33, 64⟩, ⟨219, 512⟩, ⟨30109, 32768⟩, ⟨12269, 16384⟩), (⟨17, 32⟩, ⟨217, 512⟩, ⟨60051, 65536⟩, ⟨12347, 16384⟩), (⟨35, 64⟩, ⟨431, 1024⟩, ⟨59889, 65536⟩, ⟨12423, 16384⟩), (⟨9, 16⟩, ⟨107, 256⟩, ⟨59729, 65536⟩, ⟨24993, 32768⟩), (⟨37, 64⟩, ⟨425, 1024⟩, ⟨59569, 65536⟩, ⟨25135, 32768⟩), (⟨19, 32⟩, ⟨421, 1024⟩, ⟨59405, 65536⟩, ⟨25271, 32768⟩), (⟨39, 64⟩, ⟨209, 512⟩, ⟨59247, 65536⟩, ⟨6351, 8192⟩), (⟨5, 8⟩, ⟨415, 1024⟩, ⟨29545, 32768⟩, ⟨25533, 32768⟩), (⟨41, 64⟩, ⟨103, 256⟩, ⟨29467, 32768⟩, ⟨12829, 16384⟩), (⟨21, 32⟩, ⟨409, 1024⟩, ⟨58779, 65536⟩, ⟨25779, 32768⟩), (⟨43, 64⟩, ⟨405, 1024⟩, ⟨14655, 16384⟩, ⟨51789, 65536⟩), (⟨11, 16⟩, ⟨201, 512⟩, ⟨29233, 32768⟩, ⟨52017, 65536⟩), (⟨45, 64⟩, ⟨399, 1024⟩, ⟨29157, 32768⟩, ⟨52237, 65536⟩), (⟨23, 32⟩, ⟨99, 256⟩, ⟨29081, 32768⟩, ⟨13113, 16384⟩), (⟨47, 64⟩, ⟨393, 1024⟩, ⟨58011, 65536⟩, ⟨13165, 16384⟩), (⟨3, 4⟩, ⟨195, 512⟩, ⟨28931, 32768⟩, ⟨26431, 32768⟩), (⟨49, 64⟩, ⟨387, 1024⟩, ⟨57713, 65536⟩, ⟨53059, 65536⟩), (⟨25, 32⟩, ⟨3, 8⟩, ⟨57565, 65536⟩, ⟨26625, 32768⟩), (⟨51, 64⟩, ⟨95, 256⟩, ⟨57413, 65536⟩, ⟨6679, 8192⟩), (⟨13, 16⟩, ⟨377, 1024⟩, ⟨57267, 65536⟩, ⟨53613, 65536⟩), (⟨53, 64⟩, ⟨187, 512⟩, ⟨28561, 32768⟩, ⟨53789, 65536⟩), (⟨27, 32⟩, ⟨93, 256⟩, ⟨56983, 65536⟩, ⟨13491, 16384⟩), (⟨55, 64⟩, ⟨369, 1024⟩, ⟨7105, 8192⟩, ⟨27065, 32768⟩), (⟨7, 8⟩, ⟨183, 512⟩, ⟨28349, 32768⟩, ⟨13573, 16384⟩), (⟨57, 64⟩, ⟨363, 1024⟩, ⟨14139, 16384⟩, ⟨27225, 32768⟩), (⟨29, 32⟩, ⟨45, 128⟩, ⟨1763, 2048⟩, ⟨13651, 16384⟩), (⟨59, 64⟩, ⟨357, 1024⟩, ⟨14069, 16384⟩, ⟨27377, 32768⟩), (⟨15, 16⟩, ⟨177, 512⟩, ⟨28069, 32768⟩, ⟨13725, 16384⟩), (⟨31, 32⟩, ⟨351, 1024⟩, ⟨56027, 65536⟩, ⟨27597, 32768⟩), (⟨1, 1⟩, ⟨173, 512⟩, ⟨27879, 32768⟩, ⟨27733, 32768⟩)]

/-! #### `cert17_b2` (`n = 17`, `S ≤ 67/100`, `M₄ = 1137/1000`, `Gp = 1213/500`, gain `+4.0246` nats) -/

def cert17_b2_Bp : List QPair := [⟨1, 23409⟩, ⟨1, 5184⟩, ⟨1, 2025⟩, ⟨4, 3969⟩, ⟨25, 13689⟩, ⟨1, 324⟩, ⟨49, 9801⟩, ⟨259, 32768⟩, ⟨407, 32768⟩, ⟨5, 256⟩, ⟨1013, 32768⟩, ⟨205, 4096⟩, ⟨1383, 16384⟩, ⟨49, 324⟩, ⟨25, 81⟩, ⟨64, 81⟩]
def cert17_b2_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨325, 524288⟩, [(⟨521, 1048576⟩, ⟨37, 10⟩, false), (⟨277, 524288⟩, ⟨73, 20⟩, false), (⟨285, 524288⟩, ⟨18, 5⟩, false), (⟨293, 524288⟩, ⟨18, 5⟩, false), (⟨325, 524288⟩, ⟨18, 5⟩, false), (⟨163, 262144⟩, ⟨18, 5⟩, true)]), (⟨31, 32768⟩, [(⟨683, 1048576⟩, ⟨73, 20⟩, false), (⟨95, 131072⟩, ⟨73, 20⟩, false), (⟨419, 524288⟩, ⟨18, 5⟩, false), (⟨31, 32768⟩, ⟨73, 20⟩, false), (⟨497, 524288⟩, ⟨37, 10⟩, true)]), (⟨539, 524288⟩, [(⟨181, 262144⟩, ⟨15, 4⟩, false), (⟨901, 1048576⟩, ⟨15, 4⟩, false), (⟨495, 524288⟩, ⟨15, 4⟩, false), (⟨517, 524288⟩, ⟨37, 10⟩, false), (⟨539, 524288⟩, ⟨73, 20⟩, false), (⟨135, 131072⟩, ⟨73, 20⟩, true)]), (⟨1163, 1048576⟩, [(⟨191, 262144⟩, ⟨73, 20⟩, false), (⟨241, 262144⟩, ⟨77, 20⟩, false), (⟨1163, 1048576⟩, ⟨73, 20⟩, false), (⟨1165, 1048576⟩, ⟨37, 10⟩, true)]), (⟨667, 524288⟩, [(⟨845, 1048576⟩, ⟨73, 20⟩, false), (⟨121, 131072⟩, ⟨77, 20⟩, false), (⟨545, 524288⟩, ⟨37, 10⟩, false), (⟨667, 524288⟩, ⟨15, 4⟩, false), (⟨167, 131072⟩, ⟨37, 10⟩, true)]), (⟨419, 262144⟩, [(⟨63, 65536⟩, ⟨37, 10⟩, false), (⟨671, 524288⟩, ⟨77, 20⟩, false), (⟨713, 524288⟩, ⟨15, 4⟩, false), (⟨1509, 1048576⟩, ⟨15, 4⟩, false), (⟨419, 262144⟩, ⟨77, 20⟩, false), (⟨839, 524288⟩, ⟨79, 20⟩, false)]), (⟨1009, 524288⟩, [(⟨373, 524288⟩, ⟨39, 10⟩, false), (⟨585, 524288⟩, ⟨77, 20⟩, false), (⟨797, 524288⟩, ⟨77, 20⟩, false), (⟨1009, 524288⟩, ⟨77, 20⟩, false), (⟨505, 262144⟩, ⟨39, 10⟩, false)]), (⟨2361, 1048576⟩, [(⟨333, 262144⟩, ⟨37, 10⟩, false), (⟨923, 524288⟩, ⟨39, 10⟩, false), (⟨2361, 1048576⟩, ⟨15, 4⟩, false), (⟨2363, 1048576⟩, ⟨87, 20⟩, true)]), (⟨169, 65536⟩, [(⟨887, 1048576⟩, ⟨79, 20⟩, false), (⟨93, 65536⟩, ⟨39, 10⟩, false), (⟨1045, 524288⟩, ⟨77, 20⟩, false), (⟨2691, 1048576⟩, ⟨39, 10⟩, false)]), (⟨1523, 524288⟩, [(⟨327, 262144⟩, ⟨15, 4⟩, false), (⟨587, 262144⟩, ⟨37, 10⟩, false)])],
  [(⟨39, 65536⟩, [(⟨21, 32768⟩, ⟨18, 5⟩, false)]), (⟨449, 524288⟩, [(⟨21, 32768⟩, ⟨73, 20⟩, false), (⟨785, 1048576⟩, ⟨37, 10⟩, false), (⟨449, 524288⟩, ⟨18, 5⟩, false), (⟨473, 524288⟩, ⟨73, 20⟩, true)]), (⟨293, 262144⟩, [(⟨201, 262144⟩, ⟨15, 4⟩, false), (⟨293, 262144⟩, ⟨73, 20⟩, false), (⟨299, 262144⟩, ⟨18, 5⟩, true), (⟨601, 524288⟩, ⟨18, 5⟩, true), (⟨151, 131072⟩, ⟨18, 5⟩, true), (⟨305, 262144⟩, ⟨18, 5⟩, true)]), (⟨723, 524288⟩, [(⟨117, 131072⟩, ⟨73, 20⟩, false), (⟨1191, 1048576⟩, ⟨73, 20⟩, false), (⟨723, 524288⟩, ⟨37, 10⟩, false), (⟨747, 524288⟩, ⟨15, 4⟩, true)]), (⟨997, 524288⟩, [(⟨803, 1048576⟩, ⟨39, 10⟩, false), (⟨75, 65536⟩, ⟨73, 20⟩, false), (⟨1597, 1048576⟩, ⟨73, 20⟩, false), (⟨997, 524288⟩, ⟨73, 20⟩, false), (⟨1021, 524288⟩, ⟨73, 20⟩, true)]), (⟨2543, 1048576⟩, [(⟨183, 131072⟩, ⟨37, 10⟩, false), (⟨501, 262144⟩, ⟨77, 20⟩, false), (⟨2139, 1048576⟩, ⟨77, 20⟩, false), (⟨1137, 524288⟩, ⟨15, 4⟩, false), (⟨2543, 1048576⟩, ⟨77, 20⟩, false), (⟨2591, 1048576⟩, ⟨79, 20⟩, false)]), (⟨455, 131072⟩, [(⟨73, 65536⟩, ⟨15, 4⟩, false), (⟨249, 131072⟩, ⟨15, 4⟩, false), (⟨11, 4096⟩, ⟨77, 20⟩, false), (⟨807, 262144⟩, ⟨15, 4⟩, false), (⟨455, 131072⟩, ⟨37, 10⟩, false), (⟨461, 131072⟩, ⟨77, 20⟩, false)]), (⟨1047, 262144⟩, [(⟨639, 524288⟩, ⟨81, 20⟩, false), (⟨2233, 1048576⟩, ⟨39, 10⟩, false), (⟨797, 262144⟩, ⟨39, 10⟩, false), (⟨2071, 524288⟩, ⟨39, 10⟩, false)]), (⟨37, 8192⟩, [(⟨975, 524288⟩, ⟨77, 20⟩, false), (⟨1797, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨843, 1048576⟩, [(⟨995, 1048576⟩, ⟨73, 20⟩, false)]), (⟨321, 262144⟩, [(⟨321, 262144⟩, ⟨18, 5⟩, false), (⟨85, 65536⟩, ⟨18, 5⟩, true), (⟨359, 262144⟩, ⟨18, 5⟩, true)]), (⟨1725, 1048576⟩, [(⟨139, 131072⟩, ⟨73, 20⟩, false), (⟨1725, 1048576⟩, ⟨18, 5⟩, false), (⟨1801, 1048576⟩, ⟨73, 20⟩, true), (⟨1839, 1048576⟩, ⟨73, 20⟩, true), (⟨1877, 1048576⟩, ⟨18, 5⟩, true)]), (⟨1083, 524288⟩, [(⟨1327, 1048576⟩, ⟨37, 10⟩, false), (⟨873, 524288⟩, ⟨15, 4⟩, false), (⟨1083, 524288⟩, ⟨73, 20⟩, false), (⟨1159, 524288⟩, ⟨37, 10⟩, true)]), (⟨1193, 524288⟩, [(⟨717, 524288⟩, ⟨73, 20⟩, false), (⟨1193, 524288⟩, ⟨73, 20⟩, false), (⟨1231, 524288⟩, ⟨37, 10⟩, true), (⟨1269, 524288⟩, ⟨73, 20⟩, true)]), (⟨2607, 1048576⟩, [(⟨771, 524288⟩, ⟨37, 10⟩, false), (⟨1037, 524288⟩, ⟨15, 4⟩, false), (⟨585, 262144⟩, ⟨77, 20⟩, false), (⟨2607, 1048576⟩, ⟨73, 20⟩, false), (⟨2759, 1048576⟩, ⟨37, 10⟩, true)]), (⟨381, 131072⟩, [(⟨439, 262144⟩, ⟨15, 4⟩, false), (⟨1201, 524288⟩, ⟨15, 4⟩, false), (⟨381, 131072⟩, ⟨37, 10⟩, false), (⟨25, 8192⟩, ⟨37, 10⟩, true)]), (⟨3929, 1048576⟩, [(⟨2185, 1048576⟩, ⟨73, 20⟩, false), (⟨3057, 1048576⟩, ⟨15, 4⟩, false), (⟨3493, 1048576⟩, ⟨15, 4⟩, false), (⟨3929, 1048576⟩, ⟨77, 20⟩, false), (⟨4081, 1048576⟩, ⟨79, 20⟩, false)]), (⟨2405, 524288⟩, [(⟨379, 262144⟩, ⟨79, 20⟩, false), (⟨1307, 524288⟩, ⟨77, 20⟩, false), (⟨29, 8192⟩, ⟨15, 4⟩, false), (⟨2405, 524288⟩, ⟨77, 20⟩, false), (⟨2481, 524288⟩, ⟨39, 10⟩, false)]), (⟨1423, 262144⟩, [(⟨1521, 524288⟩, ⟨37, 10⟩, false), (⟨4367, 1048576⟩, ⟨79, 20⟩, false), (⟨1423, 262144⟩, ⟨15, 4⟩, false), (⟨1461, 262144⟩, ⟨87, 20⟩, true)]), (⟨3287, 524288⟩, [(⟨951, 524288⟩, ⟨81, 20⟩, false), (⟨1717, 524288⟩, ⟨39, 10⟩, false), (⟨4967, 1048576⟩, ⟨77, 20⟩, false), (⟨1625, 262144⟩, ⟨39, 10⟩, false)]), (⟨233, 32768⟩, [(⟨2985, 1048576⟩, ⟨39, 10⟩, false), (⟨2809, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨951, 524288⟩, [(⟨625, 524288⟩, ⟨18, 5⟩, false), (⟨197, 131072⟩, ⟨73, 20⟩, false), (⟨951, 524288⟩, ⟨18, 5⟩, false), (⟨543, 262144⟩, ⟨18, 5⟩, true)]), (⟨2619, 1048576⟩, [(⟨1601, 1048576⟩, ⟨73, 20⟩, false), (⟨2619, 1048576⟩, ⟨18, 5⟩, false), (⟨2889, 1048576⟩, ⟨73, 20⟩, true)]), (⟨417, 131072⟩, [(⟨61, 32768⟩, ⟨37, 10⟩, false), (⟨661, 262144⟩, ⟨37, 10⟩, false), (⟨417, 131072⟩, ⟨73, 20⟩, false), (⟨1803, 524288⟩, ⟨37, 10⟩, true)]), (⟨4769, 1048576⟩, [(⟨2655, 1048576⟩, ⟨73, 20⟩, false), (⟨29, 8192⟩, ⟨37, 10⟩, false), (⟨497, 131072⟩, ⟨73, 20⟩, false), (⟨265, 65536⟩, ⟨73, 20⟩, false), (⟨4769, 1048576⟩, ⟨37, 10⟩, false), (⟨5039, 1048576⟩, ⟨73, 20⟩, true)]), (⟨3101, 524288⟩, [(⟨3357, 1048576⟩, ⟨73, 20⟩, false), (⟨1195, 262144⟩, ⟨15, 4⟩, false), (⟨5491, 1048576⟩, ⟨15, 4⟩, false), (⟨3101, 524288⟩, ⟨77, 20⟩, false), (⟨809, 131072⟩, ⟨79, 20⟩, false)]), (⟨1909, 262144⟩, [(⟨71, 32768⟩, ⟨79, 20⟩, false), (⟨1015, 262144⟩, ⟨15, 4⟩, false), (⟨731, 131072⟩, ⟨15, 4⟩, false), (⟨1909, 262144⟩, ⟨77, 20⟩, false), (⟨3953, 524288⟩, ⟨39, 10⟩, false)]), (⟨9069, 1048576⟩, [(⟨2381, 524288⟩, ⟨37, 10⟩, false), (⟨1729, 262144⟩, ⟨79, 20⟩, false), (⟨9069, 1048576⟩, ⟨15, 4⟩, false), (⟨9339, 1048576⟩, ⟨87, 20⟩, true)]), (⟨5251, 524288⟩, [(⟨725, 262144⟩, ⟨81, 20⟩, false), (⟨2687, 524288⟩, ⟨39, 10⟩, false), (⟨981, 131072⟩, ⟨77, 20⟩, false), (⟨10323, 1048576⟩, ⟨39, 10⟩, false)]), (⟨373, 32768⟩, [(⟨581, 131072⟩, ⟨39, 10⟩, false), (⟨6769, 1048576⟩, ⟨83, 20⟩, false), (⟨4445, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨1501, 524288⟩, [(⟨465, 262144⟩, ⟨73, 20⟩, false), (⟨2431, 1048576⟩, ⟨73, 20⟩, false), (⟨1501, 524288⟩, ⟨18, 5⟩, false), (⟨1711, 524288⟩, ⟨18, 5⟩, true)]), (⟨1055, 262144⟩, [(⟨615, 262144⟩, ⟨15, 4⟩, false), (⟨1055, 262144⟩, ⟨18, 5⟩, false), (⟨145, 32768⟩, ⟨73, 20⟩, true)]), (⟨5439, 1048576⟩, [(⟨765, 262144⟩, ⟨37, 10⟩, false), (⟨2125, 524288⟩, ⟨15, 4⟩, false), (⟨5439, 1048576⟩, ⟨73, 20⟩, false), (⟨5859, 1048576⟩, ⟨15, 4⟩, true)]), (⟨189, 32768⟩, [(⟨105, 32768⟩, ⟨37, 10⟩, false), (⟨189, 32768⟩, ⟨73, 20⟩, false), (⟨1617, 262144⟩, ⟨73, 20⟩, true)]), (⟨3329, 524288⟩, [(⟨915, 262144⟩, ⟨37, 10⟩, false), (⟨5159, 1048576⟩, ⟨15, 4⟩, false), (⟨1477, 262144⟩, ⟨77, 20⟩, false), (⟨3329, 524288⟩, ⟨37, 10⟩, false), (⟨3539, 524288⟩, ⟨37, 10⟩, true)]), (⟨1969, 262144⟩, [(⟨1065, 262144⟩, ⟨15, 4⟩, false), (⟨1517, 262144⟩, ⟨15, 4⟩, false), (⟨1969, 262144⟩, ⟨15, 4⟩, false), (⟨1037, 131072⟩, ⟨37, 10⟩, true)]), (⟨5157, 524288⟩, [(⟨2731, 524288⟩, ⟨73, 20⟩, false), (⟨493, 65536⟩, ⟨15, 4⟩, false), (⟨4247, 524288⟩, ⟨77, 20⟩, false), (⟨9101, 1048576⟩, ⟨15, 4⟩, false), (⟨5157, 524288⟩, ⟨77, 20⟩, false), (⟨5367, 524288⟩, ⟨79, 20⟩, false)]), (⟨797, 65536⟩, [(⟨1809, 524288⟩, ⟨79, 20⟩, false), (⟨3331, 524288⟩, ⟨77, 20⟩, false), (⟨9707, 1048576⟩, ⟨15, 4⟩, false), (⟨797, 65536⟩, ⟨15, 4⟩, false), (⟨3293, 262144⟩, ⟨39, 10⟩, false)]), (⟨15189, 1048576⟩, [(⟨7863, 1048576⟩, ⟨37, 10⟩, false), (⟨5763, 524288⟩, ⟨39, 10⟩, false), (⟨15189, 1048576⟩, ⟨37, 10⟩, false), (⟨15609, 1048576⟩, ⟨9, 2⟩, true)]), (⟨2051, 131072⟩, [(⟨529, 65536⟩, ⟨37, 10⟩, false), (⟨3109, 262144⟩, ⟨39, 10⟩, false), (⟨2051, 131072⟩, ⟨39, 10⟩, false), (⟨16811, 1048576⟩, ⟨29, 5⟩, true)]), (⟨8813, 524288⟩, [(⟨8047, 1048576⟩, ⟨15, 4⟩, false), (⟨2955, 262144⟩, ⟨4, 1⟩, false), (⟨1949, 131072⟩, ⟨81, 20⟩, false)]), (⟨627, 32768⟩, [(⟨7425, 1048576⟩, ⟨39, 10⟩, false), (⟨2725, 262144⟩, ⟨83, 20⟩, false), (⟨7187, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨1281, 262144⟩, [(⟨3011, 1048576⟩, ⟨73, 20⟩, false), (⟨1017, 262144⟩, ⟨73, 20⟩, false), (⟨1281, 262144⟩, ⟨18, 5⟩, false), (⟨5725, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1833, 262144⟩, [(⟨4103, 1048576⟩, ⟨15, 4⟩, false), (⟨1833, 262144⟩, ⟨18, 5⟩, false), (⟨7933, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2385, 262144⟩, [(⟨5195, 1048576⟩, ⟨37, 10⟩, false), (⟨921, 131072⟩, ⟨15, 4⟩, false), (⟨2385, 262144⟩, ⟨73, 20⟩, false), (⟨10141, 1048576⟩, ⟨15, 4⟩, true)]), (⟨13955, 1048576⟩, [(⟨3689, 524288⟩, ⟨73, 20⟩, false), (⟨5333, 524288⟩, ⟨73, 20⟩, false), (⟨13955, 1048576⟩, ⟨73, 20⟩, false), (⟨3639, 262144⟩, ⟨15, 4⟩, false)]), (⟨9185, 524288⟩, [(⟨4781, 524288⟩, ⟨73, 20⟩, false), (⟨6983, 524288⟩, ⟨77, 20⟩, false), (⟨15067, 1048576⟩, ⟨15, 4⟩, false), (⟨2021, 131072⟩, ⟨77, 20⟩, false), (⟨9185, 524288⟩, ⟨39, 10⟩, false), (⟨18971, 1048576⟩, ⟨4, 1⟩, false)]), (⟨10289, 524288⟩, [(⟨5327, 524288⟩, ⟨37, 10⟩, false), (⟨61, 4096⟩, ⟨77, 20⟩, false), (⟨10289, 524288⟩, ⟨77, 20⟩, false), (⟨21179, 1048576⟩, ⟨39, 10⟩, false)]), (⟨11393, 524288⟩, [(⟨5873, 524288⟩, ⟨73, 20⟩, false), (⟨8633, 524288⟩, ⟨79, 20⟩, false), (⟨10013, 524288⟩, ⟨79, 20⟩, false), (⟨11393, 524288⟩, ⟨77, 20⟩, false), (⟨23387, 1048576⟩, ⟨79, 20⟩, false)]), (⟨27201, 1048576⟩, [(⟨13929, 1048576⟩, ⟨37, 10⟩, false), (⟨20565, 1048576⟩, ⟨15, 4⟩, false), (⟨23883, 1048576⟩, ⟨77, 20⟩, false), (⟨27201, 1048576⟩, ⟨39, 10⟩, false), (⟨13901, 524288⟩, ⟨19, 4⟩, true)]), (⟨1769, 65536⟩, [(⟨945, 131072⟩, ⟨21, 5⟩, false), (⟨7237, 524288⟩, ⟨4, 1⟩, false), (⟨21389, 1048576⟩, ⟨39, 10⟩, false), (⟨1769, 65536⟩, ⟨79, 20⟩, false), (⟨28895, 1048576⟩, ⟨119, 20⟩, true)]), (⟨919, 32768⟩, [(⟨3553, 262144⟩, ⟨37, 10⟩, false), (⟨10501, 524288⟩, ⟨79, 20⟩, false), (⟨1737, 65536⟩, ⟨79, 20⟩, false)]), (⟨247, 8192⟩, [(⟨853, 65536⟩, ⟨15, 4⟩, false), (⟨2521, 131072⟩, ⟨4, 1⟩, false), (⟨417, 16384⟩, ⟨4, 1⟩, false)]), (⟨563, 16384⟩, [(⟨6263, 524288⟩, ⟨79, 20⟩, false), (⟨18503, 1048576⟩, ⟨83, 20⟩, false), (⟨765, 32768⟩, ⟨83, 20⟩, false)])],
  [],
  [],
  [],
]

-- Gp Bernstein [1/2,5/8]: ['2209/134000', '211/134000', '3407/1072000', '153251/2144000', '1810629/34304000']

-- Gp Bernstein [5/8,1]:   ['1810629/34304000', '337719/536000', '84501/33500', '28521/8375', '47271/33500']

def cert17_b2_ymax : QPair := ⟨567, 1024⟩

def cert17_b2_Gp : QPair := ⟨1213, 500⟩

def cert17_b2_pair1 : List (QPair × QPair × QPair) := [(⟨567, 8192⟩, ⟨1, 1⟩, ⟨26347, 65536⟩), (⟨1701, 16384⟩, ⟨32705, 32768⟩, ⟨29841, 65536⟩), (⟨3969, 32768⟩, ⟨16317, 16384⟩, ⟨7813, 16384⟩), (⟨567, 4096⟩, ⟨65181, 65536⟩, ⟨8127, 16384⟩), (⟨5103, 32768⟩, ⟨65085, 65536⟩, ⟨4205, 8192⟩), (⟨10773, 65536⟩, ⟨64979, 65536⟩, ⟨34167, 65536⟩), (⟨2835, 16384⟩, ⟨64923, 65536⟩, ⟨34671, 65536⟩), (⟨11907, 65536⟩, ⟨64865, 65536⟩, ⟨35153, 65536⟩), (⟨6237, 32768⟩, ⟨64805, 65536⟩, ⟨1113, 2048⟩), (⟨25515, 131072⟩, ⟨8093, 8192⟩, ⟨35, 64⟩), (⟨13041, 65536⟩, ⟨8089, 8192⟩, ⟨9015, 16384⟩), (⟨26649, 131072⟩, ⟨8085, 8192⟩, ⟨9069, 16384⟩), (⟨1701, 8192⟩, ⟨8081, 8192⟩, ⟨4561, 8192⟩), (⟨27783, 131072⟩, ⟨64615, 65536⟩, ⟨4587, 8192⟩), (⟨14175, 65536⟩, ⟨32291, 32768⟩, ⟨9225, 16384⟩), (⟨57267, 262144⟩, ⟨16137, 16384⟩, ⟨4625, 8192⟩), (⟨28917, 131072⟩, ⟨64531, 65536⟩, ⟨9275, 16384⟩), (⟨58401, 262144⟩, ⟨32257, 32768⟩, ⟨37199, 65536⟩), (⟨7371, 32768⟩, ⟨64497, 65536⟩, ⟨37297, 65536⟩), (⟨59535, 262144⟩, ⟨64479, 65536⟩, ⟨18697, 32768⟩), (⟨30051, 131072⟩, ⟨32231, 32768⟩, ⟨37491, 65536⟩), (⟨60669, 262144⟩, ⟨16111, 16384⟩, ⟨18793, 32768⟩), (⟨15309, 65536⟩, ⟨64427, 65536⟩, ⟨37681, 65536⟩), (⟨61803, 262144⟩, ⟨64409, 65536⟩, ⟨37775, 65536⟩), (⟨31185, 131072⟩, ⟨64391, 65536⟩, ⟨9467, 16384⟩), (⟨62937, 262144⟩, ⟨64373, 65536⟩, ⟨4745, 8192⟩), (⟨3969, 16384⟩, ⟨64355, 65536⟩, ⟨9513, 16384⟩), (⟨64071, 262144⟩, ⟨64337, 65536⟩, ⟨19071, 32768⟩), (⟨32319, 131072⟩, ⟨64319, 65536⟩, ⟨4779, 8192⟩), (⟨65205, 262144⟩, ⟨64301, 65536⟩, ⟨19161, 32768⟩), (⟨16443, 65536⟩, ⟨32141, 32768⟩, ⟨19205, 32768⟩), (⟨66339, 262144⟩, ⟨8033, 8192⟩, ⟨19249, 32768⟩), (⟨33453, 131072⟩, ⟨64245, 65536⟩, ⟨38585, 65536⟩), (⟨67473, 262144⟩, ⟨64227, 65536⟩, ⟨2417, 4096⟩), (⟨8505, 32768⟩, ⟨4013, 4096⟩, ⟨19379, 32768⟩), (⟨68607, 262144⟩, ⟨64189, 65536⟩, ⟨38843, 65536⟩), (⟨34587, 131072⟩, ⟨32085, 32768⟩, ⟨38927, 65536⟩), (⟨69741, 262144⟩, ⟨64151, 65536⟩, ⟨39011, 65536⟩), (⟨17577, 65536⟩, ⟨16033, 16384⟩, ⟨19547, 32768⟩), (⟨70875, 262144⟩, ⟨64113, 65536⟩, ⟨39177, 65536⟩), (⟨35721, 131072⟩, ⟨32047, 32768⟩, ⟨39259, 65536⟩), (⟨72009, 262144⟩, ⟨32037, 32768⟩, ⟨9835, 16384⟩), (⟨567, 2048⟩, ⟨64055, 65536⟩, ⟨39421, 65536⟩), (⟨73143, 262144⟩, ⟨64035, 65536⟩, ⟨39501, 65536⟩), (⟨36855, 131072⟩, ⟨64015, 65536⟩, ⟨9895, 16384⟩), (⟨74277, 262144⟩, ⟨15999, 16384⟩, ⟨39659, 65536⟩), (⟨18711, 65536⟩, ⟨7997, 8192⟩, ⟨19869, 32768⟩), (⟨75411, 262144⟩, ⟨15989, 16384⟩, ⟨39815, 65536⟩), (⟨37989, 131072⟩, ⟨999, 1024⟩, ⟨39893, 65536⟩), (⟨76545, 262144⟩, ⟨15979, 16384⟩, ⟨39969, 65536⟩), (⟨9639, 32768⟩, ⟨7987, 8192⟩, ⟨40045, 65536⟩), (⟨77679, 262144⟩, ⟨15969, 16384⟩, ⟨40121, 65536⟩), (⟨39123, 131072⟩, ⟨63855, 65536⟩, ⟨10049, 16384⟩), (⟨78813, 262144⟩, ⟨63835, 65536⟩, ⟨40271, 65536⟩), (⟨19845, 65536⟩, ⟨31907, 32768⟩, ⟨40345, 65536⟩), (⟨40257, 131072⟩, ⟨31897, 32768⟩, ⟨40491, 65536⟩), (⟨5103, 16384⟩, ⟨7969, 8192⟩, ⟨40635, 65536⟩), (⟨41391, 131072⟩, ⟨63711, 65536⟩, ⟨20389, 32768⟩), (⟨20979, 65536⟩, ⟨63669, 65536⟩, ⟨20459, 32768⟩), (⟨42525, 131072⟩, ⟨31813, 32768⟩, ⟨41057, 65536⟩), (⟨10773, 32768⟩, ⟨1987, 2048⟩, ⟨20597, 32768⟩), (⟨43659, 131072⟩, ⟨63541, 65536⟩, ⟨41329, 65536⟩), (⟨22113, 65536⟩, ⟨63497, 65536⟩, ⟨20731, 32768⟩), (⟨2835, 8192⟩, ⟨31727, 32768⟩, ⟨10431, 16384⟩), (⟨23247, 65536⟩, ⟨63365, 65536⟩, ⟨41979, 65536⟩), (⟨11907, 32768⟩, ⟨15819, 16384⟩, ⟨10557, 16384⟩), (⟨24381, 65536⟩, ⟨31593, 32768⟩, ⟨42471, 65536⟩), (⟨6237, 16384⟩, ⟨31547, 32768⟩, ⟨10677, 16384⟩), (⟨13041, 32768⟩, ⟨63001, 65536⟩, ⟨21583, 32768⟩), (⟨1701, 4096⟩, ⟨15703, 16384⟩, ⟨10901, 16384⟩), (⟨14175, 32768⟩, ⟨31309, 32768⟩, ⟨22011, 32768⟩), (⟨7371, 16384⟩, ⟨15605, 16384⟩, ⟨44423, 65536⟩), (⟨3969, 8192⟩, ⟨62217, 65536⟩, ⟨22589, 32768⟩), (⟨8505, 16384⟩, ⟨30899, 32768⟩, ⟨45875, 65536⟩), (⟨567, 1024⟩, ⟨61361, 65536⟩, ⟨23261, 32768⟩)]

def cert17_b2_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨567, 1024⟩, ⟨4119, 4096⟩, ⟨10999, 32768⟩), (⟨1, 16⟩, ⟨283, 512⟩, ⟨65573, 65536⟩, ⟨13721, 32768⟩), (⟨3, 32⟩, ⟨565, 1024⟩, ⟨32621, 32768⟩, ⟨31111, 65536⟩), (⟨1, 8⟩, ⟨281, 512⟩, ⟨64907, 65536⟩, ⟨16961, 32768⟩), (⟨5, 32⟩, ⟨559, 1024⟩, ⟨16143, 16384⟩, ⟨36209, 65536⟩), (⟨3, 16⟩, ⟨555, 1024⟩, ⟨32117, 32768⟩, ⟨38137, 65536⟩), (⟨7, 32⟩, ⟨275, 512⟩, ⟨63893, 65536⟩, ⟨19901, 32768⟩), (⟨1, 4⟩, ⟨545, 1024⟩, ⟨993, 1024⟩, ⟨2579, 4096⟩), (⟨9, 32⟩, ⟨135, 256⟩, ⟨15803, 16384⟩, ⟨10641, 16384⟩), (⟨19, 64⟩, ⟨267, 512⟩, ⟨62773, 65536⟩, ⟨10791, 16384⟩), (⟨5, 16⟩, ⟨531, 1024⟩, ⟨62605, 65536⟩, ⟨43733, 65536⟩), (⟨21, 64⟩, ⟨527, 1024⟩, ⟨31217, 32768⟩, ⟨44275, 65536⟩), (⟨11, 32⟩, ⟨131, 256⟩, ⟨62267, 65536⟩, ⟨5599, 8192⟩), (⟨23, 64⟩, ⟨521, 1024⟩, ⟨15525, 16384⟩, ⟨22643, 32768⟩), (⟨3, 8⟩, ⟨517, 1024⟩, ⟨30965, 32768⟩, ⟨22879, 32768⟩), (⟨25, 64⟩, ⟨257, 512⟩, ⟨15441, 16384⟩, ⟨46211, 65536⟩), (⟨13, 32⟩, ⟨511, 1024⟩, ⟨30799, 32768⟩, ⟨46617, 65536⟩), (⟨27, 64⟩, ⟨507, 1024⟩, ⟨61429, 65536⟩, ⟨23515, 32768⟩), (⟨7, 16⟩, ⟨63, 128⟩, ⟨61265, 65536⟩, ⟨11857, 16384⟩), (⟨29, 64⟩, ⟨125, 256⟩, ⟨61097, 65536⟩, ⟨47809, 65536⟩), (⟨15, 32⟩, ⟨497, 1024⟩, ⟨60933, 65536⟩, ⟨48177, 65536⟩), (⟨31, 64⟩, ⟨493, 1024⟩, ⟨60767, 65536⟩, ⟨48531, 65536⟩), (⟨1, 2⟩, ⟨489, 1024⟩, ⟨7575, 8192⟩, ⟨48871, 65536⟩), (⟨33, 64⟩, ⟨243, 512⟩, ⟨60439, 65536⟩, ⟨3075, 4096⟩), (⟨17, 32⟩, ⟨241, 512⟩, ⟨30137, 32768⟩, ⟨49517, 65536⟩), (⟨35, 64⟩, ⟨479, 1024⟩, ⟨30057, 32768⟩, ⟨1557, 2048⟩), (⟨9, 16⟩, ⟨475, 1024⟩, ⟨29975, 32768⟩, ⟨6265, 8192⟩), (⟨37, 64⟩, ⟨59, 128⟩, ⟨3737, 4096⟩, ⟨50407, 65536⟩), (⟨19, 32⟩, ⟨117, 256⟩, ⟨29815, 32768⟩, ⟨12671, 16384⟩), (⟨39, 64⟩, ⟨29, 64⟩, ⟨59469, 65536⟩, ⟨50951, 65536⟩), (⟨79, 128⟩, ⟨461, 1024⟩, ⟨7411, 8192⟩, ⟨51079, 65536⟩), (⟨5, 8⟩, ⟨459, 1024⟩, ⟨7401, 8192⟩, ⟨6401, 8192⟩), (⟨81, 128⟩, ⟨457, 1024⟩, ⟨59129, 65536⟩, ⟨25667, 32768⟩), (⟨41, 64⟩, ⟨455, 1024⟩, ⟨29525, 32768⟩, ⟨25729, 32768⟩), (⟨83, 128⟩, ⟨227, 512⟩, ⟨58975, 65536⟩, ⟨51583, 65536⟩), (⟨21, 32⟩, ⟨113, 256⟩, ⟨3681, 4096⟩, ⟨51703, 65536⟩), (⟨85, 128⟩, ⟨225, 512⟩, ⟨29409, 32768⟩, ⟨25911, 32768⟩), (⟨43, 64⟩, ⟨7, 16⟩, ⟨14685, 16384⟩, ⟨25969, 32768⟩), (⟨87, 128⟩, ⟨447, 1024⟩, ⟨29333, 32768⟩, ⟨6507, 8192⟩), (⟨11, 16⟩, ⟨445, 1024⟩, ⟨14647, 16384⟩, ⟨52169, 65536⟩), (⟨89, 128⟩, ⟨443, 1024⟩, ⟨29255, 32768⟩, ⟨52281, 65536⟩), (⟨45, 64⟩, ⟨441, 1024⟩, ⟨58433, 65536⟩, ⟨26195, 32768⟩), (⟨91, 128⟩, ⟨55, 128⟩, ⟨7295, 8192⟩, ⟨52501, 65536⟩), (⟨23, 32⟩, ⟨219, 512⟩, ⟨58283, 65536⟩, ⟨411, 512⟩), (⟨93, 128⟩, ⟨109, 256⟩, ⟨29103, 32768⟩, ⟨52713, 65536⟩), (⟨47, 64⟩, ⟨217, 512⟩, ⟨58129, 65536⟩, ⟨3301, 4096⟩), (⟨95, 128⟩, ⟨433, 1024⟩, ⟨58057, 65536⟩, ⟨52921, 65536⟩), (⟨3, 4⟩, ⟨431, 1024⟩, ⟨57981, 65536⟩, ⟨53021, 65536⟩), (⟨97, 128⟩, ⟨429, 1024⟩, ⟨57905, 65536⟩, ⟨53121, 65536⟩), (⟨49, 64⟩, ⟨107, 256⟩, ⟨57833, 65536⟩, ⟨53221, 65536⟩), (⟨99, 128⟩, ⟨213, 512⟩, ⟨28879, 32768⟩, ⟨53317, 65536⟩), (⟨25, 32⟩, ⟨53, 128⟩, ⟨28841, 32768⟩, ⟨13353, 16384⟩), (⟨101, 128⟩, ⟨423, 1024⟩, ⟨14403, 16384⟩, ⟨53509, 65536⟩), (⟨51, 64⟩, ⟨421, 1024⟩, ⟨57537, 65536⟩, ⟨53601, 65536⟩), (⟨103, 128⟩, ⟨419, 1024⟩, ⟨28731, 32768⟩, ⟨13423, 16384⟩), (⟨13, 16⟩, ⟨209, 512⟩, ⟨3587, 4096⟩, ⟨6723, 8192⟩), (⟨105, 128⟩, ⟨13, 32⟩, ⟨28659, 32768⟩, ⟨53873, 65536⟩), (⟨53, 64⟩, ⟨207, 512⟩, ⟨14311, 16384⟩, ⟨6745, 8192⟩), (⟨107, 128⟩, ⟨413, 1024⟩, ⟨28587, 32768⟩, ⟨54049, 65536⟩), (⟨27, 32⟩, ⟨411, 1024⟩, ⟨57101, 65536⟩, ⟨27067, 32768⟩), (⟨109, 128⟩, ⟨409, 1024⟩, ⟨57027, 65536⟩, ⟨27109, 32768⟩), (⟨55, 64⟩, ⟨51, 128⟩, ⟨28479, 32768⟩, ⟨54303, 65536⟩), (⟨111, 128⟩, ⟨203, 512⟩, ⟨28443, 32768⟩, ⟨54385, 65536⟩), (⟨7, 8⟩, ⟨405, 1024⟩, ⟨56817, 65536⟩, ⟨13617, 16384⟩), (⟨113, 128⟩, ⟨403, 1024⟩, ⟨56745, 65536⟩, ⟨54547, 65536⟩), (⟨57, 64⟩, ⟨401, 1024⟩, ⟨56673, 65536⟩, ⟨54625, 65536⟩), (⟨115, 128⟩, ⟨25, 64⟩, ⟨56605, 65536⟩, ⟨27353, 32768⟩), (⟨29, 32⟩, ⟨199, 512⟩, ⟨56533, 65536⟩, ⟨27391, 32768⟩), (⟨117, 128⟩, ⟨397, 1024⟩, ⟨28233, 32768⟩, ⟨54861, 65536⟩), (⟨59, 64⟩, ⟨395, 1024⟩, ⟨28197, 32768⟩, ⟨54935, 65536⟩), (⟨119, 128⟩, ⟨393, 1024⟩, ⟨56323, 65536⟩, ⟨1719, 2048⟩), (⟨15, 16⟩, ⟨49, 128⟩, ⟨56257, 65536⟩, ⟨55083, 65536⟩), (⟨121, 128⟩, ⟨195, 512⟩, ⟨28093, 32768⟩, ⟨27577, 32768⟩), (⟨61, 64⟩, ⟨389, 1024⟩, ⟨7015, 8192⟩, ⟨13807, 16384⟩), (⟨123, 128⟩, ⟨387, 1024⟩, ⟨28025, 32768⟩, ⟨55297, 65536⟩), (⟨31, 32⟩, ⟨193, 512⟩, ⟨3499, 4096⟩, ⟨27685, 32768⟩), (⟨125, 128⟩, ⟨3, 8⟩, ⟨27957, 32768⟩, ⟨55437, 65536⟩), (⟨63, 64⟩, ⟨383, 1024⟩, ⟨55849, 65536⟩, ⟨55507, 65536⟩), (⟨127, 128⟩, ⟨381, 1024⟩, ⟨55779, 65536⟩, ⟨55573, 65536⟩), (⟨1, 1⟩, ⟨95, 256⟩, ⟨27857, 32768⟩, ⟨27821, 32768⟩)]

/-! #### `cert17_b3` (`n = 17`, `S ≤ 173/250`, `M₄ = 289/250`, `Gp = 2453/1000`, gain `+4.0843` nats) -/

def cert17_b3_Bp : List QPair := [⟨1, 23409⟩, ⟨1, 5184⟩, ⟨1, 2025⟩, ⟨4, 3969⟩, ⟨25, 13689⟩, ⟨1, 324⟩, ⟨49, 9801⟩, ⟨16, 2025⟩, ⟨405, 32768⟩, ⟨1271, 65536⟩, ⟨2013, 65536⟩, ⟨3259, 65536⟩, ⟨5493, 65536⟩, ⟨49, 324⟩, ⟨25, 81⟩, ⟨64, 81⟩]
def cert17_b3_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨155, 262144⟩, [(⟨629, 1048576⟩, ⟨37, 10⟩, false)]), (⟨445, 524288⟩, [(⟨167, 262144⟩, ⟨73, 20⟩, false), (⟨779, 1048576⟩, ⟨37, 10⟩, false), (⟨417, 524288⟩, ⟨37, 10⟩, false), (⟨445, 524288⟩, ⟨18, 5⟩, false), (⟨899, 1048576⟩, ⟨18, 5⟩, true)]), (⟨145, 131072⟩, [(⟨399, 524288⟩, ⟨37, 10⟩, false), (⟨145, 131072⟩, ⟨73, 20⟩, false), (⟨1169, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1431, 1048576⟩, [(⟨29, 32768⟩, ⟨73, 20⟩, false), (⟨295, 262144⟩, ⟨18, 5⟩, false), (⟨1431, 1048576⟩, ⟨73, 20⟩, false), (⟨45, 32768⟩, ⟨15, 4⟩, true)]), (⟨783, 524288⟩, [(⟨497, 524288⟩, ⟨37, 10⟩, false), (⟨783, 524288⟩, ⟨73, 20⟩, false), (⟨1575, 1048576⟩, ⟨37, 10⟩, true)]), (⟨851, 524288⟩, [(⟨1059, 1048576⟩, ⟨15, 4⟩, false), (⟨345, 262144⟩, ⟨15, 4⟩, false), (⟨1541, 1048576⟩, ⟨15, 4⟩, false), (⟨851, 524288⟩, ⟨73, 20⟩, false), (⟨1711, 1048576⟩, ⟨73, 20⟩, true)]), (⟨493, 262144⟩, [(⟨399, 524288⟩, ⟨39, 10⟩, false), (⟨1189, 1048576⟩, ⟨37, 10⟩, false), (⟨395, 262144⟩, ⟨37, 10⟩, false), (⟨493, 262144⟩, ⟨15, 4⟩, false), (⟨1981, 1048576⟩, ⟨15, 4⟩, true)]), (⟨1121, 524288⟩, [(⟨1319, 1048576⟩, ⟨73, 20⟩, false), (⟨445, 262144⟩, ⟨15, 4⟩, false), (⟨2011, 1048576⟩, ⟨39, 10⟩, false), (⟨1063, 524288⟩, ⟨77, 20⟩, false), (⟨1121, 524288⟩, ⟨15, 4⟩, false), (⟨2251, 1048576⟩, ⟨15, 4⟩, false)]), (⟨157, 65536⟩, [(⟨1449, 1048576⟩, ⟨15, 4⟩, false), (⟨495, 262144⟩, ⟨39, 10⟩, false), (⟨157, 65536⟩, ⟨77, 20⟩, false), (⟨2521, 1048576⟩, ⟨81, 20⟩, false)]), (⟨1797, 524288⟩, [(⟨579, 524288⟩, ⟨15, 4⟩, false), (⟨985, 524288⟩, ⟨15, 4⟩, false), (⟨1391, 524288⟩, ⟨15, 4⟩, false), (⟨797, 262144⟩, ⟨15, 4⟩, false), (⟨1797, 524288⟩, ⟨37, 10⟩, false), (⟨3603, 1048576⟩, ⟨77, 20⟩, false)]), (⟨2067, 524288⟩, [(⟨319, 262144⟩, ⟨81, 20⟩, false), (⟨2225, 1048576⟩, ⟨39, 10⟩, false), (⟨1587, 524288⟩, ⟨77, 20⟩, false), (⟨1031, 262144⟩, ⟨39, 10⟩, false)]), (⟨4675, 1048576⟩, [(⟨973, 524288⟩, ⟨77, 20⟩, false), (⟨7, 2048⟩, ⟨37, 10⟩, false)])],
  [(⟨637, 524288⟩, [(⟨893, 1048576⟩, ⟨18, 5⟩, false), (⟨637, 524288⟩, ⟨18, 5⟩, false), (⟨335, 262144⟩, ⟨18, 5⟩, true)]), (⟨855, 524288⟩, [(⟨553, 524288⟩, ⟨73, 20⟩, false), (⟨855, 524288⟩, ⟨18, 5⟩, false), (⟨111, 65536⟩, ⟨37, 10⟩, true)]), (⟨1073, 524288⟩, [(⟨659, 524288⟩, ⟨37, 10⟩, false), (⟨433, 262144⟩, ⟨15, 4⟩, false), (⟨1073, 524288⟩, ⟨73, 20⟩, false), (⟨553, 262144⟩, ⟨37, 10⟩, true)]), (⟨591, 262144⟩, [(⟨89, 65536⟩, ⟨73, 20⟩, false), (⟨591, 262144⟩, ⟨73, 20⟩, false), (⟨1215, 524288⟩, ⟨37, 10⟩, true)]), (⟨1291, 524288⟩, [(⟨765, 524288⟩, ⟨37, 10⟩, false), (⟨257, 131072⟩, ⟨37, 10⟩, false), (⟨2319, 1048576⟩, ⟨77, 20⟩, false), (⟨1291, 524288⟩, ⟨73, 20⟩, false), (⟨331, 131072⟩, ⟨73, 20⟩, true)]), (⟨1509, 524288⟩, [(⟨871, 524288⟩, ⟨15, 4⟩, false), (⟨595, 262144⟩, ⟨15, 4⟩, false), (⟨1509, 524288⟩, ⟨37, 10⟩, false), (⟨771, 262144⟩, ⟨15, 4⟩, true)]), (⟨3889, 1048576⟩, [(⟨1083, 524288⟩, ⟨73, 20⟩, false), (⟨757, 262144⟩, ⟨15, 4⟩, false), (⟨1729, 524288⟩, ⟨15, 4⟩, false), (⟨3889, 1048576⟩, ⟨77, 20⟩, false), (⟨3955, 1048576⟩, ⟨39, 10⟩, false)]), (⟨595, 131072⟩, [(⟨47, 32768⟩, ⟨79, 20⟩, false), (⟨2589, 1048576⟩, ⟨15, 4⟩, false), (⟨1837, 524288⟩, ⟨15, 4⟩, false), (⟨595, 131072⟩, ⟨77, 20⟩, false), (⟨2413, 524288⟩, ⟨39, 10⟩, false)]), (⟨11, 2048⟩, [(⟨3013, 1048576⟩, ⟨73, 20⟩, false), (⟨2161, 524288⟩, ⟨79, 20⟩, false), (⟨11, 2048⟩, ⟨15, 4⟩, false), (⟨2849, 524288⟩, ⟨87, 20⟩, true)]), (⟨813, 131072⟩, [(⟨1883, 1048576⟩, ⟨81, 20⟩, false), (⟨3395, 1048576⟩, ⟨39, 10⟩, false), (⟨4907, 1048576⟩, ⟨77, 20⟩, false), (⟨6419, 1048576⟩, ⟨39, 10⟩, false)]), (⟨461, 65536⟩, [(⟨737, 262144⟩, ⟨39, 10⟩, false), (⟨5547, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨947, 524288⟩, [(⟨623, 524288⟩, ⟨18, 5⟩, false), (⟨785, 524288⟩, ⟨18, 5⟩, false), (⟨947, 524288⟩, ⟨18, 5⟩, false), (⟨2039, 1048576⟩, ⟨18, 5⟩, true)]), (⟨2607, 1048576⟩, [(⟨399, 262144⟩, ⟨18, 5⟩, false), (⟨2607, 1048576⟩, ⟨18, 5⟩, false), (⟨43, 16384⟩, ⟨37, 10⟩, true)]), (⟨415, 131072⟩, [(⟨243, 131072⟩, ⟨37, 10⟩, false), (⟨329, 131072⟩, ⟨37, 10⟩, false), (⟨415, 131072⟩, ⟨18, 5⟩, false), (⟨3465, 1048576⟩, ⟨37, 10⟩, true)]), (⟨919, 262144⟩, [(⟨2119, 1048576⟩, ⟨73, 20⟩, false), (⟨919, 262144⟩, ⟨73, 20⟩, false), (⟨3821, 1048576⟩, ⟨37, 10⟩, true)]), (⟨63, 16384⟩, [(⟨1147, 524288⟩, ⟨37, 10⟩, false), (⟨3163, 1048576⟩, ⟨37, 10⟩, false), (⟨1799, 524288⟩, ⟨77, 20⟩, false), (⟨3815, 1048576⟩, ⟨15, 4⟩, false), (⟨63, 16384⟩, ⟨37, 10⟩, false), (⟨4177, 1048576⟩, ⟨73, 20⟩, true)]), (⟨4745, 1048576⟩, [(⟨2643, 1048576⟩, ⟨37, 10⟩, false), (⟨1847, 524288⟩, ⟨15, 4⟩, false), (⟨4745, 1048576⟩, ⟨37, 10⟩, false), (⟨2445, 524288⟩, ⟨15, 4⟩, true)]), (⟨3085, 524288⟩, [(⟨1671, 524288⟩, ⟨18, 5⟩, false), (⟨1189, 262144⟩, ⟨15, 4⟩, false), (⟨2555, 524288⟩, ⟨77, 20⟩, false), (⟨5463, 1048576⟩, ⟨15, 4⟩, false), (⟨3085, 524288⟩, ⟨77, 20⟩, false), (⟨6315, 1048576⟩, ⟨79, 20⟩, false)]), (⟨1899, 262144⟩, [(⟨1131, 524288⟩, ⟨79, 20⟩, false), (⟨505, 131072⟩, ⟨15, 4⟩, false), (⟨2909, 524288⟩, ⟨15, 4⟩, false), (⟨1899, 262144⟩, ⟨15, 4⟩, false), (⟨7741, 1048576⟩, ⟨39, 10⟩, false)]), (⟨9021, 1048576⟩, [(⟨2369, 524288⟩, ⟨73, 20⟩, false), (⟨215, 32768⟩, ⟨39, 10⟩, false), (⟨9021, 1048576⟩, ⟨37, 10⟩, false), (⟨4583, 524288⟩, ⟨89, 20⟩, true)]), (⟨5223, 524288⟩, [(⟨1439, 524288⟩, ⟨81, 20⟩, false), (⟨333, 65536⟩, ⟨39, 10⟩, false), (⟨3889, 524288⟩, ⟨77, 20⟩, false), (⟨10227, 1048576⟩, ⟨39, 10⟩, false)]), (⟨371, 32768⟩, [(⟨4603, 1048576⟩, ⟨39, 10⟩, false), (⟨3351, 524288⟩, ⟨83, 20⟩, false), (⟨4401, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨1493, 524288⟩, [(⟨463, 262144⟩, ⟨73, 20⟩, false), (⟨2419, 1048576⟩, ⟨73, 20⟩, false), (⟨1493, 524288⟩, ⟨18, 5⟩, false), (⟨801, 262144⟩, ⟨18, 5⟩, true)]), (⟨1049, 262144⟩, [(⟨153, 65536⟩, ⟨37, 10⟩, false), (⟨1049, 262144⟩, ⟨18, 5⟩, false), (⟨2207, 524288⟩, ⟨37, 10⟩, true)]), (⟨5407, 1048576⟩, [(⟨761, 262144⟩, ⟨37, 10⟩, false), (⟨2113, 524288⟩, ⟨37, 10⟩, false), (⟨5407, 1048576⟩, ⟨73, 20⟩, false), (⟨5625, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1503, 262144⟩, [(⟨1671, 524288⟩, ⟨37, 10⟩, false), (⟨1503, 262144⟩, ⟨73, 20⟩, false), (⟨3115, 524288⟩, ⟨37, 10⟩, true)]), (⟨3309, 524288⟩, [(⟨455, 131072⟩, ⟨37, 10⟩, false), (⟨5129, 1048576⟩, ⟨37, 10⟩, false), (⟨2937, 524288⟩, ⟨77, 20⟩, false), (⟨3309, 524288⟩, ⟨73, 20⟩, false), (⟨1709, 262144⟩, ⟨37, 10⟩, true)]), (⟨1957, 262144⟩, [(⟨4237, 1048576⟩, ⟨37, 10⟩, false), (⟨377, 65536⟩, ⟨15, 4⟩, false), (⟨1957, 262144⟩, ⟨15, 4⟩, false), (⟨4023, 524288⟩, ⟨15, 4⟩, true)]), (⟨5125, 524288⟩, [(⟨2715, 524288⟩, ⟨73, 20⟩, false), (⟨245, 32768⟩, ⟨15, 4⟩, false), (⟨4221, 524288⟩, ⟨77, 20⟩, false), (⟨9045, 1048576⟩, ⟨15, 4⟩, false), (⟨5125, 524288⟩, ⟨77, 20⟩, false), (⟨2617, 262144⟩, ⟨79, 20⟩, false)]), (⟨99, 8192⟩, [(⟨1799, 524288⟩, ⟨79, 20⟩, false), (⟨6623, 1048576⟩, ⟨77, 20⟩, false), (⟨603, 65536⟩, ⟨15, 4⟩, false), (⟨1395, 131072⟩, ⟨4, 1⟩, false), (⟨99, 8192⟩, ⟨77, 20⟩, false), (⟨6445, 524288⟩, ⟨39, 10⟩, false)]), (⟨15093, 1048576⟩, [(⟨977, 131072⟩, ⟨37, 10⟩, false), (⟨5727, 524288⟩, ⟨39, 10⟩, false), (⟨15093, 1048576⟩, ⟨37, 10⟩, false), (⟨15311, 1048576⟩, ⟨9, 2⟩, true)]), (⟨1019, 65536⟩, [(⟨2103, 262144⟩, ⟨73, 20⟩, false), (⟨6179, 524288⟩, ⟨39, 10⟩, false), (⟨1019, 65536⟩, ⟨39, 10⟩, false), (⟨8261, 524288⟩, ⟨29, 5⟩, true)]), (⟨8757, 524288⟩, [(⟨2001, 262144⟩, ⟨15, 4⟩, false), (⟨5877, 524288⟩, ⟨4, 1⟩, false), (⟨969, 65536⟩, ⟨81, 20⟩, false)]), (⟨623, 32768⟩, [(⟨923, 131072⟩, ⟨39, 10⟩, false), (⟨10839, 1048576⟩, ⟨83, 20⟩, false), (⟨7147, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨159, 32768⟩, [(⟨2993, 1048576⟩, ⟨73, 20⟩, false), (⟨505, 131072⟩, ⟨73, 20⟩, false), (⟨159, 32768⟩, ⟨18, 5⟩, false), (⟨5315, 1048576⟩, ⟨18, 5⟩, true)]), (⟨3639, 524288⟩, [(⟨1019, 262144⟩, ⟨15, 4⟩, false), (⟨3639, 524288⟩, ⟨18, 5⟩, false), (⟨7505, 1048576⟩, ⟨15, 4⟩, true)]), (⟨2367, 262144⟩, [(⟨5159, 1048576⟩, ⟨37, 10⟩, false), (⟨3657, 524288⟩, ⟨15, 4⟩, false), (⟨2367, 262144⟩, ⟨73, 20⟩, false), (⟨9695, 1048576⟩, ⟨15, 4⟩, true)]), (⟨13847, 1048576⟩, [(⟨7325, 1048576⟩, ⟨73, 20⟩, false), (⟨5293, 524288⟩, ⟨73, 20⟩, false), (⟨13847, 1048576⟩, ⟨73, 20⟩, false), (⟨7037, 524288⟩, ⟨73, 20⟩, true)]), (⟨9113, 524288⟩, [(⟨4745, 524288⟩, ⟨73, 20⟩, false), (⟨6929, 524288⟩, ⟨77, 20⟩, false), (⟨7475, 524288⟩, ⟨15, 4⟩, false), (⟨8021, 524288⟩, ⟨77, 20⟩, false), (⟨9113, 524288⟩, ⟨39, 10⟩, false), (⟨18453, 1048576⟩, ⟨81, 20⟩, false)]), (⟨319, 16384⟩, [(⟨5287, 524288⟩, ⟨37, 10⟩, false), (⟨15495, 1048576⟩, ⟨15, 4⟩, false), (⟨319, 16384⟩, ⟨77, 20⟩, false), (⟨20643, 1048576⟩, ⟨79, 20⟩, false)]), (⟨11303, 524288⟩, [(⟨1457, 131072⟩, ⟨73, 20⟩, false), (⟨17131, 1048576⟩, ⟨39, 10⟩, false), (⟨4967, 262144⟩, ⟨79, 20⟩, false), (⟨11303, 524288⟩, ⟨77, 20⟩, false), (⟨22833, 1048576⟩, ⟨79, 20⟩, false)]), (⟨26985, 1048576⟩, [(⟨6911, 524288⟩, ⟨37, 10⟩, false), (⟨5101, 262144⟩, ⟨15, 4⟩, false), (⟨11847, 524288⟩, ⟨77, 20⟩, false), (⟨26985, 1048576⟩, ⟨77, 20⟩, false), (⟨6803, 262144⟩, ⟨93, 20⟩, true)]), (⟨1755, 65536⟩, [(⟨3753, 524288⟩, ⟨21, 5⟩, false), (⟨3591, 262144⟩, ⟨79, 20⟩, false), (⟨10611, 524288⟩, ⟨39, 10⟩, false), (⟨1755, 65536⟩, ⟨79, 20⟩, false), (⟨28307, 1048576⟩, ⟨119, 20⟩, true)]), (⟨14587, 524288⟩, [(⟨7059, 524288⟩, ⟨37, 10⟩, false), (⟨20859, 1048576⟩, ⟨39, 10⟩, false), (⟨1725, 65536⟩, ⟨79, 20⟩, false)]), (⟨7841, 262144⟩, [(⟨13559, 1048576⟩, ⟨15, 4⟩, false), (⟨313, 16384⟩, ⟨4, 1⟩, false), (⟨13253, 524288⟩, ⟨4, 1⟩, false)]), (⟨1117, 32768⟩, [(⟨6221, 524288⟩, ⟨39, 10⟩, false), (⟨18379, 1048576⟩, ⟨83, 20⟩, false), (⟨6079, 262144⟩, ⟨81, 20⟩, false)])],
  [],
  [],
  [],
]

-- Gp Bernstein [1/2,5/8]: ['7863/346000', '5077/346000', '8799/2768000', '316357/5536000', '4014053/88576000']

-- Gp Bernstein [5/8,1]:   ['4014053/88576000', '1532491/2768000', '1606731/692000', '138619/43250', '232369/173000']

def cert17_b3_ymax : QPair := ⟨19, 32⟩

def cert17_b3_Gp : QPair := ⟨2453, 1000⟩

def cert17_b3_pair1 : List (QPair × QPair × QPair) := [(⟨19, 256⟩, ⟨1, 1⟩, ⟨27127, 65536⟩), (⟨57, 512⟩, ⟨32697, 32768⟩, ⟨30703, 65536⟩), (⟨19, 128⟩, ⟨32617, 32768⟩, ⟨33425, 65536⟩), (⟨171, 1024⟩, ⟨65029, 65536⟩, ⟨17289, 32768⟩), (⟨361, 2048⟩, ⟨4057, 4096⟩, ⟨17557, 32768⟩), (⟨95, 512⟩, ⟨64849, 65536⟩, ⟨17813, 32768⟩), (⟨399, 2048⟩, ⟨64785, 65536⟩, ⟨9029, 16384⟩), (⟨209, 1024⟩, ⟨64719, 65536⟩, ⟨18293, 32768⟩), (⟨437, 2048⟩, ⟨32325, 32768⟩, ⟨18519, 32768⟩), (⟨893, 4096⟩, ⟨16145, 16384⟩, ⟨37257, 65536⟩), (⟨57, 256⟩, ⟨2017, 2048⟩, ⟨37471, 65536⟩), (⟨931, 4096⟩, ⟨64507, 65536⟩, ⟨18841, 32768⟩), (⟨475, 2048⟩, ⟨32235, 32768⟩, ⟨37889, 65536⟩), (⟨969, 4096⟩, ⟨64433, 65536⟩, ⟨9523, 16384⟩), (⟨247, 1024⟩, ⟨64395, 65536⟩, ⟨9573, 16384⟩), (⟨1007, 4096⟩, ⟨64357, 65536⟩, ⟨4811, 8192⟩), (⟨513, 2048⟩, ⟨32159, 32768⟩, ⟨38681, 65536⟩), (⟨1045, 4096⟩, ⟨64279, 65536⟩, ⟨19435, 32768⟩), (⟨133, 512⟩, ⟨4015, 4096⟩, ⟨2441, 4096⟩), (⟨1083, 4096⟩, ⟨8025, 8192⟩, ⟨39239, 65536⟩), (⟨2185, 8192⟩, ⟨2005, 2048⟩, ⟨39329, 65536⟩), (⟨551, 2048⟩, ⟨64139, 65536⟩, ⟨39419, 65536⟩), (⟨2223, 8192⟩, ⟨64119, 65536⟩, ⟨9877, 16384⟩), (⟨1121, 4096⟩, ⟨32049, 32768⟩, ⟨9899, 16384⟩), (⟨2261, 8192⟩, ⟨32039, 32768⟩, ⟨39683, 65536⟩), (⟨285, 1024⟩, ⟨64057, 65536⟩, ⟨19885, 32768⟩), (⟨2299, 8192⟩, ⟨16009, 16384⟩, ⟨2491, 4096⟩), (⟨1159, 4096⟩, ⟨64015, 65536⟩, ⟨19971, 32768⟩), (⟨589, 2048⟩, ⟨31997, 32768⟩, ⟨40111, 65536⟩), (⟨1197, 4096⟩, ⟨3997, 4096⟩, ⟨40277, 65536⟩), (⟨19, 64⟩, ⟨63909, 65536⟩, ⟨5055, 8192⟩), (⟨1235, 4096⟩, ⟨31933, 32768⟩, ⟨20301, 32768⟩), (⟨627, 2048⟩, ⟨63823, 65536⟩, ⟨5095, 8192⟩), (⟨1273, 4096⟩, ⟨63779, 65536⟩, ⟨40917, 65536⟩), (⟨323, 1024⟩, ⟨63735, 65536⟩, ⟨41071, 65536⟩), (⟨1311, 4096⟩, ⟨31845, 32768⟩, ⟨41223, 65536⟩), (⟨665, 2048⟩, ⟨63645, 65536⟩, ⟨41373, 65536⟩), (⟨1349, 4096⟩, ⟨3975, 4096⟩, ⟨2595, 4096⟩), (⟨171, 512⟩, ⟨31777, 32768⟩, ⟨20833, 32768⟩), (⟨1387, 4096⟩, ⟨15877, 16384⟩, ⟨20905, 32768⟩), (⟨703, 2048⟩, ⟨31731, 32768⟩, ⟨41951, 65536⟩), (⟨361, 1024⟩, ⟨63415, 65536⟩, ⟨42229, 65536⟩), (⟨741, 2048⟩, ⟨63321, 65536⟩, ⟨42499, 65536⟩), (⟨95, 256⟩, ⟨63225, 65536⟩, ⟨21381, 32768⟩), (⟨779, 2048⟩, ⟨7891, 8192⟩, ⟨43019, 65536⟩), (⟨399, 1024⟩, ⟨31515, 32768⟩, ⟨43269, 65536⟩), (⟨209, 512⟩, ⟨31465, 32768⟩, ⟨5469, 8192⟩), (⟨437, 1024⟩, ⟨62727, 65536⟩, ⟨44211, 65536⟩), (⟨57, 128⟩, ⟨62519, 65536⟩, ⟨22325, 32768⟩), (⟨247, 512⟩, ⟨31153, 32768⟩, ⟨1421, 2048⟩), (⟨133, 256⟩, ⟨61865, 65536⟩, ⟨23113, 32768⟩), (⟨19, 32⟩, ⟨15351, 16384⟩, ⟨2973, 4096⟩)]

def cert17_b3_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨19, 32⟩, ⟨65929, 65536⟩, ⟨22019, 65536⟩), (⟨1, 16⟩, ⟨19, 32⟩, ⟨32811, 32768⟩, ⟨27467, 65536⟩), (⟨3, 32⟩, ⟨303, 512⟩, ⟨32655, 32768⟩, ⟨7785, 16384⟩), (⟨1, 8⟩, ⟨603, 1024⟩, ⟨2031, 2048⟩, ⟨33953, 65536⟩), (⟨5, 32⟩, ⟨75, 128⟩, ⟨2021, 2048⟩, ⟨18121, 32768⟩), (⟨3, 16⟩, ⟨595, 1024⟩, ⟨8043, 8192⟩, ⟨9543, 16384⟩), (⟨7, 32⟩, ⟨295, 512⟩, ⟨32007, 32768⟩, ⟨39839, 65536⟩), (⟨1, 4⟩, ⟨585, 1024⟩, ⟨63683, 65536⟩, ⟨20651, 32768⟩), (⟨17, 64⟩, ⟨579, 1024⟩, ⟨7905, 8192⟩, ⟨41971, 65536⟩), (⟨9, 32⟩, ⟨9, 16⟩, ⟨15769, 16384⟩, ⟨10651, 16384⟩), (⟨19, 64⟩, ⟨573, 1024⟩, ⟨983, 1024⟩, ⟨43203, 65536⟩), (⟨5, 16⟩, ⟨569, 1024⟩, ⟨7843, 8192⟩, ⟨43773, 65536⟩), (⟨21, 64⟩, ⟨283, 512⟩, ⟨15645, 16384⟩, ⟨11079, 16384⟩), (⟨11, 32⟩, ⟨281, 512⟩, ⟨15603, 16384⟩, ⟨44833, 65536⟩), (⟨23, 64⟩, ⟨559, 1024⟩, ⟨7781, 8192⟩, ⟨2833, 4096⟩), (⟨3, 8⟩, ⟨555, 1024⟩, ⟨485, 512⟩, ⟨5725, 8192⟩), (⟨25, 64⟩, ⟨69, 128⟩, ⟨15479, 16384⟩, ⟨46253, 65536⟩), (⟨13, 32⟩, ⟨137, 256⟩, ⟨61749, 65536⟩, ⟨1459, 2048⟩), (⟨27, 64⟩, ⟨17, 32⟩, ⟨30791, 32768⟩, ⟨47105, 65536⟩), (⟨7, 16⟩, ⟨541, 1024⟩, ⟨61419, 65536⟩, ⟨23753, 32768⟩), (⟨29, 64⟩, ⟨537, 1024⟩, ⟨15313, 16384⟩, ⟨11973, 16384⟩), (⟨15, 32⟩, ⟨533, 1024⟩, ⟨30543, 32768⟩, ⟨6033, 8192⟩), (⟨61, 128⟩, ⟨529, 1024⟩, ⟨7611, 8192⟩, ⟨48445, 65536⟩), (⟨31, 64⟩, ⟨527, 1024⟩, ⟨30403, 32768⟩, ⟨48623, 65536⟩), (⟨63, 128⟩, ⟨525, 1024⟩, ⟨15181, 16384⟩, ⟨48797, 65536⟩), (⟨1, 2⟩, ⟨523, 1024⟩, ⟨30321, 32768⟩, ⟨48969, 65536⟩), (⟨65, 128⟩, ⟨521, 1024⟩, ⟨3785, 4096⟩, ⟨49137, 65536⟩), (⟨33, 64⟩, ⟨65, 128⟩, ⟨60483, 65536⟩, ⟨49303, 65536⟩), (⟨67, 128⟩, ⟨259, 512⟩, ⟨30201, 32768⟩, ⟨24733, 32768⟩), (⟨17, 32⟩, ⟨129, 256⟩, ⟨1885, 2048⟩, ⟨24813, 32768⟩), (⟨69, 128⟩, ⟨257, 512⟩, ⟨60239, 65536⟩, ⟨6223, 8192⟩), (⟨35, 64⟩, ⟨1, 2⟩, ⟨30079, 32768⟩, ⟨12475, 16384⟩), (⟨71, 128⟩, ⟨255, 512⟩, ⟨30039, 32768⟩, ⟨25025, 32768⟩), (⟨9, 16⟩, ⟨127, 256⟩, ⟨59997, 65536⟩, ⟨25099, 32768⟩), (⟨73, 128⟩, ⟨253, 512⟩, ⟨59917, 65536⟩, ⟨50343, 65536⟩), (⟨37, 64⟩, ⟨63, 128⟩, ⟨14959, 16384⟩, ⟨25243, 32768⟩), (⟨75, 128⟩, ⟨251, 512⟩, ⟨14939, 16384⟩, ⟨50627, 65536⟩), (⟨19, 32⟩, ⟨125, 256⟩, ⟨14919, 16384⟩, ⟨50765, 65536⟩), (⟨77, 128⟩, ⟨249, 512⟩, ⟨14899, 16384⟩, ⟨50901, 65536⟩), (⟨39, 64⟩, ⟨497, 1024⟩, ⟨59521, 65536⟩, ⟨12759, 16384⟩), (⟨79, 128⟩, ⟨495, 1024⟩, ⟨59441, 65536⟩, ⟨1599, 2048⟩), (⟨5, 8⟩, ⟨493, 1024⟩, ⟨29681, 32768⟩, ⟨25649, 32768⟩), (⟨81, 128⟩, ⟨491, 1024⟩, ⟨59283, 65536⟩, ⟨51425, 65536⟩), (⟨41, 64⟩, ⟨489, 1024⟩, ⟨14801, 16384⟩, ⟨51551, 65536⟩), (⟨83, 128⟩, ⟨487, 1024⟩, ⟨29563, 32768⟩, ⟨51675, 65536⟩), (⟨21, 32⟩, ⟨485, 1024⟩, ⟨59047, 65536⟩, ⟨12949, 16384⟩), (⟨85, 128⟩, ⟨483, 1024⟩, ⟨58969, 65536⟩, ⟨12979, 16384⟩), (⟨43, 64⟩, ⟨481, 1024⟩, ⟨58891, 65536⟩, ⟨26017, 32768⟩), (⟨173, 256⟩, ⟨479, 1024⟩, ⟨29401, 32768⟩, ⟨52091, 65536⟩), (⟨87, 128⟩, ⟨479, 1024⟩, ⟨58767, 65536⟩, ⟨52151, 65536⟩), (⟨175, 256⟩, ⟨239, 512⟩, ⟨7341, 8192⟩, ⟨3263, 4096⟩), (⟨11, 16⟩, ⟨477, 1024⟩, ⟨29345, 32768⟩, ⟨52265, 65536⟩), (⟨177, 256⟩, ⟨119, 256⟩, ⟨58651, 65536⟩, ⟨26161, 32768⟩), (⟨89, 128⟩, ⟨475, 1024⟩, ⟨14653, 16384⟩, ⟨26189, 32768⟩), (⟨179, 256⟩, ⟨237, 512⟩, ⟨29287, 32768⟩, ⟨26217, 32768⟩), (⟨45, 64⟩, ⟨473, 1024⟩, ⟨58535, 65536⟩, ⟨52489, 65536⟩), (⟨181, 256⟩, ⟨59, 128⟩, ⟨58497, 65536⟩, ⟨821, 1024⟩), (⟨91, 128⟩, ⟨471, 1024⟩, ⟨29229, 32768⟩, ⟨52599, 65536⟩), (⟨183, 256⟩, ⟨235, 512⟩, ⟨14605, 16384⟩, ⟨52653, 65536⟩), (⟨23, 32⟩, ⟨469, 1024⟩, ⟨29191, 32768⟩, ⟨52707, 65536⟩), (⟨185, 256⟩, ⟨117, 256⟩, ⟨58343, 65536⟩, ⟨6595, 8192⟩), (⟨93, 128⟩, ⟨467, 1024⟩, ⟨58305, 65536⟩, ⟨52813, 65536⟩), (⟨187, 256⟩, ⟨233, 512⟩, ⟨58267, 65536⟩, ⟨26433, 32768⟩), (⟨47, 64⟩, ⟨233, 512⟩, ⟨58233, 65536⟩, ⟨6615, 8192⟩), (⟨189, 256⟩, ⟨465, 1024⟩, ⟨58195, 65536⟩, ⟨13243, 16384⟩), (⟨95, 128⟩, ⟨29, 64⟩, ⟨58157, 65536⟩, ⟨53023, 65536⟩), (⟨191, 256⟩, ⟨463, 1024⟩, ⟨58119, 65536⟩, ⟨26537, 32768⟩), (⟨3, 4⟩, ⟨231, 512⟩, ⟨58081, 65536⟩, ⟨53125, 65536⟩), (⟨193, 256⟩, ⟨461, 1024⟩, ⟨58043, 65536⟩, ⟨6647, 8192⟩), (⟨97, 128⟩, ⟨115, 256⟩, ⟨29003, 32768⟩, ⟨26613, 32768⟩), (⟨195, 256⟩, ⟨459, 1024⟩, ⟨3623, 4096⟩, ⟨53275, 65536⟩), (⟨49, 64⟩, ⟨229, 512⟩, ⟨28965, 32768⟩, ⟨13331, 16384⟩), (⟨197, 256⟩, ⟨457, 1024⟩, ⟨14473, 16384⟩, ⟨53373, 65536⟩), (⟨99, 128⟩, ⟨57, 128⟩, ⟨57855, 65536⟩, ⟨26711, 32768⟩), (⟨199, 256⟩, ⟨455, 1024⟩, ⟨57817, 65536⟩, ⟨26735, 32768⟩), (⟨25, 32⟩, ⟨455, 1024⟩, ⟨7223, 8192⟩, ⟨3345, 4096⟩), (⟨201, 256⟩, ⟨227, 512⟩, ⟨28873, 32768⟩, ⟨837, 1024⟩), (⟨101, 128⟩, ⟨453, 1024⟩, ⟨57709, 65536⟩, ⟨53615, 65536⟩), (⟨203, 256⟩, ⟨113, 256⟩, ⟨7209, 8192⟩, ⟨26831, 32768⟩), (⟨51, 64⟩, ⟨451, 1024⟩, ⟨57635, 65536⟩, ⟨53709, 65536⟩), (⟨205, 256⟩, ⟨225, 512⟩, ⟨57597, 65536⟩, ⟨53755, 65536⟩), (⟨103, 128⟩, ⟨449, 1024⟩, ⟨7195, 8192⟩, ⟨53801, 65536⟩), (⟨207, 256⟩, ⟨7, 16⟩, ⟨57523, 65536⟩, ⟨53847, 65536⟩), (⟨13, 16⟩, ⟨447, 1024⟩, ⟨28743, 32768⟩, ⟨13473, 16384⟩), (⟨417, 512⟩, ⟨447, 1024⟩, ⟨57449, 65536⟩, ⟨13479, 16384⟩), (⟨209, 256⟩, ⟨223, 512⟩, ⟨14357, 16384⟩, ⟨53937, 65536⟩), (⟨419, 512⟩, ⟨223, 512⟩, ⟨14353, 16384⟩, ⟨6745, 8192⟩), (⟨105, 128⟩, ⟨445, 1024⟩, ⟨3587, 4096⟩, ⟨53981, 65536⟩), (⟨421, 512⟩, ⟨445, 1024⟩, ⟨57375, 65536⟩, ⟨54005, 65536⟩), (⟨211, 256⟩, ⟨111, 256⟩, ⟨57355, 65536⟩, ⟨27013, 32768⟩), (⟨423, 512⟩, ⟨111, 256⟩, ⟨28669, 32768⟩, ⟨54049, 65536⟩), (⟨53, 64⟩, ⟨443, 1024⟩, ⟨28659, 32768⟩, ⟨27035, 32768⟩), (⟨425, 512⟩, ⟨443, 1024⟩, ⟨28651, 32768⟩, ⟨54093, 65536⟩), (⟨213, 256⟩, ⟨443, 1024⟩, ⟨57285, 65536⟩, ⟨13529, 16384⟩), (⟨427, 512⟩, ⟨221, 512⟩, ⟨57265, 65536⟩, ⟨54137, 65536⟩), (⟨107, 128⟩, ⟨221, 512⟩, ⟨57249, 65536⟩, ⟨3385, 4096⟩), (⟨429, 512⟩, ⟨441, 1024⟩, ⟨14307, 16384⟩, ⟨13545, 16384⟩), (⟨215, 256⟩, ⟨441, 1024⟩, ⟨14303, 16384⟩, ⟨54203, 65536⟩), (⟨431, 512⟩, ⟨55, 128⟩, ⟨7149, 8192⟩, ⟨54223, 65536⟩), (⟨27, 32⟩, ⟨55, 128⟩, ⟨57175, 65536⟩, ⟨27123, 32768⟩), (⟨433, 512⟩, ⟨55, 128⟩, ⟨57159, 65536⟩, ⟨13567, 16384⟩), (⟨217, 256⟩, ⟨439, 1024⟩, ⟨57139, 65536⟩, ⟨3393, 4096⟩), (⟨435, 512⟩, ⟨439, 1024⟩, ⟨57123, 65536⟩, ⟨54311, 65536⟩), (⟨109, 128⟩, ⟨219, 512⟩, ⟨28551, 32768⟩, ⟨54331, 65536⟩), (⟨437, 512⟩, ⟨219, 512⟩, ⟨28543, 32768⟩, ⟨54353, 65536⟩), (⟨219, 256⟩, ⟨437, 1024⟩, ⟨28533, 32768⟩, ⟨54373, 65536⟩), (⟨439, 512⟩, ⟨437, 1024⟩, ⟨28525, 32768⟩, ⟨54395, 65536⟩), (⟨55, 64⟩, ⟨109, 256⟩, ⟨28515, 32768⟩, ⟨27207, 32768⟩), (⟨441, 512⟩, ⟨109, 256⟩, ⟨28507, 32768⟩, ⟨13609, 16384⟩), (⟨221, 256⟩, ⟨109, 256⟩, ⟨56997, 65536⟩, ⟨27229, 32768⟩), (⟨443, 512⟩, ⟨435, 1024⟩, ⟨56977, 65536⟩, ⟨27239, 32768⟩), (⟨111, 128⟩, ⟨435, 1024⟩, ⟨56961, 65536⟩, ⟨13625, 16384⟩), (⟨445, 512⟩, ⟨217, 512⟩, ⟨56941, 65536⟩, ⟨54519, 65536⟩), (⟨223, 256⟩, ⟨217, 512⟩, ⟨56925, 65536⟩, ⟨13635, 16384⟩), (⟨447, 512⟩, ⟨433, 1024⟩, ⟨56905, 65536⟩, ⟨54559, 65536⟩), (⟨7, 8⟩, ⟨433, 1024⟩, ⟨56889, 65536⟩, ⟨54581, 65536⟩), (⟨449, 512⟩, ⟨433, 1024⟩, ⟨56873, 65536⟩, ⟨54603, 65536⟩), (⟨225, 256⟩, ⟨27, 64⟩, ⟨56853, 65536⟩, ⟨54621, 65536⟩), (⟨451, 512⟩, ⟨27, 64⟩, ⟨56837, 65536⟩, ⟨54643, 65536⟩), (⟨113, 128⟩, ⟨431, 1024⟩, ⟨56817, 65536⟩, ⟨54661, 65536⟩), (⟨453, 512⟩, ⟨431, 1024⟩, ⟨56801, 65536⟩, ⟨54683, 65536⟩), (⟨227, 256⟩, ⟨215, 512⟩, ⟨56781, 65536⟩, ⟨54701, 65536⟩), (⟨455, 512⟩, ⟨215, 512⟩, ⟨56765, 65536⟩, ⟨27361, 32768⟩), (⟨57, 64⟩, ⟨215, 512⟩, ⟨56749, 65536⟩, ⟨6843, 8192⟩), (⟨457, 512⟩, ⟨429, 1024⟩, ⟨56729, 65536⟩, ⟨27381, 32768⟩), (⟨229, 256⟩, ⟨429, 1024⟩, ⟨56713, 65536⟩, ⟨54783, 65536⟩), (⟨459, 512⟩, ⟨107, 256⟩, ⟨56693, 65536⟩, ⟨54801, 65536⟩), (⟨115, 128⟩, ⟨107, 256⟩, ⟨56677, 65536⟩, ⟨27411, 32768⟩), (⟨461, 512⟩, ⟨107, 256⟩, ⟨56661, 65536⟩, ⟨54843, 65536⟩), (⟨231, 256⟩, ⟨427, 1024⟩, ⟨28321, 32768⟩, ⟨54861, 65536⟩), (⟨463, 512⟩, ⟨427, 1024⟩, ⟨28313, 32768⟩, ⟨54881, 65536⟩), (⟨29, 32⟩, ⟨213, 512⟩, ⟨28303, 32768⟩, ⟨54899, 65536⟩), (⟨465, 512⟩, ⟨213, 512⟩, ⟨28295, 32768⟩, ⟨6865, 8192⟩), (⟨233, 256⟩, ⟨425, 1024⟩, ⟨28285, 32768⟩, ⟨54937, 65536⟩), (⟨467, 512⟩, ⟨425, 1024⟩, ⟨28277, 32768⟩, ⟨27479, 32768⟩), (⟨117, 128⟩, ⟨425, 1024⟩, ⟨28269, 32768⟩, ⟨27489, 32768⟩), (⟨469, 512⟩, ⟨53, 128⟩, ⟨56519, 65536⟩, ⟨13749, 16384⟩), (⟨235, 256⟩, ⟨53, 128⟩, ⟨56503, 65536⟩, ⟨6877, 8192⟩), (⟨471, 512⟩, ⟨423, 1024⟩, ⟨56483, 65536⟩, ⟨55033, 65536⟩), (⟨59, 64⟩, ⟨423, 1024⟩, ⟨14117, 16384⟩, ⟨27527, 32768⟩), (⟨473, 512⟩, ⟨211, 512⟩, ⟨441, 512⟩, ⟨55071, 65536⟩), (⟨237, 256⟩, ⟨211, 512⟩, ⟨3527, 4096⟩, ⟨55091, 65536⟩), (⟨475, 512⟩, ⟨211, 512⟩, ⟨1763, 2048⟩, ⟨55111, 65536⟩), (⟨119, 128⟩, ⟨421, 1024⟩, ⟨56397, 65536⟩, ⟨6891, 8192⟩), (⟨477, 512⟩, ⟨421, 1024⟩, ⟨56381, 65536⟩, ⟨13787, 16384⟩), (⟨239, 256⟩, ⟨105, 256⟩, ⟨28181, 32768⟩, ⟨13791, 16384⟩), (⟨479, 512⟩, ⟨105, 256⟩, ⟨28173, 32768⟩, ⟨3449, 4096⟩), (⟨15, 16⟩, ⟨105, 256⟩, ⟨28165, 32768⟩, ⟨13801, 16384⟩), (⟨481, 512⟩, ⟨419, 1024⟩, ⟨56311, 65536⟩, ⟨55221, 65536⟩), (⟨241, 256⟩, ⟨419, 1024⟩, ⟨56295, 65536⟩, ⟨6905, 8192⟩), (⟨483, 512⟩, ⟨209, 512⟩, ⟨14069, 16384⟩, ⟨55257, 65536⟩), (⟨121, 128⟩, ⟨209, 512⟩, ⟨14065, 16384⟩, ⟨13819, 16384⟩), (⟨485, 512⟩, ⟨209, 512⟩, ⟨14061, 16384⟩, ⟨27, 32⟩), (⟨243, 256⟩, ⟨417, 1024⟩, ⟨56225, 65536⟩, ⟨3457, 4096⟩), (⟨487, 512⟩, ⟨417, 1024⟩, ⟨56209, 65536⟩, ⟨13833, 16384⟩), (⟨61, 64⟩, ⟨13, 32⟩, ⟨28095, 32768⟩, ⟨13837, 16384⟩), (⟨489, 512⟩, ⟨13, 32⟩, ⟨28087, 32768⟩, ⟨55367, 65536⟩), (⟨245, 256⟩, ⟨415, 1024⟩, ⟨56155, 65536⟩, ⟨55383, 65536⟩), (⟨491, 512⟩, ⟨415, 1024⟩, ⟨56139, 65536⟩, ⟨27701, 32768⟩), (⟨123, 128⟩, ⟨415, 1024⟩, ⟨14031, 16384⟩, ⟨55421, 65536⟩), (⟨493, 512⟩, ⟨207, 512⟩, ⟨7013, 8192⟩, ⟨55437, 65536⟩), (⟨247, 256⟩, ⟨207, 512⟩, ⟨56089, 65536⟩, ⟨1733, 2048⟩), (⟨495, 512⟩, ⟨413, 1024⟩, ⟨28035, 32768⟩, ⟨3467, 4096⟩), (⟨31, 32⟩, ⟨413, 1024⟩, ⟨28027, 32768⟩, ⟨55491, 65536⟩), (⟨497, 512⟩, ⟨413, 1024⟩, ⟨28019, 32768⟩, ⟨27755, 32768⟩), (⟨249, 256⟩, ⟨103, 256⟩, ⟨56019, 65536⟩, ⟨55525, 65536⟩), (⟨499, 512⟩, ⟨103, 256⟩, ⟨14001, 16384⟩, ⟨6943, 8192⟩), (⟨125, 128⟩, ⟨411, 1024⟩, ⟨55985, 65536⟩, ⟨6945, 8192⟩), (⟨501, 512⟩, ⟨411, 1024⟩, ⟨55969, 65536⟩, ⟨27789, 32768⟩), (⟨251, 256⟩, ⟨411, 1024⟩, ⟨27977, 32768⟩, ⟨55597, 65536⟩), (⟨503, 512⟩, ⟨205, 512⟩, ⟨55935, 65536⟩, ⟨13903, 16384⟩), (⟨63, 64⟩, ⟨205, 512⟩, ⟨55919, 65536⟩, ⟨55631, 65536⟩), (⟨505, 512⟩, ⟨409, 1024⟩, ⟨13975, 16384⟩, ⟨27823, 32768⟩), (⟨253, 256⟩, ⟨409, 1024⟩, ⟨55885, 65536⟩, ⟨3479, 4096⟩), (⟨507, 512⟩, ⟨409, 1024⟩, ⟨55869, 65536⟩, ⟨55683, 65536⟩), (⟨127, 128⟩, ⟨51, 128⟩, ⟨27925, 32768⟩, ⟨27849, 32768⟩), (⟨509, 512⟩, ⟨51, 128⟩, ⟨55835, 65536⟩, ⟨13929, 16384⟩), (⟨255, 256⟩, ⟨407, 1024⟩, ⟨6977, 8192⟩, ⟨55731, 65536⟩), (⟨511, 512⟩, ⟨407, 1024⟩, ⟨55801, 65536⟩, ⟨55749, 65536⟩), (⟨1, 1⟩, ⟨407, 1024⟩, ⟨55785, 65536⟩, ⟨55767, 65536⟩)]

/-! #### `cert18_b0` (`n = 18`, `S ≤ 78/125`, `M₄ = 138/125`, `Gp = 2371/1000`, gain `+4.5837` nats) -/

def cert18_b0_Bp : List QPair := [⟨1, 29241⟩, ⟨16, 104329⟩, ⟨9, 23104⟩, ⟨64, 81225⟩, ⟨25, 17689⟩, ⟨144, 61009⟩, ⟨31, 8192⟩, ⟨389, 65536⟩, ⟨601, 65536⟩, ⟨115, 8192⟩, ⟨709, 32768⟩, ⟨2207, 65536⟩, ⟨3511, 65536⟩, ⟨729, 8192⟩, ⟨10307, 65536⟩, ⟨1024, 3249⟩, ⟨289, 361⟩]
def cert18_b0_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨91, 262144⟩, [(⟨373, 1048576⟩, ⟨18, 5⟩, false)]), (⟨445, 1048576⟩, [(⟨349, 1048576⟩, ⟨77, 20⟩, false), (⟨445, 1048576⟩, ⟨73, 20⟩, false), (⟨227, 524288⟩, ⟨15, 4⟩, true)]), (⟨243, 524288⟩, [(⟨495, 1048576⟩, ⟨73, 20⟩, false)]), (⟨263, 524288⟩, [(⟨193, 524288⟩, ⟨37, 10⟩, false), (⟨57, 131072⟩, ⟨77, 20⟩, false), (⟨491, 1048576⟩, ⟨15, 4⟩, false), (⟨127, 262144⟩, ⟨37, 10⟩, false), (⟨263, 524288⟩, ⟨37, 10⟩, false), (⟨535, 1048576⟩, ⟨73, 20⟩, true)]), (⟨687, 1048576⟩, [(⟨461, 1048576⟩, ⟨37, 10⟩, false), (⟨287, 524288⟩, ⟨73, 20⟩, false), (⟨687, 1048576⟩, ⟨37, 10⟩, false), (⟨87, 131072⟩, ⟨15, 4⟩, false)]), (⟨53, 65536⟩, [(⟨95, 262144⟩, ⟨39, 10⟩, false), (⟨67, 131072⟩, ⟨15, 4⟩, false), (⟨173, 262144⟩, ⟨15, 4⟩, false), (⟨53, 65536⟩, ⟨77, 20⟩, false), (⟨857, 1048576⟩, ⟨81, 20⟩, false)]), (⟨505, 524288⟩, [(⟨611, 1048576⟩, ⟨37, 10⟩, false), (⟨405, 524288⟩, ⟨39, 10⟩, false), (⟨505, 524288⟩, ⟨15, 4⟩, false), (⟨1019, 1048576⟩, ⟨39, 10⟩, false)]), (⟨1171, 1048576⟩, [(⟨343, 524288⟩, ⟨73, 20⟩, false), (⟨29, 32768⟩, ⟨39, 10⟩, false), (⟨1171, 1048576⟩, ⟨15, 4⟩, false), (⟨295, 262144⟩, ⟨87, 20⟩, true)]), (⟨333, 262144⟩, [(⟨235, 524288⟩, ⟨39, 10⟩, false), (⟨47, 65536⟩, ⟨79, 20⟩, false), (⟨517, 524288⟩, ⟨77, 20⟩, false), (⟨329, 262144⟩, ⟨39, 10⟩, false)]), (⟨747, 524288⟩, [(⟨211, 524288⟩, ⟨81, 20⟩, false), (⟨333, 524288⟩, ⟨81, 20⟩, false), (⟨1155, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨15, 32768⟩, [(⟨385, 1048576⟩, ⟨37, 10⟩, false), (⟨27, 65536⟩, ⟨18, 5⟩, false), (⟨15, 32768⟩, ⟨18, 5⟩, false), (⟨33, 65536⟩, ⟨73, 20⟩, true)]), (⟨367, 524288⟩, [(⟨253, 524288⟩, ⟨73, 20⟩, false), (⟨563, 1048576⟩, ⟨37, 10⟩, false), (⟨155, 262144⟩, ⟨73, 20⟩, false), (⟨367, 524288⟩, ⟨73, 20⟩, false), (⟨391, 524288⟩, ⟨73, 20⟩, true)]), (⟨861, 1048576⟩, [(⟨283, 524288⟩, ⟨37, 10⟩, false), (⟨357, 524288⟩, ⟨15, 4⟩, false), (⟨197, 262144⟩, ⟨73, 20⟩, false), (⟨861, 1048576⟩, ⟨37, 10⟩, false), (⟨909, 1048576⟩, ⟨73, 20⟩, true)]), (⟨247, 262144⟩, [(⟨313, 524288⟩, ⟨37, 10⟩, false), (⟨247, 262144⟩, ⟨73, 20⟩, false), (⟨259, 262144⟩, ⟨73, 20⟩, true)]), (⟨621, 524288⟩, [(⟨373, 524288⟩, ⟨15, 4⟩, false), (⟨497, 524288⟩, ⟨77, 20⟩, false), (⟨621, 524288⟩, ⟨15, 4⟩, false), (⟨645, 524288⟩, ⟨79, 20⟩, false)]), (⟨1749, 1048576⟩, [(⟨303, 524288⟩, ⟨77, 20⟩, false), (⟨987, 1048576⟩, ⟨15, 4⟩, false), (⟨171, 131072⟩, ⟨77, 20⟩, false), (⟨779, 524288⟩, ⟨15, 4⟩, false), (⟨1749, 1048576⟩, ⟨15, 4⟩, false), (⟨1797, 1048576⟩, ⟨77, 20⟩, false)]), (⟨1001, 524288⟩, [(⟨659, 1048576⟩, ⟨4, 1⟩, false), (⟨553, 524288⟩, ⟨79, 20⟩, false), (⟨777, 524288⟩, ⟨39, 10⟩, false), (⟨2001, 1048576⟩, ⟨79, 20⟩, false)]), (⟨141, 65536⟩, [(⟨61, 65536⟩, ⟨15, 4⟩, false), (⟨437, 262144⟩, ⟨15, 4⟩, false)])],
  [(⟨225, 524288⟩, [(⟨573, 1048576⟩, ⟨18, 5⟩, false)]), (⟨323, 524288⟩, [(⟨323, 524288⟩, ⟨18, 5⟩, false), (⟨769, 1048576⟩, ⟨18, 5⟩, true)]), (⟨421, 524288⟩, [(⟨145, 262144⟩, ⟨37, 10⟩, false), (⟨421, 524288⟩, ⟨73, 20⟩, false), (⟨873, 1048576⟩, ⟨73, 20⟩, true), (⟨111, 131072⟩, ⟨18, 5⟩, true), (⟨113, 131072⟩, ⟨18, 5⟩, true), (⟨965, 1048576⟩, ⟨73, 20⟩, true)]), (⟨519, 524288⟩, [(⟨337, 524288⟩, ⟨73, 20⟩, false), (⟨107, 131072⟩, ⟨37, 10⟩, false), (⟨519, 524288⟩, ⟨73, 20⟩, false), (⟨1161, 1048576⟩, ⟨37, 10⟩, true)]), (⟨617, 524288⟩, [(⟨3, 4096⟩, ⟨37, 10⟩, false), (⟨1001, 1048576⟩, ⟨37, 10⟩, false), (⟨559, 524288⟩, ⟨15, 4⟩, false), (⟨147, 131072⟩, ⟨37, 10⟩, false), (⟨617, 524288⟩, ⟨73, 20⟩, false), (⟨1357, 1048576⟩, ⟨73, 20⟩, true)]), (⟨715, 524288⟩, [(⟨431, 524288⟩, ⟨73, 20⟩, false), (⟨573, 524288⟩, ⟨15, 4⟩, false), (⟨715, 524288⟩, ⟨15, 4⟩, false), (⟨1553, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1823, 1048576⟩, [(⟨263, 262144⟩, ⟨73, 20⟩, false), (⟨719, 524288⟩, ⟨15, 4⟩, false), (⟨815, 524288⟩, ⟨15, 4⟩, false), (⟨1823, 1048576⟩, ⟨77, 20⟩, false), (⟨973, 524288⟩, ⟨39, 10⟩, false)]), (⟨163, 65536⟩, [(⟨841, 1048576⟩, ⟨15, 4⟩, false), (⟨715, 524288⟩, ⟨15, 4⟩, false), (⟨2019, 1048576⟩, ⟨77, 20⟩, false), (⟨1157, 524288⟩, ⟨77, 20⟩, false), (⟨163, 65536⟩, ⟨15, 4⟩, false), (⟨2731, 1048576⟩, ⟨77, 20⟩, false)]), (⟨375, 131072⟩, [(⟨29, 32768⟩, ⟨81, 20⟩, false), (⟨809, 524288⟩, ⟨39, 10⟩, false), (⟨2309, 1048576⟩, ⟨39, 10⟩, false), (⟨375, 131072⟩, ⟨79, 20⟩, false), (⟨95, 32768⟩, ⟨111, 20⟩, true)]), (⟨53, 16384⟩, [(⟨1439, 1048576⟩, ⟨77, 20⟩, false), (⟨331, 131072⟩, ⟨15, 4⟩, false)])],
  [(⟨293, 524288⟩, [(⟨293, 524288⟩, ⟨73, 20⟩, false), (⟨391, 524288⟩, ⟨18, 5⟩, true)]), (⟨111, 131072⟩, [(⟨111, 131072⟩, ⟨18, 5⟩, false), (⟨59, 65536⟩, ⟨37, 10⟩, true), (⟨1001, 1048576⟩, ⟨18, 5⟩, true), (⟨557, 524288⟩, ⟨73, 20⟩, true)]), (⟨1189, 1048576⟩, [(⟨193, 262144⟩, ⟨73, 20⟩, false), (⟨1189, 1048576⟩, ⟨18, 5⟩, false), (⟨651, 524288⟩, ⟨73, 20⟩, true), (⟨1415, 1048576⟩, ⟨18, 5⟩, true)]), (⟨745, 524288⟩, [(⟨459, 524288⟩, ⟨15, 4⟩, false), (⟨301, 262144⟩, ⟨15, 4⟩, false), (⟨745, 524288⟩, ⟨73, 20⟩, false), (⟨429, 262144⟩, ⟨37, 10⟩, true)]), (⟨523, 262144⟩, [(⟨303, 262144⟩, ⟨73, 20⟩, false), (⟨413, 262144⟩, ⟨37, 10⟩, false), (⟨881, 524288⟩, ⟨37, 10⟩, false), (⟨117, 65536⟩, ⟨73, 20⟩, false), (⟨523, 262144⟩, ⟨37, 10⟩, false), (⟨1159, 524288⟩, ⟨73, 20⟩, true)]), (⟨1347, 524288⟩, [(⟨47, 32768⟩, ⟨73, 20⟩, false), (⟨2099, 1048576⟩, ⟨15, 4⟩, false), (⟨599, 262144⟩, ⟨77, 20⟩, false), (⟨1347, 524288⟩, ⟨15, 4⟩, false), (⟨365, 131072⟩, ⟨39, 10⟩, false)]), (⟨3899, 1048576⟩, [(⟨593, 524288⟩, ⟨39, 10⟩, false), (⟨1045, 524288⟩, ⟨15, 4⟩, false), (⟨1497, 524288⟩, ⟨77, 20⟩, false), (⟨1723, 524288⟩, ⟨77, 20⟩, false), (⟨3899, 1048576⟩, ⟨15, 4⟩, false), (⟨4125, 1048576⟩, ⟨77, 20⟩, false)]), (⟨319, 65536⟩, [(⟨21, 16384⟩, ⟨4, 1⟩, false), (⟨607, 262144⟩, ⟨77, 20⟩, false), (⟨439, 131072⟩, ⟨77, 20⟩, false), (⟨4597, 1048576⟩, ⟨39, 10⟩, false)])],
  [(⟨25, 32768⟩, [(⟨1067, 1048576⟩, ⟨18, 5⟩, false)]), (⟨639, 524288⟩, [(⟨211, 262144⟩, ⟨73, 20⟩, false), (⟨639, 524288⟩, ⟨18, 5⟩, false), (⟨1491, 1048576⟩, ⟨18, 5⟩, true), (⟨213, 131072⟩, ⟨18, 5⟩, true)]), (⟨1517, 1048576⟩, [(⟨481, 524288⟩, ⟨37, 10⟩, false), (⟨155, 131072⟩, ⟨37, 10⟩, false), (⟨1517, 1048576⟩, ⟨18, 5⟩, false), (⟨975, 524288⟩, ⟨73, 20⟩, true)]), (⟨439, 262144⟩, [(⟨1079, 1048576⟩, ⟨37, 10⟩, false), (⟨439, 262144⟩, ⟨18, 5⟩, false), (⟨493, 262144⟩, ⟨73, 20⟩, true), (⟨2189, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1117, 524288⟩, [(⟨1313, 1048576⟩, ⟨73, 20⟩, false), (⟨887, 524288⟩, ⟨37, 10⟩, false), (⟨501, 262144⟩, ⟨73, 20⟩, false), (⟨1117, 524288⟩, ⟨73, 20⟩, false), (⟨2667, 1048576⟩, ⟨73, 20⟩, true)]), (⟨339, 131072⟩, [(⟨1547, 1048576⟩, ⟨18, 5⟩, false), (⟨339, 131072⟩, ⟨73, 20⟩, false), (⟨1383, 524288⟩, ⟨73, 20⟩, true), (⟨705, 262144⟩, ⟨73, 20⟩, true), (⟨183, 65536⟩, ⟨37, 10⟩, true), (⟨3145, 1048576⟩, ⟨15, 4⟩, true)]), (⟨1595, 524288⟩, [(⟨891, 524288⟩, ⟨37, 10⟩, false), (⟨1243, 524288⟩, ⟨15, 4⟩, false), (⟨1595, 524288⟩, ⟨37, 10⟩, false), (⟨3623, 1048576⟩, ⟨73, 20⟩, true)]), (⟨4145, 1048576⟩, [(⟨651, 524288⟩, ⟨39, 10⟩, false), (⟨1125, 524288⟩, ⟨15, 4⟩, false), (⟨1599, 524288⟩, ⟨15, 4⟩, false), (⟨459, 131072⟩, ⟨15, 4⟩, false), (⟨4145, 1048576⟩, ⟨15, 4⟩, false), (⟨2289, 524288⟩, ⟨39, 10⟩, false)]), (⟨757, 131072⟩, [(⟨1751, 1048576⟩, ⟨39, 10⟩, false), (⟨1593, 524288⟩, ⟨15, 4⟩, false), (⟨4621, 1048576⟩, ⟨15, 4⟩, false), (⟨2669, 524288⟩, ⟨15, 4⟩, false), (⟨757, 131072⟩, ⟨15, 4⟩, false), (⟨6489, 1048576⟩, ⟨15, 4⟩, false)]), (⟨1753, 262144⟩, [(⟨247, 131072⟩, ⟨4, 1⟩, false), (⟨1827, 524288⟩, ⟨39, 10⟩, false), (⟨5333, 1048576⟩, ⟨39, 10⟩, false), (⟨1753, 262144⟩, ⟨79, 20⟩, false), (⟨877, 131072⟩, ⟨23, 4⟩, true)]), (⟨249, 32768⟩, [(⟨397, 131072⟩, ⟨39, 10⟩, false), (⟨1515, 262144⟩, ⟨15, 4⟩, false)])],
  [(⟨569, 524288⟩, [(⟨569, 524288⟩, ⟨73, 20⟩, false), (⟨759, 524288⟩, ⟨18, 5⟩, true)]), (⟨119, 65536⟩, [(⟨297, 262144⟩, ⟨37, 10⟩, false), (⟨119, 65536⟩, ⟨18, 5⟩, false), (⟨1111, 524288⟩, ⟨73, 20⟩, true), (⟨2539, 1048576⟩, ⟨18, 5⟩, true)]), (⟨1335, 524288⟩, [(⟨783, 524288⟩, ⟨37, 10⟩, false), (⟨1059, 524288⟩, ⟨37, 10⟩, false), (⟨1335, 524288⟩, ⟨18, 5⟩, false), (⟨755, 262144⟩, ⟨37, 10⟩, true), (⟨799, 262144⟩, ⟨18, 5⟩, true), (⟨3371, 1048576⟩, ⟨73, 20⟩, true)]), (⟨3435, 1048576⟩, [(⟨1943, 1048576⟩, ⟨73, 20⟩, false), (⟨2689, 1048576⟩, ⟨37, 10⟩, false), (⟨1531, 524288⟩, ⟨37, 10⟩, false), (⟨3435, 1048576⟩, ⟨73, 20⟩, false), (⟨517, 131072⟩, ⟨73, 20⟩, true)]), (⟨525, 131072⟩, [(⟨145, 65536⟩, ⟨18, 5⟩, false), (⟨525, 131072⟩, ⟨73, 20⟩, false), (⟨67, 16384⟩, ⟨73, 20⟩, true), (⟨4375, 1048576⟩, ⟨73, 20⟩, true), (⟨2275, 524288⟩, ⟨37, 10⟩, true), (⟨4901, 1048576⟩, ⟨15, 4⟩, true)]), (⟨2483, 524288⟩, [(⟨2697, 1048576⟩, ⟨37, 10⟩, false), (⟨479, 131072⟩, ⟨15, 4⟩, false), (⟨2483, 524288⟩, ⟨37, 10⟩, false), (⟨5667, 1048576⟩, ⟨73, 20⟩, true)]), (⟨3249, 524288⟩, [(⟨1929, 1048576⟩, ⟨39, 10⟩, false), (⟨863, 262144⟩, ⟨15, 4⟩, false), (⟨4975, 1048576⟩, ⟨15, 4⟩, false), (⟨717, 131072⟩, ⟨15, 4⟩, false), (⟨3249, 524288⟩, ⟨15, 4⟩, false), (⟨7199, 1048576⟩, ⟨39, 10⟩, false)]), (⟨9561, 1048576⟩, [(⟨2661, 1048576⟩, ⟨39, 10⟩, false), (⟨4961, 1048576⟩, ⟨15, 4⟩, false), (⟨7261, 1048576⟩, ⟨15, 4⟩, false), (⟨8411, 1048576⟩, ⟨15, 4⟩, false), (⟨9561, 1048576⟩, ⟨37, 10⟩, false), (⟨5131, 524288⟩, ⟨15, 4⟩, false)]), (⟨2773, 262144⟩, [(⟨3011, 1048576⟩, ⟨4, 1⟩, false), (⟨1421, 262144⟩, ⟨39, 10⟩, false), (⟨4179, 524288⟩, ⟨39, 10⟩, false), (⟨11031, 1048576⟩, ⟨39, 10⟩, false)]), (⟨789, 65536⟩, [(⟨1229, 262144⟩, ⟨79, 20⟩, false), (⟨2375, 262144⟩, ⟨15, 4⟩, false)])],
  [(⟨2995, 1048576⟩, [(⟨889, 524288⟩, ⟨73, 20⟩, false), (⟨1193, 524288⟩, ⟨73, 20⟩, false), (⟨2995, 1048576⟩, ⟨18, 5⟩, false), (⟨3485, 1048576⟩, ⟨18, 5⟩, true), (⟨1865, 524288⟩, ⟨73, 20⟩, true), (⟨3975, 1048576⟩, ⟨18, 5⟩, true)]), (⟨267, 65536⟩, [(⟨1205, 524288⟩, ⟨37, 10⟩, false), (⟨267, 65536⟩, ⟨18, 5⟩, false), (⟨2381, 524288⟩, ⟨37, 10⟩, true), (⟨1313, 262144⟩, ⟨18, 5⟩, true)]), (⟨1387, 262144⟩, [(⟨3041, 1048576⟩, ⟨37, 10⟩, false), (⟨2147, 524288⟩, ⟨37, 10⟩, false), (⟨1387, 262144⟩, ⟨73, 20⟩, false), (⟨51, 8192⟩, ⟨37, 10⟩, true)]), (⟨2025, 262144⟩, [(⟨4303, 1048576⟩, ⟨73, 20⟩, false), (⟨3101, 524288⟩, ⟨37, 10⟩, false), (⟨1669, 262144⟩, ⟨37, 10⟩, false), (⟨7151, 1048576⟩, ⟨73, 20⟩, false), (⟨2025, 262144⟩, ⟨37, 10⟩, false), (⟨1135, 131072⟩, ⟨73, 20⟩, true)]), (⟨10653, 1048576⟩, [(⟨2783, 524288⟩, ⟨73, 20⟩, false), (⟨4055, 524288⟩, ⟨15, 4⟩, false), (⟨4691, 524288⟩, ⟨15, 4⟩, false), (⟨10653, 1048576⟩, ⟨77, 20⟩, false), (⟨11633, 1048576⟩, ⟨79, 20⟩, false)]), (⟨6603, 524288⟩, [(⟨1707, 262144⟩, ⟨73, 20⟩, false), (⟨10017, 1048576⟩, ⟨77, 20⟩, false), (⟨6603, 524288⟩, ⟨77, 20⟩, false), (⟨7093, 524288⟩, ⟨39, 10⟩, false)]), (⟨7879, 524288⟩, [(⟨4045, 524288⟩, ⟨37, 10⟩, false), (⟨2981, 262144⟩, ⟨79, 20⟩, false), (⟨7879, 524288⟩, ⟨15, 4⟩, false), (⟨8369, 524288⟩, ⟨9, 2⟩, true)]), (⟨18311, 1048576⟩, [(⟨591, 131072⟩, ⟨81, 20⟩, false), (⟨4531, 524288⟩, ⟨39, 10⟩, false), (⟨3349, 262144⟩, ⟨39, 10⟩, false), (⟨8865, 524288⟩, ⟨79, 20⟩, false)]), (⟨163, 8192⟩, [(⟨7781, 1048576⟩, ⟨79, 20⟩, false), (⟨15177, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨5123, 1048576⟩, [(⟨1455, 524288⟩, ⟨73, 20⟩, false), (⟨251, 65536⟩, ⟨73, 20⟩, false), (⟨5123, 1048576⟩, ⟨18, 5⟩, false), (⟨2895, 524288⟩, ⟨73, 20⟩, true), (⟨1531, 262144⟩, ⟨37, 10⟩, true), (⟨6457, 1048576⟩, ⟨18, 5⟩, true)]), (⟨3705, 524288⟩, [(⟨1011, 262144⟩, ⟨15, 4⟩, false), (⟨3705, 524288⟩, ⟨73, 20⟩, false), (⟨8077, 1048576⟩, ⟨15, 4⟩, true), (⟨1093, 131072⟩, ⟨73, 20⟩, true)]), (⟨303, 32768⟩, [(⟨2589, 524288⟩, ⟨15, 4⟩, false), (⟨7437, 1048576⟩, ⟨15, 4⟩, false), (⟨303, 32768⟩, ⟨73, 20⟩, false), (⟨5515, 524288⟩, ⟨15, 4⟩, true)]), (⟨7135, 524288⟩, [(⟨3723, 524288⟩, ⟨73, 20⟩, false), (⟨5429, 524288⟩, ⟨15, 4⟩, false), (⟨7135, 524288⟩, ⟨37, 10⟩, false), (⟨3901, 262144⟩, ⟨37, 10⟩, false)]), (⟨18843, 1048576⟩, [(⟨4857, 524288⟩, ⟨37, 10⟩, false), (⟨7139, 524288⟩, ⟨39, 10⟩, false), (⟨18843, 1048576⟩, ⟨15, 4⟩, false), (⟨20177, 1048576⟩, ⟨4, 1⟩, false)]), (⟨2927, 131072⟩, [(⟨6265, 1048576⟩, ⟨4, 1⟩, false), (⟨5991, 524288⟩, ⟨39, 10⟩, false), (⟨17699, 1048576⟩, ⟨77, 20⟩, false), (⟨10279, 524288⟩, ⟨79, 20⟩, false), (⟨2927, 131072⟩, ⟨15, 4⟩, false), (⟨12375, 524288⟩, ⟨77, 20⟩, false)]), (⟨13995, 524288⟩, [(⟨7125, 524288⟩, ⟨37, 10⟩, false), (⟨165, 8192⟩, ⟨39, 10⟩, false), (⟨13995, 524288⟩, ⟨37, 10⟩, false), (⟨7331, 262144⟩, ⟨19, 4⟩, true)]), (⟨7569, 262144⟩, [(⟨123, 16384⟩, ⟨21, 5⟩, false), (⟨3813, 262144⟩, ⟨4, 1⟩, false), (⟨22631, 1048576⟩, ⟨39, 10⟩, false), (⟨15005, 524288⟩, ⟨79, 20⟩, false)]), (⟨32563, 1048576⟩, [(⟨14099, 1048576⟩, ⟨77, 20⟩, false), (⟨1307, 65536⟩, ⟨81, 20⟩, false), (⟨6931, 262144⟩, ⟨81, 20⟩, false)]), (⟨2321, 65536⟩, [(⟨6473, 524288⟩, ⟨4, 1⟩, false), (⟨2399, 131072⟩, ⟨21, 5⟩, false), (⟨25437, 1048576⟩, ⟨21, 5⟩, false)])],
  [(⟨4797, 524288⟩, [(⟨2631, 524288⟩, ⟨15, 4⟩, false), (⟨4797, 524288⟩, ⟨73, 20⟩, false), (⟨5255, 524288⟩, ⟨15, 4⟩, true)]), (⟨4613, 262144⟩, [(⟨151, 16384⟩, ⟨15, 4⟩, false), (⟨7029, 524288⟩, ⟨15, 4⟩, false), (⟨4613, 262144⟩, ⟨37, 10⟩, false), (⟨2421, 131072⟩, ⟨15, 4⟩, true)]), (⟨13655, 524288⟩, [(⟨7033, 524288⟩, ⟨15, 4⟩, false), (⟨1293, 65536⟩, ⟨37, 10⟩, false), (⟨13655, 524288⟩, ⟨15, 4⟩, false), (⟨14113, 524288⟩, ⟨15, 4⟩, false)]), (⟨4521, 131072⟩, [(⟨4617, 262144⟩, ⟨15, 4⟩, false), (⟨13659, 524288⟩, ⟨77, 20⟩, false), (⟨4521, 131072⟩, ⟨39, 10⟩, false), (⟨9271, 262144⟩, ⟨81, 20⟩, false)]), (⟨22513, 524288⟩, [(⟨11435, 524288⟩, ⟨73, 20⟩, false), (⟨8487, 262144⟩, ⟨39, 10⟩, false), (⟨39487, 1048576⟩, ⟨39, 10⟩, false), (⟨22513, 524288⟩, ⟨15, 4⟩, false), (⟨22971, 524288⟩, ⟨39, 10⟩, false)]), (⟨13471, 262144⟩, [(⟨27273, 1048576⟩, ⟨37, 10⟩, false), (⟨20289, 524288⟩, ⟨15, 4⟩, false), (⟨47231, 1048576⟩, ⟨39, 10⟩, false), (⟨13471, 262144⟩, ⟨79, 20⟩, false), (⟨3425, 65536⟩, ⟨51, 10⟩, true)]), (⟨54991, 1048576⟩, [(⟨13877, 524288⟩, ⟨37, 10⟩, false), (⟨41303, 1048576⟩, ⟨79, 20⟩, false), (⟨13713, 262144⟩, ⟨79, 20⟩, false)]), (⟨28049, 524288⟩, [(⟨6799, 262144⟩, ⟨15, 4⟩, false), (⟨20235, 524288⟩, ⟨4, 1⟩, false), (⟨53745, 1048576⟩, ⟨79, 20⟩, false)]), (⟨58313, 1048576⟩, [(⟨6659, 262144⟩, ⟨15, 4⟩, false), (⟨39637, 1048576⟩, ⟨4, 1⟩, false), (⟨26319, 524288⟩, ⟨4, 1⟩, false)]), (⟨31371, 524288⟩, [(⟨6379, 262144⟩, ⟨39, 10⟩, false), (⟨18985, 524288⟩, ⟨81, 20⟩, false), (⟨50423, 1048576⟩, ⟨4, 1⟩, false)]), (⟨4475, 65536⟩, [(⟨23279, 1048576⟩, ⟨81, 20⟩, false), (⟨22997, 524288⟩, ⟨77, 20⟩, false)])],
  [],
  [],
]

-- Gp Bernstein [1/2,5/8]: ['1501/156000', '127/78000', '60923/1248000', '56219/416000', '3102881/39936000']

-- Gp Bernstein [5/8,1]:   ['3102881/39936000', '2090939/2496000', '630883/208000', '5851/1500', '61469/39000']

def cert18_b0_ymax : QPair := ⟨59, 128⟩

def cert18_b0_Gp : QPair := ⟨2371, 1000⟩

def cert18_b0_pair1 : List (QPair × QPair × QPair) := [(⟨59, 1024⟩, ⟨1, 1⟩, ⟨12187, 32768⟩), (⟨177, 2048⟩, ⟨65445, 65536⟩, ⟨6913, 16384⟩), (⟨59, 512⟩, ⟨65341, 65536⟩, ⟨30171, 65536⟩), (⟨531, 4096⟩, ⟨65205, 65536⟩, ⟨31245, 65536⟩), (⟨1121, 8192⟩, ⟨65127, 65536⟩, ⟨15873, 32768⟩), (⟨295, 2048⟩, ⟨65085, 65536⟩, ⟨32225, 65536⟩), (⟨1239, 8192⟩, ⟨65041, 65536⟩, ⟨32685, 65536⟩), (⟨649, 4096⟩, ⟨16249, 16384⟩, ⟨33127, 65536⟩), (⟨1357, 8192⟩, ⟨32475, 32768⟩, ⟨2097, 4096⟩), (⟨2773, 16384⟩, ⟨32451, 32768⟩, ⟨33759, 65536⟩), (⟨177, 1024⟩, ⟨64877, 65536⟩, ⟨16981, 32768⟩), (⟨2891, 16384⟩, ⟨64853, 65536⟩, ⟨34161, 65536⟩), (⟨1475, 8192⟩, ⟨64827, 65536⟩, ⟨34357, 65536⟩), (⟨3009, 16384⟩, ⟨32401, 32768⟩, ⟨34549, 65536⟩), (⟨767, 4096⟩, ⟨8097, 8192⟩, ⟨17369, 32768⟩), (⟨3127, 16384⟩, ⟨32375, 32768⟩, ⟨8731, 16384⟩), (⟨6313, 32768⟩, ⟨64723, 65536⟩, ⟨4377, 8192⟩), (⟨1593, 8192⟩, ⟨32355, 32768⟩, ⟨35107, 65536⟩), (⟨6431, 32768⟩, ⟨8087, 8192⟩, ⟨17599, 32768⟩), (⟨3245, 16384⟩, ⟨64683, 65536⟩, ⟨35287, 65536⟩), (⟨6549, 32768⟩, ⟨64669, 65536⟩, ⟨2211, 4096⟩), (⟨413, 2048⟩, ⟨4041, 4096⟩, ⟨4433, 8192⟩), (⟨6667, 32768⟩, ⟨32321, 32768⟩, ⟨1111, 2048⟩), (⟨3363, 16384⟩, ⟨16157, 16384⟩, ⟨17819, 32768⟩), (⟨6785, 32768⟩, ⟨32307, 32768⟩, ⟨35725, 65536⟩), (⟨1711, 8192⟩, ⟨8075, 8192⟩, ⟨17905, 32768⟩), (⟨6903, 32768⟩, ⟨32293, 32768⟩, ⟨35895, 65536⟩), (⟨3481, 16384⟩, ⟨16143, 16384⟩, ⟨35979, 65536⟩), (⟨7021, 32768⟩, ⟨64557, 65536⟩, ⟨36063, 65536⟩), (⟨885, 4096⟩, ⟨64543, 65536⟩, ⟨36145, 65536⟩), (⟨7139, 32768⟩, ⟨64529, 65536⟩, ⟨9057, 16384⟩), (⟨3599, 16384⟩, ⟨32257, 32768⟩, ⟨36309, 65536⟩), (⟨7257, 32768⟩, ⟨16125, 16384⟩, ⟨18195, 32768⟩), (⟨1829, 8192⟩, ⟨64485, 65536⟩, ⟨36471, 65536⟩), (⟨7375, 32768⟩, ⟨64471, 65536⟩, ⟨36551, 65536⟩), (⟨3717, 16384⟩, ⟨8057, 8192⟩, ⟨18315, 32768⟩), (⟨7493, 32768⟩, ⟨64441, 65536⟩, ⟨36709, 65536⟩), (⟨59, 256⟩, ⟨32213, 32768⟩, ⟨36787, 65536⟩), (⟨7611, 32768⟩, ⟨64411, 65536⟩, ⟨9, 16⟩), (⟨3835, 16384⟩, ⟨16099, 16384⟩, ⟨36941, 65536⟩), (⟨7729, 32768⟩, ⟨64381, 65536⟩, ⟨18509, 32768⟩), (⟨1947, 8192⟩, ⟨32183, 32768⟩, ⟨18547, 32768⟩), (⟨7847, 32768⟩, ⟨32175, 32768⟩, ⟨37169, 65536⟩), (⟨3953, 16384⟩, ⟨64335, 65536⟩, ⟨9311, 16384⟩), (⟨7965, 32768⟩, ⟨1005, 1024⟩, ⟨18659, 32768⟩), (⟨1003, 4096⟩, ⟨4019, 4096⟩, ⟨2337, 4096⟩), (⟨8083, 32768⟩, ⟨64289, 65536⟩, ⟨18733, 32768⟩), (⟨4071, 16384⟩, ⟨64273, 65536⟩, ⟨37539, 65536⟩), (⟨8201, 32768⟩, ⟨32129, 32768⟩, ⟨37611, 65536⟩), (⟨2065, 8192⟩, ⟨32121, 32768⟩, ⟨37683, 65536⟩), (⟨4189, 16384⟩, ⟨32113, 32768⟩, ⟨37825, 65536⟩), (⟨531, 2048⟩, ⟨32097, 32768⟩, ⟨18983, 32768⟩), (⟨4307, 16384⟩, ⟨32081, 32768⟩, ⟨4763, 8192⟩), (⟨2183, 8192⟩, ⟨32065, 32768⟩, ⟨38241, 65536⟩), (⟨4425, 16384⟩, ⟨64097, 65536⟩, ⟨4797, 8192⟩), (⟨1121, 4096⟩, ⟨1001, 1024⟩, ⟨19255, 32768⟩), (⟨4543, 16384⟩, ⟨64031, 65536⟩, ⟨19321, 32768⟩), (⟨2301, 8192⟩, ⟨31999, 32768⟩, ⟨9693, 16384⟩), (⟨295, 1024⟩, ⟨15991, 16384⟩, ⟨39027, 65536⟩), (⟨2419, 8192⟩, ⟨63897, 65536⟩, ⟨39277, 65536⟩), (⟨1239, 4096⟩, ⟨15957, 16384⟩, ⟨39521, 65536⟩), (⟨2537, 8192⟩, ⟨31879, 32768⟩, ⟨39759, 65536⟩), (⟨649, 2048⟩, ⟨63687, 65536⟩, ⟨39991, 65536⟩), (⟨1357, 4096⟩, ⟨63615, 65536⟩, ⟨40441, 65536⟩), (⟨177, 512⟩, ⟨63469, 65536⟩, ⟨5109, 8192⟩), (⟨1475, 4096⟩, ⟨63319, 65536⟩, ⟨41285, 65536⟩), (⟨767, 2048⟩, ⟨31583, 32768⟩, ⟨20841, 32768⟩), (⟨413, 1024⟩, ⟨63009, 65536⟩, ⟨21215, 32768⟩), (⟨885, 2048⟩, ⟨62685, 65536⟩, ⟨10781, 16384⟩), (⟨59, 128⟩, ⟨15587, 16384⟩, ⟨21885, 32768⟩)]

def cert18_b0_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨59, 128⟩, ⟨65843, 65536⟩, ⟨5483, 16384⟩), (⟨1, 16⟩, ⟨471, 1024⟩, ⟨16365, 16384⟩, ⟨27359, 65536⟩), (⟨3, 32⟩, ⟨235, 512⟩, ⟨32541, 32768⟩, ⟨3877, 8192⟩), (⟨1, 8⟩, ⟨117, 256⟩, ⟨16177, 16384⟩, ⟨4227, 8192⟩), (⟨5, 32⟩, ⟨465, 1024⟩, ⟨64337, 65536⟩, ⟨36093, 65536⟩), (⟨3, 16⟩, ⟨231, 512⟩, ⟨31985, 32768⟩, ⟨38011, 65536⟩), (⟨7, 32⟩, ⟨229, 512⟩, ⟨63605, 65536⟩, ⟨39665, 65536⟩), (⟨1, 4⟩, ⟨227, 512⟩, ⟨63243, 65536⟩, ⟨41117, 65536⟩), (⟨9, 32⟩, ⟨449, 1024⟩, ⟨31441, 32768⟩, ⟨42405, 65536⟩), (⟨5, 16⟩, ⟨111, 256⟩, ⟨15631, 16384⟩, ⟨43561, 65536⟩), (⟨11, 32⟩, ⟨439, 1024⟩, ⟨62171, 65536⟩, ⟨22303, 32768⟩), (⟨3, 8⟩, ⟨217, 512⟩, ⟨61821, 65536⟩, ⟨45559, 65536⟩), (⟨13, 32⟩, ⟨107, 256⟩, ⟨61471, 65536⟩, ⟨46429, 65536⟩), (⟨7, 16⟩, ⟨211, 512⟩, ⟨61125, 65536⟩, ⟨47229, 65536⟩), (⟨15, 32⟩, ⟨13, 32⟩, ⟨60783, 65536⟩, ⟨1499, 2048⟩), (⟨1, 2⟩, ⟨205, 512⟩, ⟨60445, 65536⟩, ⟨48653, 65536⟩), (⟨17, 32⟩, ⟨101, 256⟩, ⟨30055, 32768⟩, ⟨49289, 65536⟩), (⟨9, 16⟩, ⟨199, 512⟩, ⟨14945, 16384⟩, ⟨49883, 65536⟩), (⟨19, 32⟩, ⟨49, 128⟩, ⟨29727, 32768⟩, ⟨50437, 65536⟩), (⟨5, 8⟩, ⟨193, 512⟩, ⟨14783, 16384⟩, ⟨50957, 65536⟩), (⟨21, 32⟩, ⟨381, 1024⟩, ⟨58819, 65536⟩, ⟨51447, 65536⟩), (⟨11, 16⟩, ⟨375, 1024⟩, ⟨58505, 65536⟩, ⟨51905, 65536⟩), (⟨23, 32⟩, ⟨369, 1024⟩, ⟨14549, 16384⟩, ⟨3271, 4096⟩), (⟨3, 4⟩, ⟨363, 1024⟩, ⟨28945, 32768⟩, ⟨52743, 65536⟩), (⟨25, 32⟩, ⟨357, 1024⟩, ⟨14397, 16384⟩, ⟨26563, 32768⟩), (⟨13, 16⟩, ⟨11, 32⟩, ⟨3581, 4096⟩, ⟨53493, 65536⟩), (⟨27, 32⟩, ⟨173, 512⟩, ⟨28501, 32768⟩, ⟨13459, 16384⟩), (⟨7, 8⟩, ⟨341, 1024⟩, ⟨56717, 65536⟩, ⟨54165, 65536⟩), (⟨29, 32⟩, ⟨335, 1024⟩, ⟨56431, 65536⟩, ⟨54473, 65536⟩), (⟨15, 16⟩, ⟨165, 512⟩, ⟨28077, 32768⟩, ⟨27385, 32768⟩), (⟨31, 32⟩, ⟨325, 1024⟩, ⟨55881, 65536⟩, ⟨13763, 16384⟩), (⟨1, 1⟩, ⟨5, 16⟩, ⟨55611, 65536⟩, ⟨6915, 8192⟩)]

/-! #### `cert18_b1` (`n = 18`, `S ≤ 83/125`, `M₄ = 1133/1000`, `Gp = 2419/1000`, gain `+4.5209` nats) -/

def cert18_b1_Bp : List QPair := [⟨1, 29241⟩, ⟨16, 104329⟩, ⟨9, 23104⟩, ⟨64, 81225⟩, ⟨25, 17689⟩, ⟨144, 61009⟩, ⟨49, 12996⟩, ⟨385, 65536⟩, ⟨595, 65536⟩, ⟨911, 65536⟩, ⟨1401, 65536⟩, ⟨2181, 65536⟩, ⟨217, 4096⟩, ⟨2887, 32768⟩, ⟨225, 1444⟩, ⟨1024, 3249⟩, ⟨289, 361⟩]
def cert18_b1_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨175, 524288⟩, [(⟨359, 1048576⟩, ⟨37, 10⟩, false)]), (⟨237, 524288⟩, [(⟨191, 524288⟩, ⟨15, 4⟩, false), (⟨237, 524288⟩, ⟨73, 20⟩, false), (⟨483, 1048576⟩, ⟨37, 10⟩, true)]), (⟨67, 131072⟩, [(⟨545, 1048576⟩, ⟨73, 20⟩, false)]), (⟨299, 524288⟩, [(⟨441, 1048576⟩, ⟨37, 10⟩, false), (⟨65, 131072⟩, ⟨15, 4⟩, false), (⟨299, 524288⟩, ⟨73, 20⟩, false), (⟨607, 1048576⟩, ⟨73, 20⟩, true)]), (⟨361, 524288⟩, [(⟨125, 262144⟩, ⟨37, 10⟩, false), (⟨361, 524288⟩, ⟨73, 20⟩, false), (⟨731, 1048576⟩, ⟨15, 4⟩, true)]), (⟨423, 524288⟩, [(⟨559, 1048576⟩, ⟨73, 20⟩, false), (⟨351, 524288⟩, ⟨15, 4⟩, false), (⟨387, 524288⟩, ⟨73, 20⟩, false), (⟨423, 524288⟩, ⟨73, 20⟩, false), (⟨855, 1048576⟩, ⟨73, 20⟩, true)]), (⟨485, 524288⟩, [(⟨309, 524288⟩, ⟨73, 20⟩, false), (⟨353, 524288⟩, ⟨39, 10⟩, false), (⟨397, 524288⟩, ⟨37, 10⟩, false), (⟨485, 524288⟩, ⟨15, 4⟩, false), (⟨979, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1217, 1048576⟩, [(⟨735, 1048576⟩, ⟨15, 4⟩, false), (⟨61, 65536⟩, ⟨77, 20⟩, false), (⟨259, 262144⟩, ⟨77, 20⟩, false), (⟨137, 131072⟩, ⟨15, 4⟩, false), (⟨1217, 1048576⟩, ⟨77, 20⟩, false), (⟨613, 524288⟩, ⟨79, 20⟩, false)]), (⟨107, 65536⟩, [(⟨299, 524288⟩, ⟨15, 4⟩, false), (⟨485, 524288⟩, ⟨15, 4⟩, false), (⟨1341, 1048576⟩, ⟨77, 20⟩, false), (⟨763, 524288⟩, ⟨15, 4⟩, false), (⟨107, 65536⟩, ⟨15, 4⟩, false), (⟨1721, 1048576⟩, ⟨39, 10⟩, false)]), (⟨245, 131072⟩, [(⟨325, 524288⟩, ⟨4, 1⟩, false), (⟨1087, 1048576⟩, ⟨39, 10⟩, false), (⟨381, 262144⟩, ⟨39, 10⟩, false), (⟨245, 131072⟩, ⟨39, 10⟩, false), (⟨1969, 1048576⟩, ⟨111, 20⟩, true)]), (⟨2207, 1048576⟩, [(⟨241, 262144⟩, ⟨15, 4⟩, false), (⟨863, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨7, 16384⟩, [(⟨257, 524288⟩, ⟨71, 20⟩, false)]), (⟨321, 524288⟩, [(⟨321, 524288⟩, ⟨18, 5⟩, false), (⟨177, 262144⟩, ⟨18, 5⟩, true)]), (⟨739, 1048576⟩, [(⟨265, 524288⟩, ⟨37, 10⟩, false), (⟨739, 1048576⟩, ⟨73, 20⟩, false), (⟨805, 1048576⟩, ⟨37, 10⟩, true)]), (⟨209, 262144⟩, [(⟨209, 262144⟩, ⟨18, 5⟩, false), (⟨869, 1048576⟩, ⟨18, 5⟩, true), (⟨451, 524288⟩, ⟨73, 20⟩, true)]), (⟨515, 524288⟩, [(⟨335, 524288⟩, ⟨18, 5⟩, false), (⟨425, 524288⟩, ⟨73, 20⟩, false), (⟨515, 524288⟩, ⟨73, 20⟩, false), (⟨137, 131072⟩, ⟨15, 4⟩, true)]), (⟨1127, 1048576⟩, [(⟨717, 1048576⟩, ⟨37, 10⟩, false), (⟨1127, 1048576⟩, ⟨73, 20⟩, false), (⟨145, 131072⟩, ⟨37, 10⟩, true), (⟨1193, 1048576⟩, ⟨73, 20⟩, true)]), (⟨153, 131072⟩, [(⟨191, 262144⟩, ⟨15, 4⟩, false), (⟨497, 524288⟩, ⟨15, 4⟩, false), (⟨1109, 1048576⟩, ⟨15, 4⟩, false), (⟨153, 131072⟩, ⟨73, 20⟩, false), (⟨645, 524288⟩, ⟨73, 20⟩, true)]), (⟨709, 524288⟩, [(⟨857, 1048576⟩, ⟨73, 20⟩, false), (⟨569, 524288⟩, ⟨37, 10⟩, false), (⟨709, 524288⟩, ⟨37, 10⟩, false), (⟨371, 262144⟩, ⟨37, 10⟩, true)]), (⟨1807, 1048576⟩, [(⟨261, 262144⟩, ⟨73, 20⟩, false), (⟨713, 524288⟩, ⟨15, 4⟩, false), (⟨101, 65536⟩, ⟨15, 4⟩, false), (⟨1807, 1048576⟩, ⟨15, 4⟩, false), (⟨1873, 1048576⟩, ⟨39, 10⟩, false)]), (⟨323, 131072⟩, [(⟨209, 262144⟩, ⟨15, 4⟩, false), (⟨709, 524288⟩, ⟨15, 4⟩, false), (⟨2001, 1048576⟩, ⟨77, 20⟩, false), (⟨573, 262144⟩, ⟨15, 4⟩, false), (⟨323, 131072⟩, ⟨15, 4⟩, false), (⟨1325, 524288⟩, ⟨77, 20⟩, false)]), (⟨743, 262144⟩, [(⟨461, 524288⟩, ⟨81, 20⟩, false), (⟨1605, 1048576⟩, ⟨39, 10⟩, false), (⟨143, 65536⟩, ⟨39, 10⟩, false), (⟨743, 262144⟩, ⟨79, 20⟩, false), (⟨2983, 1048576⟩, ⟨113, 20⟩, true)]), (⟨105, 32768⟩, [(⟨353, 262144⟩, ⟨77, 20⟩, false), (⟨2595, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨73, 131072⟩, [(⟨181, 262144⟩, ⟨18, 5⟩, false)]), (⟨441, 524288⟩, [(⟨441, 524288⟩, ⟨18, 5⟩, false), (⟨119, 131072⟩, ⟨73, 20⟩, true), (⟨511, 524288⟩, ⟨18, 5⟩, true)]), (⟨295, 262144⟩, [(⟨3, 4096⟩, ⟨73, 20⟩, false), (⟨295, 262144⟩, ⟨18, 5⟩, false), (⟨625, 524288⟩, ⟨37, 10⟩, true), (⟨165, 131072⟩, ⟨18, 5⟩, true)]), (⟨739, 524288⟩, [(⟨913, 1048576⟩, ⟨37, 10⟩, false), (⟨299, 262144⟩, ⟨37, 10⟩, false), (⟨739, 524288⟩, ⟨18, 5⟩, false), (⟨809, 524288⟩, ⟨37, 10⟩, true)]), (⟨1627, 1048576⟩, [(⟨493, 524288⟩, ⟨73, 20⟩, false), (⟨1627, 1048576⟩, ⟨73, 20⟩, false), (⟨1767, 1048576⟩, ⟨73, 20⟩, true)]), (⟨111, 65536⟩, [(⟨529, 524288⟩, ⟨37, 10⟩, false), (⟨1417, 1048576⟩, ⟨37, 10⟩, false), (⟨111, 65536⟩, ⟨73, 20⟩, false), (⟨479, 262144⟩, ⟨73, 20⟩, true)]), (⟨1037, 524288⟩, [(⟨1203, 1048576⟩, ⟨37, 10⟩, false), (⟨819, 524288⟩, ⟨15, 4⟩, false), (⟨1037, 524288⟩, ⟨37, 10⟩, false), (⟨1107, 524288⟩, ⟨15, 4⟩, true)]), (⟨1335, 524288⟩, [(⟨373, 262144⟩, ⟨18, 5⟩, false), (⟨2081, 1048576⟩, ⟨15, 4⟩, false), (⟨297, 131072⟩, ⟨15, 4⟩, false), (⟨1335, 524288⟩, ⟨15, 4⟩, false), (⟨1405, 524288⟩, ⟨39, 10⟩, false)]), (⟨3863, 1048576⟩, [(⟨589, 524288⟩, ⟨77, 20⟩, false), (⟨2073, 1048576⟩, ⟨15, 4⟩, false), (⟨371, 131072⟩, ⟨15, 4⟩, false), (⟨427, 131072⟩, ⟨77, 20⟩, false), (⟨3863, 1048576⟩, ⟨15, 4⟩, false), (⟨4003, 1048576⟩, ⟨77, 20⟩, false)]), (⟨1115, 262144⟩, [(⟨591, 262144⟩, ⟨73, 20⟩, false), (⟨853, 262144⟩, ⟨39, 10⟩, false), (⟨1115, 262144⟩, ⟨39, 10⟩, false), (⟨4553, 1048576⟩, ⟨111, 20⟩, true)]), (⟨79, 16384⟩, [(⟨1053, 524288⟩, ⟨39, 10⟩, false), (⟨989, 262144⟩, ⟨15, 4⟩, false)])],
  [(⟨99, 131072⟩, [(⟨33, 32768⟩, ⟨18, 5⟩, false)]), (⟨631, 524288⟩, [(⟨209, 262144⟩, ⟨73, 20⟩, false), (⟨631, 524288⟩, ⟨18, 5⟩, false), (⟨1397, 1048576⟩, ⟨73, 20⟩, true), (⟨383, 262144⟩, ⟨18, 5⟩, true)]), (⟨433, 262144⟩, [(⟨1067, 1048576⟩, ⟨37, 10⟩, false), (⟨175, 131072⟩, ⟨37, 10⟩, false), (⟨433, 262144⟩, ⟨18, 5⟩, false), (⟨1001, 524288⟩, ⟨18, 5⟩, true)]), (⟨1101, 524288⟩, [(⟨649, 524288⟩, ⟨73, 20⟩, false), (⟨875, 524288⟩, ⟨37, 10⟩, false), (⟨247, 131072⟩, ⟨73, 20⟩, false), (⟨1101, 524288⟩, ⟨73, 20⟩, false), (⟨309, 131072⟩, ⟨37, 10⟩, true)]), (⟨167, 65536⟩, [(⟨191, 131072⟩, ⟨18, 5⟩, false), (⟨167, 65536⟩, ⟨73, 20⟩, false), (⟨1353, 524288⟩, ⟨73, 20⟩, true), (⟨685, 262144⟩, ⟨73, 20⟩, true), (⟨2807, 1048576⟩, ⟨73, 20⟩, true), (⟨1471, 524288⟩, ⟨37, 10⟩, true)]), (⟨1571, 524288⟩, [(⟨879, 524288⟩, ⟨37, 10⟩, false), (⟨1225, 524288⟩, ⟨15, 4⟩, false), (⟨1571, 524288⟩, ⟨37, 10⟩, false), (⟨853, 262144⟩, ⟨15, 4⟩, true)]), (⟨4081, 1048576⟩, [(⟨643, 524288⟩, ⟨39, 10⟩, false), (⟨1109, 524288⟩, ⟨15, 4⟩, false), (⟨1575, 524288⟩, ⟨15, 4⟩, false), (⟨113, 32768⟩, ⟨15, 4⟩, false), (⟨4081, 1048576⟩, ⟨15, 4⟩, false), (⟨4351, 1048576⟩, ⟨39, 10⟩, false)]), (⟨745, 131072⟩, [(⟨27, 16384⟩, ⟨39, 10⟩, false), (⟨3139, 1048576⟩, ⟨15, 4⟩, false), (⟨2275, 524288⟩, ⟨15, 4⟩, false), (⟨5255, 1048576⟩, ⟨15, 4⟩, false), (⟨745, 131072⟩, ⟨15, 4⟩, false), (⟨3115, 524288⟩, ⟨77, 20⟩, false)]), (⟨1725, 262144⟩, [(⟨975, 524288⟩, ⟨4, 1⟩, false), (⟨225, 65536⟩, ⟨39, 10⟩, false), (⟨2625, 524288⟩, ⟨39, 10⟩, false), (⟨1725, 262144⟩, ⟨39, 10⟩, false), (⟨867, 131072⟩, ⟨57, 10⟩, true)]), (⟨245, 32768⟩, [(⟨1571, 524288⟩, ⟨39, 10⟩, false), (⟨1499, 262144⟩, ⟨15, 4⟩, false)])],
  [(⟨1129, 1048576⟩, [(⟨1129, 1048576⟩, ⟨18, 5⟩, false), (⟨753, 524288⟩, ⟨18, 5⟩, true)]), (⟨943, 524288⟩, [(⟨295, 262144⟩, ⟨37, 10⟩, false), (⟨943, 524288⟩, ⟨18, 5⟩, false), (⟨33, 16384⟩, ⟨73, 20⟩, true), (⟨2337, 1048576⟩, ⟨18, 5⟩, true)]), (⟨1321, 524288⟩, [(⟨97, 65536⟩, ⟨37, 10⟩, false), (⟨2097, 1048576⟩, ⟨37, 10⟩, false), (⟨1321, 524288⟩, ⟨18, 5⟩, false), (⟨3093, 1048576⟩, ⟨18, 5⟩, true)]), (⟨3399, 1048576⟩, [(⟨1925, 1048576⟩, ⟨73, 20⟩, false), (⟨1331, 524288⟩, ⟨37, 10⟩, false), (⟨1515, 524288⟩, ⟨73, 20⟩, false), (⟨3399, 1048576⟩, ⟨73, 20⟩, false), (⟨1925, 524288⟩, ⟨37, 10⟩, true)]), (⟨1039, 262144⟩, [(⟨1149, 524288⟩, ⟨18, 5⟩, false), (⟨1039, 262144⟩, ⟨18, 5⟩, false), (⟨1053, 262144⟩, ⟨73, 20⟩, true), (⟨4269, 1048576⟩, ⟨73, 20⟩, true), (⟨2191, 524288⟩, ⟨73, 20⟩, true), (⟨4607, 1048576⟩, ⟨37, 10⟩, true)]), (⟨307, 65536⟩, [(⟨1335, 524288⟩, ⟨37, 10⟩, false), (⟨3791, 1048576⟩, ⟨15, 4⟩, false), (⟨307, 65536⟩, ⟨37, 10⟩, false), (⟨5363, 1048576⟩, ⟨37, 10⟩, true)]), (⟨3213, 524288⟩, [(⟨239, 131072⟩, ⟨39, 10⟩, false), (⟨427, 131072⟩, ⟨15, 4⟩, false), (⟨4921, 1048576⟩, ⟨15, 4⟩, false), (⟨2837, 524288⟩, ⟨15, 4⟩, false), (⟨3213, 524288⟩, ⟨15, 4⟩, false), (⟨6877, 1048576⟩, ⟨39, 10⟩, false)]), (⟨9453, 1048576⟩, [(⟨2635, 1048576⟩, ⟨39, 10⟩, false), (⟨1227, 262144⟩, ⟨15, 4⟩, false), (⟨1795, 262144⟩, ⟨15, 4⟩, false), (⟨2079, 262144⟩, ⟨15, 4⟩, false), (⟨9453, 1048576⟩, ⟨37, 10⟩, false), (⟨619, 65536⟩, ⟨15, 4⟩, false)]), (⟨5483, 524288⟩, [(⟨743, 262144⟩, ⟨4, 1⟩, false), (⟨1401, 262144⟩, ⟨39, 10⟩, false), (⟨2059, 262144⟩, ⟨39, 10⟩, false), (⟨10867, 1048576⟩, ⟨39, 10⟩, false)]), (⟨195, 16384⟩, [(⟨2421, 524288⟩, ⟨79, 20⟩, false), (⟨4677, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨2969, 1048576⟩, [(⟨883, 524288⟩, ⟨73, 20⟩, false), (⟨37, 16384⟩, ⟨18, 5⟩, false), (⟨667, 262144⟩, ⟨73, 20⟩, false), (⟨2969, 1048576⟩, ⟨18, 5⟩, false), (⟨3575, 1048576⟩, ⟨18, 5⟩, true)]), (⟨529, 131072⟩, [(⟨1195, 524288⟩, ⟨37, 10⟩, false), (⟨529, 131072⟩, ⟨18, 5⟩, false), (⟨2419, 524288⟩, ⟨73, 20⟩, true)]), (⟨687, 131072⟩, [(⟨3015, 1048576⟩, ⟨37, 10⟩, false), (⟨133, 32768⟩, ⟨37, 10⟩, false), (⟨687, 131072⟩, ⟨18, 5⟩, false), (⟨3051, 524288⟩, ⟨37, 10⟩, true)]), (⟨4011, 524288⟩, [(⟨533, 131072⟩, ⟨73, 20⟩, false), (⟨6143, 1048576⟩, ⟨37, 10⟩, false), (⟨1653, 262144⟩, ⟨37, 10⟩, false), (⟨3541, 524288⟩, ⟨73, 20⟩, false), (⟨4011, 524288⟩, ⟨37, 10⟩, false), (⟨2157, 262144⟩, ⟨73, 20⟩, true)]), (⟨10549, 1048576⟩, [(⟨2757, 524288⟩, ⟨18, 5⟩, false), (⟨251, 32768⟩, ⟨15, 4⟩, false), (⟨4645, 524288⟩, ⟨15, 4⟩, false), (⟨10549, 1048576⟩, ⟨77, 20⟩, false), (⟨11155, 1048576⟩, ⟨79, 20⟩, false)]), (⟨3269, 262144⟩, [(⟨1691, 262144⟩, ⟨73, 20⟩, false), (⟨155, 16384⟩, ⟨15, 4⟩, false), (⟨3269, 262144⟩, ⟨77, 20⟩, false), (⟨6841, 524288⟩, ⟨39, 10⟩, false)]), (⟨7801, 524288⟩, [(⟨8013, 1048576⟩, ⟨37, 10⟩, false), (⟨369, 32768⟩, ⟨79, 20⟩, false), (⟨7801, 524288⟩, ⟨15, 4⟩, false), (⟨1013, 65536⟩, ⟨9, 2⟩, true)]), (⟨18129, 1048576⟩, [(⟨2341, 524288⟩, ⟨81, 20⟩, false), (⟨4483, 524288⟩, ⟨39, 10⟩, false), (⟨6625, 524288⟩, ⟨39, 10⟩, false), (⟨8767, 524288⟩, ⟨39, 10⟩, false)]), (⟨1291, 65536⟩, [(⟨3847, 524288⟩, ⟨79, 20⟩, false), (⟨15007, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨5085, 1048576⟩, [(⟨2891, 1048576⟩, ⟨73, 20⟩, false), (⟨997, 262144⟩, ⟨73, 20⟩, false), (⟨5085, 1048576⟩, ⟨18, 5⟩, false), (⟨2931, 524288⟩, ⟨18, 5⟩, true)]), (⟨919, 131072⟩, [(⟨251, 65536⟩, ⟨15, 4⟩, false), (⟨919, 131072⟩, ⟨18, 5⟩, false), (⟨8129, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2405, 262144⟩, [(⟨1285, 262144⟩, ⟨37, 10⟩, false), (⟨1845, 262144⟩, ⟨15, 4⟩, false), (⟨2405, 262144⟩, ⟨73, 20⟩, false), (⟨10397, 1048576⟩, ⟨15, 4⟩, true)]), (⟨3539, 262144⟩, [(⟨3695, 524288⟩, ⟨73, 20⟩, false), (⟨10773, 1048576⟩, ⟨15, 4⟩, false), (⟨3539, 262144⟩, ⟨73, 20⟩, false), (⟨14933, 1048576⟩, ⟨15, 4⟩, false)]), (⟨18691, 1048576⟩, [(⟨9639, 1048576⟩, ⟨73, 20⟩, false), (⟨14165, 1048576⟩, ⟨77, 20⟩, false), (⟨239, 16384⟩, ⟨77, 20⟩, false), (⟨4107, 262144⟩, ⟨77, 20⟩, false), (⟨18691, 1048576⟩, ⟨39, 10⟩, false), (⟨4867, 262144⟩, ⟨81, 20⟩, false)]), (⟨11613, 524288⟩, [(⟨6219, 1048576⟩, ⟨4, 1⟩, false), (⟨743, 65536⟩, ⟨77, 20⟩, false), (⟨17557, 1048576⟩, ⟨77, 20⟩, false), (⟨2549, 131072⟩, ⟨79, 20⟩, false), (⟨11613, 524288⟩, ⟨15, 4⟩, false), (⟨24003, 1048576⟩, ⟨39, 10⟩, false)]), (⟨13881, 524288⟩, [(⟨7069, 524288⟩, ⟨37, 10⟩, false), (⟨10475, 524288⟩, ⟨77, 20⟩, false), (⟨13881, 524288⟩, ⟨37, 10⟩, false), (⟨28539, 1048576⟩, ⟨93, 20⟩, true)]), (⟨903, 32768⟩, [(⟨3675, 262144⟩, ⟨37, 10⟩, false), (⟨10899, 524288⟩, ⟨39, 10⟩, false), (⟨903, 32768⟩, ⟨79, 20⟩, false), (⟨29673, 1048576⟩, ⟨119, 20⟩, true)]), (⟨15015, 524288⟩, [(⟨909, 65536⟩, ⟨15, 4⟩, false), (⟨337, 16384⟩, ⟨79, 20⟩, false), (⟨1787, 65536⟩, ⟨4, 1⟩, false)]), (⟨32297, 1048576⟩, [(⟨13967, 1048576⟩, ⟨77, 20⟩, false), (⟨2589, 131072⟩, ⟨4, 1⟩, false), (⟨13729, 524288⟩, ⟨81, 20⟩, false)]), (⟨1151, 32768⟩, [(⟨3205, 262144⟩, ⟨4, 1⟩, false), (⟨9503, 524288⟩, ⟨21, 5⟩, false), (⟨25191, 1048576⟩, ⟨83, 20⟩, false)])],
  [],
  [],
  [],
]

-- Gp Bernstein [1/2,5/8]: ['1277/83000', '91/166000', '1199/166000', '207831/2656000', '73807/1328000']

-- Gp Bernstein [5/8,1]:   ['73807/1328000', '1738331/2656000', '1715421/664000', '35951/10375', '118777/83000']

def cert18_b1_ymax : QPair := ⟨555, 1024⟩

def cert18_b1_Gp : QPair := ⟨2419, 1000⟩

def cert18_b1_pair1 : List (QPair × QPair × QPair) := [(⟨555, 8192⟩, ⟨1, 1⟩, ⟨26113, 65536⟩), (⟨1665, 16384⟩, ⟨65415, 65536⟩, ⟨29583, 65536⟩), (⟨3885, 32768⟩, ⟨32639, 32768⟩, ⟨3873, 8192⟩), (⟨555, 4096⟩, ⟨32597, 32768⟩, ⟨32233, 65536⟩), (⟨4995, 32768⟩, ⟨16275, 16384⟩, ⟨16679, 32768⟩), (⟨10545, 65536⟩, ⟨32499, 32768⟩, ⟨16941, 32768⟩), (⟨2775, 16384⟩, ⟨4059, 4096⟩, ⟨34383, 65536⟩), (⟨11655, 65536⟩, ⟨8111, 8192⟩, ⟨34863, 65536⟩), (⟨6105, 32768⟩, ⟨64831, 65536⟩, ⟨35323, 65536⟩), (⟨24975, 131072⟩, ⟨64771, 65536⟩, ⟨35547, 65536⟩), (⟨12765, 65536⟩, ⟨16185, 16384⟩, ⟨17883, 32768⟩), (⟨26085, 131072⟩, ⟨64709, 65536⟩, ⟨8995, 16384⟩), (⟨1665, 8192⟩, ⟨32339, 32768⟩, ⟨36191, 65536⟩), (⟨27195, 131072⟩, ⟨32323, 32768⟩, ⟨18199, 32768⟩), (⟨13875, 65536⟩, ⟨32307, 32768⟩, ⟨36601, 65536⟩), (⟨28305, 131072⟩, ⟨64581, 65536⟩, ⟨36801, 65536⟩), (⟨57165, 262144⟩, ⟨16137, 16384⟩, ⟨36899, 65536⟩), (⟨7215, 32768⟩, ⟨64531, 65536⟩, ⟨36997, 65536⟩), (⟨58275, 262144⟩, ⟨64515, 65536⟩, ⟨18547, 32768⟩), (⟨29415, 131072⟩, ⟨32249, 32768⟩, ⟨18595, 32768⟩), (⟨59385, 262144⟩, ⟨64481, 65536⟩, ⟨37285, 65536⟩), (⟨14985, 65536⟩, ⟨4029, 4096⟩, ⟨37379, 65536⟩), (⟨60495, 262144⟩, ⟨64447, 65536⟩, ⟨37473, 65536⟩), (⟨30525, 131072⟩, ⟨64429, 65536⟩, ⟨37565, 65536⟩), (⟨61605, 262144⟩, ⟨16103, 16384⟩, ⟨37657, 65536⟩), (⟨3885, 16384⟩, ⟨64395, 65536⟩, ⟨37749, 65536⟩), (⟨62715, 262144⟩, ⟨64377, 65536⟩, ⟨37839, 65536⟩), (⟨31635, 131072⟩, ⟨64359, 65536⟩, ⟨37929, 65536⟩), (⟨63825, 262144⟩, ⟨32171, 32768⟩, ⟨19009, 32768⟩), (⟨16095, 65536⟩, ⟨16081, 16384⟩, ⟨19053, 32768⟩), (⟨64935, 262144⟩, ⟨32153, 32768⟩, ⟨38193, 65536⟩), (⟨32745, 131072⟩, ⟨2009, 2048⟩, ⟨4785, 8192⟩), (⟨66045, 262144⟩, ⟨32135, 32768⟩, ⟨38367, 65536⟩), (⟨8325, 32768⟩, ⟨16063, 16384⟩, ⟨9613, 16384⟩), (⟨67155, 262144⟩, ⟨64233, 65536⟩, ⟨38537, 65536⟩), (⟨33855, 131072⟩, ⟨64215, 65536⟩, ⟨38621, 65536⟩), (⟨68265, 262144⟩, ⟨64197, 65536⟩, ⟨38705, 65536⟩), (⟨17205, 65536⟩, ⟨32089, 32768⟩, ⟨38787, 65536⟩), (⟨69375, 262144⟩, ⟨64159, 65536⟩, ⟨19435, 32768⟩), (⟨34965, 131072⟩, ⟨64141, 65536⟩, ⟨38951, 65536⟩), (⟨70485, 262144⟩, ⟨32061, 32768⟩, ⟨4879, 8192⟩), (⟨555, 2048⟩, ⟨64103, 65536⟩, ⟨39113, 65536⟩), (⟨71595, 262144⟩, ⟨16021, 16384⟩, ⟨39193, 65536⟩), (⟨36075, 131072⟩, ⟨64065, 65536⟩, ⟨4909, 8192⟩), (⟨72705, 262144⟩, ⟨32023, 32768⟩, ⟨39351, 65536⟩), (⟨18315, 65536⟩, ⟨64027, 65536⟩, ⟨39429, 65536⟩), (⟨73815, 262144⟩, ⟨64007, 65536⟩, ⟨19753, 32768⟩), (⟨37185, 131072⟩, ⟨15997, 16384⟩, ⟨39583, 65536⟩), (⟨74925, 262144⟩, ⟨1999, 2048⟩, ⟨9915, 16384⟩), (⟨9435, 32768⟩, ⟨63949, 65536⟩, ⟨4967, 8192⟩), (⟨76035, 262144⟩, ⟨63929, 65536⟩, ⟨39811, 65536⟩), (⟨38295, 131072⟩, ⟨31955, 32768⟩, ⟨19943, 32768⟩), (⟨77145, 262144⟩, ⟨31945, 32768⟩, ⟨4995, 8192⟩), (⟨19425, 65536⟩, ⟨31935, 32768⟩, ⟨20017, 32768⟩), (⟨39405, 131072⟩, ⟨31925, 32768⟩, ⟨10045, 16384⟩), (⟨4995, 16384⟩, ⟨31905, 32768⟩, ⟨10081, 16384⟩), (⟨40515, 131072⟩, ⟨63769, 65536⟩, ⟨20233, 32768⟩), (⟨20535, 65536⟩, ⟨3983, 4096⟩, ⟨20303, 32768⟩), (⟨41625, 131072⟩, ⟨63687, 65536⟩, ⟨40745, 65536⟩), (⟨10545, 32768⟩, ⟨31823, 32768⟩, ⟨40881, 65536⟩), (⟨42735, 131072⟩, ⟨15901, 16384⟩, ⟨5127, 8192⟩), (⟨21645, 65536⟩, ⟨31781, 32768⟩, ⟨41149, 65536⟩), (⟨2775, 8192⟩, ⟨1985, 2048⟩, ⟨20705, 32768⟩), (⟨22755, 65536⟩, ⟨31717, 32768⟩, ⟨41665, 65536⟩), (⟨11655, 32768⟩, ⟨15837, 16384⟩, ⟨41913, 65536⟩), (⟨23865, 65536⟩, ⟨15815, 16384⟩, ⟨42155, 65536⟩), (⟨6105, 16384⟩, ⟨63171, 65536⟩, ⟨5299, 8192⟩), (⟨12765, 32768⟩, ⟨7885, 8192⟩, ⟨42849, 65536⟩), (⟨1665, 4096⟩, ⟨62897, 65536⟩, ⟨21643, 32768⟩), (⟨13875, 32768⟩, ⟨62709, 65536⟩, ⟨43705, 65536⟩), (⟨7215, 16384⟩, ⟨15629, 16384⟩, ⟨22053, 32768⟩), (⟨3885, 8192⟩, ⟨62319, 65536⟩, ⟨11215, 16384⟩), (⟨8325, 16384⟩, ⟨61913, 65536⟩, ⟨45557, 65536⟩), (⟨555, 1024⟩, ⟨61489, 65536⟩, ⟨11551, 16384⟩)]

def cert18_b1_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨555, 1024⟩, ⟨8237, 8192⟩, ⟨21993, 65536⟩), (⟨1, 16⟩, ⟨555, 1024⟩, ⟨8195, 8192⟩, ⟨27435, 65536⟩), (⟨3, 32⟩, ⟨553, 1024⟩, ⟨32611, 32768⟩, ⟨31103, 65536⟩), (⟨1, 8⟩, ⟨551, 1024⟩, ⟨16221, 16384⟩, ⟨16957, 32768⟩), (⟨5, 32⟩, ⟨137, 256⟩, ⟨64545, 65536⟩, ⟨4525, 8192⟩), (⟨3, 16⟩, ⟨17, 32⟩, ⟨64203, 65536⟩, ⟨2383, 4096⟩), (⟨7, 32⟩, ⟨539, 1024⟩, ⟨63859, 65536⟩, ⟨2487, 4096⟩), (⟨1, 4⟩, ⟨267, 512⟩, ⟨15879, 16384⟩, ⟨20627, 32768⟩), (⟨9, 32⟩, ⟨529, 1024⟩, ⟨63173, 65536⟩, ⟨21277, 32768⟩), (⟨19, 64⟩, ⟨523, 1024⟩, ⟨62733, 65536⟩, ⟨43153, 65536⟩), (⟨5, 16⟩, ⟨65, 128⟩, ⟨15641, 16384⟩, ⟨21861, 32768⟩), (⟨21, 64⟩, ⟨517, 1024⟩, ⟨15599, 16384⟩, ⟨5533, 8192⟩), (⟨11, 32⟩, ⟨513, 1024⟩, ⟨3889, 4096⟩, ⟨44781, 65536⟩), (⟨23, 64⟩, ⟨255, 512⟩, ⟨62057, 65536⟩, ⟨45249, 65536⟩), (⟨3, 8⟩, ⟨507, 1024⟩, ⟨30945, 32768⟩, ⟨45719, 65536⟩), (⟨25, 64⟩, ⟨503, 1024⟩, ⟨61719, 65536⟩, ⟨46167, 65536⟩), (⟨13, 32⟩, ⟨125, 256⟩, ⟨61553, 65536⟩, ⟨23299, 32768⟩), (⟨27, 64⟩, ⟨497, 1024⟩, ⟨61387, 65536⟩, ⟨47011, 65536⟩), (⟨7, 16⟩, ⟨493, 1024⟩, ⟨30609, 32768⟩, ⟨47407, 65536⟩), (⟨29, 64⟩, ⟨245, 512⟩, ⟨30527, 32768⟩, ⟨47789, 65536⟩), (⟨15, 32⟩, ⟨243, 512⟩, ⟨30443, 32768⟩, ⟨48155, 65536⟩), (⟨31, 64⟩, ⟨483, 1024⟩, ⟨30361, 32768⟩, ⟨48509, 65536⟩), (⟨1, 2⟩, ⟨479, 1024⟩, ⟨15139, 16384⟩, ⟨3053, 4096⟩), (⟨33, 64⟩, ⟨119, 256⟩, ⟨30197, 32768⟩, ⟨49177, 65536⟩), (⟨17, 32⟩, ⟨59, 128⟩, ⟨60229, 65536⟩, ⟨49493, 65536⟩), (⟨35, 64⟩, ⟨469, 1024⟩, ⟨15017, 16384⟩, ⟨6225, 8192⟩), (⟨9, 16⟩, ⟨465, 1024⟩, ⟨59905, 65536⟩, ⟨25047, 32768⟩), (⟨37, 64⟩, ⟨231, 512⟩, ⟨29873, 32768⟩, ⟨50381, 65536⟩), (⟨19, 32⟩, ⟨229, 512⟩, ⟨931, 1024⟩, ⟨1583, 2048⟩), (⟨39, 64⟩, ⟨455, 1024⟩, ⟨29713, 32768⟩, ⟨50925, 65536⟩), (⟨5, 8⟩, ⟨451, 1024⟩, ⟨29633, 32768⟩, ⟨51183, 65536⟩), (⟨41, 64⟩, ⟨7, 16⟩, ⟨29555, 32768⟩, ⟨51435, 65536⟩), (⟨21, 32⟩, ⟨111, 256⟩, ⟨58951, 65536⟩, ⟨51677, 65536⟩), (⟨43, 64⟩, ⟨441, 1024⟩, ⟨58797, 65536⟩, ⟨25957, 32768⟩), (⟨11, 16⟩, ⟨437, 1024⟩, ⟨3665, 4096⟩, ⟨26071, 32768⟩), (⟨45, 64⟩, ⟨217, 512⟩, ⟨7311, 8192⟩, ⟨52365, 65536⟩), (⟨23, 32⟩, ⟨431, 1024⟩, ⟨58337, 65536⟩, ⟨26291, 32768⟩), (⟨47, 64⟩, ⟨427, 1024⟩, ⟨29091, 32768⟩, ⟨26395, 32768⟩), (⟨3, 4⟩, ⟨53, 128⟩, ⟨58033, 65536⟩, ⟨52995, 65536⟩), (⟨49, 64⟩, ⟨105, 256⟩, ⟨7235, 8192⟩, ⟨53191, 65536⟩), (⟨99, 128⟩, ⟨417, 1024⟩, ⟨28857, 32768⟩, ⟨13321, 16384⟩), (⟨25, 32⟩, ⟨415, 1024⟩, ⟨57639, 65536⟩, ⟨26689, 32768⟩), (⟨101, 128⟩, ⟨207, 512⟩, ⟨1799, 2048⟩, ⟨53475, 65536⟩), (⟨51, 64⟩, ⟨103, 256⟩, ⟨57493, 65536⟩, ⟨26783, 32768⟩), (⟨103, 128⟩, ⟨411, 1024⟩, ⟨57423, 65536⟩, ⟨13415, 16384⟩), (⟨13, 16⟩, ⟨409, 1024⟩, ⟨14337, 16384⟩, ⟨53749, 65536⟩), (⟨105, 128⟩, ⟨407, 1024⟩, ⟨28637, 32768⟩, ⟨53837, 65536⟩), (⟨53, 64⟩, ⟨203, 512⟩, ⟨14301, 16384⟩, ⟨53927, 65536⟩), (⟨107, 128⟩, ⟨101, 256⟩, ⟨57131, 65536⟩, ⟨54013, 65536⟩), (⟨27, 32⟩, ⟨201, 512⟩, ⟨57057, 65536⟩, ⟨54097, 65536⟩), (⟨109, 128⟩, ⟨401, 1024⟩, ⟨14247, 16384⟩, ⟨6773, 8192⟩), (⟨55, 64⟩, ⟨399, 1024⟩, ⟨56915, 65536⟩, ⟨27133, 32768⟩), (⟨111, 128⟩, ⟨199, 512⟩, ⟨28423, 32768⟩, ⟨54351, 65536⟩), (⟨7, 8⟩, ⟨99, 256⟩, ⟨28387, 32768⟩, ⟨27215, 32768⟩), (⟨113, 128⟩, ⟨395, 1024⟩, ⟨28353, 32768⟩, ⟨54513, 65536⟩), (⟨57, 64⟩, ⟨393, 1024⟩, ⟨56633, 65536⟩, ⟨27295, 32768⟩), (⟨115, 128⟩, ⟨391, 1024⟩, ⟨56561, 65536⟩, ⟨54667, 65536⟩), (⟨29, 32⟩, ⟨195, 512⟩, ⟨28247, 32768⟩, ⟨27373, 32768⟩), (⟨59, 64⟩, ⟨97, 256⟩, ⟨14109, 16384⟩, ⟨27451, 32768⟩), (⟨15, 16⟩, ⟨385, 1024⟩, ⟨28149, 32768⟩, ⟨27525, 32768⟩), (⟨61, 64⟩, ⟨191, 512⟩, ⟨1755, 2048⟩, ⟨55195, 65536⟩), (⟨31, 32⟩, ⟨379, 1024⟩, ⟨56023, 65536⟩, ⟨6917, 8192⟩), (⟨63, 64⟩, ⟨47, 128⟩, ⟨3493, 4096⟩, ⟨55473, 65536⟩), (⟨1, 1⟩, ⟨373, 1024⟩, ⟨55753, 65536⟩, ⟨55607, 65536⟩)]

/-! #### `cert18_b2` (`n = 18`, `S ≤ 347/500`, `M₄ = 1159/1000`, `Gp = 491/200`, gain `+4.5432` nats) -/

def cert18_b2_Bp : List QPair := [⟨1, 29241⟩, ⟨16, 104329⟩, ⟨9, 23104⟩, ⟨64, 81225⟩, ⟨25, 17689⟩, ⟨144, 61009⟩, ⟨49, 12996⟩, ⟨256, 43681⟩, ⟨295, 32768⟩, ⟨903, 65536⟩, ⟨1391, 65536⟩, ⟨541, 16384⟩, ⟨215, 4096⟩, ⟨5713, 65536⟩, ⟨225, 1444⟩, ⟨1024, 3249⟩, ⟨289, 361⟩]
def cert18_b2_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨111, 262144⟩, [(⟨231, 524288⟩, ⟨73, 20⟩, false)]), (⟨539, 1048576⟩, [(⟨557, 1048576⟩, ⟨18, 5⟩, false)]), (⟨317, 524288⟩, [(⟨317, 524288⟩, ⟨18, 5⟩, false), (⟨163, 262144⟩, ⟨18, 5⟩, true)]), (⟨103, 131072⟩, [(⟨571, 1048576⟩, ⟨37, 10⟩, false), (⟨103, 131072⟩, ⟨73, 20⟩, false), (⟨421, 524288⟩, ⟨73, 20⟩, true)]), (⟨507, 524288⟩, [(⟨331, 524288⟩, ⟨18, 5⟩, false), (⟨419, 524288⟩, ⟨73, 20⟩, false), (⟨507, 524288⟩, ⟨73, 20⟩, false), (⟨129, 131072⟩, ⟨37, 10⟩, true)]), (⟨1109, 1048576⟩, [(⟨177, 262144⟩, ⟨73, 20⟩, false), (⟨1109, 1048576⟩, ⟨73, 20⟩, false), (⟨1127, 1048576⟩, ⟨37, 10⟩, true)]), (⟨301, 262144⟩, [(⟨377, 524288⟩, ⟨37, 10⟩, false), (⟨979, 1048576⟩, ⟨37, 10⟩, false), (⟨273, 262144⟩, ⟨15, 4⟩, false), (⟨287, 262144⟩, ⟨37, 10⟩, false), (⟨301, 262144⟩, ⟨73, 20⟩, false), (⟨611, 524288⟩, ⟨73, 20⟩, true)]), (⟨697, 524288⟩, [(⟨423, 524288⟩, ⟨73, 20⟩, false), (⟨35, 32768⟩, ⟨37, 10⟩, false), (⟨697, 524288⟩, ⟨37, 10⟩, false), (⟨353, 262144⟩, ⟨37, 10⟩, true)]), (⟨887, 524288⟩, [(⟨257, 262144⟩, ⟨73, 20⟩, false), (⟨1401, 1048576⟩, ⟨15, 4⟩, false), (⟨397, 262144⟩, ⟨15, 4⟩, false), (⟨887, 524288⟩, ⟨15, 4⟩, false), (⟨7, 4096⟩, ⟨39, 10⟩, false)]), (⟨1267, 524288⟩, [(⟨103, 131072⟩, ⟨37, 10⟩, false), (⟨697, 524288⟩, ⟨15, 4⟩, false), (⟨491, 262144⟩, ⟨15, 4⟩, false), (⟨2249, 1048576⟩, ⟨15, 4⟩, false), (⟨1267, 524288⟩, ⟨37, 10⟩, false), (⟨319, 131072⟩, ⟨39, 10⟩, false)]), (⟨1457, 524288⟩, [(⟨227, 262144⟩, ⟨4, 1⟩, false), (⟨1577, 1048576⟩, ⟨39, 10⟩, false), (⟨1123, 524288⟩, ⟨39, 10⟩, false), (⟨1457, 524288⟩, ⟨39, 10⟩, false), (⟨733, 262144⟩, ⟨11, 2⟩, true)]), (⟨3295, 1048576⟩, [(⟨175, 131072⟩, ⟨77, 20⟩, false), (⟨2573, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨219, 262144⟩, [(⟨155, 262144⟩, ⟨18, 5⟩, false), (⟨171, 262144⟩, ⟨73, 20⟩, false), (⟨179, 262144⟩, ⟨18, 5⟩, false), (⟨187, 262144⟩, ⟨18, 5⟩, false), (⟨219, 262144⟩, ⟨18, 5⟩, false), (⟨939, 1048576⟩, ⟨18, 5⟩, true)]), (⟨1171, 1048576⟩, [(⟨191, 262144⟩, ⟨18, 5⟩, false), (⟨1171, 1048576⟩, ⟨18, 5⟩, false), (⟨617, 524288⟩, ⟨37, 10⟩, true)]), (⟨733, 524288⟩, [(⟨907, 1048576⟩, ⟨37, 10⟩, false), (⟨593, 524288⟩, ⟨37, 10⟩, false), (⟨157, 131072⟩, ⟨37, 10⟩, false), (⟨663, 524288⟩, ⟨18, 5⟩, false), (⟨733, 524288⟩, ⟨73, 20⟩, false), (⟨1529, 1048576⟩, ⟨37, 10⟩, true)]), (⟨807, 524288⟩, [(⟨979, 1048576⟩, ⟨73, 20⟩, false), (⟨807, 524288⟩, ⟨73, 20⟩, false), (⟨1677, 1048576⟩, ⟨15, 4⟩, true)]), (⟨1761, 1048576⟩, [(⟨525, 524288⟩, ⟨73, 20⟩, false), (⟨703, 524288⟩, ⟨37, 10⟩, false), (⟨99, 65536⟩, ⟨15, 4⟩, false), (⟨1761, 1048576⟩, ⟨73, 20⟩, false), (⟨57, 32768⟩, ⟨73, 20⟩, true)]), (⟨257, 131072⟩, [(⟨597, 524288⟩, ⟨37, 10⟩, false), (⟨1625, 1048576⟩, ⟨15, 4⟩, false), (⟨257, 131072⟩, ⟨37, 10⟩, false), (⟨2119, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1323, 524288⟩, [(⟨1481, 1048576⟩, ⟨18, 5⟩, false), (⟨129, 65536⟩, ⟨15, 4⟩, false), (⟨2355, 1048576⟩, ⟨15, 4⟩, false), (⟨1323, 524288⟩, ⟨15, 4⟩, false), (⟨2709, 1048576⟩, ⟨39, 10⟩, false)]), (⟨3827, 1048576⟩, [(⟨585, 524288⟩, ⟨77, 20⟩, false), (⟨257, 131072⟩, ⟨15, 4⟩, false), (⟨1471, 524288⟩, ⟨15, 4⟩, false), (⟨423, 131072⟩, ⟨77, 20⟩, false), (⟨3827, 1048576⟩, ⟨15, 4⟩, false), (⟨1945, 524288⟩, ⟨39, 10⟩, false)]), (⟨2209, 524288⟩, [(⟨653, 524288⟩, ⟨4, 1⟩, false), (⟨2343, 1048576⟩, ⟨39, 10⟩, false), (⟨845, 262144⟩, ⟨39, 10⟩, false), (⟨2209, 524288⟩, ⟨39, 10⟩, false), (⟨1119, 262144⟩, ⟨113, 20⟩, true)]), (⟨313, 65536⟩, [(⟨1035, 524288⟩, ⟨39, 10⟩, false), (⟨3885, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨395, 524288⟩, [(⟨395, 524288⟩, ⟨18, 5⟩, false), (⟨241, 262144⟩, ⟨18, 5⟩, true)]), (⟨629, 524288⟩, [(⟨417, 524288⟩, ⟨18, 5⟩, false), (⟨629, 524288⟩, ⟨18, 5⟩, false), (⟨179, 131072⟩, ⟨73, 20⟩, true)]), (⟨863, 524288⟩, [(⟨133, 131072⟩, ⟨73, 20⟩, false), (⟨1395, 1048576⟩, ⟨37, 10⟩, false), (⟨863, 524288⟩, ⟨18, 5⟩, false), (⟨475, 262144⟩, ⟨73, 20⟩, true)]), (⟨1097, 524288⟩, [(⟨647, 524288⟩, ⟨73, 20⟩, false), (⟨109, 65536⟩, ⟨73, 20⟩, false), (⟨1969, 1048576⟩, ⟨18, 5⟩, false), (⟨1097, 524288⟩, ⟨18, 5⟩, false), (⟨37, 16384⟩, ⟨73, 20⟩, true)]), (⟨607, 262144⟩, [(⟨11, 8192⟩, ⟨37, 10⟩, false), (⟨959, 524288⟩, ⟨37, 10⟩, false), (⟨607, 262144⟩, ⟨37, 10⟩, false), (⟨1301, 524288⟩, ⟨37, 10⟩, true)]), (⟨1331, 524288⟩, [(⟨761, 524288⟩, ⟨73, 20⟩, false), (⟨523, 262144⟩, ⟨73, 20⟩, false), (⟨1331, 524288⟩, ⟨73, 20⟩, false), (⟨709, 262144⟩, ⟨73, 20⟩, true)]), (⟨1565, 524288⟩, [(⟨219, 131072⟩, ⟨73, 20⟩, false), (⟨2441, 1048576⟩, ⟨15, 4⟩, false), (⟨1565, 524288⟩, ⟨73, 20⟩, false), (⟨413, 131072⟩, ⟨37, 10⟩, true)]), (⟨4065, 1048576⟩, [(⟨1283, 1048576⟩, ⟨39, 10⟩, false), (⟨1105, 524288⟩, ⟨15, 4⟩, false), (⟨1569, 524288⟩, ⟨37, 10⟩, false), (⟨1801, 524288⟩, ⟨15, 4⟩, false), (⟨4065, 1048576⟩, ⟨15, 4⟩, false), (⟨4239, 1048576⟩, ⟨39, 10⟩, false)]), (⟨371, 65536⟩, [(⟨861, 524288⟩, ⟨77, 20⟩, false), (⟨3127, 1048576⟩, ⟨15, 4⟩, false), (⟨1133, 262144⟩, ⟨15, 4⟩, false), (⟨2617, 524288⟩, ⟨15, 4⟩, false), (⟨371, 65536⟩, ⟨37, 10⟩, false), (⟨3055, 524288⟩, ⟨77, 20⟩, false)]), (⟨859, 131072⟩, [(⟨1943, 1048576⟩, ⟨4, 1⟩, false), (⟨1793, 524288⟩, ⟨39, 10⟩, false), (⟨5229, 1048576⟩, ⟨77, 20⟩, false), (⟨859, 131072⟩, ⟨39, 10⟩, false), (⟨215, 32768⟩, ⟨23, 4⟩, true)]), (⟨61, 8192⟩, [(⟨779, 262144⟩, ⟨39, 10⟩, false), (⟨743, 131072⟩, ⟨15, 4⟩, false)])],
  [(⟨561, 524288⟩, [(⟨561, 524288⟩, ⟨18, 5⟩, false), (⟨705, 524288⟩, ⟨18, 5⟩, true)]), (⟨117, 65536⟩, [(⟨1173, 1048576⟩, ⟨73, 20⟩, false), (⟨761, 524288⟩, ⟨73, 20⟩, false), (⟨117, 65536⟩, ⟨18, 5⟩, false), (⟨135, 65536⟩, ⟨73, 20⟩, true)]), (⟨1311, 524288⟩, [(⟨771, 524288⟩, ⟨73, 20⟩, false), (⟨1041, 524288⟩, ⟨73, 20⟩, false), (⟨1311, 524288⟩, ⟨18, 5⟩, false), (⟨1455, 524288⟩, ⟨73, 20⟩, true)]), (⟨3371, 1048576⟩, [(⟨239, 131072⟩, ⟨73, 20⟩, false), (⟨1321, 524288⟩, ⟨73, 20⟩, false), (⟨1503, 524288⟩, ⟨73, 20⟩, false), (⟨3371, 1048576⟩, ⟨18, 5⟩, false), (⟨3659, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1873, 524288⟩, [(⟨131, 65536⟩, ⟨37, 10⟩, false), (⟨2921, 1048576⟩, ⟨37, 10⟩, false), (⟨1873, 524288⟩, ⟨37, 10⟩, false), (⟨2017, 524288⟩, ⟨37, 10⟩, true)]), (⟨515, 131072⟩, [(⟨285, 131072⟩, ⟨18, 5⟩, false), (⟨515, 131072⟩, ⟨18, 5⟩, false), (⟨551, 131072⟩, ⟨73, 20⟩, true)]), (⟨2435, 524288⟩, [(⟨1325, 524288⟩, ⟨73, 20⟩, false), (⟨235, 65536⟩, ⟨15, 4⟩, false), (⟨2435, 524288⟩, ⟨73, 20⟩, false), (⟨2579, 524288⟩, ⟨37, 10⟩, true)]), (⟨3185, 524288⟩, [(⟨949, 524288⟩, ⟨39, 10⟩, false), (⟨3389, 1048576⟩, ⟨15, 4⟩, false), (⟨305, 65536⟩, ⟨37, 10⟩, false), (⟨5625, 1048576⟩, ⟨15, 4⟩, false), (⟨3185, 524288⟩, ⟨15, 4⟩, false), (⟨3329, 524288⟩, ⟨39, 10⟩, false)]), (⟨9369, 1048576⟩, [(⟨2615, 1048576⟩, ⟨77, 20⟩, false), (⟨2433, 524288⟩, ⟨15, 4⟩, false), (⟨3559, 524288⟩, ⟨15, 4⟩, false), (⟨2061, 262144⟩, ⟨15, 4⟩, false), (⟨9369, 1048576⟩, ⟨37, 10⟩, false), (⟨9657, 1048576⟩, ⟨15, 4⟩, false)]), (⟨2717, 262144⟩, [(⟨1479, 524288⟩, ⟨4, 1⟩, false), (⟨2787, 524288⟩, ⟨39, 10⟩, false), (⟨4095, 524288⟩, ⟨77, 20⟩, false), (⟨10807, 1048576⟩, ⟨39, 10⟩, false)]), (⟨773, 65536⟩, [(⟨2409, 524288⟩, ⟨39, 10⟩, false), (⟨7063, 1048576⟩, ⟨83, 20⟩, false), (⟨2327, 262144⟩, ⟨83, 20⟩, false)])],
  [(⟨2939, 1048576⟩, [(⟨875, 524288⟩, ⟨18, 5⟩, false), (⟨293, 131072⟩, ⟨18, 5⟩, false), (⟨1321, 524288⟩, ⟨73, 20⟩, false), (⟨2939, 1048576⟩, ⟨18, 5⟩, false), (⟨1619, 524288⟩, ⟨18, 5⟩, true)]), (⟨1047, 262144⟩, [(⟨37, 16384⟩, ⟨37, 10⟩, false), (⟨1639, 524288⟩, ⟨37, 10⟩, false), (⟨1047, 262144⟩, ⟨73, 20⟩, false), (⟨4487, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1359, 262144⟩, [(⟨1493, 524288⟩, ⟨73, 20⟩, false), (⟨4211, 1048576⟩, ⟨37, 10⟩, false), (⟨1359, 262144⟩, ⟨18, 5⟩, false), (⟨5735, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1671, 262144⟩, [(⟨1801, 524288⟩, ⟨73, 20⟩, false), (⟨5143, 1048576⟩, ⟨73, 20⟩, false), (⟨2957, 524288⟩, ⟨15, 4⟩, false), (⟨1671, 262144⟩, ⟨73, 20⟩, false), (⟨6983, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1983, 262144⟩, [(⟨1055, 262144⟩, ⟨37, 10⟩, false), (⟨1519, 262144⟩, ⟨15, 4⟩, false), (⟨1983, 262144⟩, ⟨37, 10⟩, false), (⟨8231, 1048576⟩, ⟨15, 4⟩, true)]), (⟨10429, 1048576⟩, [(⟨5455, 1048576⟩, ⟨18, 5⟩, false), (⟨3971, 524288⟩, ⟨15, 4⟩, false), (⟨4593, 524288⟩, ⟨15, 4⟩, false), (⟨10429, 1048576⟩, ⟨77, 20⟩, false), (⟨1341, 131072⟩, ⟨79, 20⟩, false)]), (⟨6463, 524288⟩, [(⟨893, 262144⟩, ⟨79, 20⟩, false), (⟨3345, 524288⟩, ⟨15, 4⟩, false), (⟨613, 65536⟩, ⟨15, 4⟩, false), (⟨6463, 524288⟩, ⟨15, 4⟩, false), (⟨13225, 1048576⟩, ⟨39, 10⟩, false)]), (⟨7711, 524288⟩, [(⟨1981, 262144⟩, ⟨73, 20⟩, false), (⟨11673, 1048576⟩, ⟨39, 10⟩, false), (⟨7711, 524288⟩, ⟨37, 10⟩, false), (⟨15721, 1048576⟩, ⟨89, 20⟩, true)]), (⟨8335, 524288⟩, [(⟨8541, 1048576⟩, ⟨37, 10⟩, false), (⟨6303, 524288⟩, ⟨39, 10⟩, false), (⟨8335, 524288⟩, ⟨39, 10⟩, false), (⟨16969, 1048576⟩, ⟨113, 20⟩, true)]), (⟨17919, 1048576⟩, [(⟨129, 16384⟩, ⟨15, 4⟩, false), (⟨12185, 1048576⟩, ⟨4, 1⟩, false), (⟨8057, 524288⟩, ⟨81, 20⟩, false)]), (⟨319, 16384⟩, [(⟨7621, 1048576⟩, ⟨79, 20⟩, false), (⟨11243, 1048576⟩, ⟨83, 20⟩, false), (⟨14865, 1048576⟩, ⟨83, 20⟩, false)])],
  [(⟨5027, 1048576⟩, [(⟨1431, 524288⟩, ⟨73, 20⟩, false), (⟨493, 131072⟩, ⟨73, 20⟩, false), (⟨5027, 1048576⟩, ⟨18, 5⟩, false), (⟨5219, 1048576⟩, ⟨18, 5⟩, true)]), (⟨3633, 524288⟩, [(⟨993, 262144⟩, ⟨15, 4⟩, false), (⟨3633, 524288⟩, ⟨18, 5⟩, false), (⟨3729, 524288⟩, ⟨15, 4⟩, true)]), (⟨297, 32768⟩, [(⟨2541, 524288⟩, ⟨37, 10⟩, false), (⟨7293, 1048576⟩, ⟨15, 4⟩, false), (⟨297, 32768⟩, ⟨73, 20⟩, false), (⟨303, 32768⟩, ⟨15, 4⟩, true)]), (⟨6991, 524288⟩, [(⟨913, 131072⟩, ⟨73, 20⟩, false), (⟨10643, 1048576⟩, ⟨15, 4⟩, false), (⟨6991, 524288⟩, ⟨73, 20⟩, false), (⟨7087, 524288⟩, ⟨37, 10⟩, true)]), (⟨18459, 1048576⟩, [(⟨2381, 262144⟩, ⟨73, 20⟩, false), (⟨1749, 131072⟩, ⟨77, 20⟩, false), (⟨15109, 1048576⟩, ⟨77, 20⟩, false), (⟨8113, 524288⟩, ⟨77, 20⟩, false), (⟨18459, 1048576⟩, ⟨39, 10⟩, false), (⟨18651, 1048576⟩, ⟨81, 20⟩, false)]), (⟨2867, 131072⟩, [(⟨1537, 262144⟩, ⟨4, 1⟩, false), (⟨367, 32768⟩, ⟨77, 20⟩, false), (⟨4335, 262144⟩, ⟨77, 20⟩, false), (⟨10069, 524288⟩, ⟨79, 20⟩, false), (⟨2867, 131072⟩, ⟨15, 4⟩, false), (⟨2891, 131072⟩, ⟨39, 10⟩, false)]), (⟨13707, 524288⟩, [(⟨13965, 1048576⟩, ⟨37, 10⟩, false), (⟨10345, 524288⟩, ⟨77, 20⟩, false), (⟨13707, 524288⟩, ⟨37, 10⟩, false), (⟨13803, 524288⟩, ⟨93, 20⟩, true)]), (⟨28533, 1048576⟩, [(⟨1815, 131072⟩, ⟨37, 10⟩, false), (⟨10763, 524288⟩, ⟨39, 10⟩, false), (⟨28533, 1048576⟩, ⟨79, 20⟩, false), (⟨28725, 1048576⟩, ⟨119, 20⟩, true)]), (⟨7413, 262144⟩, [(⟨7187, 524288⟩, ⟨15, 4⟩, false), (⟨333, 16384⟩, ⟨79, 20⟩, false), (⟨28251, 1048576⟩, ⟨4, 1⟩, false)]), (⟨31891, 1048576⟩, [(⟨6903, 524288⟩, ⟨77, 20⟩, false), (⟨20469, 1048576⟩, ⟨4, 1⟩, false), (⟨6783, 262144⟩, ⟨81, 20⟩, false)]), (⟨2273, 65536⟩, [(⟨6335, 524288⟩, ⟨4, 1⟩, false), (⟨9391, 524288⟩, ⟨21, 5⟩, false), (⟨24893, 1048576⟩, ⟨83, 20⟩, false)])],
  [],
  [],
  [],
]

-- Gp Bernstein [1/2,5/8]: ['3179/138800', '1991/138800', '1067/1110400', '120831/2220800', '1573849/35532800']

-- Gp Bernstein [5/8,1]:   ['1573849/35532800', '302839/555200', '79881/34700', '55277/17350', '92777/69400']

def cert18_b2_ymax : QPair := ⟨153, 256⟩

def cert18_b2_Gp : QPair := ⟨491, 200⟩

def cert18_b2_pair1 : List (QPair × QPair × QPair) := [(⟨153, 2048⟩, ⟨1, 1⟩, ⟨27199, 65536⟩), (⟨459, 4096⟩, ⟨4087, 4096⟩, ⟨15391, 32768⟩), (⟨153, 1024⟩, ⟨65231, 65536⟩, ⟨33509, 65536⟩), (⟨1377, 8192⟩, ⟨127, 128⟩, ⟨4333, 8192⟩), (⟨765, 4096⟩, ⟨64905, 65536⟩, ⟨17857, 32768⟩), (⟨3213, 16384⟩, ⟨64777, 65536⟩, ⟨36205, 65536⟩), (⟨1683, 8192⟩, ⟨32355, 32768⟩, ⟨9169, 16384⟩), (⟨3519, 16384⟩, ⟨64641, 65536⟩, ⟨37127, 65536⟩), (⟨459, 2048⟩, ⟨32285, 32768⟩, ⟨18781, 32768⟩), (⟨7497, 32768⟩, ⟨64497, 65536⟩, ⟨37773, 65536⟩), (⟨3825, 16384⟩, ⟨64459, 65536⟩, ⟨9495, 16384⟩), (⟨7803, 32768⟩, ⟨32211, 32768⟩, ⟨4773, 8192⟩), (⟨1989, 8192⟩, ⟨64383, 65536⟩, ⟨38383, 65536⟩), (⟨8109, 32768⟩, ⟨64345, 65536⟩, ⟨9645, 16384⟩), (⟨4131, 16384⟩, ⟨32153, 32768⟩, ⟨9693, 16384⟩), (⟨8415, 32768⟩, ⟨32133, 32768⟩, ⟨19481, 32768⟩), (⟨1071, 4096⟩, ⟨64227, 65536⟩, ⟨9787, 16384⟩), (⟨8721, 32768⟩, ⟨32093, 32768⟩, ⟨39331, 65536⟩), (⟨4437, 16384⟩, ⟨32073, 32768⟩, ⟨39511, 65536⟩), (⟨9027, 32768⟩, ⟨8013, 8192⟩, ⟨39689, 65536⟩), (⟨2295, 8192⟩, ⟨64063, 65536⟩, ⟨39863, 65536⟩), (⟨9333, 32768⟩, ⟨64021, 65536⟩, ⟨40035, 65536⟩), (⟨4743, 16384⟩, ⟨63979, 65536⟩, ⟨10051, 16384⟩), (⟨9639, 32768⟩, ⟨999, 1024⟩, ⟨20185, 32768⟩), (⟨153, 512⟩, ⟨63893, 65536⟩, ⟨20267, 32768⟩), (⟨9945, 32768⟩, ⟨63849, 65536⟩, ⟨40695, 65536⟩), (⟨5049, 16384⟩, ⟨63805, 65536⟩, ⟨20427, 32768⟩), (⟨10251, 32768⟩, ⟨63761, 65536⟩, ⟨41011, 65536⟩), (⟨2601, 8192⟩, ⟨63717, 65536⟩, ⟨41165, 65536⟩), (⟨10557, 32768⟩, ⟨7959, 8192⟩, ⟨41317, 65536⟩), (⟨5355, 16384⟩, ⟨31813, 32768⟩, ⟨41467, 65536⟩), (⟨10863, 32768⟩, ⟨63581, 65536⟩, ⟨41615, 65536⟩), (⟨1377, 4096⟩, ⟨63535, 65536⟩, ⟨1305, 2048⟩), (⟨5661, 16384⟩, ⟨31, 32⟩, ⟨21023, 32768⟩), (⟨2907, 8192⟩, ⟨31697, 32768⟩, ⟨42323, 65536⟩), (⟨5967, 16384⟩, ⟨63299, 65536⟩, ⟨21297, 32768⟩), (⟨765, 2048⟩, ⟨63203, 65536⟩, ⟨42857, 65536⟩), (⟨6273, 16384⟩, ⟨63105, 65536⟩, ⟨21557, 32768⟩), (⟨3213, 8192⟩, ⟨63005, 65536⟩, ⟨10841, 16384⟩), (⟨1683, 4096⟩, ⟨62905, 65536⟩, ⟨43847, 65536⟩), (⟨3519, 8192⟩, ⟨15675, 16384⟩, ⟨44307, 65536⟩), (⟨459, 1024⟩, ⟨31245, 32768⟩, ⟨22373, 32768⟩), (⟨1989, 4096⟩, ⟨62275, 65536⟩, ⟨45567, 65536⟩), (⟨1071, 2048⟩, ⟨30915, 32768⟩, ⟨23161, 32768⟩), (⟨153, 256⟩, ⟨15341, 16384⟩, ⟨47663, 65536⟩)]

def cert18_b2_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨153, 256⟩, ⟨16483, 16384⟩, ⟨5505, 16384⟩), (⟨1, 16⟩, ⟨611, 1024⟩, ⟨32813, 32768⟩, ⟨27469, 65536⟩), (⟨3, 32⟩, ⟨305, 512⟩, ⟨16329, 16384⟩, ⟨15571, 32768⟩), (⟨1, 8⟩, ⟨607, 1024⟩, ⟨8125, 8192⟩, ⟨33955, 65536⟩), (⟨5, 32⟩, ⟨603, 1024⟩, ⟨64679, 65536⟩, ⟨36245, 65536⟩), (⟨3, 16⟩, ⟨599, 1024⟩, ⟨64355, 65536⟩, ⟨38175, 65536⟩), (⟨7, 32⟩, ⟨297, 512⟩, ⟨32013, 32768⟩, ⟨39841, 65536⟩), (⟨1, 4⟩, ⟨147, 256⟩, ⟨15923, 16384⟩, ⟨41305, 65536⟩), (⟨17, 64⟩, ⟨291, 512⟩, ⟨31625, 32768⟩, ⟨20987, 32768⟩), (⟨9, 32⟩, ⟨579, 1024⟩, ⟨31543, 32768⟩, ⟨21303, 32768⟩), (⟨19, 64⟩, ⟨9, 16⟩, ⟨31461, 32768⟩, ⟨21603, 32768⟩), (⟨5, 16⟩, ⟨573, 1024⟩, ⟨31379, 32768⟩, ⟨171, 256⟩), (⟨21, 64⟩, ⟨569, 1024⟩, ⟨62591, 65536⟩, ⟨44319, 65536⟩), (⟨11, 32⟩, ⟨283, 512⟩, ⟨62427, 65536⟩, ⟨11209, 16384⟩), (⟨23, 64⟩, ⟨281, 512⟩, ⟨62259, 65536⟩, ⟨45331, 65536⟩), (⟨3, 8⟩, ⟨559, 1024⟩, ⟨62095, 65536⟩, ⟨45803, 65536⟩), (⟨25, 64⟩, ⟨555, 1024⟩, ⟨7741, 8192⟩, ⟨2891, 4096⟩), (⟨13, 32⟩, ⟨551, 1024⟩, ⟨61761, 65536⟩, ⟨46691, 65536⟩), (⟨27, 64⟩, ⟨137, 256⟩, ⟨30799, 32768⟩, ⟨11777, 16384⟩), (⟨7, 16⟩, ⟨17, 32⟩, ⟨61431, 65536⟩, ⟨47509, 65536⟩), (⟨29, 64⟩, ⟨135, 256⟩, ⟨61265, 65536⟩, ⟨47895, 65536⟩), (⟨15, 32⟩, ⟨67, 128⟩, ⟨61099, 65536⟩, ⟨48267, 65536⟩), (⟨61, 128⟩, ⟨133, 256⟩, ⟨15225, 16384⟩, ⟨757, 1024⟩), (⟨31, 64⟩, ⟨265, 512⟩, ⟨30409, 32768⟩, ⟨24313, 32768⟩), (⟨63, 128⟩, ⟨33, 64⟩, ⟨949, 1024⟩, ⟨48801, 65536⟩), (⟨1, 2⟩, ⟨527, 1024⟩, ⟨60659, 65536⟩, ⟨12243, 16384⟩), (⟨65, 128⟩, ⟨525, 1024⟩, ⟨60577, 65536⟩, ⟨49141, 65536⟩), (⟨33, 64⟩, ⟨523, 1024⟩, ⟨3781, 4096⟩, ⟨24653, 32768⟩), (⟨67, 128⟩, ⟨521, 1024⟩, ⟨30207, 32768⟩, ⟨49469, 65536⟩), (⟨17, 32⟩, ⟨519, 1024⟩, ⟨60333, 65536⟩, ⟨49629, 65536⟩), (⟨69, 128⟩, ⟨517, 1024⟩, ⟨15063, 16384⟩, ⟨49787, 65536⟩), (⟨35, 64⟩, ⟨515, 1024⟩, ⟨60171, 65536⟩, ⟨24971, 32768⟩), (⟨71, 128⟩, ⟨513, 1024⟩, ⟨60091, 65536⟩, ⟨50095, 65536⟩), (⟨9, 16⟩, ⟨511, 1024⟩, ⟨30005, 32768⟩, ⟨12551, 16384⟩), (⟨73, 128⟩, ⟨509, 1024⟩, ⟨29965, 32768⟩, ⟨25175, 32768⟩), (⟨37, 64⟩, ⟨507, 1024⟩, ⟨59849, 65536⟩, ⟨50493, 65536⟩), (⟨75, 128⟩, ⟨505, 1024⟩, ⟨59769, 65536⟩, ⟨50633, 65536⟩), (⟨19, 32⟩, ⟨503, 1024⟩, ⟨59689, 65536⟩, ⟨12693, 16384⟩), (⟨77, 128⟩, ⟨501, 1024⟩, ⟨29805, 32768⟩, ⟨12727, 16384⟩), (⟨39, 64⟩, ⟨125, 256⟩, ⟨29767, 32768⟩, ⟨51043, 65536⟩), (⟨79, 128⟩, ⟨249, 512⟩, ⟨59455, 65536⟩, ⟨51175, 65536⟩), (⟨5, 8⟩, ⟨31, 64⟩, ⟨59375, 65536⟩, ⟨51305, 65536⟩), (⟨81, 128⟩, ⟨247, 512⟩, ⟨1853, 2048⟩, ⟨51433, 65536⟩), (⟨41, 64⟩, ⟨123, 256⟩, ⟨59217, 65536⟩, ⟨25779, 32768⟩), (⟨83, 128⟩, ⟨245, 512⟩, ⟨59139, 65536⟩, ⟨25841, 32768⟩), (⟨21, 32⟩, ⟨61, 128⟩, ⟨14765, 16384⟩, ⟨12951, 16384⟩), (⟨85, 128⟩, ⟨243, 512⟩, ⟨29491, 32768⟩, ⟨12981, 16384⟩), (⟨43, 64⟩, ⟨121, 256⟩, ⟨7363, 8192⟩, ⟨26021, 32768⟩), (⟨87, 128⟩, ⟨241, 512⟩, ⟨29413, 32768⟩, ⟨52159, 65536⟩), (⟨175, 256⟩, ⟨15, 32⟩, ⟨29369, 32768⟩, ⟨52215, 65536⟩), (⟨11, 16⟩, ⟨15, 32⟩, ⟨58703, 65536⟩, ⟨26137, 32768⟩), (⟨177, 256⟩, ⟨479, 1024⟩, ⟨7333, 8192⟩, ⟨26165, 32768⟩), (⟨89, 128⟩, ⟨239, 512⟩, ⟨29313, 32768⟩, ⟨26193, 32768⟩), (⟨179, 256⟩, ⟨477, 1024⟩, ⟨58587, 65536⟩, ⟨26221, 32768⟩), (⟨45, 64⟩, ⟨119, 256⟩, ⟨14637, 16384⟩, ⟨26249, 32768⟩), (⟨181, 256⟩, ⟨475, 1024⟩, ⟨29255, 32768⟩, ⟨52553, 65536⟩), (⟨91, 128⟩, ⟨237, 512⟩, ⟨7309, 8192⟩, ⟨52607, 65536⟩), (⟨183, 256⟩, ⟨473, 1024⟩, ⟨58433, 65536⟩, ⟨26331, 32768⟩), (⟨23, 32⟩, ⟨59, 128⟩, ⟨58395, 65536⟩, ⟨52715, 65536⟩), (⟨185, 256⟩, ⟨471, 1024⟩, ⟨58357, 65536⟩, ⟨52769, 65536⟩), (⟨93, 128⟩, ⟨235, 512⟩, ⟨58319, 65536⟩, ⟨26411, 32768⟩), (⟨187, 256⟩, ⟨469, 1024⟩, ⟨7285, 8192⟩, ⟨52875, 65536⟩), (⟨47, 64⟩, ⟨117, 256⟩, ⟨29121, 32768⟩, ⟨52927, 65536⟩), (⟨189, 256⟩, ⟨467, 1024⟩, ⟨14551, 16384⟩, ⟨52979, 65536⟩), (⟨95, 128⟩, ⟨233, 512⟩, ⟨29083, 32768⟩, ⟨26515, 32768⟩), (⟨191, 256⟩, ⟨233, 512⟩, ⟨14533, 16384⟩, ⟨53083, 65536⟩), (⟨3, 4⟩, ⟨465, 1024⟩, ⟨29047, 32768⟩, ⟨26567, 32768⟩), (⟨193, 256⟩, ⟨29, 64⟩, ⟨58057, 65536⟩, ⟨53185, 65536⟩), (⟨97, 128⟩, ⟨463, 1024⟩, ⟨58019, 65536⟩, ⟨53235, 65536⟩), (⟨195, 256⟩, ⟨231, 512⟩, ⟨57981, 65536⟩, ⟨13321, 16384⟩), (⟨49, 64⟩, ⟨461, 1024⟩, ⟨57943, 65536⟩, ⟨26667, 32768⟩), (⟨197, 256⟩, ⟨115, 256⟩, ⟨28953, 32768⟩, ⟨53383, 65536⟩), (⟨99, 128⟩, ⟨459, 1024⟩, ⟨14467, 16384⟩, ⟨53431, 65536⟩), (⟨199, 256⟩, ⟨229, 512⟩, ⟨57831, 65536⟩, ⟨6685, 8192⟩), (⟨25, 32⟩, ⟨457, 1024⟩, ⟨57793, 65536⟩, ⟨6691, 8192⟩), (⟨201, 256⟩, ⟨57, 128⟩, ⟨14439, 16384⟩, ⟨53575, 65536⟩), (⟨101, 128⟩, ⟨57, 128⟩, ⟨28861, 32768⟩, ⟨53625, 65536⟩), (⟨203, 256⟩, ⟨455, 1024⟩, ⟨57685, 65536⟩, ⟨6709, 8192⟩), (⟨51, 64⟩, ⟨227, 512⟩, ⟨3603, 4096⟩, ⟨53719, 65536⟩), (⟨205, 256⟩, ⟨453, 1024⟩, ⟨57611, 65536⟩, ⟨53765, 65536⟩), (⟨103, 128⟩, ⟨113, 256⟩, ⟨57573, 65536⟩, ⟨53811, 65536⟩), (⟨207, 256⟩, ⟨451, 1024⟩, ⟨899, 1024⟩, ⟨53857, 65536⟩), (⟨13, 16⟩, ⟨225, 512⟩, ⟨57499, 65536⟩, ⟨26951, 32768⟩), (⟨209, 256⟩, ⟨449, 1024⟩, ⟨28731, 32768⟩, ⟨53947, 65536⟩), (⟨105, 128⟩, ⟨7, 16⟩, ⟨57425, 65536⟩, ⟨6749, 8192⟩), (⟨211, 256⟩, ⟨447, 1024⟩, ⟨57389, 65536⟩, ⟨13509, 16384⟩), (⟨423, 512⟩, ⟨447, 1024⟩, ⟨57351, 65536⟩, ⟨54059, 65536⟩), (⟨53, 64⟩, ⟨223, 512⟩, ⟨57331, 65536⟩, ⟨845, 1024⟩), (⟨425, 512⟩, ⟨223, 512⟩, ⟨57315, 65536⟩, ⟨54103, 65536⟩), (⟨213, 256⟩, ⟨445, 1024⟩, ⟨57295, 65536⟩, ⟨13531, 16384⟩), (⟨427, 512⟩, ⟨445, 1024⟩, ⟨28639, 32768⟩, ⟨54147, 65536⟩), (⟨107, 128⟩, ⟨111, 256⟩, ⟨28629, 32768⟩, ⟨54167, 65536⟩), (⟨215, 256⟩, ⟨111, 256⟩, ⟨57245, 65536⟩, ⟨54213, 65536⟩), (⟨431, 512⟩, ⟨443, 1024⟩, ⟨57205, 65536⟩, ⟨54233, 65536⟩), (⟨27, 32⟩, ⟨443, 1024⟩, ⟨57189, 65536⟩, ⟨3391, 4096⟩), (⟨433, 512⟩, ⟨221, 512⟩, ⟨3573, 4096⟩, ⟨13569, 16384⟩), (⟨217, 256⟩, ⟨221, 512⟩, ⟨893, 1024⟩, ⟨54299, 65536⟩), (⟨435, 512⟩, ⟨441, 1024⟩, ⟨14283, 16384⟩, ⟨54319, 65536⟩), (⟨109, 128⟩, ⟨441, 1024⟩, ⟨14279, 16384⟩, ⟨54341, 65536⟩), (⟨219, 256⟩, ⟨55, 128⟩, ⟨57099, 65536⟩, ⟨54383, 65536⟩), (⟨439, 512⟩, ⟨55, 128⟩, ⟨57063, 65536⟩, ⟨54405, 65536⟩), (⟨55, 64⟩, ⟨439, 1024⟩, ⟨57043, 65536⟩, ⟨54425, 65536⟩), (⟨441, 512⟩, ⟨439, 1024⟩, ⟨57027, 65536⟩, ⟨54447, 65536⟩), (⟨221, 256⟩, ⟨219, 512⟩, ⟨57007, 65536⟩, ⟨27233, 32768⟩), (⟨443, 512⟩, ⟨219, 512⟩, ⟨28495, 32768⟩, ⟨6811, 8192⟩), (⟨111, 128⟩, ⟨437, 1024⟩, ⟨28485, 32768⟩, ⟨13627, 16384⟩), (⟨445, 512⟩, ⟨437, 1024⟩, ⟨28477, 32768⟩, ⟨27265, 32768⟩), (⟨223, 256⟩, ⟨437, 1024⟩, ⟨28469, 32768⟩, ⟨54551, 65536⟩), (⟨447, 512⟩, ⟨109, 256⟩, ⟨28459, 32768⟩, ⟨27285, 32768⟩), (⟨7, 8⟩, ⟨109, 256⟩, ⟨28451, 32768⟩, ⟨853, 1024⟩), (⟨449, 512⟩, ⟨435, 1024⟩, ⟨28441, 32768⟩, ⟨54611, 65536⟩), (⟨225, 256⟩, ⟨435, 1024⟩, ⟨28433, 32768⟩, ⟨6829, 8192⟩), (⟨451, 512⟩, ⟨217, 512⟩, ⟨28423, 32768⟩, ⟨54651, 65536⟩), (⟨113, 128⟩, ⟨217, 512⟩, ⟨28415, 32768⟩, ⟨3417, 4096⟩), (⟨453, 512⟩, ⟨217, 512⟩, ⟨28407, 32768⟩, ⟨27347, 32768⟩), (⟨227, 256⟩, ⟨433, 1024⟩, ⟨28397, 32768⟩, ⟨6839, 8192⟩), (⟨455, 512⟩, ⟨433, 1024⟩, ⟨28389, 32768⟩, ⟨27367, 32768⟩), (⟨57, 64⟩, ⟨27, 64⟩, ⟨28379, 32768⟩, ⟨1711, 2048⟩), (⟨457, 512⟩, ⟨27, 64⟩, ⟨28371, 32768⟩, ⟨54773, 65536⟩), (⟨229, 256⟩, ⟨431, 1024⟩, ⟨28361, 32768⟩, ⟨54791, 65536⟩), (⟨459, 512⟩, ⟨431, 1024⟩, ⟨28353, 32768⟩, ⟨13703, 16384⟩), (⟨115, 128⟩, ⟨431, 1024⟩, ⟨28345, 32768⟩, ⟨54833, 65536⟩), (⟨461, 512⟩, ⟨215, 512⟩, ⟨56671, 65536⟩, ⟨54851, 65536⟩), (⟨231, 256⟩, ⟨215, 512⟩, ⟨56655, 65536⟩, ⟨6859, 8192⟩), (⟨463, 512⟩, ⟨429, 1024⟩, ⟨56635, 65536⟩, ⟨27445, 32768⟩), (⟨29, 32⟩, ⟨429, 1024⟩, ⟨56619, 65536⟩, ⟨27455, 32768⟩), (⟨465, 512⟩, ⟨107, 256⟩, ⟨56599, 65536⟩, ⟨3433, 4096⟩), (⟨233, 256⟩, ⟨107, 256⟩, ⟨56583, 65536⟩, ⟨54949, 65536⟩), (⟨467, 512⟩, ⟨107, 256⟩, ⟨56567, 65536⟩, ⟨54969, 65536⟩), (⟨117, 128⟩, ⟨427, 1024⟩, ⟨14137, 16384⟩, ⟨54987, 65536⟩), (⟨469, 512⟩, ⟨427, 1024⟩, ⟨14133, 16384⟩, ⟨55007, 65536⟩), (⟨235, 256⟩, ⟨213, 512⟩, ⟨883, 1024⟩, ⟨55025, 65536⟩), (⟨471, 512⟩, ⟨213, 512⟩, ⟨3531, 4096⟩, ⟨55045, 65536⟩), (⟨59, 64⟩, ⟨425, 1024⟩, ⟨56477, 65536⟩, ⟨27531, 32768⟩), (⟨473, 512⟩, ⟨425, 1024⟩, ⟨56461, 65536⟩, ⟨27541, 32768⟩), (⟨237, 256⟩, ⟨425, 1024⟩, ⟨56445, 65536⟩, ⟨27551, 32768⟩), (⟨475, 512⟩, ⟨53, 128⟩, ⟨28213, 32768⟩, ⟨55119, 65536⟩), (⟨119, 128⟩, ⟨53, 128⟩, ⟨28205, 32768⟩, ⟨55139, 65536⟩), (⟨477, 512⟩, ⟨423, 1024⟩, ⟨28195, 32768⟩, ⟨13789, 16384⟩), (⟨239, 256⟩, ⟨423, 1024⟩, ⟨56375, 65536⟩, ⟨6897, 8192⟩), (⟨479, 512⟩, ⟨423, 1024⟩, ⟨56359, 65536⟩, ⟨13799, 16384⟩), (⟨15, 16⟩, ⟨211, 512⟩, ⟨56339, 65536⟩, ⟨55213, 65536⟩), (⟨481, 512⟩, ⟨211, 512⟩, ⟨14081, 16384⟩, ⟨55233, 65536⟩), (⟨241, 256⟩, ⟨421, 1024⟩, ⟨3519, 4096⟩, ⟨55249, 65536⟩), (⟨483, 512⟩, ⟨421, 1024⟩, ⟨1759, 2048⟩, ⟨55269, 65536⟩), (⟨121, 128⟩, ⟨105, 256⟩, ⟨56269, 65536⟩, ⟨55285, 65536⟩), (⟨485, 512⟩, ⟨105, 256⟩, ⟨56253, 65536⟩, ⟨55305, 65536⟩), (⟨243, 256⟩, ⟨105, 256⟩, ⟨28119, 32768⟩, ⟨13831, 16384⟩), (⟨487, 512⟩, ⟨419, 1024⟩, ⟨28109, 32768⟩, ⟨13835, 16384⟩), (⟨61, 64⟩, ⟨419, 1024⟩, ⟨56203, 65536⟩, ⟨865, 1024⟩), (⟨489, 512⟩, ⟨209, 512⟩, ⟨56183, 65536⟩, ⟨3461, 4096⟩), (⟨245, 256⟩, ⟨209, 512⟩, ⟨7021, 8192⟩, ⟨55395, 65536⟩), (⟨491, 512⟩, ⟨209, 512⟩, ⟨7019, 8192⟩, ⟨27707, 32768⟩), (⟨123, 128⟩, ⟨417, 1024⟩, ⟨56133, 65536⟩, ⟨27715, 32768⟩), (⟨493, 512⟩, ⟨417, 1024⟩, ⟨56117, 65536⟩, ⟨55449, 65536⟩), (⟨247, 256⟩, ⟨13, 32⟩, ⟨28049, 32768⟩, ⟨55465, 65536⟩), (⟨495, 512⟩, ⟨13, 32⟩, ⟨28041, 32768⟩, ⟨13871, 16384⟩), (⟨31, 32⟩, ⟨13, 32⟩, ⟨56067, 65536⟩, ⟨55503, 65536⟩), (⟨497, 512⟩, ⟨415, 1024⟩, ⟨3503, 4096⟩, ⟨55519, 65536⟩), (⟨249, 256⟩, ⟨415, 1024⟩, ⟨1751, 2048⟩, ⟨27769, 32768⟩), (⟨499, 512⟩, ⟨207, 512⟩, ⟨56013, 65536⟩, ⟨55553, 65536⟩), (⟨125, 128⟩, ⟨207, 512⟩, ⟨55997, 65536⟩, ⟨13893, 16384⟩), (⟨501, 512⟩, ⟨207, 512⟩, ⟨27991, 32768⟩, ⟨55591, 65536⟩), (⟨251, 256⟩, ⟨413, 1024⟩, ⟨55963, 65536⟩, ⟨27803, 32768⟩), (⟨503, 512⟩, ⟨413, 1024⟩, ⟨55947, 65536⟩, ⟨55625, 65536⟩), (⟨63, 64⟩, ⟨103, 256⟩, ⟨6991, 8192⟩, ⟨6955, 8192⟩), (⟨505, 512⟩, ⟨103, 256⟩, ⟨55913, 65536⟩, ⟨27829, 32768⟩), (⟨253, 256⟩, ⟨103, 256⟩, ⟨55897, 65536⟩, ⟨55677, 65536⟩), (⟨507, 512⟩, ⟨411, 1024⟩, ⟨27939, 32768⟩, ⟨13923, 16384⟩), (⟨127, 128⟩, ⟨411, 1024⟩, ⟨55863, 65536⟩, ⟨27855, 32768⟩), (⟨509, 512⟩, ⟨205, 512⟩, ⟨13961, 16384⟩, ⟨55725, 65536⟩), (⟨255, 256⟩, ⟨205, 512⟩, ⟨55829, 65536⟩, ⟨55743, 65536⟩), (⟨511, 512⟩, ⟨205, 512⟩, ⟨55813, 65536⟩, ⟨55761, 65536⟩), (⟨1, 1⟩, ⟨409, 1024⟩, ⟨27897, 32768⟩, ⟨1743, 2048⟩)]

/-! #### `cert18_b3` (`n = 18`, `S ≤ 89/125`, `M₄ = 591/500`, `Gp = 619/250`, gain `+4.5511` nats) -/

def cert18_b3_Bp : List QPair := [⟨1, 29241⟩, ⟨16, 104329⟩, ⟨9, 23104⟩, ⟨64, 81225⟩, ⟨25, 17689⟩, ⟨144, 61009⟩, ⟨49, 12996⟩, ⟨256, 43681⟩, ⟨81, 9025⟩, ⟨400, 29241⟩, ⟨1379, 65536⟩, ⟨1073, 32768⟩, ⟨3411, 65536⟩, ⟨784, 9025⟩, ⟨225, 1444⟩, ⟨1024, 3249⟩, ⟨289, 361⟩]
def cert18_b3_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨49, 65536⟩, [(⟨49, 65536⟩, ⟨18, 5⟩, false), (⟨843, 1048576⟩, ⟨18, 5⟩, true)]), (⟨1247, 1048576⟩, [(⟨415, 524288⟩, ⟨18, 5⟩, false), (⟨1247, 1048576⟩, ⟨71, 20⟩, false), (⟨653, 524288⟩, ⟨73, 20⟩, true)]), (⟨855, 524288⟩, [(⟨33, 32768⟩, ⟨73, 20⟩, false), (⟨1383, 1048576⟩, ⟨73, 20⟩, false), (⟨855, 524288⟩, ⟨18, 5⟩, false), (⟨1769, 1048576⟩, ⟨73, 20⟩, true)]), (⟨543, 262144⟩, [(⟨641, 524288⟩, ⟨73, 20⟩, false), (⟨1727, 1048576⟩, ⟨73, 20⟩, false), (⟨975, 524288⟩, ⟨18, 5⟩, false), (⟨543, 262144⟩, ⟨18, 5⟩, false), (⟨2231, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2403, 1048576⟩, [(⟨349, 262144⟩, ⟨37, 10⟩, false), (⟨475, 262144⟩, ⟨73, 20⟩, false), (⟨2403, 1048576⟩, ⟨37, 10⟩, false), (⟨1231, 524288⟩, ⟨15, 4⟩, true)]), (⟨1317, 524288⟩, [(⟨1509, 1048576⟩, ⟨18, 5⟩, false), (⟨259, 131072⟩, ⟨73, 20⟩, false), (⟨1317, 524288⟩, ⟨73, 20⟩, false), (⟨2693, 1048576⟩, ⟨73, 20⟩, true)]), (⟨3097, 1048576⟩, [(⟨217, 131072⟩, ⟨73, 20⟩, false), (⟨151, 65536⟩, ⟨15, 4⟩, false), (⟨3097, 1048576⟩, ⟨73, 20⟩, false), (⟨789, 262144⟩, ⟨37, 10⟩, true)]), (⟨2011, 524288⟩, [(⟨159, 131072⟩, ⟨39, 10⟩, false), (⟨2189, 1048576⟩, ⟨15, 4⟩, false), (⟨1553, 524288⟩, ⟨37, 10⟩, false), (⟨891, 262144⟩, ⟨15, 4⟩, false), (⟨2011, 524288⟩, ⟨15, 4⟩, false), (⟨4081, 1048576⟩, ⟨39, 10⟩, false)]), (⟨367, 65536⟩, [(⟨427, 262144⟩, ⟨77, 20⟩, false), (⟨387, 131072⟩, ⟨37, 10⟩, false), (⟨1121, 262144⟩, ⟨15, 4⟩, false), (⟨2589, 524288⟩, ⟨15, 4⟩, false), (⟨367, 65536⟩, ⟨37, 10⟩, false), (⟨5931, 1048576⟩, ⟨77, 20⟩, false)]), (⟨1699, 262144⟩, [(⟨1921, 1048576⟩, ⟨79, 20⟩, false), (⟨3541, 1048576⟩, ⟨39, 10⟩, false), (⟨5161, 1048576⟩, ⟨39, 10⟩, false), (⟨6781, 1048576⟩, ⟨39, 10⟩, false)]), (⟨7721, 1048576⟩, [(⟨3071, 1048576⟩, ⟨39, 10⟩, false), (⟨5857, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨279, 262144⟩, [(⟨1231, 1048576⟩, ⟨18, 5⟩, false)]), (⟨465, 262144⟩, [(⟨1167, 1048576⟩, ⟨73, 20⟩, false), (⟨757, 524288⟩, ⟨73, 20⟩, false), (⟨465, 262144⟩, ⟨18, 5⟩, false), (⟨1975, 1048576⟩, ⟨18, 5⟩, true)]), (⟨651, 262144⟩, [(⟨767, 524288⟩, ⟨73, 20⟩, false), (⟨2069, 1048576⟩, ⟨73, 20⟩, false), (⟨651, 262144⟩, ⟨18, 5⟩, false), (⟨2719, 1048576⟩, ⟨73, 20⟩, true)]), (⟨3347, 1048576⟩, [(⟨475, 262144⟩, ⟨73, 20⟩, false), (⟨41, 16384⟩, ⟨73, 20⟩, false), (⟨1493, 524288⟩, ⟨73, 20⟩, false), (⟨3347, 1048576⟩, ⟨18, 5⟩, false), (⟨1731, 524288⟩, ⟨73, 20⟩, true)]), (⟨1859, 524288⟩, [(⟨1041, 524288⟩, ⟨37, 10⟩, false), (⟨725, 262144⟩, ⟨37, 10⟩, false), (⟨1859, 524288⟩, ⟨37, 10⟩, false), (⟨3833, 1048576⟩, ⟨15, 4⟩, true)]), (⟨2045, 524288⟩, [(⟨1133, 524288⟩, ⟨18, 5⟩, false), (⟨1589, 524288⟩, ⟨73, 20⟩, false), (⟨2045, 524288⟩, ⟨73, 20⟩, false), (⟨4205, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2417, 524288⟩, [(⟨329, 131072⟩, ⟨73, 20⟩, false), (⟨3733, 1048576⟩, ⟨15, 4⟩, false), (⟨2417, 524288⟩, ⟨73, 20⟩, false), (⟨4949, 1048576⟩, ⟨37, 10⟩, true)]), (⟨3161, 524288⟩, [(⟨943, 524288⟩, ⟨39, 10⟩, false), (⟨3365, 1048576⟩, ⟨15, 4⟩, false), (⟨1211, 262144⟩, ⟨37, 10⟩, false), (⟨5583, 1048576⟩, ⟨15, 4⟩, false), (⟨3161, 524288⟩, ⟨15, 4⟩, false), (⟨6437, 1048576⟩, ⟨39, 10⟩, false)]), (⟨3905, 524288⟩, [(⟨2049, 524288⟩, ⟨73, 20⟩, false), (⟨2977, 524288⟩, ⟨15, 4⟩, false), (⟨3905, 524288⟩, ⟨77, 20⟩, false), (⟨7925, 1048576⟩, ⟨39, 10⟩, false)]), (⟨9297, 1048576⟩, [(⟨4831, 1048576⟩, ⟨73, 20⟩, false), (⟨883, 131072⟩, ⟨39, 10⟩, false), (⟨9297, 1048576⟩, ⟨15, 4⟩, false), (⟨2353, 262144⟩, ⟨87, 20⟩, true)]), (⟨337, 32768⟩, [(⟨733, 262144⟩, ⟨4, 1⟩, false), (⟨345, 65536⟩, ⟨39, 10⟩, false), (⟨2027, 262144⟩, ⟨77, 20⟩, false), (⟨1337, 131072⟩, ⟨39, 10⟩, false)]), (⟨767, 65536⟩, [(⟨2383, 524288⟩, ⟨39, 10⟩, false), (⟨1747, 262144⟩, ⟨83, 20⟩, false), (⟨9209, 1048576⟩, ⟨83, 20⟩, false)])],
  [(⟨105, 65536⟩, [(⟨425, 262144⟩, ⟨18, 5⟩, false)]), (⟨2917, 1048576⟩, [(⟨435, 262144⟩, ⟨37, 10⟩, false), (⟨2917, 1048576⟩, ⟨18, 5⟩, false), (⟨2937, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2077, 524288⟩, [(⟨147, 65536⟩, ⟨37, 10⟩, false), (⟨3253, 1048576⟩, ⟨37, 10⟩, false), (⟨2077, 524288⟩, ⟨18, 5⟩, false), (⟨2087, 524288⟩, ⟨37, 10⟩, true)]), (⟨337, 65536⟩, [(⟨741, 262144⟩, ⟨73, 20⟩, false), (⟨2089, 524288⟩, ⟨37, 10⟩, false), (⟨4785, 1048576⟩, ⟨73, 20⟩, false), (⟨337, 65536⟩, ⟨73, 20⟩, false), (⟨1353, 262144⟩, ⟨37, 10⟩, true)]), (⟨6629, 1048576⟩, [(⟨447, 131072⟩, ⟨18, 5⟩, false), (⟨2551, 524288⟩, ⟨73, 20⟩, false), (⟨2933, 524288⟩, ⟨15, 4⟩, false), (⟨781, 131072⟩, ⟨15, 4⟩, false), (⟨6629, 1048576⟩, ⟨73, 20⟩, false), (⟨6649, 1048576⟩, ⟨73, 20⟩, false)]), (⟨3933, 524288⟩, [(⟨4187, 1048576⟩, ⟨37, 10⟩, false), (⟨3013, 524288⟩, ⟨15, 4⟩, false), (⟨3933, 524288⟩, ⟨37, 10⟩, false), (⟨3943, 524288⟩, ⟨15, 4⟩, true)]), (⟨10341, 1048576⟩, [(⟨1473, 524288⟩, ⟨39, 10⟩, false), (⟨5411, 1048576⟩, ⟨15, 4⟩, false), (⟨1969, 262144⟩, ⟨15, 4⟩, false), (⟨2277, 262144⟩, ⟨15, 4⟩, false), (⟨10341, 1048576⟩, ⟨77, 20⟩, false), (⟨10361, 1048576⟩, ⟨79, 20⟩, false)]), (⟨801, 65536⟩, [(⟨443, 131072⟩, ⟨79, 20⟩, false), (⟨6635, 1048576⟩, ⟨15, 4⟩, false), (⟨4863, 524288⟩, ⟨15, 4⟩, false), (⟨801, 65536⟩, ⟨15, 4⟩, false), (⟨3209, 262144⟩, ⟨39, 10⟩, false)]), (⟨7645, 524288⟩, [(⟨7859, 1048576⟩, ⟨73, 20⟩, false), (⟨5787, 524288⟩, ⟨39, 10⟩, false), (⟨7645, 524288⟩, ⟨37, 10⟩, false), (⟨7655, 524288⟩, ⟨89, 20⟩, true)]), (⟨1033, 65536⟩, [(⟨8471, 1048576⟩, ⟨37, 10⟩, false), (⟨3125, 262144⟩, ⟨39, 10⟩, false), (⟨1033, 65536⟩, ⟨39, 10⟩, false), (⟨4137, 262144⟩, ⟨113, 20⟩, true)]), (⟨17765, 1048576⟩, [(⟨1, 128⟩, ⟨15, 4⟩, false), (⟨1511, 131072⟩, ⟨4, 1⟩, false), (⟨999, 65536⟩, ⟨81, 20⟩, false)]), (⟨1265, 65536⟩, [(⟨945, 131072⟩, ⟨79, 20⟩, false), (⟨5577, 524288⟩, ⟨83, 20⟩, false), (⟨14747, 1048576⟩, ⟨83, 20⟩, false)])],
  [],
  [],
  [],
  [],
]

-- Gp Bernstein [1/2,5/8]: ['2489/89000', '4537/178000', '1847/712000', '126717/2848000', '884809/22784000']

-- Gp Bernstein [5/8,1]:   ['884809/22784000', '1389467/2848000', '1530597/712000', '67489/22250', '28591/22250']

def cert18_b3_ymax : QPair := ⟨161, 256⟩

def cert18_b3_Gp : QPair := ⟨619, 250⟩

def cert18_b3_pair1 : List (QPair × QPair × QPair) := [(⟨161, 2048⟩, ⟨1, 1⟩, ⟨27777, 65536⟩), (⟨483, 4096⟩, ⟨65379, 65536⟩, ⟨7855, 16384⟩), (⟨161, 1024⟩, ⟨16301, 16384⟩, ⟨17093, 32768⟩), (⟨1449, 8192⟩, ⟨64979, 65536⟩, ⟨8839, 16384⟩), (⟨805, 4096⟩, ⟨64851, 65536⟩, ⟨18209, 32768⟩), (⟨1771, 8192⟩, ⟨64713, 65536⟩, ⟨18695, 32768⟩), (⟨3703, 16384⟩, ⟨32283, 32768⟩, ⟨18923, 32768⟩), (⟨483, 2048⟩, ⟨64489, 65536⟩, ⟨38285, 65536⟩), (⟨4025, 16384⟩, ⟨32205, 32768⟩, ⟨38707, 65536⟩), (⟨2093, 8192⟩, ⟨32165, 32768⟩, ⟨19557, 32768⟩), (⟨4347, 16384⟩, ⟨64247, 65536⟩, ⟨19753, 32768⟩), (⟨1127, 4096⟩, ⟨64163, 65536⟩, ⟨39885, 65536⟩), (⟨4669, 16384⟩, ⟨64077, 65536⟩, ⟨40251, 65536⟩), (⟨2415, 8192⟩, ⟨63989, 65536⟩, ⟨20303, 32768⟩), (⟨4991, 16384⟩, ⟨63899, 65536⟩, ⟨40949, 65536⟩), (⟨161, 512⟩, ⟨997, 1024⟩, ⟨41281, 65536⟩), (⟨5313, 16384⟩, ⟨63715, 65536⟩, ⟨41603, 65536⟩), (⟨2737, 8192⟩, ⟨15905, 16384⟩, ⟨10479, 16384⟩), (⟨5635, 16384⟩, ⟨15881, 16384⟩, ⟨42219, 65536⟩), (⟨1449, 4096⟩, ⟨63427, 65536⟩, ⟨21257, 32768⟩), (⟨5957, 16384⟩, ⟨1979, 2048⟩, ⟨42801, 65536⟩), (⟨3059, 8192⟩, ⟨63227, 65536⟩, ⟨5385, 8192⟩), (⟨805, 2048⟩, ⟨63125, 65536⟩, ⟨1363, 2048⟩), (⟨3381, 8192⟩, ⟨62917, 65536⟩, ⟨11031, 16384⟩), (⟨1771, 4096⟩, ⟨62703, 65536⟩, ⟨697, 1024⟩), (⟨3703, 8192⟩, ⟨62483, 65536⟩, ⟨45069, 65536⟩), (⟨483, 1024⟩, ⟨31129, 32768⟩, ⟨11377, 16384⟩), (⟨2093, 4096⟩, ⟨15507, 16384⟩, ⟨23165, 32768⟩), (⟨1127, 2048⟩, ⟨61551, 65536⟩, ⟨11771, 16384⟩), (⟨161, 256⟩, ⟨15263, 16384⟩, ⟨24211, 32768⟩)]

def cert18_b3_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨161, 256⟩, ⟨2061, 2048⟩, ⟨5509, 16384⟩), (⟨1, 16⟩, ⟨643, 1024⟩, ⟨65663, 65536⟩, ⟨859, 2048⟩), (⟨3, 32⟩, ⟨641, 1024⟩, ⟨65367, 65536⟩, ⟨7791, 16384⟩), (⟨1, 8⟩, ⟨319, 512⟩, ⟨8133, 8192⟩, ⟨8495, 16384⟩), (⟨5, 32⟩, ⟨635, 1024⟩, ⟨16189, 16384⟩, ⟨36271, 65536⟩), (⟨3, 16⟩, ⟨315, 512⟩, ⟨32219, 32768⟩, ⟨19101, 32768⟩), (⟨7, 32⟩, ⟨625, 1024⟩, ⟨32059, 32768⟩, ⟨19935, 32768⟩), (⟨1, 4⟩, ⟨619, 1024⟩, ⟨63791, 65536⟩, ⟨20667, 32768⟩), (⟨17, 64⟩, ⟨613, 1024⟩, ⟨7919, 8192⟩, ⟨10501, 16384⟩), (⟨9, 32⟩, ⟨609, 1024⟩, ⟨63187, 65536⟩, ⟨42637, 65536⟩), (⟨19, 64⟩, ⟨303, 512⟩, ⟨31513, 32768⟩, ⟨43237, 65536⟩), (⟨5, 16⟩, ⟨603, 1024⟩, ⟨62865, 65536⟩, ⟨43807, 65536⟩), (⟨21, 64⟩, ⟨599, 1024⟩, ⟨62699, 65536⟩, ⟨22175, 32768⟩), (⟨11, 32⟩, ⟨595, 1024⟩, ⟨31267, 32768⟩, ⟨11217, 16384⟩), (⟨23, 64⟩, ⟨37, 64⟩, ⟨15593, 16384⟩, ⟨45363, 65536⟩), (⟨3, 8⟩, ⟨147, 256⟩, ⟨31103, 32768⟩, ⟨11459, 16384⟩), (⟨25, 64⟩, ⟨73, 128⟩, ⟨7755, 8192⟩, ⟨46289, 65536⟩), (⟨13, 32⟩, ⟨145, 256⟩, ⟨30937, 32768⟩, ⟨11681, 16384⟩), (⟨27, 64⟩, ⟨9, 16⟩, ⟨61709, 65536⟩, ⟨23571, 32768⟩), (⟨7, 16⟩, ⟨143, 256⟩, ⟨61543, 65536⟩, ⟨47543, 65536⟩), (⟨29, 64⟩, ⟨71, 128⟩, ⟨30689, 32768⟩, ⟨47929, 65536⟩), (⟨15, 32⟩, ⟨141, 256⟩, ⟨61213, 65536⟩, ⟨24151, 32768⟩), (⟨31, 64⟩, ⟨35, 64⟩, ⟨61049, 65536⟩, ⟨12165, 16384⟩), (⟨63, 128⟩, ⟨139, 256⟩, ⟨15213, 16384⟩, ⟨48835, 65536⟩), (⟨1, 2⟩, ⟨277, 512⟩, ⟨60771, 65536⟩, ⟨49007, 65536⟩), (⟨65, 128⟩, ⟨69, 128⟩, ⟨30345, 32768⟩, ⟨6147, 8192⟩), (⟨33, 64⟩, ⟨275, 512⟩, ⟨60609, 65536⟩, ⟨49341, 65536⟩), (⟨67, 128⟩, ⟨137, 256⟩, ⟨3783, 4096⟩, ⟨1547, 2048⟩), (⟨17, 32⟩, ⟨273, 512⟩, ⟨60447, 65536⟩, ⟨49665, 65536⟩), (⟨69, 128⟩, ⟨17, 32⟩, ⟨30183, 32768⟩, ⟨24911, 32768⟩), (⟨35, 64⟩, ⟨271, 512⟩, ⟨60285, 65536⟩, ⟨49977, 65536⟩), (⟨71, 128⟩, ⟨135, 256⟩, ⟨60205, 65536⟩, ⟨25065, 32768⟩), (⟨9, 16⟩, ⟨269, 512⟩, ⟨15031, 16384⟩, ⟨6285, 8192⟩), (⟨73, 128⟩, ⟨67, 128⟩, ⟨15011, 16384⟩, ⟨12607, 16384⟩), (⟨37, 64⟩, ⟨267, 512⟩, ⟨14991, 16384⟩, ⟨25287, 32768⟩), (⟨75, 128⟩, ⟨133, 256⟩, ⟨14971, 16384⟩, ⟨50717, 65536⟩), (⟨19, 32⟩, ⟨265, 512⟩, ⟨14951, 16384⟩, ⟨25429, 32768⟩), (⟨77, 128⟩, ⟨33, 64⟩, ⟨59725, 65536⟩, ⟨50997, 65536⟩), (⟨39, 64⟩, ⟨263, 512⟩, ⟨59645, 65536⟩, ⟨25567, 32768⟩), (⟨79, 128⟩, ⟨131, 256⟩, ⟨29783, 32768⟩, ⟨12817, 16384⟩), (⟨5, 8⟩, ⟨261, 512⟩, ⟨59487, 65536⟩, ⟨51401, 65536⟩), (⟨161, 256⟩, ⟨65, 128⟩, ⟨14849, 16384⟩, ⟨51467, 65536⟩), (⟨81, 128⟩, ⟨519, 1024⟩, ⟨59357, 65536⟩, ⟨12883, 16384⟩), (⟨163, 256⟩, ⟨259, 512⟩, ⟨59317, 65536⟩, ⟨51597, 65536⟩), (⟨41, 64⟩, ⟨517, 1024⟩, ⟨29639, 32768⟩, ⟨51661, 65536⟩), (⟨165, 256⟩, ⟨129, 256⟩, ⟨59239, 65536⟩, ⟨51725, 65536⟩), (⟨83, 128⟩, ⟨515, 1024⟩, ⟨925, 1024⟩, ⟨12947, 16384⟩), (⟨167, 256⟩, ⟨257, 512⟩, ⟨59161, 65536⟩, ⟨51851, 65536⟩), (⟨21, 32⟩, ⟨513, 1024⟩, ⟨29561, 32768⟩, ⟨51913, 65536⟩), (⟨85, 128⟩, ⟨1, 2⟩, ⟨29547, 32768⟩, ⟨51987, 65536⟩), (⟨43, 64⟩, ⟨255, 512⟩, ⟨7377, 8192⟩, ⟨52107, 65536⟩), (⟨173, 256⟩, ⟨127, 256⟩, ⟨58927, 65536⟩, ⟨13041, 16384⟩), (⟨87, 128⟩, ⟨507, 1024⟩, ⟨7361, 8192⟩, ⟨52223, 65536⟩), (⟨175, 256⟩, ⟨253, 512⟩, ⟨29425, 32768⟩, ⟨52281, 65536⟩), (⟨11, 16⟩, ⟨505, 1024⟩, ⟨58811, 65536⟩, ⟨26169, 32768⟩), (⟨177, 256⟩, ⟨63, 128⟩, ⟨14693, 16384⟩, ⟨13099, 16384⟩), (⟨89, 128⟩, ⟨503, 1024⟩, ⟨29367, 32768⟩, ⟨13113, 16384⟩), (⟨179, 256⟩, ⟨251, 512⟩, ⟨58695, 65536⟩, ⟨52509, 65536⟩), (⟨45, 64⟩, ⟨501, 1024⟩, ⟨58657, 65536⟩, ⟨52565, 65536⟩), (⟨181, 256⟩, ⟨125, 256⟩, ⟨29309, 32768⟩, ⟨13155, 16384⟩), (⟨91, 128⟩, ⟨499, 1024⟩, ⟨14645, 16384⟩, ⟨52675, 65536⟩), (⟨183, 256⟩, ⟨249, 512⟩, ⟨29271, 32768⟩, ⟨26365, 32768⟩), (⟨23, 32⟩, ⟨497, 1024⟩, ⟨58503, 65536⟩, ⟨3299, 4096⟩), (⟨185, 256⟩, ⟨31, 64⟩, ⟨58465, 65536⟩, ⟨26419, 32768⟩), (⟨93, 128⟩, ⟨495, 1024⟩, ⟨58427, 65536⟩, ⟨13223, 16384⟩), (⟨187, 256⟩, ⟨247, 512⟩, ⟨58389, 65536⟩, ⟨52945, 65536⟩), (⟨47, 64⟩, ⟨493, 1024⟩, ⟨58351, 65536⟩, ⟨26499, 32768⟩), (⟨189, 256⟩, ⟨123, 256⟩, ⟨58313, 65536⟩, ⟨26525, 32768⟩), (⟨95, 128⟩, ⟨491, 1024⟩, ⟨58275, 65536⟩, ⟨26551, 32768⟩), (⟨191, 256⟩, ⟨245, 512⟩, ⟨58237, 65536⟩, ⟨26577, 32768⟩), (⟨3, 4⟩, ⟨489, 1024⟩, ⟨58199, 65536⟩, ⟨53205, 65536⟩), (⟨193, 256⟩, ⟨61, 128⟩, ⟨58161, 65536⟩, ⟨6657, 8192⟩), (⟨97, 128⟩, ⟨487, 1024⟩, ⟨58123, 65536⟩, ⟨26653, 32768⟩), (⟨195, 256⟩, ⟨243, 512⟩, ⟨58085, 65536⟩, ⟨13339, 16384⟩), (⟨49, 64⟩, ⟨243, 512⟩, ⟨58051, 65536⟩, ⟨1669, 2048⟩), (⟨197, 256⟩, ⟨485, 1024⟩, ⟨58013, 65536⟩, ⟨26729, 32768⟩), (⟨99, 128⟩, ⟨121, 256⟩, ⟨7247, 8192⟩, ⟨53507, 65536⟩), (⟨199, 256⟩, ⟨483, 1024⟩, ⟨28969, 32768⟩, ⟨13389, 16384⟩), (⟨25, 32⟩, ⟨241, 512⟩, ⟨57901, 65536⟩, ⟨13401, 16384⟩), (⟨201, 256⟩, ⟨481, 1024⟩, ⟨57863, 65536⟩, ⟨13413, 16384⟩), (⟨101, 128⟩, ⟨15, 32⟩, ⟨28913, 32768⟩, ⟨13425, 16384⟩), (⟨203, 256⟩, ⟨479, 1024⟩, ⟨57789, 65536⟩, ⟨53747, 65536⟩), (⟨51, 64⟩, ⟨239, 512⟩, ⟨57751, 65536⟩, ⟨26897, 32768⟩), (⟨205, 256⟩, ⟨477, 1024⟩, ⟨28857, 32768⟩, ⟨53841, 65536⟩), (⟨103, 128⟩, ⟨119, 256⟩, ⟨57677, 65536⟩, ⟨421, 512⟩), (⟨207, 256⟩, ⟨475, 1024⟩, ⟨7205, 8192⟩, ⟨26967, 32768⟩), (⟨13, 16⟩, ⟨237, 512⟩, ⟨57603, 65536⟩, ⟨13495, 16384⟩), (⟨209, 256⟩, ⟨473, 1024⟩, ⟨28783, 32768⟩, ⟨54025, 65536⟩), (⟨105, 128⟩, ⟨59, 128⟩, ⟨57529, 65536⟩, ⟨27035, 32768⟩), (⟨211, 256⟩, ⟨471, 1024⟩, ⟨14373, 16384⟩, ⟨54115, 65536⟩), (⟨53, 64⟩, ⟨235, 512⟩, ⟨57455, 65536⟩, ⟨3385, 4096⟩), (⟨213, 256⟩, ⟨469, 1024⟩, ⟨28709, 32768⟩, ⟨13551, 16384⟩), (⟨427, 512⟩, ⟨469, 1024⟩, ⟨57381, 65536⟩, ⟨54227, 65536⟩), (⟨107, 128⟩, ⟨117, 256⟩, ⟨57361, 65536⟩, ⟨6781, 8192⟩), (⟨429, 512⟩, ⟨117, 256⟩, ⟨57345, 65536⟩, ⟨54271, 65536⟩), (⟨215, 256⟩, ⟨467, 1024⟩, ⟨57325, 65536⟩, ⟨13573, 16384⟩), (⟨431, 512⟩, ⟨467, 1024⟩, ⟨14327, 16384⟩, ⟨54315, 65536⟩), (⟨27, 32⟩, ⟨233, 512⟩, ⟨7161, 8192⟩, ⟨54335, 65536⟩), (⟨433, 512⟩, ⟨233, 512⟩, ⟨57271, 65536⟩, ⟨27179, 32768⟩), (⟨217, 256⟩, ⟨465, 1024⟩, ⟨14313, 16384⟩, ⟨27189, 32768⟩), (⟨435, 512⟩, ⟨465, 1024⟩, ⟨57235, 65536⟩, ⟨54401, 65536⟩), (⟨109, 128⟩, ⟨29, 64⟩, ⟨57215, 65536⟩, ⟨54421, 65536⟩), (⟨437, 512⟩, ⟨29, 64⟩, ⟨57199, 65536⟩, ⟨13611, 16384⟩), (⟨219, 256⟩, ⟨463, 1024⟩, ⟨57179, 65536⟩, ⟨851, 1024⟩), (⟨439, 512⟩, ⟨463, 1024⟩, ⟨28581, 32768⟩, ⟨27243, 32768⟩), (⟨55, 64⟩, ⟨463, 1024⟩, ⟨28573, 32768⟩, ⟨13627, 16384⟩), (⟨441, 512⟩, ⟨231, 512⟩, ⟨28563, 32768⟩, ⟨213, 256⟩), (⟨221, 256⟩, ⟨231, 512⟩, ⟨57109, 65536⟩, ⟨27275, 32768⟩), (⟨443, 512⟩, ⟨461, 1024⟩, ⟨28545, 32768⟩, ⟨27285, 32768⟩), (⟨111, 128⟩, ⟨461, 1024⟩, ⟨57073, 65536⟩, ⟨853, 1024⟩), (⟨445, 512⟩, ⟨115, 256⟩, ⟨57053, 65536⟩, ⟨54611, 65536⟩), (⟨223, 256⟩, ⟨115, 256⟩, ⟨57037, 65536⟩, ⟨54633, 65536⟩), (⟨447, 512⟩, ⟨459, 1024⟩, ⟨57017, 65536⟩, ⟨54653, 65536⟩), (⟨7, 8⟩, ⟨459, 1024⟩, ⟨57001, 65536⟩, ⟨27337, 32768⟩), (⟨449, 512⟩, ⟨229, 512⟩, ⟨56981, 65536⟩, ⟨27347, 32768⟩), (⟨225, 256⟩, ⟨229, 512⟩, ⟨56965, 65536⟩, ⟨54715, 65536⟩), (⟨451, 512⟩, ⟨229, 512⟩, ⟨14237, 16384⟩, ⟨54737, 65536⟩), (⟨113, 128⟩, ⟨457, 1024⟩, ⟨56929, 65536⟩, ⟨13689, 16384⟩), (⟨453, 512⟩, ⟨457, 1024⟩, ⟨3557, 4096⟩, ⟨54777, 65536⟩), (⟨227, 256⟩, ⟨57, 128⟩, ⟨56893, 65536⟩, ⟨13699, 16384⟩), (⟨455, 512⟩, ⟨57, 128⟩, ⟨14219, 16384⟩, ⟨54817, 65536⟩), (⟨57, 64⟩, ⟨455, 1024⟩, ⟨56857, 65536⟩, ⟨13709, 16384⟩), (⟨457, 512⟩, ⟨455, 1024⟩, ⟨56841, 65536⟩, ⟨54857, 65536⟩), (⟨229, 256⟩, ⟨227, 512⟩, ⟨56821, 65536⟩, ⟨13719, 16384⟩), (⟨459, 512⟩, ⟨227, 512⟩, ⟨56805, 65536⟩, ⟨54897, 65536⟩), (⟨115, 128⟩, ⟨453, 1024⟩, ⟨56785, 65536⟩, ⟨54915, 65536⟩), (⟨461, 512⟩, ⟨453, 1024⟩, ⟨56769, 65536⟩, ⟨6867, 8192⟩), (⟨231, 256⟩, ⟨453, 1024⟩, ⟨56753, 65536⟩, ⟨54957, 65536⟩), (⟨463, 512⟩, ⟨113, 256⟩, ⟨56733, 65536⟩, ⟨54975, 65536⟩), (⟨29, 32⟩, ⟨113, 256⟩, ⟨56717, 65536⟩, ⟨13749, 16384⟩), (⟨465, 512⟩, ⟨451, 1024⟩, ⟨28349, 32768⟩, ⟨27507, 32768⟩), (⟨233, 256⟩, ⟨451, 1024⟩, ⟨56681, 65536⟩, ⟨55035, 65536⟩), (⟨467, 512⟩, ⟨225, 512⟩, ⟨28331, 32768⟩, ⟨55053, 65536⟩), (⟨117, 128⟩, ⟨225, 512⟩, ⟨28323, 32768⟩, ⟨55073, 65536⟩), (⟨469, 512⟩, ⟨449, 1024⟩, ⟨28313, 32768⟩, ⟨55091, 65536⟩), (⟨235, 256⟩, ⟨449, 1024⟩, ⟨28305, 32768⟩, ⟨6889, 8192⟩), (⟨471, 512⟩, ⟨449, 1024⟩, ⟨28297, 32768⟩, ⟨13783, 16384⟩), (⟨59, 64⟩, ⟨7, 16⟩, ⟨56575, 65536⟩, ⟨27575, 32768⟩), (⟨473, 512⟩, ⟨7, 16⟩, ⟨56559, 65536⟩, ⟨27585, 32768⟩), (⟨237, 256⟩, ⟨447, 1024⟩, ⟨56539, 65536⟩, ⟨55187, 65536⟩), (⟨475, 512⟩, ⟨447, 1024⟩, ⟨56523, 65536⟩, ⟨6901, 8192⟩), (⟨119, 128⟩, ⟨223, 512⟩, ⟨7063, 8192⟩, ⟨55225, 65536⟩), (⟨477, 512⟩, ⟨223, 512⟩, ⟨7061, 8192⟩, ⟨55245, 65536⟩), (⟨239, 256⟩, ⟨223, 512⟩, ⟨7059, 8192⟩, ⟨55265, 65536⟩), (⟨479, 512⟩, ⟨445, 1024⟩, ⟨56453, 65536⟩, ⟨27641, 32768⟩), (⟨15, 16⟩, ⟨445, 1024⟩, ⟨56437, 65536⟩, ⟨27651, 32768⟩), (⟨481, 512⟩, ⟨111, 256⟩, ⟨28209, 32768⟩, ⟨55319, 65536⟩), (⟨241, 256⟩, ⟨111, 256⟩, ⟨28201, 32768⟩, ⟨55339, 65536⟩), (⟨483, 512⟩, ⟨443, 1024⟩, ⟨28191, 32768⟩, ⟨13839, 16384⟩), (⟨121, 128⟩, ⟨443, 1024⟩, ⟨28183, 32768⟩, ⟨55375, 65536⟩), (⟨485, 512⟩, ⟨221, 512⟩, ⟨56347, 65536⟩, ⟨1731, 2048⟩), (⟨243, 256⟩, ⟨221, 512⟩, ⟨56331, 65536⟩, ⟨13853, 16384⟩), (⟨487, 512⟩, ⟨221, 512⟩, ⟨56315, 65536⟩, ⟨55431, 65536⟩), (⟨61, 64⟩, ⟨441, 1024⟩, ⟨7037, 8192⟩, ⟨6931, 8192⟩), (⟨489, 512⟩, ⟨441, 1024⟩, ⟨7035, 8192⟩, ⟨55467, 65536⟩), (⟨245, 256⟩, ⟨55, 128⟩, ⟨56261, 65536⟩, ⟨55483, 65536⟩), (⟨491, 512⟩, ⟨55, 128⟩, ⟨28123, 32768⟩, ⟨55503, 65536⟩), (⟨123, 128⟩, ⟨439, 1024⟩, ⟨28113, 32768⟩, ⟨55519, 65536⟩), (⟨493, 512⟩, ⟨439, 1024⟩, ⟨56211, 65536⟩, ⟨27769, 32768⟩), (⟨247, 256⟩, ⟨439, 1024⟩, ⟨56195, 65536⟩, ⟨55557, 65536⟩), (⟨495, 512⟩, ⟨219, 512⟩, ⟨3511, 4096⟩, ⟨55573, 65536⟩), (⟨31, 32⟩, ⟨219, 512⟩, ⟨1755, 2048⟩, ⟨6949, 8192⟩), (⟨497, 512⟩, ⟨437, 1024⟩, ⟨56141, 65536⟩, ⟨6951, 8192⟩), (⟨249, 256⟩, ⟨437, 1024⟩, ⟨56125, 65536⟩, ⟨55627, 65536⟩), (⟨499, 512⟩, ⟨109, 256⟩, ⟨28053, 32768⟩, ⟨55643, 65536⟩), (⟨125, 128⟩, ⟨109, 256⟩, ⟨56091, 65536⟩, ⟨27831, 32768⟩), (⟨501, 512⟩, ⟨109, 256⟩, ⟨56075, 65536⟩, ⟨55681, 65536⟩), (⟨251, 256⟩, ⟨435, 1024⟩, ⟨7007, 8192⟩, ⟨3481, 4096⟩), (⟨503, 512⟩, ⟨435, 1024⟩, ⟨7005, 8192⟩, ⟨55715, 65536⟩), (⟨63, 64⟩, ⟨217, 512⟩, ⟨56021, 65536⟩, ⟨55731, 65536⟩), (⟨505, 512⟩, ⟨217, 512⟩, ⟨28003, 32768⟩, ⟨55749, 65536⟩), (⟨253, 256⟩, ⟨433, 1024⟩, ⟨55987, 65536⟩, ⟨55765, 65536⟩), (⟨507, 512⟩, ⟨433, 1024⟩, ⟨55971, 65536⟩, ⟨55783, 65536⟩), (⟨127, 128⟩, ⟨433, 1024⟩, ⟨13989, 16384⟩, ⟨27901, 32768⟩), (⟨509, 512⟩, ⟨27, 64⟩, ⟨55937, 65536⟩, ⟨55817, 65536⟩), (⟨255, 256⟩, ⟨27, 64⟩, ⟨55921, 65536⟩, ⟨55835, 65536⟩), (⟨511, 512⟩, ⟨431, 1024⟩, ⟨27951, 32768⟩, ⟨27925, 32768⟩), (⟨1, 1⟩, ⟨431, 1024⟩, ⟨55887, 65536⟩, ⟨55869, 65536⟩)]


theorem cert17_b0_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 153 250).toRat : ℝ) t ≤ (cert17_b0_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 153 250).toRat : ℝ) = (153 / 250 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert17_b0_Gp.toRat : ℝ) = (471 / 200 : ℝ) := by norm_num [cert17_b0_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (471 / 200 : ℝ) - gPoly (153 / 250 : ℝ) t =
      (451 / 61200 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (29 / 61200 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (29423 / 489600 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (49663 / 326400 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (77893 / 921600 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (451 / 61200 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (29 / 61200 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (29423 / 489600 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (49663 / 326400 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (77893 / 921600 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (471 / 200 : ℝ) - gPoly (153 / 250 : ℝ) t =
      (77893 / 921600 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (438607 / 489600 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (129629 / 40800 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (30913 / 7650 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (49663 / 30600 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (77893 / 921600 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (438607 / 489600 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (129629 / 40800 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (30913 / 7650 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (49663 / 30600 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert17_b0_hpair4_chk : checkHpair4QP (QPair.mkQ 153 250) (QPair.mkQ 219 200) cert17_b0_Gp cert17_b0_ymax cert17_b0_pair1 cert17_b0_non1 = true := by decide
theorem cert17_b0_valid : ∀ j < 16, (cert17_b0_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert17_b0_Bp (by decide) j
theorem cert17_b0_dual_chk : checkDualV2QP 17 (cOfBpQP cert17_b0_Bp) = true := by decide
theorem cert17_b0_B0 : (cert17_b0_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 17 1 :=
  toRat_le_flagB_of_leB (by omega) (cert17_b0_valid 0 (by omega)) (by decide)
theorem cert17_b0_Blast : (cert17_b0_Bp.getD 15 (QPair.ofNat 0)).toRat ≤ flagB 17 16 :=
  toRat_le_flagB_of_leB (by omega) (cert17_b0_valid 15 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_1 : checkL4StepQP 17 1 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_2 : checkL4StepQP 17 2 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_3 : checkL4StepQP 17 3 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_4 : checkL4StepQP 17 4 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_5 : checkL4StepQP 17 5 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_6 : checkL4StepQP 17 6 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_7 : checkL4StepQP 17 7 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_8 : checkL4StepQP 17 8 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_9 : checkL4StepQP 17 9 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_10 : checkL4StepQP 17 10 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_11 : checkL4StepQP 17 11 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_12 : checkL4StepQP 17 12 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_13 : checkL4StepQP 17 13 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_14 : checkL4StepQP 17 14 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b0_step_15 : checkL4StepQP 17 15 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD 15 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD 15 []) = true := by decide
theorem cert17_b0_steps : ∀ r : Fin 16, 1 ≤ r.1 → checkL4StepQP 17 r.1 (fun j => cert17_b0_Bp.getD j (QPair.ofNat 0)) (cert17_b0_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 219 200) (cert17_b0_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert17_b0_step_1
  | 2 => exact cert17_b0_step_2
  | 3 => exact cert17_b0_step_3
  | 4 => exact cert17_b0_step_4
  | 5 => exact cert17_b0_step_5
  | 6 => exact cert17_b0_step_6
  | 7 => exact cert17_b0_step_7
  | 8 => exact cert17_b0_step_8
  | 9 => exact cert17_b0_step_9
  | 10 => exact cert17_b0_step_10
  | 11 => exact cert17_b0_step_11
  | 12 => exact cert17_b0_step_12
  | 13 => exact cert17_b0_step_13
  | 14 => exact cert17_b0_step_14
  | 15 => exact cert17_b0_step_15
  | _ + 16 => omega

theorem cert17_b0_pack (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 17} (hall_max : ∀ j : Fin 17, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 17, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (153 / 250 : ℝ)) :
    (∏ i : Fin 17, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 17, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 17 cert17_b0_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 153 250).toRat : ℝ) = (153 / 250 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 219 200) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert17_b0_valid cert17_b0_dual_chk cert17_b0_B0 cert17_b0_Blast cert17_b0_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert17_b0_hpair4_chk cert17_b0_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

theorem cert17_b1_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 321 500).toRat : ℝ) t ≤ (cert17_b1_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 321 500).toRat : ℝ) = (321 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert17_b1_Gp.toRat : ℝ) = (1197 / 500 : ℝ) := by norm_num [cert17_b1_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (1197 / 500 : ℝ) - gPoly (321 / 500 : ℝ) t =
      (8323 / 642000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (2417 / 642000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (171629 / 5136000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (381099 / 3424000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (11186063 / 164352000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (8323 / 642000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (2417 / 642000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (171629 / 5136000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (381099 / 3424000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (11186063 / 164352000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (1197 / 500 : ℝ) - gPoly (321 / 500 : ℝ) t =
      (11186063 / 164352000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1939043 / 2568000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (302573 / 107000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (148487 / 40125 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (242237 / 160500 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (11186063 / 164352000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1939043 / 2568000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (302573 / 107000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (148487 / 40125 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (242237 / 160500 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert17_b1_hpair4_chk : checkHpair4QP (QPair.mkQ 321 500) (QPair.mkQ 1117 1000) cert17_b1_Gp cert17_b1_ymax cert17_b1_pair1 cert17_b1_non1 = true := by decide
theorem cert17_b1_valid : ∀ j < 16, (cert17_b1_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert17_b1_Bp (by decide) j
theorem cert17_b1_dual_chk : checkDualV2QP 17 (cOfBpQP cert17_b1_Bp) = true := by decide
theorem cert17_b1_B0 : (cert17_b1_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 17 1 :=
  toRat_le_flagB_of_leB (by omega) (cert17_b1_valid 0 (by omega)) (by decide)
theorem cert17_b1_Blast : (cert17_b1_Bp.getD 15 (QPair.ofNat 0)).toRat ≤ flagB 17 16 :=
  toRat_le_flagB_of_leB (by omega) (cert17_b1_valid 15 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_1 : checkL4StepQP 17 1 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_2 : checkL4StepQP 17 2 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_3 : checkL4StepQP 17 3 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_4 : checkL4StepQP 17 4 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_5 : checkL4StepQP 17 5 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_6 : checkL4StepQP 17 6 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_7 : checkL4StepQP 17 7 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_8 : checkL4StepQP 17 8 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_9 : checkL4StepQP 17 9 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_10 : checkL4StepQP 17 10 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_11 : checkL4StepQP 17 11 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_12 : checkL4StepQP 17 12 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_13 : checkL4StepQP 17 13 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_14 : checkL4StepQP 17 14 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b1_step_15 : checkL4StepQP 17 15 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD 15 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD 15 []) = true := by decide
theorem cert17_b1_steps : ∀ r : Fin 16, 1 ≤ r.1 → checkL4StepQP 17 r.1 (fun j => cert17_b1_Bp.getD j (QPair.ofNat 0)) (cert17_b1_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 1117 1000) (cert17_b1_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert17_b1_step_1
  | 2 => exact cert17_b1_step_2
  | 3 => exact cert17_b1_step_3
  | 4 => exact cert17_b1_step_4
  | 5 => exact cert17_b1_step_5
  | 6 => exact cert17_b1_step_6
  | 7 => exact cert17_b1_step_7
  | 8 => exact cert17_b1_step_8
  | 9 => exact cert17_b1_step_9
  | 10 => exact cert17_b1_step_10
  | 11 => exact cert17_b1_step_11
  | 12 => exact cert17_b1_step_12
  | 13 => exact cert17_b1_step_13
  | 14 => exact cert17_b1_step_14
  | 15 => exact cert17_b1_step_15
  | _ + 16 => omega

theorem cert17_b1_pack (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 17} (hall_max : ∀ j : Fin 17, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 17, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (321 / 500 : ℝ)) :
    (∏ i : Fin 17, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 17, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 17 cert17_b1_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 321 500).toRat : ℝ) = (321 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 1117 1000) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert17_b1_valid cert17_b1_dual_chk cert17_b1_B0 cert17_b1_Blast cert17_b1_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert17_b1_hpair4_chk cert17_b1_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

theorem cert17_b2_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 67 100).toRat : ℝ) t ≤ (cert17_b2_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 67 100).toRat : ℝ) = (67 / 100 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert17_b2_Gp.toRat : ℝ) = (1213 / 500 : ℝ) := by norm_num [cert17_b2_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (1213 / 500 : ℝ) - gPoly (67 / 100 : ℝ) t =
      (2209 / 134000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (211 / 134000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (3407 / 1072000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (153251 / 2144000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (1810629 / 34304000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (2209 / 134000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (211 / 134000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (3407 / 1072000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (153251 / 2144000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (1810629 / 34304000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (1213 / 500 : ℝ) - gPoly (67 / 100 : ℝ) t =
      (1810629 / 34304000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (337719 / 536000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (84501 / 33500 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (28521 / 8375 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (47271 / 33500 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (1810629 / 34304000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (337719 / 536000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (84501 / 33500 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (28521 / 8375 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (47271 / 33500 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert17_b2_hpair4_chk : checkHpair4QP (QPair.mkQ 67 100) (QPair.mkQ 1137 1000) cert17_b2_Gp cert17_b2_ymax cert17_b2_pair1 cert17_b2_non1 = true := by decide
theorem cert17_b2_valid : ∀ j < 16, (cert17_b2_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert17_b2_Bp (by decide) j
theorem cert17_b2_dual_chk : checkDualV2QP 17 (cOfBpQP cert17_b2_Bp) = true := by decide
theorem cert17_b2_B0 : (cert17_b2_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 17 1 :=
  toRat_le_flagB_of_leB (by omega) (cert17_b2_valid 0 (by omega)) (by decide)
theorem cert17_b2_Blast : (cert17_b2_Bp.getD 15 (QPair.ofNat 0)).toRat ≤ flagB 17 16 :=
  toRat_le_flagB_of_leB (by omega) (cert17_b2_valid 15 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_1 : checkL4StepQP 17 1 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_2 : checkL4StepQP 17 2 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_3 : checkL4StepQP 17 3 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_4 : checkL4StepQP 17 4 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_5 : checkL4StepQP 17 5 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_6 : checkL4StepQP 17 6 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_7 : checkL4StepQP 17 7 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_8 : checkL4StepQP 17 8 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_9 : checkL4StepQP 17 9 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_10 : checkL4StepQP 17 10 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_11 : checkL4StepQP 17 11 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_12 : checkL4StepQP 17 12 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_13 : checkL4StepQP 17 13 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_14 : checkL4StepQP 17 14 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b2_step_15 : checkL4StepQP 17 15 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD 15 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD 15 []) = true := by decide
theorem cert17_b2_steps : ∀ r : Fin 16, 1 ≤ r.1 → checkL4StepQP 17 r.1 (fun j => cert17_b2_Bp.getD j (QPair.ofNat 0)) (cert17_b2_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 1137 1000) (cert17_b2_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert17_b2_step_1
  | 2 => exact cert17_b2_step_2
  | 3 => exact cert17_b2_step_3
  | 4 => exact cert17_b2_step_4
  | 5 => exact cert17_b2_step_5
  | 6 => exact cert17_b2_step_6
  | 7 => exact cert17_b2_step_7
  | 8 => exact cert17_b2_step_8
  | 9 => exact cert17_b2_step_9
  | 10 => exact cert17_b2_step_10
  | 11 => exact cert17_b2_step_11
  | 12 => exact cert17_b2_step_12
  | 13 => exact cert17_b2_step_13
  | 14 => exact cert17_b2_step_14
  | 15 => exact cert17_b2_step_15
  | _ + 16 => omega

theorem cert17_b2_pack (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 17} (hall_max : ∀ j : Fin 17, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 17, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (67 / 100 : ℝ)) :
    (∏ i : Fin 17, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 17, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 17 cert17_b2_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 67 100).toRat : ℝ) = (67 / 100 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 1137 1000) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert17_b2_valid cert17_b2_dual_chk cert17_b2_B0 cert17_b2_Blast cert17_b2_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert17_b2_hpair4_chk cert17_b2_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

theorem cert17_b3_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 173 250).toRat : ℝ) t ≤ (cert17_b3_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 173 250).toRat : ℝ) = (173 / 250 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert17_b3_Gp.toRat : ℝ) = (2453 / 1000 : ℝ) := by norm_num [cert17_b3_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (2453 / 1000 : ℝ) - gPoly (173 / 250 : ℝ) t =
      (7863 / 346000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (5077 / 346000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (8799 / 2768000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (316357 / 5536000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (4014053 / 88576000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (7863 / 346000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (5077 / 346000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (8799 / 2768000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (316357 / 5536000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (4014053 / 88576000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (2453 / 1000 : ℝ) - gPoly (173 / 250 : ℝ) t =
      (4014053 / 88576000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1532491 / 2768000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (1606731 / 692000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (138619 / 43250 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (232369 / 173000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (4014053 / 88576000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1532491 / 2768000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (1606731 / 692000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (138619 / 43250 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (232369 / 173000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert17_b3_hpair4_chk : checkHpair4QP (QPair.mkQ 173 250) (QPair.mkQ 289 250) cert17_b3_Gp cert17_b3_ymax cert17_b3_pair1 cert17_b3_non1 = true := by decide
theorem cert17_b3_valid : ∀ j < 16, (cert17_b3_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert17_b3_Bp (by decide) j
theorem cert17_b3_dual_chk : checkDualV2QP 17 (cOfBpQP cert17_b3_Bp) = true := by decide
theorem cert17_b3_B0 : (cert17_b3_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 17 1 :=
  toRat_le_flagB_of_leB (by omega) (cert17_b3_valid 0 (by omega)) (by decide)
theorem cert17_b3_Blast : (cert17_b3_Bp.getD 15 (QPair.ofNat 0)).toRat ≤ flagB 17 16 :=
  toRat_le_flagB_of_leB (by omega) (cert17_b3_valid 15 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_1 : checkL4StepQP 17 1 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_2 : checkL4StepQP 17 2 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_3 : checkL4StepQP 17 3 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_4 : checkL4StepQP 17 4 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_5 : checkL4StepQP 17 5 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_6 : checkL4StepQP 17 6 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_7 : checkL4StepQP 17 7 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_8 : checkL4StepQP 17 8 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_9 : checkL4StepQP 17 9 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_10 : checkL4StepQP 17 10 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_11 : checkL4StepQP 17 11 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_12 : checkL4StepQP 17 12 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_13 : checkL4StepQP 17 13 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_14 : checkL4StepQP 17 14 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert17_b3_step_15 : checkL4StepQP 17 15 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD 15 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD 15 []) = true := by decide
theorem cert17_b3_steps : ∀ r : Fin 16, 1 ≤ r.1 → checkL4StepQP 17 r.1 (fun j => cert17_b3_Bp.getD j (QPair.ofNat 0)) (cert17_b3_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 289 250) (cert17_b3_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert17_b3_step_1
  | 2 => exact cert17_b3_step_2
  | 3 => exact cert17_b3_step_3
  | 4 => exact cert17_b3_step_4
  | 5 => exact cert17_b3_step_5
  | 6 => exact cert17_b3_step_6
  | 7 => exact cert17_b3_step_7
  | 8 => exact cert17_b3_step_8
  | 9 => exact cert17_b3_step_9
  | 10 => exact cert17_b3_step_10
  | 11 => exact cert17_b3_step_11
  | 12 => exact cert17_b3_step_12
  | 13 => exact cert17_b3_step_13
  | 14 => exact cert17_b3_step_14
  | 15 => exact cert17_b3_step_15
  | _ + 16 => omega

theorem cert17_b3_pack (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 17} (hall_max : ∀ j : Fin 17, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 17, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (173 / 250 : ℝ)) :
    (∏ i : Fin 17, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 17, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 17 cert17_b3_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 173 250).toRat : ℝ) = (173 / 250 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 289 250) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert17_b3_valid cert17_b3_dual_chk cert17_b3_B0 cert17_b3_Blast cert17_b3_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert17_b3_hpair4_chk cert17_b3_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

theorem cert18_b0_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 78 125).toRat : ℝ) t ≤ (cert18_b0_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 78 125).toRat : ℝ) = (78 / 125 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert18_b0_Gp.toRat : ℝ) = (2371 / 1000 : ℝ) := by norm_num [cert18_b0_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (2371 / 1000 : ℝ) - gPoly (78 / 125 : ℝ) t =
      (1501 / 156000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (127 / 78000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (60923 / 1248000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (56219 / 416000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (3102881 / 39936000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (1501 / 156000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (127 / 78000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (60923 / 1248000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (56219 / 416000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (3102881 / 39936000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (2371 / 1000 : ℝ) - gPoly (78 / 125 : ℝ) t =
      (3102881 / 39936000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (2090939 / 2496000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (630883 / 208000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (5851 / 1500 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (61469 / 39000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (3102881 / 39936000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (2090939 / 2496000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (630883 / 208000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (5851 / 1500 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (61469 / 39000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert18_b0_hpair4_chk : checkHpair4QP (QPair.mkQ 78 125) (QPair.mkQ 138 125) cert18_b0_Gp cert18_b0_ymax cert18_b0_pair1 cert18_b0_non1 = true := by decide
theorem cert18_b0_valid : ∀ j < 17, (cert18_b0_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert18_b0_Bp (by decide) j
theorem cert18_b0_dual_chk : checkDualV2QP 18 (cOfBpQP cert18_b0_Bp) = true := by decide
theorem cert18_b0_B0 : (cert18_b0_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 18 1 :=
  toRat_le_flagB_of_leB (by omega) (cert18_b0_valid 0 (by omega)) (by decide)
theorem cert18_b0_Blast : (cert18_b0_Bp.getD 16 (QPair.ofNat 0)).toRat ≤ flagB 18 17 :=
  toRat_le_flagB_of_leB (by omega) (cert18_b0_valid 16 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_1 : checkL4StepQP 18 1 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_2 : checkL4StepQP 18 2 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_3 : checkL4StepQP 18 3 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_4 : checkL4StepQP 18 4 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_5 : checkL4StepQP 18 5 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_6 : checkL4StepQP 18 6 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_7 : checkL4StepQP 18 7 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_8 : checkL4StepQP 18 8 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_9 : checkL4StepQP 18 9 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_10 : checkL4StepQP 18 10 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_11 : checkL4StepQP 18 11 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_12 : checkL4StepQP 18 12 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_13 : checkL4StepQP 18 13 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_14 : checkL4StepQP 18 14 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_15 : checkL4StepQP 18 15 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 15 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 15 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b0_step_16 : checkL4StepQP 18 16 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD 16 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD 16 []) = true := by decide
theorem cert18_b0_steps : ∀ r : Fin 17, 1 ≤ r.1 → checkL4StepQP 18 r.1 (fun j => cert18_b0_Bp.getD j (QPair.ofNat 0)) (cert18_b0_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 138 125) (cert18_b0_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert18_b0_step_1
  | 2 => exact cert18_b0_step_2
  | 3 => exact cert18_b0_step_3
  | 4 => exact cert18_b0_step_4
  | 5 => exact cert18_b0_step_5
  | 6 => exact cert18_b0_step_6
  | 7 => exact cert18_b0_step_7
  | 8 => exact cert18_b0_step_8
  | 9 => exact cert18_b0_step_9
  | 10 => exact cert18_b0_step_10
  | 11 => exact cert18_b0_step_11
  | 12 => exact cert18_b0_step_12
  | 13 => exact cert18_b0_step_13
  | 14 => exact cert18_b0_step_14
  | 15 => exact cert18_b0_step_15
  | 16 => exact cert18_b0_step_16
  | _ + 17 => omega

theorem cert18_b0_pack (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 18} (hall_max : ∀ j : Fin 18, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 18, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (78 / 125 : ℝ)) :
    (∏ i : Fin 18, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 18, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 18 cert18_b0_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 78 125).toRat : ℝ) = (78 / 125 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 138 125) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert18_b0_valid cert18_b0_dual_chk cert18_b0_B0 cert18_b0_Blast cert18_b0_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert18_b0_hpair4_chk cert18_b0_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

theorem cert18_b1_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 83 125).toRat : ℝ) t ≤ (cert18_b1_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 83 125).toRat : ℝ) = (83 / 125 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert18_b1_Gp.toRat : ℝ) = (2419 / 1000 : ℝ) := by norm_num [cert18_b1_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (2419 / 1000 : ℝ) - gPoly (83 / 125 : ℝ) t =
      (1277 / 83000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (91 / 166000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (1199 / 166000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (207831 / 2656000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (73807 / 1328000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (1277 / 83000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (91 / 166000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (1199 / 166000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (207831 / 2656000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (73807 / 1328000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (2419 / 1000 : ℝ) - gPoly (83 / 125 : ℝ) t =
      (73807 / 1328000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1738331 / 2656000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (1715421 / 664000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (35951 / 10375 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (118777 / 83000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (73807 / 1328000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1738331 / 2656000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (1715421 / 664000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (35951 / 10375 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (118777 / 83000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert18_b1_hpair4_chk : checkHpair4QP (QPair.mkQ 83 125) (QPair.mkQ 1133 1000) cert18_b1_Gp cert18_b1_ymax cert18_b1_pair1 cert18_b1_non1 = true := by decide
theorem cert18_b1_valid : ∀ j < 17, (cert18_b1_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert18_b1_Bp (by decide) j
theorem cert18_b1_dual_chk : checkDualV2QP 18 (cOfBpQP cert18_b1_Bp) = true := by decide
theorem cert18_b1_B0 : (cert18_b1_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 18 1 :=
  toRat_le_flagB_of_leB (by omega) (cert18_b1_valid 0 (by omega)) (by decide)
theorem cert18_b1_Blast : (cert18_b1_Bp.getD 16 (QPair.ofNat 0)).toRat ≤ flagB 18 17 :=
  toRat_le_flagB_of_leB (by omega) (cert18_b1_valid 16 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_1 : checkL4StepQP 18 1 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_2 : checkL4StepQP 18 2 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_3 : checkL4StepQP 18 3 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_4 : checkL4StepQP 18 4 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_5 : checkL4StepQP 18 5 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_6 : checkL4StepQP 18 6 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_7 : checkL4StepQP 18 7 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_8 : checkL4StepQP 18 8 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_9 : checkL4StepQP 18 9 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_10 : checkL4StepQP 18 10 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_11 : checkL4StepQP 18 11 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_12 : checkL4StepQP 18 12 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_13 : checkL4StepQP 18 13 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_14 : checkL4StepQP 18 14 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_15 : checkL4StepQP 18 15 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 15 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 15 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b1_step_16 : checkL4StepQP 18 16 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD 16 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD 16 []) = true := by decide
theorem cert18_b1_steps : ∀ r : Fin 17, 1 ≤ r.1 → checkL4StepQP 18 r.1 (fun j => cert18_b1_Bp.getD j (QPair.ofNat 0)) (cert18_b1_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 1133 1000) (cert18_b1_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert18_b1_step_1
  | 2 => exact cert18_b1_step_2
  | 3 => exact cert18_b1_step_3
  | 4 => exact cert18_b1_step_4
  | 5 => exact cert18_b1_step_5
  | 6 => exact cert18_b1_step_6
  | 7 => exact cert18_b1_step_7
  | 8 => exact cert18_b1_step_8
  | 9 => exact cert18_b1_step_9
  | 10 => exact cert18_b1_step_10
  | 11 => exact cert18_b1_step_11
  | 12 => exact cert18_b1_step_12
  | 13 => exact cert18_b1_step_13
  | 14 => exact cert18_b1_step_14
  | 15 => exact cert18_b1_step_15
  | 16 => exact cert18_b1_step_16
  | _ + 17 => omega

theorem cert18_b1_pack (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 18} (hall_max : ∀ j : Fin 18, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 18, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (83 / 125 : ℝ)) :
    (∏ i : Fin 18, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 18, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 18 cert18_b1_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 83 125).toRat : ℝ) = (83 / 125 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 1133 1000) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert18_b1_valid cert18_b1_dual_chk cert18_b1_B0 cert18_b1_Blast cert18_b1_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert18_b1_hpair4_chk cert18_b1_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

theorem cert18_b2_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 347 500).toRat : ℝ) t ≤ (cert18_b2_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 347 500).toRat : ℝ) = (347 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert18_b2_Gp.toRat : ℝ) = (491 / 200 : ℝ) := by norm_num [cert18_b2_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (491 / 200 : ℝ) - gPoly (347 / 500 : ℝ) t =
      (3179 / 138800 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (1991 / 138800 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (1067 / 1110400 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (120831 / 2220800 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (1573849 / 35532800 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (3179 / 138800 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (1991 / 138800 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (1067 / 1110400 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (120831 / 2220800 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (1573849 / 35532800 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (491 / 200 : ℝ) - gPoly (347 / 500 : ℝ) t =
      (1573849 / 35532800 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (302839 / 555200 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (79881 / 34700 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (55277 / 17350 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (92777 / 69400 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (1573849 / 35532800 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (302839 / 555200 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (79881 / 34700 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (55277 / 17350 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (92777 / 69400 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert18_b2_hpair4_chk : checkHpair4QP (QPair.mkQ 347 500) (QPair.mkQ 1159 1000) cert18_b2_Gp cert18_b2_ymax cert18_b2_pair1 cert18_b2_non1 = true := by decide
theorem cert18_b2_valid : ∀ j < 17, (cert18_b2_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert18_b2_Bp (by decide) j
theorem cert18_b2_dual_chk : checkDualV2QP 18 (cOfBpQP cert18_b2_Bp) = true := by decide
theorem cert18_b2_B0 : (cert18_b2_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 18 1 :=
  toRat_le_flagB_of_leB (by omega) (cert18_b2_valid 0 (by omega)) (by decide)
theorem cert18_b2_Blast : (cert18_b2_Bp.getD 16 (QPair.ofNat 0)).toRat ≤ flagB 18 17 :=
  toRat_le_flagB_of_leB (by omega) (cert18_b2_valid 16 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_1 : checkL4StepQP 18 1 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_2 : checkL4StepQP 18 2 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_3 : checkL4StepQP 18 3 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_4 : checkL4StepQP 18 4 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_5 : checkL4StepQP 18 5 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_6 : checkL4StepQP 18 6 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_7 : checkL4StepQP 18 7 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_8 : checkL4StepQP 18 8 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_9 : checkL4StepQP 18 9 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_10 : checkL4StepQP 18 10 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_11 : checkL4StepQP 18 11 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_12 : checkL4StepQP 18 12 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_13 : checkL4StepQP 18 13 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_14 : checkL4StepQP 18 14 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_15 : checkL4StepQP 18 15 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 15 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 15 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b2_step_16 : checkL4StepQP 18 16 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD 16 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD 16 []) = true := by decide
theorem cert18_b2_steps : ∀ r : Fin 17, 1 ≤ r.1 → checkL4StepQP 18 r.1 (fun j => cert18_b2_Bp.getD j (QPair.ofNat 0)) (cert18_b2_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 1159 1000) (cert18_b2_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert18_b2_step_1
  | 2 => exact cert18_b2_step_2
  | 3 => exact cert18_b2_step_3
  | 4 => exact cert18_b2_step_4
  | 5 => exact cert18_b2_step_5
  | 6 => exact cert18_b2_step_6
  | 7 => exact cert18_b2_step_7
  | 8 => exact cert18_b2_step_8
  | 9 => exact cert18_b2_step_9
  | 10 => exact cert18_b2_step_10
  | 11 => exact cert18_b2_step_11
  | 12 => exact cert18_b2_step_12
  | 13 => exact cert18_b2_step_13
  | 14 => exact cert18_b2_step_14
  | 15 => exact cert18_b2_step_15
  | 16 => exact cert18_b2_step_16
  | _ + 17 => omega

theorem cert18_b2_pack (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 18} (hall_max : ∀ j : Fin 18, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 18, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (347 / 500 : ℝ)) :
    (∏ i : Fin 18, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 18, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 18 cert18_b2_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 347 500).toRat : ℝ) = (347 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 1159 1000) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert18_b2_valid cert18_b2_dual_chk cert18_b2_B0 cert18_b2_Blast cert18_b2_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert18_b2_hpair4_chk cert18_b2_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

theorem cert18_b3_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 89 125).toRat : ℝ) t ≤ (cert18_b3_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 89 125).toRat : ℝ) = (89 / 125 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert18_b3_Gp.toRat : ℝ) = (619 / 250 : ℝ) := by norm_num [cert18_b3_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (619 / 250 : ℝ) - gPoly (89 / 125 : ℝ) t =
      (2489 / 89000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (4537 / 178000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (1847 / 712000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (126717 / 2848000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (884809 / 22784000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (2489 / 89000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (4537 / 178000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (1847 / 712000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (126717 / 2848000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (884809 / 22784000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (619 / 250 : ℝ) - gPoly (89 / 125 : ℝ) t =
      (884809 / 22784000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1389467 / 2848000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (1530597 / 712000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (67489 / 22250 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (28591 / 22250 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (884809 / 22784000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1389467 / 2848000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (1530597 / 712000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (67489 / 22250 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (28591 / 22250 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert18_b3_hpair4_chk : checkHpair4QP (QPair.mkQ 89 125) (QPair.mkQ 591 500) cert18_b3_Gp cert18_b3_ymax cert18_b3_pair1 cert18_b3_non1 = true := by decide
theorem cert18_b3_valid : ∀ j < 17, (cert18_b3_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert18_b3_Bp (by decide) j
theorem cert18_b3_dual_chk : checkDualV2QP 18 (cOfBpQP cert18_b3_Bp) = true := by decide
theorem cert18_b3_B0 : (cert18_b3_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 18 1 :=
  toRat_le_flagB_of_leB (by omega) (cert18_b3_valid 0 (by omega)) (by decide)
theorem cert18_b3_Blast : (cert18_b3_Bp.getD 16 (QPair.ofNat 0)).toRat ≤ flagB 18 17 :=
  toRat_le_flagB_of_leB (by omega) (cert18_b3_valid 16 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_1 : checkL4StepQP 18 1 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_2 : checkL4StepQP 18 2 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_3 : checkL4StepQP 18 3 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_4 : checkL4StepQP 18 4 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_5 : checkL4StepQP 18 5 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_6 : checkL4StepQP 18 6 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_7 : checkL4StepQP 18 7 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_8 : checkL4StepQP 18 8 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_9 : checkL4StepQP 18 9 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_10 : checkL4StepQP 18 10 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_11 : checkL4StepQP 18 11 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_12 : checkL4StepQP 18 12 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_13 : checkL4StepQP 18 13 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_14 : checkL4StepQP 18 14 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 14 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_15 : checkL4StepQP 18 15 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 15 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 15 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert18_b3_step_16 : checkL4StepQP 18 16 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD 16 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD 16 []) = true := by decide
theorem cert18_b3_steps : ∀ r : Fin 17, 1 ≤ r.1 → checkL4StepQP 18 r.1 (fun j => cert18_b3_Bp.getD j (QPair.ofNat 0)) (cert18_b3_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 591 500) (cert18_b3_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert18_b3_step_1
  | 2 => exact cert18_b3_step_2
  | 3 => exact cert18_b3_step_3
  | 4 => exact cert18_b3_step_4
  | 5 => exact cert18_b3_step_5
  | 6 => exact cert18_b3_step_6
  | 7 => exact cert18_b3_step_7
  | 8 => exact cert18_b3_step_8
  | 9 => exact cert18_b3_step_9
  | 10 => exact cert18_b3_step_10
  | 11 => exact cert18_b3_step_11
  | 12 => exact cert18_b3_step_12
  | 13 => exact cert18_b3_step_13
  | 14 => exact cert18_b3_step_14
  | 15 => exact cert18_b3_step_15
  | 16 => exact cert18_b3_step_16
  | _ + 17 => omega

theorem cert18_b3_pack (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 18} (hall_max : ∀ j : Fin 18, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 18, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (89 / 125 : ℝ)) :
    (∏ i : Fin 18, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 18, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 18 cert18_b3_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 89 125).toRat : ℝ) = (89 / 125 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 591 500) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert18_b3_valid cert18_b3_dual_chk cert18_b3_B0 cert18_b3_Blast cert18_b3_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert18_b3_hpair4_chk cert18_b3_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))


/-! #### Section 5A: Unconditional `L₄` Bound, Threshold & Assembler for `k = 18` (`n = 17`, `log B = 681.12`) -/

/-- Exact binding rational constant for the unconditional 5-bucket `L₄` bound at `k = 18` (`n = 17`):
`log B = -(1/2) ln(effPow17) = 681.1232` (`−3.9958` nats over Euclidean `685.1190`). -/
def effPow17 : ℚ :=
  ((2 * (612 / 1000 : ℚ)) ^ 17 * (1757 : ℚ) ^ 14 * (46704403 : ℚ)) * (flagKL4 17 cert17_b1_Bp) ^ 17

def effPow17QP : QPair :=
  QPair.reduce (QPair.mul
    (QPair.reduce (QPair.mul (QPair.reduce (QPair.mul
      (QPair.powNat (QPair.mkQ 1224 1000) 17) (QPair.powNat (QPair.ofNat 1757) 14))) (QPair.ofNat 46704403)))
    (QPair.powNat (flagKL4QP 17 cert17_b1_Bp) 17))

theorem effPow17QP_valid : effPow17QP.valid := by
  unfold effPow17QP
  exact QPair.reduce_valid (QPair.mul_valid
    (QPair.reduce_valid (QPair.mul_valid (QPair.reduce_valid (QPair.mul_valid
      (QPair.powNat_valid (by decide : (QPair.mkQ 1224 1000).valid) 17) (QPair.powNat_valid (QPair.ofNat_valid _) 14))) (QPair.ofNat_valid _)))
    (QPair.powNat_valid (flagKL4QP_valid (n := 17) (by omega) cert17_b1_valid) 17))

theorem toRat_effPow17QP : effPow17QP.toRat = effPow17 := by
  unfold effPow17QP effPow17
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 1224 1000).valid) 17) (QPair.powNat_valid (QPair.ofNat_valid 1757) 14)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 46704403)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 17) (by omega) cert17_b1_valid) 17)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 17) (by omega) cert17_b1_valid]
  norm_num

theorem effPow17_nonneg : 0 ≤ effPow17 := by
  unfold effPow17
  have hk := le_of_lt (flagKL4_pos_of_check cert17_b1_valid cert17_b1_dual_chk)
  positivity

theorem effPow17_le_b0 : effPow17 ≤ ((1522 : ℚ) * flagKL4 17 cert17_b0_Bp) ^ 17 := by
  refine le_of_qpair_le effPow17QP_valid
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 1522) (flagKL4QP_valid (n := 17) (by omega) cert17_b0_valid))) 17)
    toRat_effPow17QP ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 1522) (flagKL4QP_valid (n := 17) (by omega) cert17_b0_valid)),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKL4QP (n := 17) (by omega) cert17_b0_valid]; norm_num

theorem effPow17_le_b2 :
    effPow17 ≤ ((2 * (642 / 1000 : ℚ)) ^ 17 * (1757 : ℚ) ^ 14 * (46704403 : ℚ)) * (flagKL4 17 cert17_b2_Bp) ^ 17 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 1284 1000).valid) 17) (QPair.powNat_valid (QPair.ofNat_valid 1757) 14)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 46704403)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 17) (by omega) cert17_b2_valid) 17)
  refine le_of_qpair_le effPow17QP_valid (QPair.reduce_valid hv3) toRat_effPow17QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 17) (by omega) cert17_b2_valid]; norm_num

theorem effPow17_le_b3 :
    effPow17 ≤ ((2 * (670 / 1000 : ℚ)) ^ 17 * (1757 : ℚ) ^ 14 * (46704403 : ℚ)) * (flagKL4 17 cert17_b3_Bp) ^ 17 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 1340 1000).valid) 17) (QPair.powNat_valid (QPair.ofNat_valid 1757) 14)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 46704403)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 17) (by omega) cert17_b3_valid) 17)
  refine le_of_qpair_le effPow17QP_valid (QPair.reduce_valid hv3) toRat_effPow17QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 17) (by omega) cert17_b3_valid]; norm_num

theorem effPow17_le_dc :
    effPow17 ≤ ((2 * (692 / 1000 : ℚ)) ^ 17 * (1757 : ℚ) ^ 14 * (46704403 : ℚ)) * (flagKDual 17) ^ 17 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 1384 1000).valid) 17) (QPair.powNat_valid (QPair.ofNat_valid 1757) 14)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 46704403)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKDualQP_valid (n := 17) (by omega)) 17)
  refine le_of_qpair_le effPow17QP_valid (QPair.reduce_valid hv3) toRat_effPow17QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKDualQP (n := 17) (by omega)]; norm_num

/-- **UNCONDITIONAL `L₄ + 2D-Voronoi + DualCap` Speed-Product Bound for `k = 18` (`n = 17`):**
`log B = 681.12` (`−4.00` nats over Euclidean `685.12`), proved across all `v : Fin 17 → ℕ`
via the 5-bucket `S`-split using strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem ellipsoid_speed_product_bound_seventeen_l4
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPow17 < 1 := by
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, _hall_mid, hC1⟩ :=
    counterexample_interval_cut (by omega) hv_pos hce
  set S : ℝ := ∑ k : Fin 17, shapeW ((v k : ℝ) / (v i₁ : ℝ))
  by_cases h0 : S ≤ (153 / 250 : ℝ)
  · have hwf := cert17_b0_pack hprev hv_pos hprim hce hall_max h0
    have hbd := ellipsoid_bound_of_fixed_H0 (n := 17) (K := 10) (p₁ := 152) (p₂ := 4) (pm := 1)
      (Cm := 1149652945331041548834299576318)
      (Cp := 4428803573224240697880918971843438674702040887928905083734048564124027) (H₀ := 1522)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (flagKL4_pos_of_check cert17_b0_valid cert17_b0_dual_chk)
      hmid_seventeen hpair_seventeen (by norm_num) hv_pos h12 h1n h2n hall_max hC1 hwf
    exact bound_mono_const effPow17_le_b0 hbd
  · by_cases h1 : S ≤ (321 / 500 : ℝ)
    · have hwf := cert17_b1_pack hprev hv_pos hprim hce hall_max h1
      have hS_ge : ((612 / 1000 : ℚ) : ℝ) ≤ S := by push_cast; linarith
      exact ellipsoid_bound_of_S_ge (n := 17) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (flagKL4_pos_of_check cert17_b1_valid cert17_b1_dual_chk)
        hmid_k1_seventeen hpair_k1_seventeen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
    · by_cases h2 : S ≤ (67 / 100 : ℝ)
      · have hwf := cert17_b2_pack hprev hv_pos hprim hce hall_max h2
        have hS_ge : ((642 / 1000 : ℚ) : ℝ) ≤ S := by push_cast; linarith
        have hbd := ellipsoid_bound_of_S_ge (n := 17) (by omega) (by norm_num) (by norm_num) (by norm_num)
          (flagKL4_pos_of_check cert17_b2_valid cert17_b2_dual_chk)
          hmid_k1_seventeen hpair_k1_seventeen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
        exact bound_mono_const effPow17_le_b2 hbd
      · by_cases h3 : S ≤ (173 / 250 : ℝ)
        · have hwf := cert17_b3_pack hprev hv_pos hprim hce hall_max h3
          have hS_ge : ((670 / 1000 : ℚ) : ℝ) ≤ S := by push_cast; linarith
          have hbd := ellipsoid_bound_of_S_ge (n := 17) (by omega) (by norm_num) (by norm_num) (by norm_num)
            (flagKL4_pos_of_check cert17_b3_valid cert17_b3_dual_chk)
            hmid_k1_seventeen hpair_k1_seventeen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
          exact bound_mono_const effPow17_le_b3 hbd
        · have hwf := weighted_flag_bound_dual_v2_six_to_twentyone (n := 17) (by omega) (by omega)
            hprev hv_pos hprim hce (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
          have hS_ge : ((692 / 1000 : ℚ) : ℝ) ≤ S := by push_cast; linarith
          have hbd := ellipsoid_bound_of_S_ge (n := 17) (by omega) (by norm_num) (by norm_num) (by norm_num)
            (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone 17 (by omega) (by omega)))
            hmid_k1_seventeen hpair_k1_seventeen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
          exact bound_mono_const effPow17_le_dc hbd

theorem flag_l4_threshold_seventeen :
    1 ≤ ((extSieveLcm 17 primesSeventeenDual : ℚ) ^ 2) * effPow17 := by
  rw [extSieveLcm_primesSeventeenDual]
  exact threshold_of_qpair effPow17QP_valid toRat_effPow17QP (by decide)

/-- Ready-to-use unconditional `L₄` sharded assembler for `k = 18` (`n = 17`) on `primesSeventeenDual`
(120 primes, max `709`, **drops `p = 719`** with `+1.64` nats margin!). -/
theorem posInt_seventeen_l4_of_primeDivs
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesSeventeenDual, ∀ v : Fin 17 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / ((17 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 17) (C := effPow17) (by omega) effPow17_nonneg
    primesSeventeenDual hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_seventeen_l4 hprev hv_pos hprim hce)
    flag_l4_threshold_seventeen

/-! #### Section 5B: Unconditional `L₄` Bound, Threshold & Assembler for `k = 19` (`n = 18`, `log B = 788.84`, **DROPS `p = 827`**!) -/

/-- Exact binding rational constant for the unconditional 5-bucket `L₄` bound at `k = 19` (`n = 18`):
`log B = -(1/2) ln(effPow18) = 788.8382` (`−4.5209` nats over Euclidean `793.3591`). -/
def effPow18 : ℚ :=
  ((2 * (624 / 1000 : ℚ)) ^ 18 * (1992 : ℚ) ^ 15 * (68396398 : ℚ)) * (flagKL4 18 cert18_b1_Bp) ^ 18

def effPow18QP : QPair :=
  QPair.reduce (QPair.mul
    (QPair.reduce (QPair.mul (QPair.reduce (QPair.mul
      (QPair.powNat (QPair.mkQ 1248 1000) 18) (QPair.powNat (QPair.ofNat 1992) 15))) (QPair.ofNat 68396398)))
    (QPair.powNat (flagKL4QP 18 cert18_b1_Bp) 18))

theorem effPow18QP_valid : effPow18QP.valid := by
  unfold effPow18QP
  exact QPair.reduce_valid (QPair.mul_valid
    (QPair.reduce_valid (QPair.mul_valid (QPair.reduce_valid (QPair.mul_valid
      (QPair.powNat_valid (by decide : (QPair.mkQ 1248 1000).valid) 18) (QPair.powNat_valid (QPair.ofNat_valid _) 15))) (QPair.ofNat_valid _)))
    (QPair.powNat_valid (flagKL4QP_valid (n := 18) (by omega) cert18_b1_valid) 18))

theorem toRat_effPow18QP : effPow18QP.toRat = effPow18 := by
  unfold effPow18QP effPow18
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 1248 1000).valid) 18) (QPair.powNat_valid (QPair.ofNat_valid 1992) 15)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 68396398)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 18) (by omega) cert18_b1_valid) 18)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 18) (by omega) cert18_b1_valid]
  norm_num

theorem effPow18_nonneg : 0 ≤ effPow18 := by
  unfold effPow18
  have hk := le_of_lt (flagKL4_pos_of_check cert18_b1_valid cert18_b1_dual_chk)
  positivity

theorem effPow18_le_b0 : effPow18 ≤ ((1739 : ℚ) * flagKL4 18 cert18_b0_Bp) ^ 18 := by
  refine le_of_qpair_le effPow18QP_valid
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 1739) (flagKL4QP_valid (n := 18) (by omega) cert18_b0_valid))) 18)
    toRat_effPow18QP ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 1739) (flagKL4QP_valid (n := 18) (by omega) cert18_b0_valid)),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKL4QP (n := 18) (by omega) cert18_b0_valid]; norm_num

theorem effPow18_le_b2 :
    effPow18 ≤ ((2 * (664 / 1000 : ℚ)) ^ 18 * (1992 : ℚ) ^ 15 * (68396398 : ℚ)) * (flagKL4 18 cert18_b2_Bp) ^ 18 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 1328 1000).valid) 18) (QPair.powNat_valid (QPair.ofNat_valid 1992) 15)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 68396398)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 18) (by omega) cert18_b2_valid) 18)
  refine le_of_qpair_le effPow18QP_valid (QPair.reduce_valid hv3) toRat_effPow18QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 18) (by omega) cert18_b2_valid]; norm_num

theorem effPow18_le_b3 :
    effPow18 ≤ ((2 * (694 / 1000 : ℚ)) ^ 18 * (1992 : ℚ) ^ 15 * (68396398 : ℚ)) * (flagKL4 18 cert18_b3_Bp) ^ 18 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 1388 1000).valid) 18) (QPair.powNat_valid (QPair.ofNat_valid 1992) 15)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 68396398)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 18) (by omega) cert18_b3_valid) 18)
  refine le_of_qpair_le effPow18QP_valid (QPair.reduce_valid hv3) toRat_effPow18QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 18) (by omega) cert18_b3_valid]; norm_num

theorem effPow18_le_dc :
    effPow18 ≤ ((2 * (712 / 1000 : ℚ)) ^ 18 * (1992 : ℚ) ^ 15 * (68396398 : ℚ)) * (flagKDual 18) ^ 18 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 1424 1000).valid) 18) (QPair.powNat_valid (QPair.ofNat_valid 1992) 15)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 68396398)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKDualQP_valid (n := 18) (by omega)) 18)
  refine le_of_qpair_le effPow18QP_valid (QPair.reduce_valid hv3) toRat_effPow18QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKDualQP (n := 18) (by omega)]; norm_num

/-- **UNCONDITIONAL `L₄ + 2D-Voronoi + DualCap` Speed-Product Bound for `k = 19` (`n = 18`):**
`log B = 788.84` (`−4.52` nats over Euclidean `793.36`), proved across all `v : Fin 18 → ℕ`
via the 5-bucket `S`-split using strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem ellipsoid_speed_product_bound_eighteen_l4
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPow18 < 1 := by
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, _hall_mid, hC1⟩ :=
    counterexample_interval_cut (by omega) hv_pos hce
  set S : ℝ := ∑ k : Fin 18, shapeW ((v k : ℝ) / (v i₁ : ℝ))
  by_cases h0 : S ≤ (78 / 125 : ℝ)
  · have hwf := cert18_b0_pack hprev hv_pos hprim hce hall_max h0
    have hbd := ellipsoid_bound_of_fixed_H0 (n := 18) (K := 10) (p₁ := 161) (p₂ := 4) (pm := 1)
      (Cm := 3561345109903368910473506112174)
      (Cp := 107011264384096327318489881511242064342466764335255251990498810068309815) (H₀ := 1739)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (flagKL4_pos_of_check cert18_b0_valid cert18_b0_dual_chk)
      hmid_eighteen hpair_eighteen (by norm_num) hv_pos h12 h1n h2n hall_max hC1 hwf
    exact bound_mono_const effPow18_le_b0 hbd
  · by_cases h1 : S ≤ (83 / 125 : ℝ)
    · have hwf := cert18_b1_pack hprev hv_pos hprim hce hall_max h1
      have hS_ge : ((624 / 1000 : ℚ) : ℝ) ≤ S := by push_cast; linarith
      exact ellipsoid_bound_of_S_ge (n := 18) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (flagKL4_pos_of_check cert18_b1_valid cert18_b1_dual_chk)
        hmid_k1_eighteen hpair_k1_eighteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
    · by_cases h2 : S ≤ (347 / 500 : ℝ)
      · have hwf := cert18_b2_pack hprev hv_pos hprim hce hall_max h2
        have hS_ge : ((664 / 1000 : ℚ) : ℝ) ≤ S := by push_cast; linarith
        have hbd := ellipsoid_bound_of_S_ge (n := 18) (by omega) (by norm_num) (by norm_num) (by norm_num)
          (flagKL4_pos_of_check cert18_b2_valid cert18_b2_dual_chk)
          hmid_k1_eighteen hpair_k1_eighteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
        exact bound_mono_const effPow18_le_b2 hbd
      · by_cases h3 : S ≤ (89 / 125 : ℝ)
        · have hwf := cert18_b3_pack hprev hv_pos hprim hce hall_max h3
          have hS_ge : ((694 / 1000 : ℚ) : ℝ) ≤ S := by push_cast; linarith
          have hbd := ellipsoid_bound_of_S_ge (n := 18) (by omega) (by norm_num) (by norm_num) (by norm_num)
            (flagKL4_pos_of_check cert18_b3_valid cert18_b3_dual_chk)
            hmid_k1_eighteen hpair_k1_eighteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
          exact bound_mono_const effPow18_le_b3 hbd
        · have hwf := weighted_flag_bound_dual_v2_six_to_twentyone (n := 18) (by omega) (by omega)
            hprev hv_pos hprim hce (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
          have hS_ge : ((712 / 1000 : ℚ) : ℝ) ≤ S := by push_cast; linarith
          have hbd := ellipsoid_bound_of_S_ge (n := 18) (by omega) (by norm_num) (by norm_num) (by norm_num)
            (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone 18 (by omega) (by omega)))
            hmid_k1_eighteen hpair_k1_eighteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
          exact bound_mono_const effPow18_le_dc hbd

/-- Tightened 135-prime greedy list for `k = 19` (`n = 18`, unconditional `L₄`, `log B = 788.84`):
**unconditionally drops the heaviest prime `p = 827`** (`ln D = 789.09`, margin `+0.25` nats)! -/
def primesEighteenL4 : List ℕ :=
  [
    23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
    269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
    367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
    461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
    571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
    773, 787, 797, 809, 811, 821, 823]

def modulusEighteenL4 : ℕ :=
    232792560 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 *
    83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 * 157 *
    163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 * 239 *
    241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 * 317 * 331 *
    337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 * 419 * 421 *
    431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 * 491 * 499 * 503 * 509 *
    521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 * 593 * 599 * 601 * 607 * 613 *
    617 * 619 * 631 * 641 * 643 * 647 * 653 * 659 * 661 * 673 * 677 * 683 * 691 * 701 * 709 *
    719 * 727 * 733 * 739 * 743 * 751 * 757 * 761 * 769 * 773 * 787 * 797 * 809 * 811 * 821 *
    823

theorem extSieveLcm_primesEighteenL4 :
    extSieveLcm 18 primesEighteenL4 = modulusEighteenL4 := by
  unfold extSieveLcm primesEighteenL4 modulusEighteenL4
  rw [baseLcm_eighteen]
  decide

theorem flag_l4_threshold_eighteen :
    1 ≤ ((extSieveLcm 18 primesEighteenL4 : ℚ) ^ 2) * effPow18 := by
  rw [extSieveLcm_primesEighteenL4]
  exact threshold_of_qpair effPow18QP_valid toRat_effPow18QP (by decide)

/-- Ready-to-use unconditional `L₄` sharded assembler for `k = 19` (`n = 18`) on `primesEighteenL4`
(135 primes, max `823`, **unconditionally drops `p = 827`**!). -/
theorem posInt_eighteen_l4_of_primeDivs
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesEighteenL4, ∀ v : Fin 18 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / ((18 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 18) (C := effPow18) (by omega) effPow18_nonneg
    primesEighteenL4 hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_eighteen_l4 hprev hv_pos hprim hce)
    flag_l4_threshold_eighteen

/-! #### Section 5C: Unconditional `L₄` Bounds, Thresholds & Assemblers for `k = 15, 16, 17` (`n = 14, 15, 16`)
Note: For `k = 7..14` (`n = 6..13`), the `L₄` prefix booster gives `+0.00` nats over `DualCap + 2D-Voronoi`
on the `shapeQ` ellipsoid (`r ≥ 6` threshold + `M₄` penalty), so `ellipsoid_speed_product_bound_dual_v2_{six..thirteen}`
already give the exact optimal unconditional `L₄ + 2D-Voronoi + DualCap` bounds. -/

theorem hmid_k1_fourteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((1135 : ℚ) : ℝ) * x ^ 2 ≤ (shapeQ x) ^ 14 := by
  simpa using (show ∀ x : ℝ, 0 < x → x ≤ 1 → (1135 : ℝ) * x ^ 2 ≤ (shapeQ x) ^ 14 by
    exact mid_bound_of_brackets (A := 14) (B := 2) (r₁l := (5 / 54)) (r₁h := (24 / 259))
      (r₂l := (191 / 230)) (r₂h := (240 / 289)) (C := 1135) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (5 / 54 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (5 / 54 : ℝ) ^ 2 := by norm_num
        suffices h : (5 / 54 : ℝ) ^ 2 *
            (-(2 * (14 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((14 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (5 / 54 : ℝ) ^ 2 *
            (-(2 * (14 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((14 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            -((2 : ℝ) * ((5 / 54 : ℝ) - x) ^ 2 + (16 / 9 : ℝ) * ((5 / 54 : ℝ) - x) * (x) + (1 / 1458 : ℝ) * (x) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2 : ℝ) * ((5 / 54 : ℝ) - x) ^ 2 + (16 / 9 : ℝ) * ((5 / 54 : ℝ) - x) * (x) + (1 / 1458 : ℝ) * (x) ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (24 / 259 : ℝ) := by linarith
        have hb : 0 ≤ (191 / 230 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((191 / 230 : ℝ) - (24 / 259 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((191 / 230 : ℝ) - (24 / 259 : ℝ)) ^ 2 *
            (-(2 * (14 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((14 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((191 / 230 : ℝ) - (24 / 259 : ℝ)) ^ 2 *
            (-(2 * (14 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((14 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            (46 / 67081 : ℝ) * ((191 / 230 : ℝ) - x) ^ 2 + (18328 / 1295 : ℝ) * ((191 / 230 : ℝ) - x) * (x - (24 / 259 : ℝ)) + (7 / 26450 : ℝ) * (x - (24 / 259 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (240 / 289 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (240 / 289 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (240 / 289 : ℝ)) ^ 2 *
            (-(2 * (14 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((14 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (240 / 289 : ℝ)) ^ 2 *
            (-(2 * (14 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((14 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            -((2 / 83521 : ℝ) * ((1 : ℝ) - x) ^ 2 + (940 / 289 : ℝ) * ((1 : ℝ) - x) * (x - (240 / 289 : ℝ)) + (4 : ℝ) * (x - (240 / 289 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2 / 83521 : ℝ) * ((1 : ℝ) - x) ^ 2 + (940 / 289 : ℝ) * ((1 : ℝ) - x) * (x - (240 / 289 : ℝ)) + (4 : ℝ) * (x - (240 / 289 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num))

theorem hpair_k1_fourteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((12402669 : ℚ) : ℝ) * x ^ 4 * ((14 : ℝ) - 2 * x) ^ (2 * (14 - 1)) ≤
      (shapeQ x) ^ 14 * ((14 : ℝ) ^ 2 - 2 * (14 : ℝ) * x - x ^ 2) ^ 14 := by
  simpa using (show ∀ x : ℝ, 0 < x → x ≤ 1 →
      (12402669 : ℝ) * x ^ 4 * ((14 : ℝ) - 2 * x) ^ 26 ≤
        (shapeQ x) ^ 14 * ((14 : ℝ) ^ 2 - 2 * (14 : ℝ) * x - x ^ 2) ^ 14 by
    exact pair_bound_of_brackets (n := 14) (M := 14) (Ap := 14) (Bp := 4) (Cp := 26)
      (z₁l := (49 / 205)) (z₁h := (60 / 251)) (z₂l := (173 / 228)) (z₂h := (151 / 199)) (C := 12402669)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (49 / 205 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (49 / 205 : ℝ) ^ 5 := by norm_num
        suffices h : (49 / 205 : ℝ) ^ 5 * pairDerivPoly 14 14 14 4 26 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (49 / 205 : ℝ) ^ 5 * pairDerivPoly 14 14 14 4 26 x =
            -((10976 : ℝ) * ((49 / 205 : ℝ) - x) ^ 5 +
              (1635424 / 41 : ℝ) * ((49 / 205 : ℝ) - x) ^ 4 * (x) +
              (453742352 / 8405 : ℝ) * ((49 / 205 : ℝ) - x) ^ 3 * (x) ^ 2 +
              (55496956844 / 1723025 : ℝ) * ((49 / 205 : ℝ) - x) ^ 2 * (x) ^ 3 +
              (12604368308896 / 1766100625 : ℝ) * ((49 / 205 : ℝ) - x) * (x) ^ 4 +
              (98488161128 / 362050628125 : ℝ) * (x) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (10976 : ℝ) * ((49 / 205 : ℝ) - x) ^ 5 +
              (1635424 / 41 : ℝ) * ((49 / 205 : ℝ) - x) ^ 4 * (x) +
              (453742352 / 8405 : ℝ) * ((49 / 205 : ℝ) - x) ^ 3 * (x) ^ 2 +
              (55496956844 / 1723025 : ℝ) * ((49 / 205 : ℝ) - x) ^ 2 * (x) ^ 3 +
              (12604368308896 / 1766100625 : ℝ) * ((49 / 205 : ℝ) - x) * (x) ^ 4 +
              (98488161128 / 362050628125 : ℝ) * (x) ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (60 / 251 : ℝ) := by linarith
        have hb : 0 ≤ (173 / 228 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((173 / 228 : ℝ) - (60 / 251 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((173 / 228 : ℝ) - (60 / 251 : ℝ)) ^ 5 * pairDerivPoly 14 14 14 4 26 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((173 / 228 : ℝ) - (60 / 251 : ℝ)) ^ 5 * pairDerivPoly 14 14 14 4 26 x =
            (306958896224 / 996250626251 : ℝ) * ((173 / 228 : ℝ) - x) ^ 5 +
              (3510212796173680 / 226240182057 : ℝ) * ((173 / 228 : ℝ) - x) ^ 4 * (x - (60 / 251 : ℝ)) +
              (2298304235416990 / 51377252499 : ℝ) * ((173 / 228 : ℝ) - x) ^ 3 * (x - (60 / 251 : ℝ)) ^ 2 +
              (8012524428861905 / 186677507088 : ℝ) * ((173 / 228 : ℝ) - x) ^ 2 * (x - (60 / 251 : ℝ)) ^ 3 +
              (1161993194583773 / 84785800032 : ℝ) * ((173 / 228 : ℝ) - x) * (x - (60 / 251 : ℝ)) ^ 4 +
              (14984093407 / 154033166592 : ℝ) * (x - (60 / 251 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (151 / 199 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (151 / 199 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (151 / 199 : ℝ)) ^ 5 * pairDerivPoly 14 14 14 4 26 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (151 / 199 : ℝ)) ^ 5 * pairDerivPoly 14 14 14 4 26 x =
            -((151018441880 / 312079600999 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (9978986999752 / 1568239201 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (151 / 199 : ℝ)) +
              (220738831088 / 7880599 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (151 / 199 : ℝ)) ^ 2 +
              (1808849552 / 39601 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (151 / 199 : ℝ)) ^ 3 +
              (6521848 / 199 : ℝ) * ((1 : ℝ) - x) * (x - (151 / 199 : ℝ)) ^ 4 +
              (8744 : ℝ) * (x - (151 / 199 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (151018441880 / 312079600999 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (9978986999752 / 1568239201 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (151 / 199 : ℝ)) +
              (220738831088 / 7880599 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (151 / 199 : ℝ)) ^ 2 +
              (1808849552 / 39601 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (151 / 199 : ℝ)) ^ 3 +
              (6521848 / 199 : ℝ) * ((1 : ℝ) - x) * (x - (151 / 199 : ℝ)) ^ 4 +
              (8744 : ℝ) * (x - (151 / 199 : ℝ)) ^ 5 by positivity])
      (pair_hbox_of_nat 14 14 14 4 26 12402669 49 205 60 251
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (pair_hbox_of_nat 14 14 14 4 26 12402669 173 228 151 199
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (pair_hat1_of_nat (n := 14) (by omega) (by decide)))

theorem hmid_k1_fifteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((1327 : ℚ) : ℝ) * x ^ 2 ≤ (shapeQ x) ^ 15 := by
  simpa using (show ∀ x : ℝ, 0 < x → x ≤ 1 → (1327 : ℝ) * x ^ 2 ≤ (shapeQ x) ^ 15 by
    exact mid_bound_of_brackets (A := 15) (B := 2) (r₁l := (11 / 130)) (r₁h := (16 / 189))
      (r₂l := (146 / 173)) (r₂h := (119 / 141)) (C := 1327) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (11 / 130 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (11 / 130 : ℝ) ^ 2 := by norm_num
        suffices h : (11 / 130 : ℝ) ^ 2 *
            (-(2 * (15 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((15 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (11 / 130 : ℝ) ^ 2 *
            (-(2 * (15 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((15 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            -((2 : ℝ) * ((11 / 130 : ℝ) - x) ^ 2 + (9 / 5 : ℝ) * ((11 / 130 : ℝ) - x) * (x) + (2 / 4225 : ℝ) * (x) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2 : ℝ) * ((11 / 130 : ℝ) - x) ^ 2 + (9 / 5 : ℝ) * ((11 / 130 : ℝ) - x) * (x) + (2 / 4225 : ℝ) * (x) ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (16 / 189 : ℝ) := by linarith
        have hb : 0 ≤ (146 / 173 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((146 / 173 : ℝ) - (16 / 189 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((146 / 173 : ℝ) - (16 / 189 : ℝ)) ^ 2 *
            (-(2 * (15 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((15 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((146 / 173 : ℝ) - (16 / 189 : ℝ)) ^ 2 *
            (-(2 * (15 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((15 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            (2 / 5103 : ℝ) * ((146 / 173 : ℝ) - x) ^ 2 + (175936 / 10899 : ℝ) * ((146 / 173 : ℝ) - x) * (x - (16 / 189 : ℝ)) + (2 / 29929 : ℝ) * (x - (16 / 189 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (119 / 141 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (119 / 141 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (119 / 141 : ℝ)) ^ 2 *
            (-(2 * (15 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((15 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (119 / 141 : ℝ)) ^ 2 *
            (-(2 * (15 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((15 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            -((16 / 19881 : ℝ) * ((1 : ℝ) - x) ^ 2 + (156 / 47 : ℝ) * ((1 : ℝ) - x) * (x - (119 / 141 : ℝ)) + (4 : ℝ) * (x - (119 / 141 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16 / 19881 : ℝ) * ((1 : ℝ) - x) ^ 2 + (156 / 47 : ℝ) * ((1 : ℝ) - x) * (x - (119 / 141 : ℝ)) + (4 : ℝ) * (x - (119 / 141 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num))

theorem hpair_k1_fifteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((19992331 : ℚ) : ℝ) * x ^ 4 * ((15 : ℝ) - 2 * x) ^ (2 * (15 - 1)) ≤
      (shapeQ x) ^ 15 * ((15 : ℝ) ^ 2 - 2 * (15 : ℝ) * x - x ^ 2) ^ 15 := by
  simpa using (show ∀ x : ℝ, 0 < x → x ≤ 1 →
      (19992331 : ℝ) * x ^ 4 * ((15 : ℝ) - 2 * x) ^ 28 ≤
        (shapeQ x) ^ 15 * ((15 : ℝ) ^ 2 - 2 * (15 : ℝ) * x - x ^ 2) ^ 15 by
    exact pair_bound_of_brackets (n := 15) (M := 15) (Ap := 15) (Bp := 4) (Cp := 28)
      (z₁l := (26 / 123)) (z₁h := (63 / 298)) (z₂l := (299 / 380)) (z₂h := (48 / 61)) (C := 19992331)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (26 / 123 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (26 / 123 : ℝ) ^ 5 := by norm_num
        suffices h : (26 / 123 : ℝ) ^ 5 * pairDerivPoly 15 15 15 4 28 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (26 / 123 : ℝ) ^ 5 * pairDerivPoly 15 15 15 4 28 x =
            -((13500 : ℝ) * ((26 / 123 : ℝ) - x) ^ 5 +
              (2042100 / 41 : ℝ) * ((26 / 123 : ℝ) - x) ^ 4 * (x) +
              (345824120 / 5043 : ℝ) * ((26 / 123 : ℝ) - x) ^ 3 * (x) ^ 2 +
              (77653037864 / 1860867 : ℝ) * ((26 / 123 : ℝ) - x) ^ 2 * (x) ^ 3 +
              (2165907870812 / 228886641 : ℝ) * ((26 / 123 : ℝ) - x) * (x) ^ 4 +
              (30640380796 / 28153056843 : ℝ) * (x) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (13500 : ℝ) * ((26 / 123 : ℝ) - x) ^ 5 +
              (2042100 / 41 : ℝ) * ((26 / 123 : ℝ) - x) ^ 4 * (x) +
              (345824120 / 5043 : ℝ) * ((26 / 123 : ℝ) - x) ^ 3 * (x) ^ 2 +
              (77653037864 / 1860867 : ℝ) * ((26 / 123 : ℝ) - x) ^ 2 * (x) ^ 3 +
              (2165907870812 / 228886641 : ℝ) * ((26 / 123 : ℝ) - x) * (x) ^ 4 +
              (30640380796 / 28153056843 : ℝ) * (x) ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (63 / 298 : ℝ) := by linarith
        have hb : 0 ≤ (299 / 380 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((299 / 380 : ℝ) - (63 / 298 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((299 / 380 : ℝ) - (63 / 298 : ℝ)) ^ 5 * pairDerivPoly 15 15 15 4 28 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((299 / 380 : ℝ) - (63 / 298 : ℝ)) ^ 5 * pairDerivPoly 15 15 15 4 28 x =
            (38836156617 / 293759102996 : ℝ) * ((299 / 380 : ℝ) - x) ^ 5 +
              (9643168059641613 / 374592144760 : ℝ) * ((299 / 380 : ℝ) - x) ^ 4 * (x - (63 / 298 : ℝ)) +
              (442740762996816 / 5970847945 : ℝ) * ((299 / 380 : ℝ) - x) ^ 3 * (x - (63 / 298 : ℝ)) ^ 2 +
              (5411167975743271 / 76138329500 : ℝ) * ((299 / 380 : ℝ) - x) ^ 2 * (x - (63 / 298 : ℝ)) ^ 3 +
              (17605622343697567 / 776713160000 : ℝ) * ((299 / 380 : ℝ) - x) * (x - (63 / 298 : ℝ)) ^ 4 +
              (485344819027 / 990439600000 : ℝ) * (x - (63 / 298 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (48 / 61 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (48 / 61 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (48 / 61 : ℝ)) ^ 5 * pairDerivPoly 15 15 15 4 28 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (48 / 61 : ℝ)) ^ 5 * pairDerivPoly 15 15 15 4 28 x =
            -((1021325004 / 844596301 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (116319103416 / 13845841 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (48 / 61 : ℝ)) +
              (8234688516 / 226981 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (48 / 61 : ℝ)) ^ 2 +
              (216889432 / 3721 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (48 / 61 : ℝ)) ^ 3 +
              (2521528 / 61 : ℝ) * ((1 : ℝ) - x) * (x - (48 / 61 : ℝ)) ^ 4 +
              (10928 : ℝ) * (x - (48 / 61 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (1021325004 / 844596301 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (116319103416 / 13845841 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (48 / 61 : ℝ)) +
              (8234688516 / 226981 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (48 / 61 : ℝ)) ^ 2 +
              (216889432 / 3721 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (48 / 61 : ℝ)) ^ 3 +
              (2521528 / 61 : ℝ) * ((1 : ℝ) - x) * (x - (48 / 61 : ℝ)) ^ 4 +
              (10928 : ℝ) * (x - (48 / 61 : ℝ)) ^ 5 by positivity])
      (pair_hbox_of_nat 15 15 15 4 28 19992331 26 123 63 298
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (pair_hbox_of_nat 15 15 15 4 28 19992331 299 380 48 61
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (pair_hat1_of_nat (n := 15) (by omega) (by decide)))

theorem hmid_k1_sixteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((1534 : ℚ) : ℝ) * x ^ 2 ≤ (shapeQ x) ^ 16 := by
  simpa using (show ∀ x : ℝ, 0 < x → x ≤ 1 → (1534 : ℝ) * x ^ 2 ≤ (shapeQ x) ^ 16 by
    exact mid_bound_of_brackets (A := 16) (B := 2) (r₁l := (6 / 77)) (r₁h := (23 / 295))
      (r₂l := (207 / 242)) (r₂h := (71 / 83)) (C := 1534) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (6 / 77 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (6 / 77 : ℝ) ^ 2 := by norm_num
        suffices h : (6 / 77 : ℝ) ^ 2 *
            (-(2 * (16 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((16 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (6 / 77 : ℝ) ^ 2 *
            (-(2 * (16 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((16 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            -((2 : ℝ) * ((6 / 77 : ℝ) - x) ^ 2 + (20 / 11 : ℝ) * ((6 / 77 : ℝ) - x) * (x) + (2 / 5929 : ℝ) * (x) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2 : ℝ) * ((6 / 77 : ℝ) - x) ^ 2 + (20 / 11 : ℝ) * ((6 / 77 : ℝ) - x) * (x) + (2 / 5929 : ℝ) * (x) ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (23 / 295 : ℝ) := by linarith
        have hb : 0 ≤ (207 / 242 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((207 / 242 : ℝ) - (23 / 295 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((207 / 242 : ℝ) - (23 / 295 : ℝ)) ^ 2 *
            (-(2 * (16 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((16 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((207 / 242 : ℝ) - (23 / 295 : ℝ)) ^ 2 *
            (-(2 * (16 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((16 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            (12 / 17405 : ℝ) * ((207 / 242 : ℝ) - x) ^ 2 + (647224 / 35695 : ℝ) * ((207 / 242 : ℝ) - x) * (x - (23 / 295 : ℝ)) + (17 / 29282 : ℝ) * (x - (23 / 295 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (71 / 83 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (71 / 83 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (71 / 83 : ℝ)) ^ 2 *
            (-(2 * (16 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((16 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (71 / 83 : ℝ)) ^ 2 *
            (-(2 * (16 : ℝ) - (2 : ℝ)) * x ^ 2 + 2 * ((16 : ℝ) - (2 : ℝ)) * x - (2 : ℝ)) =
            -((4 / 6889 : ℝ) * ((1 : ℝ) - x) ^ 2 + (280 / 83 : ℝ) * ((1 : ℝ) - x) * (x - (71 / 83 : ℝ)) + (4 : ℝ) * (x - (71 / 83 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (4 / 6889 : ℝ) * ((1 : ℝ) - x) ^ 2 + (280 / 83 : ℝ) * ((1 : ℝ) - x) * (x - (71 / 83 : ℝ)) + (4 : ℝ) * (x - (71 / 83 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num))

theorem hpair_k1_sixteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((31048256 : ℚ) : ℝ) * x ^ 4 * ((16 : ℝ) - 2 * x) ^ (2 * (16 - 1)) ≤
      (shapeQ x) ^ 16 * ((16 : ℝ) ^ 2 - 2 * (16 : ℝ) * x - x ^ 2) ^ 16 := by
  simpa using (show ∀ x : ℝ, 0 < x → x ≤ 1 →
      (31048256 : ℝ) * x ^ 4 * ((16 : ℝ) - 2 * x) ^ 30 ≤
        (shapeQ x) ^ 16 * ((16 : ℝ) ^ 2 - 2 * (16 : ℝ) * x - x ^ 2) ^ 16 by
    exact pair_bound_of_brackets (n := 16) (M := 16) (Ap := 16) (Bp := 4) (Cp := 30)
      (z₁l := (34 / 179)) (z₁h := (53 / 279)) (z₂l := (300 / 371)) (z₂h := (131 / 162)) (C := 31048256)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (34 / 179 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (34 / 179 : ℝ) ^ 5 := by norm_num
        suffices h : (34 / 179 : ℝ) ^ 5 * pairDerivPoly 16 16 16 4 30 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (34 / 179 : ℝ) ^ 5 * pairDerivPoly 16 16 16 4 30 x =
            -((16384 : ℝ) * ((34 / 179 : ℝ) - x) ^ 5 +
              (10938368 / 179 : ℝ) * ((34 / 179 : ℝ) - x) ^ 4 * (x) +
              (2728540416 / 32041 : ℝ) * ((34 / 179 : ℝ) - x) ^ 3 * (x) ^ 2 +
              (301267016480 / 5735339 : ℝ) * ((34 / 179 : ℝ) - x) ^ 2 * (x) ^ 3 +
              (12417759691840 / 1026625681 : ℝ) * ((34 / 179 : ℝ) - x) * (x) ^ 4 +
              (202093054752 / 183765996899 : ℝ) * (x) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16384 : ℝ) * ((34 / 179 : ℝ) - x) ^ 5 +
              (10938368 / 179 : ℝ) * ((34 / 179 : ℝ) - x) ^ 4 * (x) +
              (2728540416 / 32041 : ℝ) * ((34 / 179 : ℝ) - x) ^ 3 * (x) ^ 2 +
              (301267016480 / 5735339 : ℝ) * ((34 / 179 : ℝ) - x) ^ 2 * (x) ^ 3 +
              (12417759691840 / 1026625681 : ℝ) * ((34 / 179 : ℝ) - x) * (x) ^ 4 +
              (202093054752 / 183765996899 : ℝ) * (x) ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (53 / 279 : ℝ) := by linarith
        have hb : 0 ≤ (300 / 371 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((300 / 371 : ℝ) - (53 / 279 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((300 / 371 : ℝ) - (53 / 279 : ℝ)) ^ 5 * pairDerivPoly 16 16 16 4 30 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((300 / 371 : ℝ) - (53 / 279 : ℝ)) ^ 5 * pairDerivPoly 16 16 16 4 30 x =
            (98475645944 / 563507579133 : ℝ) * ((300 / 371 : ℝ) - x) ^ 5 +
              (29505858731760128 / 749323698417 : ℝ) * ((300 / 371 : ℝ) - x) ^ 4 * (x - (53 / 279 : ℝ)) +
              (37668496886813228 / 332137505511 : ℝ) * ((300 / 371 : ℝ) - x) ^ 3 * (x - (53 / 279 : ℝ)) ^ 2 +
              (20573564282035952 / 189282664431 : ℝ) * ((300 / 371 : ℝ) - x) ^ 2 * (x - (53 / 279 : ℝ)) ^ 3 +
              (183214229888916544 / 5285667521799 : ℝ) * ((300 / 371 : ℝ) - x) * (x - (53 / 279 : ℝ)) ^ 4 +
              (4351062159616 / 7028611650851 : ℝ) * (x - (53 / 279 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (131 / 162 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (131 / 162 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (131 / 162 : ℝ)) ^ 5 * pairDerivPoly 16 16 16 4 30 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (131 / 162 : ℝ)) ^ 5 * pairDerivPoly 16 16 16 4 30 x =
            -((2911293775 / 9298091736 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (205142454749 / 19131876 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (131 / 162 : ℝ)) +
              (16209853583 / 354294 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (131 / 162 : ℝ)) ^ 2 +
              (159184135 / 2187 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (131 / 162 : ℝ)) ^ 3 +
              (4147540 / 81 : ℝ) * ((1 : ℝ) - x) * (x - (131 / 162 : ℝ)) ^ 4 +
              (13448 : ℝ) * (x - (131 / 162 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2911293775 / 9298091736 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (205142454749 / 19131876 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (131 / 162 : ℝ)) +
              (16209853583 / 354294 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (131 / 162 : ℝ)) ^ 2 +
              (159184135 / 2187 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (131 / 162 : ℝ)) ^ 3 +
              (4147540 / 81 : ℝ) * ((1 : ℝ) - x) * (x - (131 / 162 : ℝ)) ^ 4 +
              (13448 : ℝ) * (x - (131 / 162 : ℝ)) ^ 5 by positivity])
      (pair_hbox_of_nat 16 16 16 4 30 31048256 34 179 53 279
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (pair_hbox_of_nat 16 16 16 4 30 31048256 300 371 131 162
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (pair_hat1_of_nat (n := 16) (by omega) (by decide)))

theorem hmid_fourteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((17489277510041964508320 : ℚ) : ℝ) * x ^ (2 * 8 - 2 * 1) ≤ (shapeQ x) ^ (14 * 8 - 1) := by
  -- Middle factor: `A = 111`, `B = 14`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 111) (B := 14) (r₁l := (16 / 203)) (r₁h := (19 / 241))
      (r₂l := (111 / 130)) (r₂h := (187 / 219)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (16 / 203 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (16 / 203 : ℝ) ^ 2 := by norm_num
        suffices h : (16 / 203 : ℝ) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (16 / 203 : ℝ) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            -((14 : ℝ) * ((16 / 203 : ℝ) - x) ^2 +
              (2580 / 203 : ℝ) * ((16 / 203 : ℝ) - x) * x +
              (62 / 41209 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (14 : ℝ) * ((16 / 203 : ℝ) - x) ^2 +
              (2580 / 203 : ℝ) * ((16 / 203 : ℝ) - x) * x +
              (62 / 41209 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (19 / 241 : ℝ) := by linarith
        have hb : 0 ≤ (111 / 130 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            (104 / 58081 : ℝ) * ((111 / 130 : ℝ) - x) ^2 +
              (391429 / 3133 : ℝ) * ((111 / 130 : ℝ) - x) * (x - (19 / 241 : ℝ)) +
              (1 / 325 : ℝ) * (x - (19 / 241 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (187 / 219 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            -((124 / 47961 : ℝ) * ((1 : ℝ) - x) ^2 +
              (1720 / 73 : ℝ) * ((1 : ℝ) - x) * (x - (187 / 219 : ℝ)) +
              (28 : ℝ) * (x - (187 / 219 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (124 / 47961 : ℝ) * ((1 : ℝ) - x) ^2 +
              (1720 / 73 : ℝ) * ((1 : ℝ) - x) * (x - (187 / 219 : ℝ)) +
              (28 : ℝ) * (x - (187 / 219 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

theorem hpair_fourteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((311435653638956381476654015410674192105462334221693 : ℚ) : ℝ) * x ^ (4 * 8 - 2 * 4) * ((14 : ℝ) - 2 * x) ^ (2 * 8 * (14 - 1)) ≤
      (shapeQ x) ^ (14 * 8 - 4) * ((14 : ℝ) ^ 2 - 2 * (14 : ℝ) * x - x ^ 2) ^ (14 * 8) := by
  -- Pair factor: `M = 112`, `Ap = 108`, `Bp = 24`, `Cp = 208`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 14) (M := 112) (Ap := 108) (Bp := 24) (Cp := 208)
      (z₁l := (41 / 267)) (z₁h := (43 / 280)) (z₂l := (98 / 111)) (z₂h := (181 / 205))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (41 / 267 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (41 / 267 : ℝ) ^ 5 := by norm_num
        suffices h : (41 / 267 : ℝ) ^ 5 * pairDerivPoly 14 112 108 24 208 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (41 / 267 : ℝ) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            -((65856 : ℝ) * ((41 / 267 : ℝ) - x) ^5 +
              (22234240 / 89 : ℝ) * ((41 / 267 : ℝ) - x) ^4 * x +
              (25286944816 / 71289 : ℝ) * ((41 / 267 : ℝ) - x) ^3 * x ^2 +
              (1417289049488 / 6344721 : ℝ) * ((41 / 267 : ℝ) - x) ^2 * x ^3 +
              (267532439729536 / 5082121521 : ℝ) * ((41 / 267 : ℝ) - x) * x ^4 +
              (6101070450112 / 1356926446107 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (65856 : ℝ) * ((41 / 267 : ℝ) - x) ^5 +
              (22234240 / 89 : ℝ) * ((41 / 267 : ℝ) - x) ^4 * x +
              (25286944816 / 71289 : ℝ) * ((41 / 267 : ℝ) - x) ^3 * x ^2 +
              (1417289049488 / 6344721 : ℝ) * ((41 / 267 : ℝ) - x) ^2 * x ^3 +
              (267532439729536 / 5082121521 : ℝ) * ((41 / 267 : ℝ) - x) * x ^4 +
              (6101070450112 / 1356926446107 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (43 / 280 : ℝ) := by linarith
        have hb : 0 ≤ (98 / 111 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            (4691510461 / 53782400000 : ℝ) * ((98 / 111 : ℝ) - x) ^5 +
              (10656233419038343 / 42641760000 : ℝ) * ((98 / 111 : ℝ) - x) ^4 * (x - (43 / 280 : ℝ)) +
              (41648428235777 / 58695875 : ℝ) * ((98 / 111 : ℝ) - x) ^3 * (x - (43 / 280 : ℝ)) ^2 +
              (71201489489477 / 106371300 : ℝ) * ((98 / 111 : ℝ) - x) ^2 * (x - (43 / 280 : ℝ)) ^3 +
              (4303937068928 / 20514465 : ℝ) * ((98 / 111 : ℝ) - x) * (x - (43 / 280 : ℝ)) ^4 +
              (145786788224 / 16850581551 : ℝ) * (x - (43 / 280 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (181 / 205 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            -((1443957477376 / 362050628125 : ℝ) * ((1 : ℝ) - x) ^5 +
              (59508007227392 / 1766100625 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (181 / 205 : ℝ)) +
              (1198470132736 / 8615125 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (181 / 205 : ℝ)) ^2 +
              (9037253632 / 42025 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (181 / 205 : ℝ)) ^3 +
              (30239744 / 205 : ℝ) * ((1 : ℝ) - x) * (x - (181 / 205 : ℝ)) ^4 +
              (37888 : ℝ) * (x - (181 / 205 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (1443957477376 / 362050628125 : ℝ) * ((1 : ℝ) - x) ^5 +
              (59508007227392 / 1766100625 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (181 / 205 : ℝ)) +
              (1198470132736 / 8615125 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (181 / 205 : ℝ)) ^2 +
              (9037253632 / 42025 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (181 / 205 : ℝ)) ^3 +
              (30239744 / 205 : ℝ) * ((1 : ℝ) - x) * (x - (181 / 205 : ℝ)) ^4 +
              (37888 : ℝ) * (x - (181 / 205 : ℝ)) ^5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)


theorem hmid_fifteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((70031722633168980542037331 : ℚ) : ℝ) * x ^ (2 * 9 - 2 * 1) ≤ (shapeQ x) ^ (15 * 9 - 1) := by
  -- Middle factor: `A = 134`, `B = 16`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 134) (B := 16) (r₁l := (27 / 367)) (r₁h := (22 / 299))
      (r₂l := (277 / 321)) (r₂h := (170 / 197)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (27 / 367 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (27 / 367 : ℝ) ^ 2 := by norm_num
        suffices h : (27 / 367 : ℝ) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (27 / 367 : ℝ) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((16 : ℝ) * ((27 / 367 : ℝ) - x) ^2 +
              (5372 / 367 : ℝ) * ((27 / 367 : ℝ) - x) * x +
              (208 / 134689 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16 : ℝ) * ((27 / 367 : ℝ) - x) ^2 +
              (5372 / 367 : ℝ) * ((27 / 367 : ℝ) - x) * x +
              (208 / 134689 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (22 / 299 : ℝ) := by linarith
        have hb : 0 ≤ (277 / 321 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            (24 / 89401 : ℝ) * ((277 / 321 : ℝ) - x) ^2 +
              (15070156 / 95979 : ℝ) * ((277 / 321 : ℝ) - x) * (x - (22 / 299 : ℝ)) +
              (16 / 34347 : ℝ) * (x - (22 / 299 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (170 / 197 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((104 / 38809 : ℝ) * ((1 : ℝ) - x) ^2 +
              (5372 / 197 : ℝ) * ((1 : ℝ) - x) * (x - (170 / 197 : ℝ)) +
              (32 : ℝ) * (x - (170 / 197 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (104 / 38809 : ℝ) * ((1 : ℝ) - x) ^2 +
              (5372 / 197 : ℝ) * ((1 : ℝ) - x) * (x - (170 / 197 : ℝ)) +
              (32 : ℝ) * (x - (170 / 197 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

theorem hpair_fifteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((154307806531156616568690494074802067540112106731255770572774 : ℚ) : ℝ) * x ^ (4 * 9 - 2 * 4) * ((15 : ℝ) - 2 * x) ^ (2 * 9 * (15 - 1)) ≤
      (shapeQ x) ^ (15 * 9 - 4) * ((15 : ℝ) ^ 2 - 2 * (15 : ℝ) * x - x ^ 2) ^ (15 * 9) := by
  -- Pair factor: `M = 135`, `Ap = 131`, `Bp = 28`, `Cp = 252`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 15) (M := 135) (Ap := 131) (Bp := 28) (Cp := 252)
      (z₁l := (27 / 185)) (z₁h := (47 / 322)) (z₂l := (84 / 95)) (z₂h := (275 / 311))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (27 / 185 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (27 / 185 : ℝ) ^ 5 := by norm_num
        suffices h : (27 / 185 : ℝ) ^ 5 * pairDerivPoly 15 135 131 28 252 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (27 / 185 : ℝ) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            -((94500 : ℝ) * ((27 / 185 : ℝ) - x) ^5 +
              (13307760 / 37 : ℝ) * ((27 / 185 : ℝ) - x) ^4 * x +
              (3507839244 / 6845 : ℝ) * ((27 / 185 : ℝ) - x) ^3 * x ^2 +
              (410208346224 / 1266325 : ℝ) * ((27 / 185 : ℝ) - x) ^2 * x ^3 +
              (89779672317816 / 1171350625 : ℝ) * ((27 / 185 : ℝ) - x) * x ^4 +
              (1828964333088 / 216699865625 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (94500 : ℝ) * ((27 / 185 : ℝ) - x) ^5 +
              (13307760 / 37 : ℝ) * ((27 / 185 : ℝ) - x) ^4 * x +
              (3507839244 / 6845 : ℝ) * ((27 / 185 : ℝ) - x) ^3 * x ^2 +
              (410208346224 / 1266325 : ℝ) * ((27 / 185 : ℝ) - x) ^2 * x ^3 +
              (89779672317816 / 1171350625 : ℝ) * ((27 / 185 : ℝ) - x) * x ^4 +
              (1828964333088 / 216699865625 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (47 / 322 : ℝ) := by linarith
        have hb : 0 ≤ (84 / 95 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            (22922871975 / 61814638172 : ℝ) * ((84 / 95 : ℝ) - x) ^5 +
              (24732526876482454 / 63830332895 : ℝ) * ((84 / 95 : ℝ) - x) ^4 * (x - (47 / 322 : ℝ)) +
              (83144718261377273 / 75327722050 : ℝ) * ((84 / 95 : ℝ) - x) ^3 * (x - (47 / 322 : ℝ)) ^2 +
              (23225167688459949 / 22224017375 : ℝ) * ((84 / 95 : ℝ) - x) ^2 * (x - (47 / 322 : ℝ)) ^3 +
              (4312542882998214 / 13113550625 : ℝ) * ((84 / 95 : ℝ) - x) * (x - (47 / 322 : ℝ)) ^4 +
              (27256588884 / 7737809375 : ℝ) * (x - (47 / 322 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (275 / 311 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            -((33617009042000 / 2909390022551 : ℝ) * ((1 : ℝ) - x) ^5 +
              (482936933704400 / 9354951841 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (275 / 311 : ℝ)) +
              (6407869851680 / 30080231 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (275 / 311 : ℝ)) ^2 +
              (31843154080 / 96721 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (275 / 311 : ℝ)) ^3 +
              (70227856 / 311 : ℝ) * ((1 : ℝ) - x) * (x - (275 / 311 : ℝ)) ^4 +
              (58000 : ℝ) * (x - (275 / 311 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (33617009042000 / 2909390022551 : ℝ) * ((1 : ℝ) - x) ^5 +
              (482936933704400 / 9354951841 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (275 / 311 : ℝ)) +
              (6407869851680 / 30080231 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (275 / 311 : ℝ)) ^2 +
              (31843154080 / 96721 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (275 / 311 : ℝ)) ^3 +
              (70227856 / 311 : ℝ) * ((1 : ℝ) - x) * (x - (275 / 311 : ℝ)) ^4 +
              (58000 : ℝ) * (x - (275 / 311 : ℝ)) ^5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)


theorem hmid_sixteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((220798552032138245004479671 : ℚ) : ℝ) * x ^ (2 * 9 - 2 * 1) ≤ (shapeQ x) ^ (16 * 9 - 1) := by
  -- Middle factor: `A = 143`, `B = 16`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 143) (B := 16) (r₁l := (26 / 383)) (r₁h := (11 / 162))
      (r₂l := (151 / 173)) (r₂h := (254 / 291)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (26 / 383 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (26 / 383 : ℝ) ^ 2 := by norm_num
        suffices h : (26 / 383 : ℝ) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (26 / 383 : ℝ) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((16 : ℝ) * ((26 / 383 : ℝ) - x) ^2 +
              (5652 / 383 : ℝ) * ((26 / 383 : ℝ) - x) * x +
              (212 / 146689 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16 : ℝ) * ((26 / 383 : ℝ) - x) ^2 +
              (5652 / 383 : ℝ) * ((26 / 383 : ℝ) - x) * x +
              (212 / 146689 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (11 / 162 : ℝ) := by linarith
        have hb : 0 ≤ (151 / 173 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            (1 / 486 : ℝ) * ((151 / 173 : ℝ) - x) ^2 +
              (2451469 / 14013 : ℝ) * ((151 / 173 : ℝ) - x) * (x - (11 / 162 : ℝ)) +
              (108 / 29929 : ℝ) * (x - (11 / 162 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (254 / 291 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((20 / 28227 : ℝ) * ((1 : ℝ) - x) ^2 +
              (8042 / 291 : ℝ) * ((1 : ℝ) - x) * (x - (254 / 291 : ℝ)) +
              (32 : ℝ) * (x - (254 / 291 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (20 / 28227 : ℝ) * ((1 : ℝ) - x) ^2 +
              (8042 / 291 : ℝ) * ((1 : ℝ) - x) * (x - (254 / 291 : ℝ)) +
              (32 : ℝ) * (x - (254 / 291 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

theorem hpair_sixteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((3871327305132546708101277280948640813810843034618190713463998 : ℚ) : ℝ) * x ^ (4 * 9 - 2 * 4) * ((16 : ℝ) - 2 * x) ^ (2 * 9 * (16 - 1)) ≤
      (shapeQ x) ^ (16 * 9 - 4) * ((16 : ℝ) ^ 2 - 2 * (16 : ℝ) * x - x ^ 2) ^ (16 * 9) := by
  -- Pair factor: `M = 144`, `Ap = 140`, `Bp = 28`, `Cp = 270`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 16) (M := 144) (Ap := 140) (Bp := 28) (Cp := 270)
      (z₁l := (53 / 398)) (z₁h := (2 / 15)) (z₂l := (205 / 229)) (z₂h := (299 / 334))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (53 / 398 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (53 / 398 : ℝ) ^ 5 := by norm_num
        suffices h : (53 / 398 : ℝ) ^ 5 * pairDerivPoly 16 144 140 28 270 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (53 / 398 : ℝ) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            -((114688 : ℝ) * ((53 / 398 : ℝ) - x) ^5 +
              (87331328 / 199 : ℝ) * ((53 / 398 : ℝ) - x) ^4 * x +
              (24903313968 / 39601 : ℝ) * ((53 / 398 : ℝ) - x) ^3 * x ^2 +
              (6303205181409 / 15761198 : ℝ) * ((53 / 398 : ℝ) - x) ^2 * x ^3 +
              (298700996525173 / 3136478402 : ℝ) * ((53 / 398 : ℝ) - x) * x ^4 +
              (20371232847755 / 2496636807992 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (114688 : ℝ) * ((53 / 398 : ℝ) - x) ^5 +
              (87331328 / 199 : ℝ) * ((53 / 398 : ℝ) - x) ^4 * x +
              (24903313968 / 39601 : ℝ) * ((53 / 398 : ℝ) - x) ^3 * x ^2 +
              (6303205181409 / 15761198 : ℝ) * ((53 / 398 : ℝ) - x) ^2 * x ^3 +
              (298700996525173 / 3136478402 : ℝ) * ((53 / 398 : ℝ) - x) * x ^4 +
              (20371232847755 / 2496636807992 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 15 : ℝ) := by linarith
        have hb : 0 ≤ (205 / 229 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            (5647264 / 50625 : ℝ) * ((205 / 229 : ℝ) - x) ^5 +
              (6317116959184 / 11593125 : ℝ) * ((205 / 229 : ℝ) - x) ^4 * (x - (2 / 15 : ℝ)) +
              (275144414525512 / 176988375 : ℝ) * ((205 / 229 : ℝ) - x) ^3 * (x - (2 / 15 : ℝ)) ^2 +
              (796995557528204 / 540404505 : ℝ) * ((205 / 229 : ℝ) - x) ^2 * (x - (2 / 15 : ℝ)) ^3 +
              (6395991370821552 / 13750292405 : ℝ) * ((205 / 229 : ℝ) - x) * (x - (2 / 15 : ℝ)) ^4 +
              (909984372728 / 629763392149 : ℝ) * (x - (2 / 15 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (299 / 334 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            -((6793342510365 / 1039135884856 : ℝ) * ((1 : ℝ) - x) ^5 +
              (199156207943985 / 3111185284 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (299 / 334 : ℝ)) +
              (2452479752585 / 9314926 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (299 / 334 : ℝ)) ^2 +
              (11312809185 / 27889 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (299 / 334 : ℝ)) ^3 +
              (46332220 / 167 : ℝ) * ((1 : ℝ) - x) * (x - (299 / 334 : ℝ)) ^4 +
              (71080 : ℝ) * (x - (299 / 334 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (6793342510365 / 1039135884856 : ℝ) * ((1 : ℝ) - x) ^5 +
              (199156207943985 / 3111185284 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (299 / 334 : ℝ)) +
              (2452479752585 / 9314926 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (299 / 334 : ℝ)) ^2 +
              (11312809185 / 27889 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (299 / 334 : ℝ)) ^3 +
              (46332220 / 167 : ℝ) * ((1 : ℝ) - x) * (x - (299 / 334 : ℝ)) ^4 +
              (71080 : ℝ) * (x - (299 / 334 : ℝ)) ^5 by positivity])
      (pair_hbox_of_nat 16 144 140 28 270
        3871327305132546708101277280948640813810843034618190713463998
        53 398 2 15 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (pair_hbox_of_nat 16 144 140 28 270
        3871327305132546708101277280948640813810843034618190713463998
        205 229 299 334 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (pair_hat1_of_nat (n := 16) (by omega) (by decide))


/-! #### `cert14_b0` (`n = 14`, `S ≤ 301/500`, `M₄ = 217/200`, `Gp = 1171/500`, gain `+2.3044` nats) -/
def cert14_b0_Bp : List QPair := [⟨1, 11025⟩, ⟨16, 38025⟩, ⟨1, 900⟩, ⟨64, 27225⟩, ⟨1, 225⟩, ⟨16, 2025⟩, ⟨893, 65536⟩, ⟨767, 32768⟩, ⟨2647, 65536⟩, ⟨1175, 16384⟩, ⟨121, 900⟩, ⟨64, 225⟩, ⟨169, 225⟩]
def cert14_b0_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨531, 524288⟩, [(⟨67, 65536⟩, ⟨15, 4⟩, false)]), (⟨1391, 1048576⟩, [(⟨1391, 1048576⟩, ⟨18, 5⟩, false), (⟨1401, 1048576⟩, ⟨37, 10⟩, true)]), (⟨215, 131072⟩, [(⟨865, 524288⟩, ⟨73, 20⟩, false)]), (⟨1025, 524288⟩, [(⟨733, 524288⟩, ⟨15, 4⟩, false), (⟨879, 524288⟩, ⟨77, 20⟩, false), (⟨1025, 524288⟩, ⟨37, 10⟩, false), (⟨515, 262144⟩, ⟨37, 10⟩, true)]), (⟨595, 262144⟩, [(⟨1619, 1048576⟩, ⟨77, 20⟩, false), (⟨595, 262144⟩, ⟨15, 4⟩, false), (⟨1195, 524288⟩, ⟨15, 4⟩, true)]), (⟨2709, 1048576⟩, [(⟨443, 262144⟩, ⟨77, 20⟩, false), (⟨35, 16384⟩, ⟨39, 10⟩, false), (⟨1237, 524288⟩, ⟨77, 20⟩, false), (⟨81, 32768⟩, ⟨15, 4⟩, false), (⟨2709, 1048576⟩, ⟨15, 4⟩, false), (⟨2719, 1048576⟩, ⟨77, 20⟩, false)]), (⟨421, 131072⟩, [(⟨2077, 1048576⟩, ⟨37, 10⟩, false), (⟨75, 32768⟩, ⟨39, 10⟩, false), (⟨1361, 524288⟩, ⟨77, 20⟩, false), (⟨421, 131072⟩, ⟨39, 10⟩, false), (⟨1689, 524288⟩, ⟨4, 1⟩, false)]), (⟨4027, 1048576⟩, [(⟨2383, 1048576⟩, ⟨15, 4⟩, false), (⟨3205, 1048576⟩, ⟨79, 20⟩, false), (⟨113, 32768⟩, ⟨77, 20⟩, false), (⟨4027, 1048576⟩, ⟨15, 4⟩, false), (⟨4037, 1048576⟩, ⟨39, 10⟩, false)]), (⟨2343, 524288⟩, [(⟨845, 524288⟩, ⟨39, 10⟩, false), (⟨21, 8192⟩, ⟨39, 10⟩, false), (⟨797, 262144⟩, ⟨81, 20⟩, false), (⟨3687, 1048576⟩, ⟨39, 10⟩, false), (⟨2343, 524288⟩, ⟨37, 10⟩, false), (⟨587, 131072⟩, ⟨19, 4⟩, true)]), (⟨2425, 524288⟩, [(⟨2765, 1048576⟩, ⟨15, 4⟩, false), (⟨119, 32768⟩, ⟨39, 10⟩, false), (⟨2425, 524288⟩, ⟨79, 20⟩, false), (⟨1215, 262144⟩, ⟨29, 5⟩, true)]), (⟨5015, 1048576⟩, [(⟨2723, 1048576⟩, ⟨15, 4⟩, false), (⟨1875, 524288⟩, ⟨79, 20⟩, false), (⟨2389, 524288⟩, ⟨4, 1⟩, false)]), (⟨167, 32768⟩, [(⟨657, 262144⟩, ⟨15, 4⟩, false), (⟨905, 262144⟩, ⟨4, 1⟩, false), (⟨4613, 1048576⟩, ⟨4, 1⟩, false)]), (⟨6003, 1048576⟩, [(⟨305, 131072⟩, ⟨77, 20⟩, false), (⟨1681, 524288⟩, ⟨81, 20⟩, false), (⟨1071, 262144⟩, ⟨81, 20⟩, false)])],
  [(⟨2071, 1048576⟩, [(⟨2189, 1048576⟩, ⟨18, 5⟩, false)]), (⟨83, 32768⟩, [(⟨471, 262144⟩, ⟨15, 4⟩, false), (⟨83, 32768⟩, ⟨73, 20⟩, false), (⟨1387, 524288⟩, ⟨15, 4⟩, true)]), (⟨737, 262144⟩, [(⟨1533, 524288⟩, ⟨73, 20⟩, false)]), (⟨405, 131072⟩, [(⟨1081, 524288⟩, ⟨77, 20⟩, false), (⟨2701, 1048576⟩, ⟨77, 20⟩, false), (⟨1485, 524288⟩, ⟨77, 20⟩, false), (⟨405, 131072⟩, ⟨37, 10⟩, false), (⟨1679, 524288⟩, ⟨37, 10⟩, true)]), (⟨3825, 1048576⟩, [(⟨2439, 1048576⟩, ⟨37, 10⟩, false), (⟨783, 262144⟩, ⟨37, 10⟩, false), (⟨3825, 1048576⟩, ⟨15, 4⟩, false), (⟨3943, 1048576⟩, ⟨15, 4⟩, true)]), (⟨2205, 524288⟩, [(⟨679, 262144⟩, ⟨15, 4⟩, false), (⟨3563, 1048576⟩, ⟨77, 20⟩, false), (⟨1993, 524288⟩, ⟨39, 10⟩, false), (⟨2205, 524288⟩, ⟨15, 4⟩, false), (⟨283, 65536⟩, ⟨15, 4⟩, false)]), (⟨5579, 1048576⟩, [(⟨2117, 1048576⟩, ⟨79, 20⟩, false), (⟨3271, 1048576⟩, ⟨15, 4⟩, false), (⟨481, 131072⟩, ⟨4, 1⟩, false), (⟨4425, 1048576⟩, ⟨15, 4⟩, false), (⟨5579, 1048576⟩, ⟨39, 10⟩, false), (⟨5697, 1048576⟩, ⟨4, 1⟩, false)]), (⟨1687, 262144⟩, [(⟨1913, 524288⟩, ⟨37, 10⟩, false), (⟨5287, 1048576⟩, ⟨39, 10⟩, false), (⟨3009, 524288⟩, ⟨39, 10⟩, false), (⟨1687, 262144⟩, ⟨15, 4⟩, false), (⟨3433, 524288⟩, ⟨39, 10⟩, false)]), (⟨3959, 524288⟩, [(⟨653, 262144⟩, ⟨81, 20⟩, false), (⟨1095, 262144⟩, ⟨77, 20⟩, false), (⟨6149, 1048576⟩, ⟨15, 4⟩, false), (⟨3959, 524288⟩, ⟨37, 10⟩, false), (⟨2009, 262144⟩, ⟨19, 4⟩, true)]), (⟨4105, 524288⟩, [(⟨1337, 524288⟩, ⟨81, 20⟩, false), (⟨4519, 1048576⟩, ⟨81, 20⟩, false), (⟨1591, 262144⟩, ⟨39, 10⟩, false), (⟨4105, 524288⟩, ⟨4, 1⟩, false), (⟨1041, 131072⟩, ⟨119, 20⟩, true)]), (⟨4251, 524288⟩, [(⟨4431, 1048576⟩, ⟨15, 4⟩, false), (⟨195, 32768⟩, ⟨79, 20⟩, false), (⟨8049, 1048576⟩, ⟨4, 1⟩, false)]), (⟨9087, 1048576⟩, [(⟨2135, 524288⟩, ⟨15, 4⟩, false), (⟨3007, 524288⟩, ⟨4, 1⟩, false), (⟨7757, 1048576⟩, ⟨81, 20⟩, false)]), (⟨641, 65536⟩, [(⟨247, 65536⟩, ⟨77, 20⟩, false), (⟨2781, 524288⟩, ⟨83, 20⟩, false), (⟨1793, 262144⟩, ⟨83, 20⟩, false)])],
  [(⟨1609, 524288⟩, [(⟨2327, 1048576⟩, ⟨37, 10⟩, false), (⟨1609, 524288⟩, ⟨18, 5⟩, false), (⟨433, 131072⟩, ⟨37, 10⟩, true)]), (⟨2651, 524288⟩, [(⟨1665, 524288⟩, ⟨37, 10⟩, false), (⟨2651, 524288⟩, ⟨73, 20⟩, false), (⟨5425, 1048576⟩, ⟨73, 20⟩, true), (⟨2743, 524288⟩, ⟨73, 20⟩, true), (⟨5517, 1048576⟩, ⟨73, 20⟩, true), (⟨1387, 262144⟩, ⟨73, 20⟩, true)]), (⟨793, 131072⟩, [(⟨479, 131072⟩, ⟨15, 4⟩, false), (⟨159, 32768⟩, ⟨77, 20⟩, false), (⟨793, 131072⟩, ⟨15, 4⟩, false), (⟨3295, 524288⟩, ⟨15, 4⟩, true)]), (⟨3693, 524288⟩, [(⟨2167, 524288⟩, ⟨15, 4⟩, false), (⟨3693, 524288⟩, ⟨37, 10⟩, false), (⟨477, 65536⟩, ⟨15, 4⟩, false)]), (⟨9471, 1048576⟩, [(⟨2669, 524288⟩, ⟨37, 10⟩, false), (⟨1851, 262144⟩, ⟨15, 4⟩, false), (⟨9471, 1048576⟩, ⟨39, 10⟩, false), (⟨9717, 1048576⟩, ⟨4, 1⟩, false)]), (⟨2889, 262144⟩, [(⟨6341, 1048576⟩, ⟨37, 10⟩, false), (⟨2237, 262144⟩, ⟨39, 10⟩, false), (⟨2563, 262144⟩, ⟨39, 10⟩, false), (⟨2889, 262144⟩, ⟨15, 4⟩, false), (⟨5901, 524288⟩, ⟨39, 10⟩, false)]), (⟨1705, 131072⟩, [(⟨1049, 262144⟩, ⟨83, 20⟩, false), (⟨459, 65536⟩, ⟨77, 20⟩, false), (⟨2623, 262144⟩, ⟨15, 4⟩, false), (⟨1705, 131072⟩, ⟨37, 10⟩, false), (⟨6943, 524288⟩, ⟨24, 5⟩, true)]), (⟨14161, 1048576⟩, [(⟨4313, 1048576⟩, ⟨21, 5⟩, false), (⟨1899, 262144⟩, ⟨81, 20⟩, false), (⟨5439, 524288⟩, ⟨39, 10⟩, false), (⟨14161, 1048576⟩, ⟨4, 1⟩, false), (⟨14407, 1048576⟩, ⟨6, 1⟩, true)]), (⟨7341, 524288⟩, [(⟨233, 32768⟩, ⟨37, 10⟩, false), (⟨1335, 131072⟩, ⟨79, 20⟩, false), (⟨13903, 1048576⟩, ⟨4, 1⟩, false)]), (⟨3931, 262144⟩, [(⟨7177, 1048576⟩, ⟨15, 4⟩, false), (⟨1285, 131072⟩, ⟨4, 1⟩, false), (⟨6691, 524288⟩, ⟨4, 1⟩, false)]), (⟨1113, 65536⟩, [(⟨6625, 1048576⟩, ⟨39, 10⟩, false), (⟨4741, 524288⟩, ⟨83, 20⟩, false), (⟨3085, 262144⟩, ⟨83, 20⟩, false)])],
  [(⟨1351, 262144⟩, [(⟨1819, 524288⟩, ⟨15, 4⟩, false), (⟨1351, 262144⟩, ⟨18, 5⟩, false), (⟨5785, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2331, 262144⟩, [(⟨693, 131072⟩, ⟨37, 10⟩, false), (⟨2331, 262144⟩, ⟨73, 20⟩, false), (⟨9705, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2821, 262144⟩, [(⟨3249, 524288⟩, ⟨39, 10⟩, false), (⟨8891, 1048576⟩, ⟨39, 10⟩, false), (⟨2821, 262144⟩, ⟨15, 4⟩, false), (⟨11665, 1048576⟩, ⟨15, 4⟩, true)]), (⟨13245, 1048576⟩, [(⟨1863, 262144⟩, ⟨15, 4⟩, false), (⟨13245, 1048576⟩, ⟨37, 10⟩, false), (⟨6813, 524288⟩, ⟨15, 4⟩, false)]), (⟨8583, 524288⟩, [(⟨585, 65536⟩, ⟨15, 4⟩, false), (⟨13263, 1048576⟩, ⟨15, 4⟩, false), (⟨8583, 524288⟩, ⟨39, 10⟩, false), (⟨17547, 1048576⟩, ⟨4, 1⟩, false)]), (⟨10543, 524288⟩, [(⟨5633, 524288⟩, ⟨37, 10⟩, false), (⟨1011, 65536⟩, ⟨79, 20⟩, false), (⟨18631, 1048576⟩, ⟨39, 10⟩, false), (⟨10543, 524288⟩, ⟨15, 4⟩, false), (⟨21467, 1048576⟩, ⟨39, 10⟩, false)]), (⟨11523, 524288⟩, [(⟨3055, 262144⟩, ⟨15, 4⟩, false), (⟨17633, 1048576⟩, ⟨79, 20⟩, false), (⟨11523, 524288⟩, ⟨15, 4⟩, false), (⟨23427, 1048576⟩, ⟨23, 5⟩, true)]), (⟨25007, 1048576⟩, [(⟨3629, 524288⟩, ⟨43, 10⟩, false), (⟨6587, 524288⟩, ⟨4, 1⟩, false), (⟨9545, 524288⟩, ⟨77, 20⟩, false), (⟨25007, 1048576⟩, ⟨77, 20⟩, false), (⟨6347, 262144⟩, ⟨11, 2⟩, true)]), (⟨12749, 524288⟩, [(⟨3685, 524288⟩, ⟨87, 20⟩, false), (⟨3353, 262144⟩, ⟨83, 20⟩, false), (⟨19455, 1048576⟩, ⟨39, 10⟩, false), (⟨12749, 524288⟩, ⟨79, 20⟩, false), (⟨25649, 1048576⟩, ⟨119, 20⟩, true)]), (⟨6497, 262144⟩, [(⟨3309, 262144⟩, ⟨15, 4⟩, false), (⟨19197, 1048576⟩, ⟨79, 20⟩, false), (⟨12579, 524288⟩, ⟨79, 20⟩, false)]), (⟨3371, 131072⟩, [(⟨6489, 524288⟩, ⟨15, 4⟩, false), (⟨18823, 1048576⟩, ⟨79, 20⟩, false), (⟨6167, 262144⟩, ⟨79, 20⟩, false)]), (⟨113, 4096⟩, [(⟨12461, 1048576⟩, ⟨15, 4⟩, false), (⟨9037, 524288⟩, ⟨81, 20⟩, false), (⟨2961, 131072⟩, ⟨4, 1⟩, false)]), (⟨2053, 65536⟩, [(⟨11437, 1048576⟩, ⟨79, 20⟩, false), (⟨8291, 524288⟩, ⟨21, 5⟩, false), (⟨679, 32768⟩, ⟨83, 20⟩, false)])],
  [],
  [],
  [],
]
def cert14_b0_ymax : QPair := ⟨421, 1024⟩
def cert14_b0_Gp : QPair := ⟨1171, 500⟩
def cert14_b0_pair1 : List (QPair × QPair × QPair) := [(⟨421, 8192⟩, ⟨1, 1⟩, ⟨11599, 32768⟩), (⟨1263, 16384⟩, ⟨32731, 32768⟩, ⟨13171, 32768⟩), (⟨421, 4096⟩, ⟨65377, 65536⟩, ⟨14383, 32768⟩), (⟨3789, 32768⟩, ⟨65265, 65536⟩, ⟨29803, 65536⟩), (⟨7999, 65536⟩, ⟨4075, 4096⟩, ⟨30287, 65536⟩), (⟨2105, 16384⟩, ⟨65165, 65536⟩, ⟨30751, 65536⟩), (⟨8841, 65536⟩, ⟨65129, 65536⟩, ⟨7799, 16384⟩), (⟨4631, 32768⟩, ⟨65091, 65536⟩, ⟨3953, 8192⟩), (⟨18945, 131072⟩, ⟨65053, 65536⟩, ⟨3979, 8192⟩), (⟨9683, 65536⟩, ⟨65033, 65536⟩, ⟨8009, 16384⟩), (⟨19787, 131072⟩, ⟨65013, 65536⟩, ⟨8059, 16384⟩), (⟨1263, 8192⟩, ⟨2031, 2048⟩, ⟨32433, 65536⟩), (⟨20629, 131072⟩, ⟨16243, 16384⟩, ⟨32627, 65536⟩), (⟨41679, 262144⟩, ⟨32475, 32768⟩, ⟨16361, 32768⟩), (⟨10525, 65536⟩, ⟨16235, 16384⟩, ⟨32817, 65536⟩), (⟨42521, 262144⟩, ⟨64929, 65536⟩, ⟨32911, 65536⟩), (⟨21471, 131072⟩, ⟨32459, 32768⟩, ⟨8251, 16384⟩), (⟨43363, 262144⟩, ⟨16227, 16384⟩, ⟨4137, 8192⟩), (⟨5473, 32768⟩, ⟨64897, 65536⟩, ⟨33187, 65536⟩), (⟨44205, 262144⟩, ⟨32443, 32768⟩, ⟨16639, 32768⟩), (⟨22313, 131072⟩, ⟨64875, 65536⟩, ⟨4171, 8192⟩), (⟨45047, 262144⟩, ⟨64863, 65536⟩, ⟨16729, 32768⟩), (⟨11367, 65536⟩, ⟨16213, 16384⟩, ⟨16773, 32768⟩), (⟨91357, 524288⟩, ⟨64841, 65536⟩, ⟨16795, 32768⟩), (⟨45889, 262144⟩, ⟨64835, 65536⟩, ⟨16817, 32768⟩), (⟨92199, 524288⟩, ⟨32415, 32768⟩, ⟨16839, 32768⟩), (⟨23155, 131072⟩, ⟨8103, 8192⟩, ⟨33721, 65536⟩), (⟨93041, 524288⟩, ⟨32409, 32768⟩, ⟨33765, 65536⟩), (⟨46731, 262144⟩, ⟨16203, 16384⟩, ⟨2113, 4096⟩), (⟨93883, 524288⟩, ⟨64807, 65536⟩, ⟨33851, 65536⟩), (⟨2947, 16384⟩, ⟨64801, 65536⟩, ⟨16947, 32768⟩), (⟨94725, 524288⟩, ⟨64795, 65536⟩, ⟨2121, 4096⟩), (⟨47573, 262144⟩, ⟨64789, 65536⟩, ⟨33979, 65536⟩), (⟨95567, 524288⟩, ⟨4049, 4096⟩, ⟨34021, 65536⟩), (⟨23997, 131072⟩, ⟨32389, 32768⟩, ⟨34063, 65536⟩), (⟨96409, 524288⟩, ⟨16193, 16384⟩, ⟨34105, 65536⟩), (⟨48415, 262144⟩, ⟨32383, 32768⟩, ⟨34147, 65536⟩), (⟨97251, 524288⟩, ⟨8095, 8192⟩, ⟨34189, 65536⟩), (⟨12209, 65536⟩, ⟨32377, 32768⟩, ⟨17115, 32768⟩), (⟨98093, 524288⟩, ⟨16187, 16384⟩, ⟨1071, 2048⟩), (⟨49257, 262144⟩, ⟨32371, 32768⟩, ⟨34313, 65536⟩), (⟨98935, 524288⟩, ⟨2023, 2048⟩, ⟨17177, 32768⟩), (⟨198291, 1048576⟩, ⟨32365, 32768⟩, ⟨17187, 32768⟩), (⟨24839, 131072⟩, ⟨64727, 65536⟩, ⟨34395, 65536⟩), (⟨199133, 1048576⟩, ⟨16181, 16384⟩, ⟨34415, 65536⟩), (⟨99777, 524288⟩, ⟨64721, 65536⟩, ⟨8609, 16384⟩), (⟨199975, 1048576⟩, ⟨32359, 32768⟩, ⟨4307, 8192⟩), (⟨50099, 262144⟩, ⟨64715, 65536⟩, ⟨8619, 16384⟩), (⟨200817, 1048576⟩, ⟨8089, 8192⟩, ⟨34497, 65536⟩), (⟨100619, 524288⟩, ⟨64709, 65536⟩, ⟨34517, 65536⟩), (⟨201659, 1048576⟩, ⟨32353, 32768⟩, ⟨34537, 65536⟩), (⟨6315, 32768⟩, ⟨64703, 65536⟩, ⟨34557, 65536⟩), (⟨202501, 1048576⟩, ⟨16175, 16384⟩, ⟨34577, 65536⟩), (⟨101461, 524288⟩, ⟨64697, 65536⟩, ⟨34597, 65536⟩), (⟨203343, 1048576⟩, ⟨32347, 32768⟩, ⟨34617, 65536⟩), (⟨50941, 262144⟩, ⟨64691, 65536⟩, ⟨34637, 65536⟩), (⟨204185, 1048576⟩, ⟨4043, 4096⟩, ⟨34657, 65536⟩), (⟨102303, 524288⟩, ⟨64685, 65536⟩, ⟨34677, 65536⟩), (⟨205027, 1048576⟩, ⟨32341, 32768⟩, ⟨34697, 65536⟩), (⟨25681, 131072⟩, ⟨64679, 65536⟩, ⟨34717, 65536⟩), (⟨205869, 1048576⟩, ⟨16169, 16384⟩, ⟨34737, 65536⟩), (⟨103145, 524288⟩, ⟨64673, 65536⟩, ⟨8689, 16384⟩), (⟨206711, 1048576⟩, ⟨32335, 32768⟩, ⟨4347, 8192⟩), (⟨51783, 262144⟩, ⟨64667, 65536⟩, ⟨8699, 16384⟩), (⟨207553, 1048576⟩, ⟨8083, 8192⟩, ⟨17, 32⟩), (⟨103987, 524288⟩, ⟨64661, 65536⟩, ⟨34835, 65536⟩), (⟨208395, 1048576⟩, ⟨32329, 32768⟩, ⟨34855, 65536⟩), (⟨13051, 65536⟩, ⟨32327, 32768⟩, ⟨17437, 32768⟩), (⟨209237, 1048576⟩, ⟨64651, 65536⟩, ⟨17447, 32768⟩), (⟨104829, 524288⟩, ⟨8081, 8192⟩, ⟨34913, 65536⟩), (⟨210079, 1048576⟩, ⟨64645, 65536⟩, ⟨34933, 65536⟩), (⟨52625, 262144⟩, ⟨32321, 32768⟩, ⟨4369, 8192⟩), (⟨210921, 1048576⟩, ⟨64639, 65536⟩, ⟨8743, 16384⟩), (⟨105671, 524288⟩, ⟨16159, 16384⟩, ⟨34991, 65536⟩), (⟨211763, 1048576⟩, ⟨64633, 65536⟩, ⟨17505, 32768⟩), (⟨26523, 131072⟩, ⟨32315, 32768⟩, ⟨17515, 32768⟩), (⟨212605, 1048576⟩, ⟨32313, 32768⟩, ⟨35049, 65536⟩), (⟨106513, 524288⟩, ⟨64623, 65536⟩, ⟨8767, 16384⟩), (⟨213447, 1048576⟩, ⟨16155, 16384⟩, ⟨35087, 65536⟩), (⟨53467, 262144⟩, ⟨64617, 65536⟩, ⟨17553, 32768⟩), (⟨214289, 1048576⟩, ⟨32307, 32768⟩, ⟨35125, 65536⟩), (⟨107355, 524288⟩, ⟨64611, 65536⟩, ⟨35145, 65536⟩), (⟨215131, 1048576⟩, ⟨2019, 2048⟩, ⟨8791, 16384⟩), (⟨421, 2048⟩, ⟨64605, 65536⟩, ⟨35183, 65536⟩), (⟨108197, 524288⟩, ⟨64601, 65536⟩, ⟨35221, 65536⟩), (⟨54309, 262144⟩, ⟨64595, 65536⟩, ⟨17629, 32768⟩), (⟨217657, 1048576⟩, ⟨64589, 65536⟩, ⟨35277, 65536⟩), (⟨109039, 524288⟩, ⟨32293, 32768⟩, ⟨1103, 2048⟩), (⟨27365, 131072⟩, ⟨32291, 32768⟩, ⟨17667, 32768⟩), (⟨109881, 524288⟩, ⟨1009, 1024⟩, ⟨35371, 65536⟩), (⟨55151, 262144⟩, ⟨32285, 32768⟩, ⟨2213, 4096⟩), (⟨110723, 524288⟩, ⟨64563, 65536⟩, ⟨35445, 65536⟩), (⟨13893, 65536⟩, ⟨64557, 65536⟩, ⟨17741, 32768⟩), (⟨111565, 524288⟩, ⟨32275, 32768⟩, ⟨35519, 65536⟩), (⟨55993, 262144⟩, ⟨2017, 2048⟩, ⟨8889, 16384⟩), (⟨112407, 524288⟩, ⟨32269, 32768⟩, ⟨35593, 65536⟩), (⟨28207, 131072⟩, ⟨64531, 65536⟩, ⟨35629, 65536⟩), (⟨113249, 524288⟩, ⟨64525, 65536⟩, ⟨17833, 32768⟩), (⟨56835, 262144⟩, ⟨32259, 32768⟩, ⟨17851, 32768⟩), (⟨114091, 524288⟩, ⟨63, 64⟩, ⟨17869, 32768⟩), (⟨7157, 32768⟩, ⟨64505, 65536⟩, ⟨17887, 32768⟩), (⟨114933, 524288⟩, ⟨32249, 32768⟩, ⟨17905, 32768⟩), (⟨57677, 262144⟩, ⟨16123, 16384⟩, ⟨17923, 32768⟩), (⟨115775, 524288⟩, ⟨64485, 65536⟩, ⟨17941, 32768⟩), (⟨29049, 131072⟩, ⟨64479, 65536⟩, ⟨35917, 65536⟩), (⟨58519, 262144⟩, ⟨8059, 8192⟩, ⟨8997, 16384⟩), (⟨14735, 65536⟩, ⟨64459, 65536⟩, ⟨18029, 32768⟩), (⟨59361, 262144⟩, ⟨32223, 32768⟩, ⟨1129, 2048⟩), (⟨29891, 131072⟩, ⟨4027, 4096⟩, ⟨18099, 32768⟩), (⟨60203, 262144⟩, ⟨64419, 65536⟩, ⟨36267, 65536⟩), (⟨3789, 16384⟩, ⟨64405, 65536⟩, ⟨36335, 65536⟩), (⟨61045, 262144⟩, ⟨8049, 8192⟩, ⟨36403, 65536⟩), (⟨30733, 131072⟩, ⟨32189, 32768⟩, ⟨36471, 65536⟩), (⟨61887, 262144⟩, ⟨16091, 16384⟩, ⟨18269, 32768⟩), (⟨15577, 65536⟩, ⟨64351, 65536⟩, ⟨36605, 65536⟩), (⟨31575, 131072⟩, ⟨64337, 65536⟩, ⟨36737, 65536⟩), (⟨7999, 32768⟩, ⟨64309, 65536⟩, ⟨9217, 16384⟩), (⟨32417, 131072⟩, ⟨64281, 65536⟩, ⟨36997, 65536⟩), (⟨16419, 65536⟩, ⟨64253, 65536⟩, ⟨37125, 65536⟩), (⟨33259, 131072⟩, ⟨64225, 65536⟩, ⟨37251, 65536⟩), (⟨2105, 8192⟩, ⟨16049, 16384⟩, ⟨73, 128⟩), (⟨34101, 131072⟩, ⟨64167, 65536⟩, ⟨37499, 65536⟩), (⟨17261, 65536⟩, ⟨32069, 32768⟩, ⟨37621, 65536⟩), (⟨8841, 32768⟩, ⟨64109, 65536⟩, ⟨9465, 16384⟩), (⟨18103, 65536⟩, ⟨32025, 32768⟩, ⟨19047, 32768⟩), (⟨4631, 16384⟩, ⟨31995, 32768⟩, ⟨38323, 65536⟩), (⟨18945, 65536⟩, ⟨63929, 65536⟩, ⟨38547, 65536⟩), (⟨9683, 32768⟩, ⟨15967, 16384⟩, ⟨19383, 32768⟩), (⟨1263, 4096⟩, ⟨31903, 32768⟩, ⟨19595, 32768⟩), (⟨10525, 32768⟩, ⟨63679, 65536⟩, ⟨19799, 32768⟩), (⟨5473, 16384⟩, ⟨63549, 65536⟩, ⟨19995, 32768⟩), (⟨2947, 8192⟩, ⟨7927, 8192⟩, ⟨20365, 32768⟩), (⟨6315, 16384⟩, ⟨63141, 65536⟩, ⟨41419, 65536⟩), (⟨421, 1024⟩, ⟨62855, 65536⟩, ⟨42061, 65536⟩)]
def cert14_b0_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 64⟩, ⟨421, 1024⟩, ⟨65675, 65536⟩, ⟨4363, 16384⟩), (⟨1, 32⟩, ⟨421, 1024⟩, ⟨1023, 1024⟩, ⟨5469, 16384⟩), (⟨1, 16⟩, ⟨421, 1024⟩, ⟨65399, 65536⟩, ⟨27289, 65536⟩), (⟨3, 32⟩, ⟨419, 1024⟩, ⟨32497, 32768⟩, ⟨30935, 65536⟩), (⟨1, 8⟩, ⟨209, 512⟩, ⟨8075, 8192⟩, ⟨527, 1024⟩), (⟨5, 32⟩, ⟨415, 1024⟩, ⟨4013, 4096⟩, ⟨35997, 65536⟩), (⟨3, 16⟩, ⟨103, 256⟩, ⟨63823, 65536⟩, ⟨37909, 65536⟩), (⟨7, 32⟩, ⟨409, 1024⟩, ⟨63445, 65536⟩, ⟨39557, 65536⟩), (⟨1, 4⟩, ⟨405, 1024⟩, ⟨63069, 65536⟩, ⟨41001, 65536⟩), (⟨9, 32⟩, ⟨401, 1024⟩, ⟨62699, 65536⟩, ⟨10571, 16384⟩), (⟨5, 16⟩, ⟨397, 1024⟩, ⟨31167, 32768⟩, ⟨43435, 65536⟩), (⟨11, 32⟩, ⟨49, 128⟩, ⟨30985, 32768⟩, ⟨22237, 32768⟩), (⟨3, 8⟩, ⟨387, 1024⟩, ⟨15403, 16384⟩, ⟨11355, 16384⟩), (⟨13, 32⟩, ⟨191, 512⟩, ⟨30629, 32768⟩, ⟨46285, 65536⟩), (⟨7, 16⟩, ⟨377, 1024⟩, ⟨60909, 65536⟩, ⟨47081, 65536⟩), (⟨15, 32⟩, ⟨93, 256⟩, ⟨30283, 32768⟩, ⟨5977, 8192⟩), (⟨1, 2⟩, ⟨367, 1024⟩, ⟨60227, 65536⟩, ⟨48497, 65536⟩), (⟨17, 32⟩, ⟨361, 1024⟩, ⟨59887, 65536⟩, ⟨49127, 65536⟩), (⟨9, 16⟩, ⟨89, 256⟩, ⟨29779, 32768⟩, ⟨49717, 65536⟩), (⟨19, 32⟩, ⟨351, 1024⟩, ⟨59233, 65536⟩, ⟨12567, 16384⟩), (⟨5, 8⟩, ⟨345, 1024⟩, ⟨58907, 65536⟩, ⟨50781, 65536⟩), (⟨21, 32⟩, ⟨85, 256⟩, ⟨58591, 65536⟩, ⟨25633, 32768⟩), (⟨11, 16⟩, ⟨335, 1024⟩, ⟨58279, 65536⟩, ⟨51721, 65536⟩), (⟨23, 32⟩, ⟨329, 1024⟩, ⟨57967, 65536⟩, ⟨26073, 32768⟩), (⟨3, 4⟩, ⟨81, 256⟩, ⟨901, 1024⟩, ⟨52551, 65536⟩), (⟨25, 32⟩, ⟨319, 1024⟩, ⟨57365, 65536⟩, ⟨52933, 65536⟩), (⟨13, 16⟩, ⟨157, 512⟩, ⟨57071, 65536⟩, ⟨26647, 32768⟩), (⟨7, 8⟩, ⟨309, 1024⟩, ⟨56847, 65536⟩, ⟨53987, 65536⟩), (⟨15, 16⟩, ⟨299, 1024⟩, ⟨56273, 65536⟩, ⟨54587, 65536⟩), (⟨1, 1⟩, ⟨145, 512⟩, ⟨55721, 65536⟩, ⟨27567, 32768⟩)]

theorem cert14_b0_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 301 500).toRat : ℝ) t ≤ (cert14_b0_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 301 500).toRat : ℝ) = (301 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert14_b0_Gp.toRat : ℝ) = (1171 / 500 : ℝ) := by norm_num [cert14_b0_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (1171 / 500 : ℝ) - gPoly (301 / 500 : ℝ) t =
      (537 / 86000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (1661 / 602000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (360057 / 4816000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (1638701 / 9632000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (2008597 / 22016000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (537 / 86000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (1661 / 602000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (360057 / 4816000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (1638701 / 9632000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (2008597 / 22016000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (1171 / 500 : ℝ) - gPoly (301 / 500 : ℝ) t =
      (2008597 / 22016000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (2286019 / 2408000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (995277 / 301000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (156721 / 37625 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (250471 / 150500 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (2008597 / 22016000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (2286019 / 2408000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (995277 / 301000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (156721 / 37625 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (250471 / 150500 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert14_b0_hpair4_chk : checkHpair4QP (QPair.mkQ 301 500) (QPair.mkQ 217 200) cert14_b0_Gp cert14_b0_ymax cert14_b0_pair1 cert14_b0_non1 = true := by decide
theorem cert14_b0_valid : ∀ j < 13, (cert14_b0_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert14_b0_Bp (by decide) j
theorem cert14_b0_dual_chk : checkDualV2QP 14 (cOfBpQP cert14_b0_Bp) = true := by decide
theorem cert14_b0_B0 : (cert14_b0_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 14 1 :=
  toRat_le_flagB_of_leB (by omega) (cert14_b0_valid 0 (by omega)) (by decide)
theorem cert14_b0_Blast : (cert14_b0_Bp.getD 12 (QPair.ofNat 0)).toRat ≤ flagB 14 13 :=
  toRat_le_flagB_of_leB (by omega) (cert14_b0_valid 12 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_1 : checkL4StepQP 14 1 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_2 : checkL4StepQP 14 2 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_3 : checkL4StepQP 14 3 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_4 : checkL4StepQP 14 4 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_5 : checkL4StepQP 14 5 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_6 : checkL4StepQP 14 6 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_7 : checkL4StepQP 14 7 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_8 : checkL4StepQP 14 8 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_9 : checkL4StepQP 14 9 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_10 : checkL4StepQP 14 10 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_11 : checkL4StepQP 14 11 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b0_step_12 : checkL4StepQP 14 12 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD 12 []) = true := by decide
theorem cert14_b0_steps : ∀ r : Fin 13, 1 ≤ r.1 → checkL4StepQP 14 r.1 (fun j => cert14_b0_Bp.getD j (QPair.ofNat 0)) (cert14_b0_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 217 200) (cert14_b0_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert14_b0_step_1
  | 2 => exact cert14_b0_step_2
  | 3 => exact cert14_b0_step_3
  | 4 => exact cert14_b0_step_4
  | 5 => exact cert14_b0_step_5
  | 6 => exact cert14_b0_step_6
  | 7 => exact cert14_b0_step_7
  | 8 => exact cert14_b0_step_8
  | 9 => exact cert14_b0_step_9
  | 10 => exact cert14_b0_step_10
  | 11 => exact cert14_b0_step_11
  | 12 => exact cert14_b0_step_12
  | _ + 13 => omega

theorem cert14_b0_pack (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 14} (hall_max : ∀ j : Fin 14, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 14, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (301 / 500 : ℝ)) :
    (∏ i : Fin 14, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 14, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 14 cert14_b0_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 301 500).toRat : ℝ) = (301 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 217 200) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert14_b0_valid cert14_b0_dual_chk cert14_b0_B0 cert14_b0_Blast cert14_b0_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert14_b0_hpair4_chk cert14_b0_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

/-! #### `cert14_b1` (`n = 14`, `S ≤ 307/500`, `M₄ = 547/500`, `Gp = 1179/500`, gain `+2.3037` nats) -/
def cert14_b1_Bp : List QPair := [⟨1, 11025⟩, ⟨16, 38025⟩, ⟨1, 900⟩, ⟨64, 27225⟩, ⟨1, 225⟩, ⟨16, 2025⟩, ⟨49, 3600⟩, ⟨1529, 65536⟩, ⟨165, 4096⟩, ⟨4683, 65536⟩, ⟨121, 900⟩, ⟨64, 225⟩, ⟨169, 225⟩]
def cert14_b1_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨2063, 1048576⟩, [(⟨2133, 1048576⟩, ⟨18, 5⟩, false)]), (⟨661, 262144⟩, [(⟨1879, 1048576⟩, ⟨15, 4⟩, false), (⟨661, 262144⟩, ⟨73, 20⟩, false), (⟨1357, 524288⟩, ⟨15, 4⟩, true)]), (⟨1467, 524288⟩, [(⟨751, 262144⟩, ⟨18, 5⟩, false)]), (⟨403, 131072⟩, [(⟨1077, 524288⟩, ⟨77, 20⟩, false), (⟨2689, 1048576⟩, ⟨77, 20⟩, false), (⟨739, 262144⟩, ⟨77, 20⟩, false), (⟨403, 131072⟩, ⟨37, 10⟩, false), (⟨1647, 524288⟩, ⟨37, 10⟩, true)]), (⟨3805, 1048576⟩, [(⟨1215, 524288⟩, ⟨37, 10⟩, false), (⟨1559, 524288⟩, ⟨37, 10⟩, false), (⟨3805, 1048576⟩, ⟨15, 4⟩, false), (⟨3875, 1048576⟩, ⟨15, 4⟩, true)]), (⟨2193, 524288⟩, [(⟨1353, 524288⟩, ⟨15, 4⟩, false), (⟨1773, 524288⟩, ⟨15, 4⟩, false), (⟨1983, 524288⟩, ⟨39, 10⟩, false), (⟨2193, 524288⟩, ⟨15, 4⟩, false), (⟨557, 131072⟩, ⟨15, 4⟩, false)]), (⟨5547, 1048576⟩, [(⟨1055, 524288⟩, ⟨79, 20⟩, false), (⟨407, 131072⟩, ⟨15, 4⟩, false), (⟨3829, 1048576⟩, ⟨4, 1⟩, false), (⟨2201, 524288⟩, ⟨15, 4⟩, false), (⟨5547, 1048576⟩, ⟨39, 10⟩, false), (⟨5617, 1048576⟩, ⟨4, 1⟩, false)]), (⟨1677, 262144⟩, [(⟨1903, 524288⟩, ⟨37, 10⟩, false), (⟨5257, 1048576⟩, ⟨39, 10⟩, false), (⟨2991, 524288⟩, ⟨39, 10⟩, false), (⟨1677, 262144⟩, ⟨15, 4⟩, false), (⟨3389, 524288⟩, ⟨39, 10⟩, false)]), (⟨3935, 524288⟩, [(⟨1301, 524288⟩, ⟨81, 20⟩, false), (⟨2179, 524288⟩, ⟨77, 20⟩, false), (⟨3057, 524288⟩, ⟨15, 4⟩, false), (⟨3935, 524288⟩, ⟨37, 10⟩, false), (⟨1985, 262144⟩, ⟨19, 4⟩, true)]), (⟨255, 32768⟩, [(⟨333, 131072⟩, ⟨81, 20⟩, false), (⟨281, 65536⟩, ⟨81, 20⟩, false), (⟨791, 131072⟩, ⟨39, 10⟩, false), (⟨255, 32768⟩, ⟨79, 20⟩, false), (⟨4115, 524288⟩, ⟨117, 20⟩, true)]), (⟨4225, 524288⟩, [(⟨2209, 524288⟩, ⟨37, 10⟩, false), (⟨3109, 524288⟩, ⟨79, 20⟩, false), (⟨8019, 1048576⟩, ⟨4, 1⟩, false)]), (⟨9031, 1048576⟩, [(⟨2129, 524288⟩, ⟨15, 4⟩, false), (⟨2997, 524288⟩, ⟨4, 1⟩, false), (⟨7729, 1048576⟩, ⟨81, 20⟩, false)]), (⟨637, 65536⟩, [(⟨985, 262144⟩, ⟨77, 20⟩, false), (⟨693, 131072⟩, ⟨83, 20⟩, false), (⟨1787, 262144⟩, ⟨83, 20⟩, false)])],
  [(⟨1607, 524288⟩, [(⟨2325, 1048576⟩, ⟨37, 10⟩, false), (⟨1607, 524288⟩, ⟨18, 5⟩, false), (⟨3393, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2647, 524288⟩, [(⟨1663, 524288⟩, ⟨37, 10⟩, false), (⟨2647, 524288⟩, ⟨73, 20⟩, false), (⟨673, 131072⟩, ⟨73, 20⟩, true), (⟨5473, 1048576⟩, ⟨73, 20⟩, true)]), (⟨3167, 524288⟩, [(⟨3827, 1048576⟩, ⟨15, 4⟩, false), (⟨635, 131072⟩, ⟨77, 20⟩, false), (⟨3167, 524288⟩, ⟨15, 4⟩, false), (⟨6513, 1048576⟩, ⟨15, 4⟩, true)]), (⟨3687, 524288⟩, [(⟨541, 131072⟩, ⟨15, 4⟩, false), (⟨3687, 524288⟩, ⟨37, 10⟩, false), (⟨7553, 1048576⟩, ⟨15, 4⟩, false)]), (⟨9455, 1048576⟩, [(⟨2665, 524288⟩, ⟨37, 10⟩, false), (⟨231, 32768⟩, ⟨15, 4⟩, false), (⟨9455, 1048576⟩, ⟨39, 10⟩, false), (⟨4817, 524288⟩, ⟨4, 1⟩, false)]), (⟨721, 65536⟩, [(⟨1583, 262144⟩, ⟨37, 10⟩, false), (⟨4467, 524288⟩, ⟨39, 10⟩, false), (⟨10235, 1048576⟩, ⟨39, 10⟩, false), (⟨721, 65536⟩, ⟨15, 4⟩, false), (⟨11715, 1048576⟩, ⟨39, 10⟩, false)]), (⟨851, 65536⟩, [(⟨131, 32768⟩, ⟨83, 20⟩, false), (⟨7333, 1048576⟩, ⟨77, 20⟩, false), (⟨5237, 524288⟩, ⟨15, 4⟩, false), (⟨851, 65536⟩, ⟨37, 10⟩, false), (⟨13795, 1048576⟩, ⟨24, 5⟩, true)]), (⟨1767, 131072⟩, [(⟨1077, 262144⟩, ⟨21, 5⟩, false), (⟨237, 32768⟩, ⟨81, 20⟩, false), (⟨2715, 262144⟩, ⟨39, 10⟩, false), (⟨1767, 131072⟩, ⟨79, 20⟩, false), (⟨14315, 1048576⟩, ⟨119, 20⟩, true)]), (⟨229, 16384⟩, [(⟨3711, 524288⟩, ⟨37, 10⟩, false), (⟨10627, 1048576⟩, ⟨79, 20⟩, false), (⟨1729, 131072⟩, ⟨4, 1⟩, false)]), (⟨981, 65536⟩, [(⟨3571, 524288⟩, ⟨15, 4⟩, false), (⟨10227, 1048576⟩, ⟨4, 1⟩, false), (⟨13, 1024⟩, ⟨4, 1⟩, false)]), (⟨1111, 65536⟩, [(⟨3295, 524288⟩, ⟨39, 10⟩, false), (⟨9431, 1048576⟩, ⟨83, 20⟩, false), (⟨767, 65536⟩, ⟨83, 20⟩, false)])],
  [(⟨673, 131072⟩, [(⟨907, 262144⟩, ⟨15, 4⟩, false), (⟨673, 131072⟩, ⟨18, 5⟩, false), (⟨2801, 524288⟩, ⟨73, 20⟩, true)]), (⟨2321, 262144⟩, [(⟨5525, 1048576⟩, ⟨37, 10⟩, false), (⟨2321, 262144⟩, ⟨73, 20⟩, false), (⟨4751, 524288⟩, ⟨37, 10⟩, true)]), (⟨13185, 1048576⟩, [(⟨3711, 524288⟩, ⟨73, 20⟩, false), (⟨161, 16384⟩, ⟨73, 20⟩, false), (⟨13185, 1048576⟩, ⟨37, 10⟩, false), (⟨13403, 1048576⟩, ⟨15, 4⟩, false)]), (⟨8543, 524288⟩, [(⟨1165, 131072⟩, ⟨15, 4⟩, false), (⟨13203, 1048576⟩, ⟨15, 4⟩, false), (⟨8543, 524288⟩, ⟨39, 10⟩, false), (⟨2163, 131072⟩, ⟨4, 1⟩, false)]), (⟨10493, 524288⟩, [(⟨5609, 524288⟩, ⟨37, 10⟩, false), (⟨8051, 524288⟩, ⟨79, 20⟩, false), (⟨1159, 65536⟩, ⟨39, 10⟩, false), (⟨10493, 524288⟩, ⟨15, 4⟩, false), (⟨5301, 262144⟩, ⟨39, 10⟩, false)]), (⟨2867, 131072⟩, [(⟨6083, 524288⟩, ⟨15, 4⟩, false), (⟨17551, 1048576⟩, ⟨79, 20⟩, false), (⟨2867, 131072⟩, ⟨15, 4⟩, false), (⟨11577, 524288⟩, ⟨23, 5⟩, true)]), (⟨24887, 1048576⟩, [(⟨3615, 524288⟩, ⟨17, 4⟩, false), (⟨3279, 262144⟩, ⟨4, 1⟩, false), (⟨9501, 524288⟩, ⟨77, 20⟩, false), (⟨24887, 1048576⟩, ⟨77, 20⟩, false), (⟨25105, 1048576⟩, ⟨109, 20⟩, true)]), (⟨12687, 524288⟩, [(⟨3671, 524288⟩, ⟨87, 20⟩, false), (⟨1669, 131072⟩, ⟨83, 20⟩, false), (⟨19363, 1048576⟩, ⟨39, 10⟩, false), (⟨12687, 524288⟩, ⟨79, 20⟩, false), (⟨25577, 1048576⟩, ⟨119, 20⟩, true)]), (⟨12931, 524288⟩, [(⟨3301, 262144⟩, ⟨37, 10⟩, false), (⟨19147, 1048576⟩, ⟨79, 20⟩, false), (⟨12545, 524288⟩, ⟨79, 20⟩, false)]), (⟨13419, 524288⟩, [(⟨6473, 524288⟩, ⟨15, 4⟩, false), (⟨9387, 524288⟩, ⟨79, 20⟩, false), (⟨12301, 524288⟩, ⟨79, 20⟩, false)]), (⟨7197, 262144⟩, [(⟨777, 65536⟩, ⟨15, 4⟩, false), (⟨18029, 1048576⟩, ⟨81, 20⟩, false), (⟨11813, 524288⟩, ⟨4, 1⟩, false)]), (⟨2043, 65536⟩, [(⟨5705, 524288⟩, ⟨39, 10⟩, false), (⟨16543, 1048576⟩, ⟨21, 5⟩, false), (⟨5419, 262144⟩, ⟨83, 20⟩, false)])],
  [],
  [],
  [],
]
def cert14_b1_ymax : QPair := ⟨449, 1024⟩
def cert14_b1_Gp : QPair := ⟨1179, 500⟩
def cert14_b1_pair1 : List (QPair × QPair × QPair) := [(⟨449, 8192⟩, ⟨1, 1⟩, ⟨23857, 65536⟩), (⟨1347, 16384⟩, ⟨65453, 65536⟩, ⟨27077, 65536⟩), (⟨3143, 32768⟩, ⟨32679, 32768⟩, ⟨28385, 65536⟩), (⟨449, 4096⟩, ⟨65299, 65536⟩, ⟨29555, 65536⟩), (⟨4041, 32768⟩, ⟨65233, 65536⟩, ⟨7653, 16384⟩), (⟨8531, 65536⟩, ⟨8145, 8192⟩, ⟨15553, 32768⟩), (⟨2245, 16384⟩, ⟨32561, 32768⟩, ⟨31579, 65536⟩), (⟨9429, 65536⟩, ⟨65081, 65536⟩, ⟨1001, 2048⟩), (⟨4939, 32768⟩, ⟨4065, 4096⟩, ⟨8117, 16384⟩), (⟨20205, 131072⟩, ⟨64997, 65536⟩, ⟨4085, 8192⟩), (⟨10327, 65536⟩, ⟨64975, 65536⟩, ⟨4111, 8192⟩), (⟨21103, 131072⟩, ⟨64953, 65536⟩, ⟨8273, 16384⟩), (⟨1347, 8192⟩, ⟨32465, 32768⟩, ⟨8323, 16384⟩), (⟨22001, 131072⟩, ⟨64907, 65536⟩, ⟨33489, 65536⟩), (⟨44451, 262144⟩, ⟨16221, 16384⟩, ⟨16793, 32768⟩), (⟨11225, 65536⟩, ⟨8109, 8192⟩, ⟨16841, 32768⟩), (⟨45349, 262144⟩, ⟨16215, 16384⟩, ⟨16889, 32768⟩), (⟨22899, 131072⟩, ⟨4053, 4096⟩, ⟨2117, 4096⟩), (⟨46247, 262144⟩, ⟨16209, 16384⟩, ⟨16983, 32768⟩), (⟨5837, 32768⟩, ⟨8103, 8192⟩, ⟨34059, 65536⟩), (⟨47145, 262144⟩, ⟨16203, 16384⟩, ⟨34151, 65536⟩), (⟨23797, 131072⟩, ⟨2025, 2048⟩, ⟨34243, 65536⟩), (⟨48043, 262144⟩, ⟨64787, 65536⟩, ⟨17167, 32768⟩), (⟨96535, 524288⟩, ⟨64775, 65536⟩, ⟨34379, 65536⟩), (⟨12123, 65536⟩, ⟨64769, 65536⟩, ⟨4303, 8192⟩), (⟨97433, 524288⟩, ⟨64763, 65536⟩, ⟨34469, 65536⟩), (⟨48941, 262144⟩, ⟨16189, 16384⟩, ⟨34513, 65536⟩), (⟨98331, 524288⟩, ⟨32375, 32768⟩, ⟨34557, 65536⟩), (⟨24695, 131072⟩, ⟨8093, 8192⟩, ⟨17301, 32768⟩), (⟨99229, 524288⟩, ⟨64737, 65536⟩, ⟨17323, 32768⟩), (⟨49839, 262144⟩, ⟨64731, 65536⟩, ⟨17345, 32768⟩), (⟨100127, 524288⟩, ⟨64725, 65536⟩, ⟨34733, 65536⟩), (⟨3143, 16384⟩, ⟨32359, 32768⟩, ⟨34777, 65536⟩), (⟨101025, 524288⟩, ⟨8089, 8192⟩, ⟨8705, 16384⟩), (⟨50737, 262144⟩, ⟨32353, 32768⟩, ⟨34863, 65536⟩), (⟨101923, 524288⟩, ⟨64699, 65536⟩, ⟨17453, 32768⟩), (⟨204295, 1048576⟩, ⟨64693, 65536⟩, ⟨2183, 4096⟩), (⟨25593, 131072⟩, ⟨64689, 65536⟩, ⟨34949, 65536⟩), (⟨102821, 524288⟩, ⟨32343, 32768⟩, ⟨2187, 4096⟩), (⟨206091, 1048576⟩, ⟨8085, 8192⟩, ⟨35013, 65536⟩), (⟨51635, 262144⟩, ⟨64677, 65536⟩, ⟨17517, 32768⟩), (⟨206989, 1048576⟩, ⟨64673, 65536⟩, ⟨35055, 65536⟩), (⟨103719, 524288⟩, ⟨32335, 32768⟩, ⟨35077, 65536⟩), (⟨207887, 1048576⟩, ⟨64667, 65536⟩, ⟨17549, 32768⟩), (⟨13021, 65536⟩, ⟨64663, 65536⟩, ⟨35119, 65536⟩), (⟨208785, 1048576⟩, ⟨16165, 16384⟩, ⟨8785, 16384⟩), (⟨104617, 524288⟩, ⟨64657, 65536⟩, ⟨35161, 65536⟩), (⟨209683, 1048576⟩, ⟨32327, 32768⟩, ⟨17591, 32768⟩), (⟨52533, 262144⟩, ⟨32325, 32768⟩, ⟨35203, 65536⟩), (⟨210581, 1048576⟩, ⟨64647, 65536⟩, ⟨35223, 65536⟩), (⟨105515, 524288⟩, ⟨16161, 16384⟩, ⟨8811, 16384⟩), (⟨211479, 1048576⟩, ⟨64641, 65536⟩, ⟨35265, 65536⟩), (⟨26491, 131072⟩, ⟨64637, 65536⟩, ⟨17643, 32768⟩), (⟨212377, 1048576⟩, ⟨32317, 32768⟩, ⟨35307, 65536⟩), (⟨106413, 524288⟩, ⟨64631, 65536⟩, ⟨35327, 65536⟩), (⟨213275, 1048576⟩, ⟨64627, 65536⟩, ⟨8837, 16384⟩), (⟨53431, 262144⟩, ⟨4039, 4096⟩, ⟨4421, 8192⟩), (⟨214173, 1048576⟩, ⟨64621, 65536⟩, ⟨35389, 65536⟩), (⟨107311, 524288⟩, ⟨64617, 65536⟩, ⟨17705, 32768⟩), (⟨215071, 1048576⟩, ⟨32307, 32768⟩, ⟨17715, 32768⟩), (⟨6735, 32768⟩, ⟨64611, 65536⟩, ⟨17725, 32768⟩), (⟨215969, 1048576⟩, ⟨64607, 65536⟩, ⟨35471, 65536⟩), (⟨108209, 524288⟩, ⟨16151, 16384⟩, ⟨35491, 65536⟩), (⟨216867, 1048576⟩, ⟨64601, 65536⟩, ⟨4439, 8192⟩), (⟨54329, 262144⟩, ⟨64597, 65536⟩, ⟨8883, 16384⟩), (⟨217765, 1048576⟩, ⟨32297, 32768⟩, ⟨1111, 2048⟩), (⟨109107, 524288⟩, ⟨64591, 65536⟩, ⟨8893, 16384⟩), (⟨218663, 1048576⟩, ⟨64587, 65536⟩, ⟨4449, 8192⟩), (⟨27389, 131072⟩, ⟨8073, 8192⟩, ⟨35613, 65536⟩), (⟨219561, 1048576⟩, ⟨16145, 16384⟩, ⟨35633, 65536⟩), (⟨110005, 524288⟩, ⟨64577, 65536⟩, ⟨35653, 65536⟩), (⟨220459, 1048576⟩, ⟨32287, 32768⟩, ⟨35673, 65536⟩), (⟨55227, 262144⟩, ⟨32285, 32768⟩, ⟨35693, 65536⟩), (⟨221357, 1048576⟩, ⟨64567, 65536⟩, ⟨35713, 65536⟩), (⟨110903, 524288⟩, ⟨64563, 65536⟩, ⟨35733, 65536⟩), (⟨222255, 1048576⟩, ⟨4035, 4096⟩, ⟨35753, 65536⟩), (⟨13919, 65536⟩, ⟨64557, 65536⟩, ⟨8943, 16384⟩), (⟨223153, 1048576⟩, ⟨64553, 65536⟩, ⟨2237, 4096⟩), (⟨111801, 524288⟩, ⟨32275, 32768⟩, ⟨8953, 16384⟩), (⟨224051, 1048576⟩, ⟨32273, 32768⟩, ⟨4479, 8192⟩), (⟨56125, 262144⟩, ⟨64543, 65536⟩, ⟨35851, 65536⟩), (⟨224949, 1048576⟩, ⟨16135, 16384⟩, ⟨35871, 65536⟩), (⟨112699, 524288⟩, ⟨8067, 8192⟩, ⟨35891, 65536⟩), (⟨225847, 1048576⟩, ⟨64533, 65536⟩, ⟨17955, 32768⟩), (⟨28287, 131072⟩, ⟨64529, 65536⟩, ⟨17965, 32768⟩), (⟨226745, 1048576⟩, ⟨32263, 32768⟩, ⟨35949, 65536⟩), (⟨113597, 524288⟩, ⟨32261, 32768⟩, ⟨35969, 65536⟩), (⟨227643, 1048576⟩, ⟨64519, 65536⟩, ⟨8997, 16384⟩), (⟨57023, 262144⟩, ⟨64515, 65536⟩, ⟨4501, 8192⟩), (⟨228541, 1048576⟩, ⟨63, 64⟩, ⟨36027, 65536⟩), (⟨114495, 524288⟩, ⟨64509, 65536⟩, ⟨36047, 65536⟩), (⟨229439, 1048576⟩, ⟨64505, 65536⟩, ⟨18033, 32768⟩), (⟨449, 2048⟩, ⟨32251, 32768⟩, ⟨36085, 65536⟩), (⟨230337, 1048576⟩, ⟨32249, 32768⟩, ⟨4513, 8192⟩), (⟨115393, 524288⟩, ⟨64495, 65536⟩, ⟨9031, 16384⟩), (⟨231235, 1048576⟩, ⟨64491, 65536⟩, ⟨36143, 65536⟩), (⟨57921, 262144⟩, ⟨8061, 8192⟩, ⟨18081, 32768⟩), (⟨232133, 1048576⟩, ⟨16121, 16384⟩, ⟨36181, 65536⟩), (⟨116291, 524288⟩, ⟨64481, 65536⟩, ⟨4525, 8192⟩), (⟨29185, 131072⟩, ⟨64477, 65536⟩, ⟨18119, 32768⟩), (⟨117189, 524288⟩, ⟨32235, 32768⟩, ⟨9069, 16384⟩), (⟨58819, 262144⟩, ⟨64463, 65536⟩, ⟨18157, 32768⟩), (⟨118087, 524288⟩, ⟨8057, 8192⟩, ⟨71, 128⟩), (⟨14817, 65536⟩, ⟨64449, 65536⟩, ⟨36389, 65536⟩), (⟨118985, 524288⟩, ⟨32221, 32768⟩, ⟨36427, 65536⟩), (⟨59717, 262144⟩, ⟨64435, 65536⟩, ⟨2279, 4096⟩), (⟨119883, 524288⟩, ⟨16107, 16384⟩, ⟨36501, 65536⟩), (⟨30083, 131072⟩, ⟨64421, 65536⟩, ⟨18269, 32768⟩), (⟨120781, 524288⟩, ⟨64413, 65536⟩, ⟨36575, 65536⟩), (⟨60615, 262144⟩, ⟨32203, 32768⟩, ⟨9153, 16384⟩), (⟨121679, 524288⟩, ⟨64399, 65536⟩, ⟨4581, 8192⟩), (⟨7633, 32768⟩, ⟨8049, 8192⟩, ⟨36685, 65536⟩), (⟨122577, 524288⟩, ⟨64385, 65536⟩, ⟨36721, 65536⟩), (⟨61513, 262144⟩, ⟨64377, 65536⟩, ⟨18379, 32768⟩), (⟨123475, 524288⟩, ⟨32185, 32768⟩, ⟨18397, 32768⟩), (⟨30981, 131072⟩, ⟨64363, 65536⟩, ⟨18415, 32768⟩), (⟨124373, 524288⟩, ⟨16089, 16384⟩, ⟨18433, 32768⟩), (⟨62411, 262144⟩, ⟨16087, 16384⟩, ⟨36901, 65536⟩), (⟨15715, 65536⟩, ⟨64341, 65536⟩, ⟨36973, 65536⟩), (⟨63309, 262144⟩, ⟨32163, 32768⟩, ⟨37043, 65536⟩), (⟨31879, 131072⟩, ⟨8039, 8192⟩, ⟨18557, 32768⟩), (⟨64207, 262144⟩, ⟨64297, 65536⟩, ⟨581, 1024⟩), (⟨4041, 16384⟩, ⟨32141, 32768⟩, ⟨37253, 65536⟩), (⟨65105, 262144⟩, ⟨64267, 65536⟩, ⟨18661, 32768⟩), (⟨32777, 131072⟩, ⟨16063, 16384⟩, ⟨18695, 32768⟩), (⟨66003, 262144⟩, ⟨64237, 65536⟩, ⟨37459, 65536⟩), (⟨16613, 65536⟩, ⟨32111, 32768⟩, ⟨18763, 32768⟩), (⟨33675, 131072⟩, ⟨64207, 65536⟩, ⟨9415, 16384⟩), (⟨8531, 32768⟩, ⟨4011, 4096⟩, ⟨1181, 2048⟩), (⟨34573, 131072⟩, ⟨32073, 32768⟩, ⟨37923, 65536⟩), (⟨17511, 65536⟩, ⟨64115, 65536⟩, ⟨9513, 16384⟩), (⟨35471, 131072⟩, ⟨64083, 65536⟩, ⟨9545, 16384⟩), (⟨2245, 8192⟩, ⟨16013, 16384⟩, ⟨19153, 32768⟩), (⟨18409, 65536⟩, ⟨16005, 16384⟩, ⟨38553, 65536⟩), (⟨9429, 32768⟩, ⟨15989, 16384⟩, ⟨38795, 65536⟩), (⟨19307, 65536⟩, ⟨63891, 65536⟩, ⟨4879, 8192⟩), (⟨4939, 16384⟩, ⟨63825, 65536⟩, ⟨39263, 65536⟩), (⟨20205, 65536⟩, ⟨63759, 65536⟩, ⟨39489, 65536⟩), (⟨10327, 32768⟩, ⟨63691, 65536⟩, ⟨19855, 32768⟩), (⟨1347, 4096⟩, ⟨63623, 65536⟩, ⟨40139, 65536⟩), (⟨11225, 32768⟩, ⟨63483, 65536⟩, ⟨20275, 32768⟩), (⟨5837, 16384⟩, ⟨15835, 16384⟩, ⟨2559, 4096⟩), (⟨3143, 8192⟩, ⟨31597, 32768⟩, ⟨41689, 65536⟩), (⟨6735, 16384⟩, ⟨62893, 65536⟩, ⟨42381, 65536⟩), (⟨449, 1024⟩, ⟨62579, 65536⟩, ⟨21513, 32768⟩)]
def cert14_b1_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 64⟩, ⟨449, 1024⟩, ⟨16421, 16384⟩, ⟨8739, 32768⟩), (⟨1, 32⟩, ⟨449, 1024⟩, ⟨32745, 32768⟩, ⟨21909, 65536⟩), (⟨1, 16⟩, ⟨449, 1024⟩, ⟨65433, 65536⟩, ⟨27331, 65536⟩), (⟨3, 32⟩, ⟨7, 16⟩, ⟨16261, 16384⟩, ⟨3873, 8192⟩), (⟨1, 8⟩, ⟨223, 512⟩, ⟨64661, 65536⟩, ⟨33781, 65536⟩), (⟨5, 32⟩, ⟨443, 1024⟩, ⟨64281, 65536⟩, ⟨18027, 32768⟩), (⟨3, 16⟩, ⟨55, 128⟩, ⟨31953, 32768⟩, ⟨18985, 32768⟩), (⟨7, 32⟩, ⟨109, 256⟩, ⟨63533, 65536⟩, ⟨39621, 65536⟩), (⟨1, 4⟩, ⟨27, 64⟩, ⟨31583, 32768⟩, ⟨41069, 65536⟩), (⟨9, 32⟩, ⟨107, 256⟩, ⟨31401, 32768⟩, ⟨10589, 16384⟩), (⟨5, 16⟩, ⟨423, 1024⟩, ⟨7805, 8192⟩, ⟨10877, 16384⟩), (⟨11, 32⟩, ⟨209, 512⟩, ⟨31041, 32768⟩, ⟨44551, 65536⟩), (⟨3, 8⟩, ⟨413, 1024⟩, ⟨61729, 65536⟩, ⟨45501, 65536⟩), (⟨13, 32⟩, ⟨51, 128⟩, ⟨15345, 16384⟩, ⟨23185, 32768⟩), (⟨7, 16⟩, ⟨201, 512⟩, ⟨61031, 65536⟩, ⟨47167, 65536⟩), (⟨15, 32⟩, ⟨397, 1024⟩, ⟨30345, 32768⟩, ⟨23953, 32768⟩), (⟨1, 2⟩, ⟨391, 1024⟩, ⟨30175, 32768⟩, ⟨48587, 65536⟩), (⟨17, 32⟩, ⟨385, 1024⟩, ⟨60013, 65536⟩, ⟨49221, 65536⟩), (⟨9, 16⟩, ⟨95, 256⟩, ⟨29843, 32768⟩, ⟨49815, 65536⟩), (⟨19, 32⟩, ⟨187, 512⟩, ⟨59359, 65536⟩, ⟨25183, 32768⟩), (⟨5, 8⟩, ⟨23, 64⟩, ⟨59035, 65536⟩, ⟨50883, 65536⟩), (⟨21, 32⟩, ⟨181, 512⟩, ⟨14679, 16384⟩, ⟨51367, 65536⟩), (⟨11, 16⟩, ⟨357, 1024⟩, ⟨29203, 32768⟩, ⟨25913, 32768⟩), (⟨23, 32⟩, ⟨351, 1024⟩, ⟨58095, 65536⟩, ⟨26127, 32768⟩), (⟨3, 4⟩, ⟨173, 512⟩, ⟨28897, 32768⟩, ⟨26331, 32768⟩), (⟨25, 32⟩, ⟨85, 256⟩, ⟨57491, 65536⟩, ⟨53043, 65536⟩), (⟨13, 16⟩, ⟨335, 1024⟩, ⟨28599, 32768⟩, ⟨53407, 65536⟩), (⟨27, 32⟩, ⟨165, 512⟩, ⟨56909, 65536⟩, ⟨6719, 8192⟩), (⟨7, 8⟩, ⟨81, 256⟩, ⟨28309, 32768⟩, ⟨27037, 32768⟩), (⟨29, 32⟩, ⟨319, 1024⟩, ⟨56337, 65536⟩, ⟨54385, 65536⟩), (⟨15, 16⟩, ⟨157, 512⟩, ⟨56059, 65536⟩, ⟨54679, 65536⟩), (⟨31, 32⟩, ⟨309, 1024⟩, ⟨55785, 65536⟩, ⟨54959, 65536⟩), (⟨1, 1⟩, ⟨305, 1024⟩, ⟨55521, 65536⟩, ⟨27615, 32768⟩)]

theorem cert14_b1_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 307 500).toRat : ℝ) t ≤ (cert14_b1_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 307 500).toRat : ℝ) = (307 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert14_b1_Gp.toRat : ℝ) = (1179 / 500 : ℝ) := by norm_num [cert14_b1_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (1179 / 500 : ℝ) - gPoly (307 / 500 : ℝ) t =
      (4937 / 614000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (1123 / 614000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (294351 / 4912000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (1477843 / 9824000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (13148997 / 157184000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (4937 / 614000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (1123 / 614000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (294351 / 4912000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (1477843 / 9824000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (13148997 / 157184000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (1179 / 500 : ℝ) - gPoly (307 / 500 : ℝ) t =
      (13148997 / 157184000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (2178867 / 2456000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (242109 / 76750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (154203 / 38375 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (247953 / 153500 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (13148997 / 157184000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (2178867 / 2456000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (242109 / 76750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (154203 / 38375 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (247953 / 153500 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert14_b1_hpair4_chk : checkHpair4QP (QPair.mkQ 307 500) (QPair.mkQ 547 500) cert14_b1_Gp cert14_b1_ymax cert14_b1_pair1 cert14_b1_non1 = true := by decide
theorem cert14_b1_valid : ∀ j < 13, (cert14_b1_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert14_b1_Bp (by decide) j
theorem cert14_b1_dual_chk : checkDualV2QP 14 (cOfBpQP cert14_b1_Bp) = true := by decide
theorem cert14_b1_B0 : (cert14_b1_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 14 1 :=
  toRat_le_flagB_of_leB (by omega) (cert14_b1_valid 0 (by omega)) (by decide)
theorem cert14_b1_Blast : (cert14_b1_Bp.getD 12 (QPair.ofNat 0)).toRat ≤ flagB 14 13 :=
  toRat_le_flagB_of_leB (by omega) (cert14_b1_valid 12 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_1 : checkL4StepQP 14 1 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_2 : checkL4StepQP 14 2 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_3 : checkL4StepQP 14 3 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_4 : checkL4StepQP 14 4 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_5 : checkL4StepQP 14 5 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_6 : checkL4StepQP 14 6 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_7 : checkL4StepQP 14 7 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_8 : checkL4StepQP 14 8 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_9 : checkL4StepQP 14 9 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_10 : checkL4StepQP 14 10 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_11 : checkL4StepQP 14 11 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert14_b1_step_12 : checkL4StepQP 14 12 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD 12 []) = true := by decide
theorem cert14_b1_steps : ∀ r : Fin 13, 1 ≤ r.1 → checkL4StepQP 14 r.1 (fun j => cert14_b1_Bp.getD j (QPair.ofNat 0)) (cert14_b1_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 547 500) (cert14_b1_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert14_b1_step_1
  | 2 => exact cert14_b1_step_2
  | 3 => exact cert14_b1_step_3
  | 4 => exact cert14_b1_step_4
  | 5 => exact cert14_b1_step_5
  | 6 => exact cert14_b1_step_6
  | 7 => exact cert14_b1_step_7
  | 8 => exact cert14_b1_step_8
  | 9 => exact cert14_b1_step_9
  | 10 => exact cert14_b1_step_10
  | 11 => exact cert14_b1_step_11
  | 12 => exact cert14_b1_step_12
  | _ + 13 => omega

theorem cert14_b1_pack (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 14} (hall_max : ∀ j : Fin 14, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 14, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (307 / 500 : ℝ)) :
    (∏ i : Fin 14, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 14, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 14 cert14_b1_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 307 500).toRat : ℝ) = (307 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 547 500) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert14_b1_valid cert14_b1_dual_chk cert14_b1_B0 cert14_b1_Blast cert14_b1_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert14_b1_hpair4_chk cert14_b1_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

/-! #### Unconditional `L₄` Bound, Threshold & Assembler for `k = 15` (`n = 14`, `log B = 411.05`) -/

def effPow14 : ℚ :=
  ((2 * (301 / 500 : ℚ)) ^ 14 * (1135 : ℚ) ^ 11 * (12402669 : ℚ)) * (flagKL4 14 cert14_b1_Bp) ^ 14

def effPow14QP : QPair :=
  QPair.reduce (QPair.mul
    (QPair.reduce (QPair.mul (QPair.reduce (QPair.mul
      (QPair.powNat (QPair.mkQ 301 250) 14) (QPair.powNat (QPair.ofNat 1135) 11))) (QPair.ofNat 12402669)))
    (QPair.powNat (flagKL4QP 14 cert14_b1_Bp) 14))

theorem effPow14QP_valid : effPow14QP.valid := by
  unfold effPow14QP
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 301 250).valid) 14) (QPair.powNat_valid (QPair.ofNat_valid 1135) 11)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 12402669)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 14) (by omega) cert14_b1_valid) 14)
  exact QPair.reduce_valid hv3

theorem toRat_effPow14QP : effPow14QP.toRat = effPow14 := by
  unfold effPow14QP effPow14
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 301 250).valid) 14) (QPair.powNat_valid (QPair.ofNat_valid 1135) 11)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 12402669)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 14) (by omega) cert14_b1_valid) 14)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 14) (by omega) cert14_b1_valid]; norm_num

theorem effPow14_nonneg : 0 ≤ effPow14 := by
  unfold effPow14
  have hk := le_of_lt (flagKL4_pos_of_check cert14_b1_valid cert14_b1_dual_chk)
  positivity

theorem effPow14_le_b0 : effPow14 ≤ ((961 : ℚ) * flagKL4 14 cert14_b0_Bp) ^ 14 := by
  refine le_of_qpair_le effPow14QP_valid (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 961) (flagKL4QP_valid (n := 14) (by omega) cert14_b0_valid))) 14) toRat_effPow14QP ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 961) (flagKL4QP_valid (n := 14) (by omega) cert14_b0_valid)), QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKL4QP (n := 14) (by omega) cert14_b0_valid]; norm_num

theorem effPow14_le_dc : effPow14 ≤ ((2 * (307 / 500 : ℚ)) ^ 14 * (1135 : ℚ) ^ 11 * (12402669 : ℚ)) * (flagKDual 14) ^ 14 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 307 250).valid) 14) (QPair.powNat_valid (QPair.ofNat_valid 1135) 11)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 12402669)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKDualQP_valid (n := 14) (by omega)) 14)
  refine le_of_qpair_le effPow14QP_valid (QPair.reduce_valid hv3) toRat_effPow14QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKDualQP (n := 14) (by omega)]; norm_num

/-- **UNCONDITIONAL `L₄ + 2D-Voronoi + DualCap` Speed-Product Bound for `k = 15` (`n = 14`):**
`log B = 411.05` (`−2.30` nats over Euclidean `413.35`), proved across all `v : Fin 14 → ℕ`
via the 3-bucket `S`-split using strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem ellipsoid_speed_product_bound_fourteen_l4
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPow14 < 1 := by
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, _hall_mid, hC1⟩ :=
    counterexample_interval_cut (by omega) hv_pos hce
  set S : ℝ := ∑ k : Fin 14, shapeW ((v k : ℝ) / (v i₁ : ℝ))
  by_cases h0 : S ≤ (301 / 500 : ℝ)
  · have hwf := cert14_b0_pack hprev hv_pos hprim hce hall_max h0
    have hbd := ellipsoid_bound_of_fixed_H0 (n := 14) (K := 8) (p₁ := 97) (p₂ := 4) (pm := 1)
      (Cm := 17489277510041964508320) (Cp := 311435653638956381476654015410674192105462334221693) (H₀ := 961)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (flagKL4_pos_of_check cert14_b0_valid cert14_b0_dual_chk)
      hmid_fourteen hpair_fourteen (by norm_num) hv_pos h12 h1n h2n hall_max hC1 hwf
    exact bound_mono_const effPow14_le_b0 hbd
  ·
    by_cases h1 : S ≤ (307 / 500 : ℝ)
    · have hwf := cert14_b1_pack hprev hv_pos hprim hce hall_max h1
      have hS_ge : ((301 / 500 : ℚ) : ℝ) ≤ S := by push_cast; linarith
      exact ellipsoid_bound_of_S_ge (n := 14) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (flagKL4_pos_of_check cert14_b1_valid cert14_b1_dual_chk)
        hmid_k1_fourteen hpair_k1_fourteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
    ·
      have hwf := weighted_flag_bound_dual_v2_six_to_twentyone (n := 14) (by omega) (by omega)
        hprev hv_pos hprim hce (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
      have hS_ge : ((307 / 500 : ℚ) : ℝ) ≤ S := by push_cast; linarith
      have hbd := ellipsoid_bound_of_S_ge (n := 14) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone 14 (by omega) (by omega)))
        hmid_k1_fourteen hpair_k1_fourteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
      exact bound_mono_const effPow14_le_dc hbd


theorem extSieveLcm_primesFourteen_pure :
    extSieveLcm 14 primesFourteen = modulusFourteen := by
  unfold extSieveLcm primesFourteen modulusFourteen
  rw [baseLcm_fourteen]
  decide

theorem flag_l4_threshold_fourteen :
    1 ≤ ((extSieveLcm 14 primesFourteen : ℚ) ^ 2) * effPow14 := by
  rw [extSieveLcm_primesFourteen_pure]
  exact threshold_of_qpair effPow14QP_valid toRat_effPow14QP (by decide)

theorem posInt_fourteen_l4_of_primeDivs
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesFourteen, ∀ v : Fin 14 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / ((14 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 14) (C := effPow14) (by omega) effPow14_nonneg
    primesFourteen hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_fourteen_l4 hprev hv_pos hprim hce)
    flag_l4_threshold_fourteen

/-! #### `cert15_b0` (`n = 15`, `S ≤ 151/250`, `M₄ = 543/500`, `Gp = 469/200`, gain `+2.8051` nats) -/
def cert15_b0_Bp : List QPair := [⟨1, 14400⟩, ⟨1, 3136⟩, ⟨9, 10816⟩, ⟨1, 576⟩, ⟨25, 7744⟩, ⟨9, 1600⟩, ⟨311, 32768⟩, ⟨1037, 65536⟩, ⟨1721, 65536⟩, ⟨2899, 65536⟩, ⟨2517, 32768⟩, ⟨9229, 65536⟩, ⟨169, 576⟩, ⟨49, 64⟩]
def cert15_b0_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨365, 524288⟩, [(⟨755, 1048576⟩, ⟨15, 4⟩, false)]), (⟨951, 1048576⟩, [(⟨951, 1048576⟩, ⟨73, 20⟩, false), (⟨61, 65536⟩, ⟨73, 20⟩, true)]), (⟨293, 262144⟩, [(⟨1197, 1048576⟩, ⟨73, 20⟩, false)]), (⟨697, 524288⟩, [(⟨251, 262144⟩, ⟨37, 10⟩, false), (⟨1199, 1048576⟩, ⟨77, 20⟩, false), (⟨81, 65536⟩, ⟨37, 10⟩, false), (⟨697, 524288⟩, ⟨37, 10⟩, false), (⟨1419, 1048576⟩, ⟨73, 20⟩, true)]), (⟨101, 65536⟩, [(⟨1107, 1048576⟩, ⟨15, 4⟩, false), (⟨101, 65536⟩, ⟨37, 10⟩, false), (⟨1641, 1048576⟩, ⟨15, 4⟩, true)]), (⟨1727, 1048576⟩, [(⟨579, 524288⟩, ⟨39, 10⟩, false), (⟨1727, 1048576⟩, ⟨15, 4⟩, false), (⟨219, 131072⟩, ⟨77, 20⟩, false)]), (⟨919, 524288⟩, [(⟨605, 524288⟩, ⟨77, 20⟩, false), (⟨381, 262144⟩, ⟨39, 10⟩, false), (⟨1681, 1048576⟩, ⟨39, 10⟩, false), (⟨55, 32768⟩, ⟨77, 20⟩, false), (⟨919, 524288⟩, ⟨77, 20⟩, false), (⟨1863, 1048576⟩, ⟨77, 20⟩, false)]), (⟨2281, 1048576⟩, [(⟨983, 1048576⟩, ⟨79, 20⟩, false), (⟨177, 131072⟩, ⟨77, 20⟩, false), (⟨51, 32768⟩, ⟨79, 20⟩, false), (⟨231, 131072⟩, ⟨15, 4⟩, false), (⟨2281, 1048576⟩, ⟨39, 10⟩, false), (⟨1153, 524288⟩, ⟨4, 1⟩, false)]), (⟨681, 262144⟩, [(⟨1621, 1048576⟩, ⟨15, 4⟩, false), (⟨543, 262144⟩, ⟨39, 10⟩, false), (⟨153, 65536⟩, ⟨39, 10⟩, false), (⟨681, 262144⟩, ⟨15, 4⟩, false), (⟨2749, 1048576⟩, ⟨39, 10⟩, false)]), (⟨99, 32768⟩, [(⟨289, 262144⟩, ⟨39, 10⟩, false), (⟨1827, 1048576⟩, ⟨77, 20⟩, false), (⟨1249, 524288⟩, ⟨15, 4⟩, false), (⟨99, 32768⟩, ⟨37, 10⟩, false), (⟨3193, 1048576⟩, ⟨23, 5⟩, true)]), (⟨1695, 524288⟩, [(⟨75, 65536⟩, ⟨81, 20⟩, false), (⟨965, 524288⟩, ⟨81, 20⟩, false), (⟨665, 262144⟩, ⟨39, 10⟩, false), (⟨1695, 524288⟩, ⟨79, 20⟩, false), (⟨3399, 1048576⟩, ⟨29, 5⟩, true)]), (⟨3611, 1048576⟩, [(⟨227, 131072⟩, ⟨15, 4⟩, false), (⟨39, 16384⟩, ⟨4, 1⟩, false), (⟨3177, 1048576⟩, ⟨81, 20⟩, false)]), (⟨2027, 524288⟩, [(⟨845, 524288⟩, ⟨77, 20⟩, false), (⟨2323, 1048576⟩, ⟨81, 20⟩, false), (⟨739, 262144⟩, ⟨83, 20⟩, false)])],
  [(⟨681, 524288⟩, [(⟨533, 524288⟩, ⟨15, 4⟩, false), (⟨681, 524288⟩, ⟨73, 20⟩, false), (⟨1487, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1739, 1048576⟩, [(⟨623, 524288⟩, ⟨15, 4⟩, false), (⟨1739, 1048576⟩, ⟨18, 5⟩, false), (⟨233, 131072⟩, ⟨15, 4⟩, true)]), (⟨241, 131072⟩, [(⟨1335, 1048576⟩, ⟨77, 20⟩, false), (⟨241, 131072⟩, ⟨15, 4⟩, false), (⟨2053, 1048576⟩, ⟨15, 4⟩, true)]), (⟨529, 262144⟩, [(⟨89, 65536⟩, ⟨39, 10⟩, false), (⟨529, 262144⟩, ⟨73, 20⟩, false), (⟨2241, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2493, 1048576⟩, [(⟨1603, 1048576⟩, ⟨73, 20⟩, false), (⟨1, 512⟩, ⟨15, 4⟩, false), (⟨2493, 1048576⟩, ⟨37, 10⟩, false), (⟨1309, 524288⟩, ⟨15, 4⟩, true)]), (⟨1341, 524288⟩, [(⟨423, 262144⟩, ⟨15, 4⟩, false), (⟨1341, 524288⟩, ⟨15, 4⟩, false), (⟨2807, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1435, 524288⟩, [(⟨891, 524288⟩, ⟨15, 4⟩, false), (⟨1435, 524288⟩, ⟨37, 10⟩, false), (⟨2995, 1048576⟩, ⟨15, 4⟩, false)]), (⟨453, 131072⟩, [(⟨699, 524288⟩, ⟨79, 20⟩, false), (⟨535, 262144⟩, ⟨15, 4⟩, false), (⟨1441, 524288⟩, ⟨15, 4⟩, false), (⟨453, 131072⟩, ⟨77, 20⟩, false), (⟨3749, 1048576⟩, ⟨4, 1⟩, false)]), (⟨2189, 524288⟩, [(⟨2497, 1048576⟩, ⟨37, 10⟩, false), (⟨1719, 524288⟩, ⟨39, 10⟩, false), (⟨977, 262144⟩, ⟨39, 10⟩, false), (⟨2189, 524288⟩, ⟨15, 4⟩, false), (⟨4503, 1048576⟩, ⟨39, 10⟩, false)]), (⟨1283, 262144⟩, [(⟨429, 262144⟩, ⟨81, 20⟩, false), (⟨1427, 524288⟩, ⟨15, 4⟩, false), (⟨3993, 1048576⟩, ⟨77, 20⟩, false), (⟨1283, 262144⟩, ⟨37, 10⟩, false), (⟨5257, 1048576⟩, ⟨23, 5⟩, true)]), (⟨5509, 1048576⟩, [(⟨449, 262144⟩, ⟨4, 1⟩, false), (⟨1517, 524288⟩, ⟨81, 20⟩, false), (⟨267, 65536⟩, ⟨39, 10⟩, false), (⟨5509, 1048576⟩, ⟨79, 20⟩, false), (⟨2781, 524288⟩, ⟨117, 20⟩, true)]), (⟨2943, 524288⟩, [(⟨425, 262144⟩, ⟨21, 5⟩, false), (⟨1431, 524288⟩, ⟨83, 20⟩, false), (⟨503, 131072⟩, ⟨4, 1⟩, false), (⟨5185, 1048576⟩, ⟨81, 20⟩, false)]), (⟨415, 65536⟩, [(⟨665, 262144⟩, ⟨15, 4⟩, false), (⟨1867, 524288⟩, ⟨83, 20⟩, false), (⟨601, 131072⟩, ⟨83, 20⟩, false)])],
  [(⟨251, 131072⟩, [(⟨367, 262144⟩, ⟨73, 20⟩, false), (⟨869, 524288⟩, ⟨15, 4⟩, false), (⟨251, 131072⟩, ⟨18, 5⟩, false), (⟨285, 131072⟩, ⟨73, 20⟩, true)]), (⟨1323, 524288⟩, [(⟨111, 65536⟩, ⟨77, 20⟩, false), (⟨2211, 1048576⟩, ⟨15, 4⟩, false), (⟨1323, 524288⟩, ⟨18, 5⟩, false), (⟨1459, 524288⟩, ⟨37, 10⟩, true)]), (⟨3285, 1048576⟩, [(⟨521, 262144⟩, ⟨15, 4⟩, false), (⟨3285, 1048576⟩, ⟨37, 10⟩, false), (⟨3421, 1048576⟩, ⟨37, 10⟩, true), (⟨3557, 1048576⟩, ⟨73, 20⟩, true)]), (⟨981, 262144⟩, [(⟨2391, 1048576⟩, ⟨77, 20⟩, false), (⟨1579, 524288⟩, ⟨77, 20⟩, false), (⟨981, 262144⟩, ⟨37, 10⟩, false), (⟨1049, 262144⟩, ⟨37, 10⟩, true)]), (⟨2281, 524288⟩, [(⟨1349, 524288⟩, ⟨37, 10⟩, false), (⟨2281, 524288⟩, ⟨37, 10⟩, false), (⟨2417, 524288⟩, ⟨15, 4⟩, false)]), (⟨2919, 524288⟩, [(⟨207, 65536⟩, ⟨15, 4⟩, false), (⟨4575, 1048576⟩, ⟨77, 20⟩, false), (⟨2919, 524288⟩, ⟨77, 20⟩, false), (⟨3055, 524288⟩, ⟨4, 1⟩, false)]), (⟨3557, 524288⟩, [(⟨3927, 1048576⟩, ⟨73, 20⟩, false), (⟨345, 65536⟩, ⟨39, 10⟩, false), (⟨6317, 1048576⟩, ⟨79, 20⟩, false), (⟨3557, 524288⟩, ⟨15, 4⟩, false), (⟨3693, 524288⟩, ⟨39, 10⟩, false)]), (⟨8391, 1048576⟩, [(⟨2271, 524288⟩, ⟨37, 10⟩, false), (⟨3233, 524288⟩, ⟨39, 10⟩, false), (⟨8391, 1048576⟩, ⟨37, 10⟩, false), (⟨8663, 1048576⟩, ⟨91, 20⟩, true)]), (⟨4515, 524288⟩, [(⟨345, 131072⟩, ⟨21, 5⟩, false), (⟨2425, 524288⟩, ⟨4, 1⟩, false), (⟨1735, 262144⟩, ⟨39, 10⟩, false), (⟨4515, 524288⟩, ⟨79, 20⟩, false), (⟨9193, 1048576⟩, ⟨117, 20⟩, true)]), (⟨2417, 262144⟩, [(⟨575, 131072⟩, ⟨37, 10⟩, false), (⟨6577, 1048576⟩, ⟨4, 1⟩, false), (⟨4277, 524288⟩, ⟨81, 20⟩, false)]), (⟨171, 16384⟩, [(⟨2133, 524288⟩, ⟨77, 20⟩, false), (⟨6091, 1048576⟩, ⟨83, 20⟩, false), (⟨1979, 262144⟩, ⟨83, 20⟩, false)])],
  [(⟨787, 262144⟩, [(⟨787, 262144⟩, ⟨18, 5⟩, false), (⟨459, 131072⟩, ⟨18, 5⟩, true)]), (⟨2695, 524288⟩, [(⟨1619, 524288⟩, ⟨18, 5⟩, false), (⟨2157, 524288⟩, ⟨73, 20⟩, false), (⟨2695, 524288⟩, ⟨73, 20⟩, false), (⟨1413, 262144⟩, ⟨37, 10⟩, true), (⟨2957, 524288⟩, ⟨73, 20⟩, true)]), (⟨407, 65536⟩, [(⟨473, 131072⟩, ⟨15, 4⟩, false), (⟨1287, 262144⟩, ⟨77, 20⟩, false), (⟨407, 65536⟩, ⟨73, 20⟩, false), (⟨1759, 262144⟩, ⟨37, 10⟩, true)]), (⟨7633, 1048576⟩, [(⟨541, 131072⟩, ⟨73, 20⟩, false), (⟨7633, 1048576⟩, ⟨37, 10⟩, false), (⟨8157, 1048576⟩, ⟨15, 4⟩, false)]), (⟨2469, 262144⟩, [(⟨1355, 262144⟩, ⟨15, 4⟩, false), (⟨239, 32768⟩, ⟨77, 20⟩, false), (⟨2469, 262144⟩, ⟨77, 20⟩, false), (⟨325, 32768⟩, ⟨4, 1⟩, false)]), (⟨12119, 1048576⟩, [(⟨6511, 1048576⟩, ⟨73, 20⟩, false), (⟨9315, 1048576⟩, ⟨39, 10⟩, false), (⟨10717, 1048576⟩, ⟨79, 20⟩, false), (⟨12119, 1048576⟩, ⟨15, 4⟩, false), (⟨12643, 1048576⟩, ⟨77, 20⟩, false)]), (⟨7181, 524288⟩, [(⟨3801, 524288⟩, ⟨37, 10⟩, false), (⟨5491, 524288⟩, ⟨77, 20⟩, false), (⟨7181, 524288⟩, ⟨37, 10⟩, false), (⟨7443, 524288⟩, ⟨93, 20⟩, true)]), (⟨14923, 1048576⟩, [(⟨4351, 1048576⟩, ⟨17, 4⟩, false), (⟨7875, 1048576⟩, ⟨4, 1⟩, false), (⟨11399, 1048576⟩, ⟨39, 10⟩, false), (⟨14923, 1048576⟩, ⟨79, 20⟩, false), (⟨7715, 524288⟩, ⟨29, 5⟩, true)]), (⟨3871, 262144⟩, [(⟨2163, 524288⟩, ⟨43, 10⟩, false), (⟨245, 32768⟩, ⟨81, 20⟩, false), (⟨5677, 524288⟩, ⟨79, 20⟩, false), (⟨14869, 1048576⟩, ⟨4, 1⟩, false)]), (⟨16605, 1048576⟩, [(⟨7545, 1048576⟩, ⟨15, 4⟩, false), (⟨5463, 524288⟩, ⟨4, 1⟩, false), (⟨3577, 262144⟩, ⟨81, 20⟩, false)]), (⟨589, 32768⟩, [(⟨3483, 524288⟩, ⟨39, 10⟩, false), (⟨2519, 262144⟩, ⟨83, 20⟩, false), (⟨13187, 1048576⟩, ⟨83, 20⟩, false)])],
  [(⟨2645, 524288⟩, [(⟨2645, 524288⟩, ⟨18, 5⟩, false), (⟨3019, 524288⟩, ⟨18, 5⟩, true)]), (⟨4707, 524288⟩, [(⟨2701, 524288⟩, ⟨37, 10⟩, false), (⟨463, 65536⟩, ⟨37, 10⟩, false), (⟨4707, 524288⟩, ⟨37, 10⟩, false), (⟨5081, 524288⟩, ⟨73, 20⟩, true)]), (⟨2869, 262144⟩, [(⟨1603, 262144⟩, ⟨15, 4⟩, false), (⟨559, 65536⟩, ⟨77, 20⟩, false), (⟨2869, 262144⟩, ⟨37, 10⟩, false), (⟨191, 16384⟩, ⟨15, 4⟩, true)]), (⟨6769, 524288⟩, [(⟨7423, 1048576⟩, ⟨37, 10⟩, false), (⟨6769, 524288⟩, ⟨37, 10⟩, false), (⟨7143, 524288⟩, ⟨15, 4⟩, false)]), (⟨8831, 524288⟩, [(⟨2361, 262144⟩, ⟨15, 4⟩, false), (⟨13553, 1048576⟩, ⟨77, 20⟩, false), (⟨8831, 524288⟩, ⟨39, 10⟩, false), (⟨9205, 524288⟩, ⟨4, 1⟩, false)]), (⟨10893, 524288⟩, [(⟨11465, 1048576⟩, ⟨73, 20⟩, false), (⟨8313, 524288⟩, ⟨39, 10⟩, false), (⟨9603, 524288⟩, ⟨39, 10⟩, false), (⟨10893, 524288⟩, ⟨15, 4⟩, false), (⟨11267, 524288⟩, ⟨77, 20⟩, false)]), (⟨25911, 1048576⟩, [(⟨6743, 524288⟩, ⟨73, 20⟩, false), (⟨9849, 524288⟩, ⟨15, 4⟩, false), (⟨5701, 262144⟩, ⟨39, 10⟩, false), (⟨25911, 1048576⟩, ⟨39, 10⟩, false), (⟨26659, 1048576⟩, ⟨97, 20⟩, true)]), (⟨13471, 524288⟩, [(⟨1879, 262144⟩, ⟨43, 10⟩, false), (⟨1749, 131072⟩, ⟨81, 20⟩, false), (⟨20467, 1048576⟩, ⟨39, 10⟩, false), (⟨13471, 524288⟩, ⟨79, 20⟩, false), (⟨27097, 1048576⟩, ⟨119, 20⟩, true)]), (⟨13987, 524288⟩, [(⟨13543, 1048576⟩, ⟨37, 10⟩, false), (⟨4951, 262144⟩, ⟨79, 20⟩, false), (⟨13033, 524288⟩, ⟨4, 1⟩, false)]), (⟨7509, 262144⟩, [(⟨6503, 524288⟩, ⟨15, 4⟩, false), (⟨4755, 262144⟩, ⟨4, 1⟩, false), (⟨12517, 524288⟩, ⟨4, 1⟩, false)]), (⟨2135, 65536⟩, [(⟨11947, 1048576⟩, ⟨79, 20⟩, false), (⟨4365, 262144⟩, ⟨21, 5⟩, false), (⟨5743, 262144⟩, ⟨83, 20⟩, false)])],
  [(⟨2449, 262144⟩, [(⟨9921, 1048576⟩, ⟨73, 20⟩, false)]), (⟨8993, 524288⟩, [(⟨1243, 131072⟩, ⟨15, 4⟩, false), (⟨8993, 524288⟩, ⟨73, 20⟩, false), (⟨18111, 1048576⟩, ⟨77, 20⟩, true)]), (⟨26175, 1048576⟩, [(⟨6989, 524288⟩, ⟨37, 10⟩, false), (⟨26175, 1048576⟩, ⟨37, 10⟩, false), (⟨6575, 262144⟩, ⟨77, 20⟩, false)]), (⟨8591, 262144⟩, [(⟨18013, 1048576⟩, ⟨77, 20⟩, false), (⟨6547, 262144⟩, ⟨77, 20⟩, false), (⟨8591, 262144⟩, ⟨79, 20⟩, false), (⟨34489, 1048576⟩, ⟨81, 20⟩, false)]), (⟨42553, 1048576⟩, [(⟨22047, 1048576⟩, ⟨15, 4⟩, false), (⟨8075, 262144⟩, ⟨4, 1⟩, false), (⟨18713, 524288⟩, ⟨39, 10⟩, false), (⟨42553, 1048576⟩, ⟨15, 4⟩, false), (⟨21339, 524288⟩, ⟨39, 10⟩, false)]), (⟨5831, 131072⟩, [(⟨47, 2048⟩, ⟨77, 20⟩, false), (⟨8839, 262144⟩, ⟨79, 20⟩, false), (⟨5831, 131072⟩, ⟨15, 4⟩, false), (⟨46773, 1048576⟩, ⟨97, 20⟩, true)]), (⟨25371, 524288⟩, [(⟨1719, 131072⟩, ⟨87, 20⟩, false), (⟨13041, 524288⟩, ⟨81, 20⟩, false), (⟨9603, 262144⟩, ⟨39, 10⟩, false), (⟨25371, 524288⟩, ⟨39, 10⟩, false), (⟨50867, 1048576⟩, ⟨119, 20⟩, true)]), (⟨25883, 524288⟩, [(⟨6493, 262144⟩, ⟨15, 4⟩, false), (⟨38255, 1048576⟩, ⟨79, 20⟩, false), (⟨25269, 524288⟩, ⟨79, 20⟩, false)]), (⟨52789, 1048576⟩, [(⟨6363, 262144⟩, ⟨15, 4⟩, false), (⟨37483, 1048576⟩, ⟨4, 1⟩, false), (⟨24757, 524288⟩, ⟨79, 20⟩, false)]), (⟨13709, 262144⟩, [(⟨12463, 524288⟩, ⟨15, 4⟩, false), (⟨9177, 262144⟩, ⟨81, 20⟩, false), (⟨48491, 1048576⟩, ⟨4, 1⟩, false)]), (⟨58931, 1048576⟩, [(⟨373, 16384⟩, ⟨39, 10⟩, false), (⟨17579, 524288⟩, ⟨83, 20⟩, false), (⟨11611, 262144⟩, ⟨4, 1⟩, false)]), (⟨4195, 65536⟩, [(⟨10883, 524288⟩, ⟨81, 20⟩, false), (⟨42349, 1048576⟩, ⟨39, 10⟩, false)])],
  [],
  [],
]
def cert15_b0_ymax : QPair := ⟨213, 512⟩
def cert15_b0_Gp : QPair := ⟨469, 200⟩
def cert15_b0_pair1 : List (QPair × QPair × QPair) := [(⟨213, 4096⟩, ⟨1, 1⟩, ⟨5829, 16384⟩), (⟨639, 8192⟩, ⟨65461, 65536⟩, ⟨13237, 32768⟩), (⟨1491, 16384⟩, ⟨32687, 32768⟩, ⟨27759, 65536⟩), (⟨213, 2048⟩, ⟨8165, 8192⟩, ⟨7227, 16384⟩), (⟨1917, 16384⟩, ⟨65259, 65536⟩, ⟨7487, 16384⟩), (⟨4047, 32768⟩, ⟨65193, 65536⟩, ⟨15217, 32768⟩), (⟨1065, 8192⟩, ⟨65157, 65536⟩, ⟨30899, 65536⟩), (⟨4473, 32768⟩, ⟨2035, 2048⟩, ⟨15673, 32768⟩), (⟨2343, 16384⟩, ⟨32541, 32768⟩, ⟨993, 2048⟩), (⟨9585, 65536⟩, ⟨65043, 65536⟩, ⟨1999, 4096⟩), (⟨4899, 32768⟩, ⟨65023, 65536⟩, ⟨32189, 65536⟩), (⟨10011, 65536⟩, ⟨32501, 32768⟩, ⟨16195, 32768⟩), (⟨639, 4096⟩, ⟨64981, 65536⟩, ⟨8147, 16384⟩), (⟨20661, 131072⟩, ⟨1015, 1024⟩, ⟨32685, 65536⟩), (⟨10437, 65536⟩, ⟨64949, 65536⟩, ⟨16391, 32768⟩), (⟨21087, 131072⟩, ⟨64939, 65536⟩, ⟨32877, 65536⟩), (⟨5325, 32768⟩, ⟨2029, 2048⟩, ⟨8243, 16384⟩), (⟨21513, 131072⟩, ⟨64917, 65536⟩, ⟨16533, 32768⟩), (⟨10863, 65536⟩, ⟨32453, 32768⟩, ⟨4145, 8192⟩), (⟨21939, 131072⟩, ⟨64895, 65536⟩, ⟨8313, 16384⟩), (⟨2769, 16384⟩, ⟨16221, 16384⟩, ⟨521, 1024⟩), (⟨44517, 262144⟩, ⟨64873, 65536⟩, ⟨16695, 32768⟩), (⟨22365, 131072⟩, ⟨64867, 65536⟩, ⟨33435, 65536⟩), (⟨44943, 262144⟩, ⟨64861, 65536⟩, ⟨4185, 8192⟩), (⟨11289, 65536⟩, ⟨8107, 8192⟩, ⟨16763, 32768⟩), (⟨45369, 262144⟩, ⟨32425, 32768⟩, ⟨16785, 32768⟩), (⟨22791, 131072⟩, ⟨16211, 16384⟩, ⟨33615, 65536⟩), (⟨45795, 262144⟩, ⟨64839, 65536⟩, ⟨8415, 16384⟩), (⟨5751, 32768⟩, ⟨64833, 65536⟩, ⟨4213, 8192⟩), (⟨46221, 262144⟩, ⟨64827, 65536⟩, ⟨8437, 16384⟩), (⟨23217, 131072⟩, ⟨64821, 65536⟩, ⟨33, 64⟩), (⟨46647, 262144⟩, ⟨4051, 4096⟩, ⟨8459, 16384⟩), (⟨11715, 65536⟩, ⟨32405, 32768⟩, ⟨4235, 8192⟩), (⟨47073, 262144⟩, ⟨16201, 16384⟩, ⟨33923, 65536⟩), (⟨23643, 131072⟩, ⟨32399, 32768⟩, ⟨16983, 32768⟩), (⟨47499, 262144⟩, ⟨8099, 8192⟩, ⟨34009, 65536⟩), (⟨95211, 524288⟩, ⟨32393, 32768⟩, ⟨34031, 65536⟩), (⟨1491, 8192⟩, ⟨64783, 65536⟩, ⟨8513, 16384⟩), (⟨95637, 524288⟩, ⟨16195, 16384⟩, ⟨17037, 32768⟩), (⟨47925, 262144⟩, ⟨64777, 65536⟩, ⟨34095, 65536⟩), (⟨96063, 524288⟩, ⟨64775, 65536⟩, ⟨8529, 16384⟩), (⟨24069, 131072⟩, ⟨16193, 16384⟩, ⟨17069, 32768⟩), (⟨96489, 524288⟩, ⟨64769, 65536⟩, ⟨34159, 65536⟩), (⟨48351, 262144⟩, ⟨32383, 32768⟩, ⟨8545, 16384⟩), (⟨96915, 524288⟩, ⟨64763, 65536⟩, ⟨34201, 65536⟩), (⟨12141, 65536⟩, ⟨8095, 8192⟩, ⟨17111, 32768⟩), (⟨97341, 524288⟩, ⟨64757, 65536⟩, ⟨8561, 16384⟩), (⟨48777, 262144⟩, ⟨32377, 32768⟩, ⟨34265, 65536⟩), (⟨97767, 524288⟩, ⟨64751, 65536⟩, ⟨17143, 32768⟩), (⟨24495, 131072⟩, ⟨16187, 16384⟩, ⟨34307, 65536⟩), (⟨98193, 524288⟩, ⟨64745, 65536⟩, ⟨4291, 8192⟩), (⟨49203, 262144⟩, ⟨32371, 32768⟩, ⟨8587, 16384⟩), (⟨98619, 524288⟩, ⟨64739, 65536⟩, ⟨34369, 65536⟩), (⟨197451, 1048576⟩, ⟨2023, 2048⟩, ⟨8595, 16384⟩), (⟨6177, 32768⟩, ⟨32367, 32768⟩, ⟨17195, 32768⟩), (⟨197877, 1048576⟩, ⟨64733, 65536⟩, ⟨1075, 2048⟩), (⟨99045, 524288⟩, ⟨64731, 65536⟩, ⟨34411, 65536⟩), (⟨198303, 1048576⟩, ⟨32365, 32768⟩, ⟨34421, 65536⟩), (⟨49629, 262144⟩, ⟨8091, 8192⟩, ⟨269, 512⟩), (⟨198729, 1048576⟩, ⟨64727, 65536⟩, ⟨17221, 32768⟩), (⟨99471, 524288⟩, ⟨64725, 65536⟩, ⟨8613, 16384⟩), (⟨199155, 1048576⟩, ⟨16181, 16384⟩, ⟨34463, 65536⟩), (⟨24921, 131072⟩, ⟨32361, 32768⟩, ⟨34473, 65536⟩), (⟨199581, 1048576⟩, ⟨64721, 65536⟩, ⟨34483, 65536⟩), (⟨99897, 524288⟩, ⟨64719, 65536⟩, ⟨17247, 32768⟩), (⟨200007, 1048576⟩, ⟨32359, 32768⟩, ⟨4313, 8192⟩), (⟨50055, 262144⟩, ⟨16179, 16384⟩, ⟨17257, 32768⟩), (⟨200433, 1048576⟩, ⟨64715, 65536⟩, ⟨8631, 16384⟩), (⟨100323, 524288⟩, ⟨64713, 65536⟩, ⟨34535, 65536⟩), (⟨12567, 65536⟩, ⟨64711, 65536⟩, ⟨34555, 65536⟩), (⟨201285, 1048576⟩, ⟨16177, 16384⟩, ⟨34565, 65536⟩), (⟨100749, 524288⟩, ⟨64707, 65536⟩, ⟨2161, 4096⟩), (⟨201711, 1048576⟩, ⟨64705, 65536⟩, ⟨17293, 32768⟩), (⟨50481, 262144⟩, ⟨1011, 1024⟩, ⟨8649, 16384⟩), (⟨202137, 1048576⟩, ⟨32351, 32768⟩, ⟨17303, 32768⟩), (⟨101175, 524288⟩, ⟨64701, 65536⟩, ⟨4327, 8192⟩), (⟨202563, 1048576⟩, ⟨64699, 65536⟩, ⟨34627, 65536⟩), (⟨25347, 131072⟩, ⟨32349, 32768⟩, ⟨34637, 65536⟩), (⟨202989, 1048576⟩, ⟨8087, 8192⟩, ⟨34647, 65536⟩), (⟨101601, 524288⟩, ⟨64695, 65536⟩, ⟨34657, 65536⟩), (⟨203415, 1048576⟩, ⟨64693, 65536⟩, ⟨34667, 65536⟩), (⟨50907, 262144⟩, ⟨16173, 16384⟩, ⟨34677, 65536⟩), (⟨203841, 1048576⟩, ⟨32345, 32768⟩, ⟨34687, 65536⟩), (⟨102027, 524288⟩, ⟨4043, 4096⟩, ⟨17349, 32768⟩), (⟨204267, 1048576⟩, ⟨64687, 65536⟩, ⟨8677, 16384⟩), (⟨3195, 16384⟩, ⟨64685, 65536⟩, ⟨17359, 32768⟩), (⟨204693, 1048576⟩, ⟨16171, 16384⟩, ⟨4341, 8192⟩), (⟨102453, 524288⟩, ⟨32341, 32768⟩, ⟨17369, 32768⟩), (⟨205119, 1048576⟩, ⟨64681, 65536⟩, ⟨8687, 16384⟩), (⟨51333, 262144⟩, ⟨64679, 65536⟩, ⟨17379, 32768⟩), (⟨205545, 1048576⟩, ⟨32339, 32768⟩, ⟨2173, 4096⟩), (⟨102879, 524288⟩, ⟨16169, 16384⟩, ⟨17389, 32768⟩), (⟨205971, 1048576⟩, ⟨64675, 65536⟩, ⟨8697, 16384⟩), (⟨25773, 131072⟩, ⟨64673, 65536⟩, ⟨17399, 32768⟩), (⟨206397, 1048576⟩, ⟨64671, 65536⟩, ⟨4351, 8192⟩), (⟨103305, 524288⟩, ⟨32335, 32768⟩, ⟨17409, 32768⟩), (⟨206823, 1048576⟩, ⟨16167, 16384⟩, ⟨8707, 16384⟩), (⟨51759, 262144⟩, ⟨64667, 65536⟩, ⟨17419, 32768⟩), (⟨207249, 1048576⟩, ⟨64665, 65536⟩, ⟨1089, 2048⟩), (⟨103731, 524288⟩, ⟨8083, 8192⟩, ⟨17429, 32768⟩), (⟨207675, 1048576⟩, ⟨32331, 32768⟩, ⟨8717, 16384⟩), (⟨12993, 65536⟩, ⟨64661, 65536⟩, ⟨17439, 32768⟩), (⟨208101, 1048576⟩, ⟨64659, 65536⟩, ⟨4361, 8192⟩), (⟨416415, 2097152⟩, ⟨32329, 32768⟩, ⟨34893, 65536⟩), (⟨104157, 524288⟩, ⟨64657, 65536⟩, ⟨17449, 32768⟩), (⟨208527, 1048576⟩, ⟨4041, 4096⟩, ⟨8727, 16384⟩), (⟨52185, 262144⟩, ⟨32327, 32768⟩, ⟨17459, 32768⟩), (⟨208953, 1048576⟩, ⟨64653, 65536⟩, ⟨2183, 4096⟩), (⟨104583, 524288⟩, ⟨64651, 65536⟩, ⟨34937, 65536⟩), (⟨209379, 1048576⟩, ⟨32325, 32768⟩, ⟨34947, 65536⟩), (⟨26199, 131072⟩, ⟨8081, 8192⟩, ⟨34957, 65536⟩), (⟨209805, 1048576⟩, ⟨64647, 65536⟩, ⟨34967, 65536⟩), (⟨105009, 524288⟩, ⟨64645, 65536⟩, ⟨34977, 65536⟩), (⟨210231, 1048576⟩, ⟨64643, 65536⟩, ⟨34987, 65536⟩), (⟨52611, 262144⟩, ⟨32321, 32768⟩, ⟨34997, 65536⟩), (⟨210657, 1048576⟩, ⟨505, 512⟩, ⟨17503, 32768⟩), (⟨105435, 524288⟩, ⟨64639, 65536⟩, ⟨4377, 8192⟩), (⟨211083, 1048576⟩, ⟨64637, 65536⟩, ⟨17513, 32768⟩), (⟨6603, 32768⟩, ⟨16159, 16384⟩, ⟨8759, 16384⟩), (⟨211509, 1048576⟩, ⟨32317, 32768⟩, ⟨17523, 32768⟩), (⟨105861, 524288⟩, ⟨8079, 8192⟩, ⟨35055, 65536⟩), (⟨211935, 1048576⟩, ⟨64631, 65536⟩, ⟨35065, 65536⟩), (⟨53037, 262144⟩, ⟨64629, 65536⟩, ⟨35075, 65536⟩), (⟨212361, 1048576⟩, ⟨16157, 16384⟩, ⟨35085, 65536⟩), (⟨106287, 524288⟩, ⟨32313, 32768⟩, ⟨17547, 32768⟩), (⟨212787, 1048576⟩, ⟨64625, 65536⟩, ⟨1097, 2048⟩), (⟨26625, 131072⟩, ⟨64623, 65536⟩, ⟨17557, 32768⟩), (⟨213213, 1048576⟩, ⟨64621, 65536⟩, ⟨8781, 16384⟩), (⟨106713, 524288⟩, ⟨16155, 16384⟩, ⟨35133, 65536⟩), (⟨213639, 1048576⟩, ⟨32309, 32768⟩, ⟨35143, 65536⟩), (⟨53463, 262144⟩, ⟨64617, 65536⟩, ⟨35153, 65536⟩), (⟨214065, 1048576⟩, ⟨64615, 65536⟩, ⟨17581, 32768⟩), (⟨107139, 524288⟩, ⟨64613, 65536⟩, ⟨8793, 16384⟩), (⟨214491, 1048576⟩, ⟨16153, 16384⟩, ⟨17591, 32768⟩), (⟨13419, 65536⟩, ⟨32305, 32768⟩, ⟨35191, 65536⟩), (⟨214917, 1048576⟩, ⟨64609, 65536⟩, ⟨35201, 65536⟩), (⟨107565, 524288⟩, ⟨64607, 65536⟩, ⟨35211, 65536⟩), (⟨215343, 1048576⟩, ⟨64605, 65536⟩, ⟨8805, 16384⟩), (⟨53889, 262144⟩, ⟨16151, 16384⟩, ⟨17615, 32768⟩), (⟨215769, 1048576⟩, ⟨32301, 32768⟩, ⟨4405, 8192⟩), (⟨107991, 524288⟩, ⟨64601, 65536⟩, ⟨35249, 65536⟩), (⟨216195, 1048576⟩, ⟨64599, 65536⟩, ⟨35259, 65536⟩), (⟨27051, 131072⟩, ⟨32299, 32768⟩, ⟨8817, 16384⟩), (⟨216621, 1048576⟩, ⟨16149, 16384⟩, ⟨17639, 32768⟩), (⟨108417, 524288⟩, ⟨32297, 32768⟩, ⟨4411, 8192⟩), (⟨217047, 1048576⟩, ⟨64593, 65536⟩, ⟨35297, 65536⟩), (⟨54315, 262144⟩, ⟨64591, 65536⟩, ⟨35307, 65536⟩), (⟨217473, 1048576⟩, ⟨32295, 32768⟩, ⟨8829, 16384⟩), (⟨108843, 524288⟩, ⟨16147, 16384⟩, ⟨17663, 32768⟩), (⟨213, 1024⟩, ⟨32293, 32768⟩, ⟨35345, 65536⟩), (⟨109269, 524288⟩, ⟨64583, 65536⟩, ⟨8841, 16384⟩), (⟨218751, 1048576⟩, ⟨16145, 16384⟩, ⟨35373, 65536⟩), (⟨54741, 262144⟩, ⟨32289, 32768⟩, ⟨35383, 65536⟩), (⟨219177, 1048576⟩, ⟨64577, 65536⟩, ⟨553, 1024⟩), (⟨109695, 524288⟩, ⟨64575, 65536⟩, ⟨17701, 32768⟩), (⟨27477, 131072⟩, ⟨64573, 65536⟩, ⟨35421, 65536⟩), (⟨110121, 524288⟩, ⟨32285, 32768⟩, ⟨2215, 4096⟩), (⟨55167, 262144⟩, ⟨64567, 65536⟩, ⟨35459, 65536⟩), (⟨110547, 524288⟩, ⟨16141, 16384⟩, ⟨35477, 65536⟩), (⟨13845, 65536⟩, ⟨64561, 65536⟩, ⟨4437, 8192⟩), (⟨110973, 524288⟩, ⟨64557, 65536⟩, ⟨35515, 65536⟩), (⟨55593, 262144⟩, ⟨32277, 32768⟩, ⟨17767, 32768⟩), (⟨111399, 524288⟩, ⟨64551, 65536⟩, ⟨1111, 2048⟩), (⟨27903, 131072⟩, ⟨16137, 16384⟩, ⟨35571, 65536⟩), (⟨111825, 524288⟩, ⟨2017, 2048⟩, ⟨17795, 32768⟩), (⟨56019, 262144⟩, ⟨64541, 65536⟩, ⟨4451, 8192⟩), (⟨112251, 524288⟩, ⟨32269, 32768⟩, ⟨35627, 65536⟩), (⟨7029, 32768⟩, ⟨32267, 32768⟩, ⟨17823, 32768⟩), (⟨112677, 524288⟩, ⟨64531, 65536⟩, ⟨2229, 4096⟩), (⟨56445, 262144⟩, ⟨4033, 4096⟩, ⟨35683, 65536⟩), (⟨113103, 524288⟩, ⟨64525, 65536⟩, ⟨35701, 65536⟩), (⟨28329, 131072⟩, ⟨64521, 65536⟩, ⟨35719, 65536⟩), (⟨113529, 524288⟩, ⟨32259, 32768⟩, ⟨17869, 32768⟩), (⟨56871, 262144⟩, ⟨64515, 65536⟩, ⟨8939, 16384⟩), (⟨14271, 65536⟩, ⟨64511, 65536⟩, ⟨35793, 65536⟩), (⟨57297, 262144⟩, ⟨64505, 65536⟩, ⟨35829, 65536⟩), (⟨28755, 131072⟩, ⟨32249, 32768⟩, ⟨17933, 32768⟩), (⟨57723, 262144⟩, ⟨16123, 16384⟩, ⟨17951, 32768⟩), (⟨3621, 16384⟩, ⟨64485, 65536⟩, ⟨17969, 32768⟩), (⟨58149, 262144⟩, ⟨32239, 32768⟩, ⟨17987, 32768⟩), (⟨29181, 131072⟩, ⟨8059, 8192⟩, ⟨18005, 32768⟩), (⟨58575, 262144⟩, ⟨64465, 65536⟩, ⟨18023, 32768⟩), (⟨14697, 65536⟩, ⟨32229, 32768⟩, ⟨36081, 65536⟩), (⟨59001, 262144⟩, ⟨16113, 16384⟩, ⟨36117, 65536⟩), (⟨29607, 131072⟩, ⟨64445, 65536⟩, ⟨4519, 8192⟩), (⟨59427, 262144⟩, ⟨32219, 32768⟩, ⟨9047, 16384⟩), (⟨7455, 32768⟩, ⟨64431, 65536⟩, ⟨36223, 65536⟩), (⟨59853, 262144⟩, ⟨8053, 8192⟩, ⟨18129, 32768⟩), (⟨30033, 131072⟩, ⟨32209, 32768⟩, ⟨36293, 65536⟩), (⟨15123, 65536⟩, ⟨64411, 65536⟩, ⟨18181, 32768⟩), (⟨30459, 131072⟩, ⟨64397, 65536⟩, ⟨2277, 4096⟩), (⟨1917, 8192⟩, ⟨64383, 65536⟩, ⟨9125, 16384⟩), (⟨30885, 131072⟩, ⟨32185, 32768⟩, ⟨4571, 8192⟩), (⟨15549, 65536⟩, ⟨16089, 16384⟩, ⟨9159, 16384⟩), (⟨31311, 131072⟩, ⟨32171, 32768⟩, ⟨1147, 2048⟩), (⟨7881, 32768⟩, ⟨8041, 8192⟩, ⟨36771, 65536⟩), (⟨31737, 131072⟩, ⟨32157, 32768⟩, ⟨36837, 65536⟩), (⟨15975, 65536⟩, ⟨16075, 16384⟩, ⟨36903, 65536⟩), (⟨4047, 16384⟩, ⟨32143, 32768⟩, ⟨18517, 32768⟩), (⟨16401, 65536⟩, ⟨64257, 65536⟩, ⟨9291, 16384⟩), (⟨8307, 32768⟩, ⟨64229, 65536⟩, ⟨9323, 16384⟩), (⟨16827, 65536⟩, ⟨8025, 8192⟩, ⟨18709, 32768⟩), (⟨1065, 4096⟩, ⟨64171, 65536⟩, ⟨37543, 65536⟩), (⟨17253, 65536⟩, ⟨64141, 65536⟩, ⟨18833, 32768⟩), (⟨8733, 32768⟩, ⟨4007, 4096⟩, ⟨9447, 16384⟩), (⟨4473, 16384⟩, ⟨32041, 32768⟩, ⟨9507, 16384⟩), (⟨9159, 32768⟩, ⟨32011, 32768⟩, ⟨38263, 65536⟩), (⟨2343, 8192⟩, ⟨63961, 65536⟩, ⟨9623, 16384⟩), (⟨9585, 32768⟩, ⟨63899, 65536⟩, ⟨9679, 16384⟩), (⟨4899, 16384⟩, ⟨63837, 65536⟩, ⟨4867, 8192⟩), (⟨639, 2048⟩, ⟨63773, 65536⟩, ⟨39361, 65536⟩), (⟨5325, 16384⟩, ⟨15911, 16384⟩, ⟨39769, 65536⟩), (⟨2769, 8192⟩, ⟨7939, 8192⟩, ⟨20081, 32768⟩), (⟨1491, 4096⟩, ⟨3961, 4096⟩, ⟨40903, 65536⟩), (⟨3195, 8192⟩, ⟨63097, 65536⟩, ⟨5199, 8192⟩), (⟨213, 512⟩, ⟨31403, 32768⟩, ⟨42235, 65536⟩)]
def cert15_b0_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 64⟩, ⟨213, 512⟩, ⟨65677, 65536⟩, ⟨17457, 65536⟩), (⟨1, 32⟩, ⟨213, 512⟩, ⟨65475, 65536⟩, ⟨10941, 32768⟩), (⟨1, 16⟩, ⟨425, 1024⟩, ⟨16351, 16384⟩, ⟨853, 2048⟩), (⟨3, 32⟩, ⟨53, 128⟩, ⟨65003, 65536⟩, ⟨967, 2048⟩), (⟨1, 8⟩, ⟨211, 512⟩, ⟨2019, 2048⟩, ⟨33737, 65536⟩), (⟨5, 32⟩, ⟨105, 256⟩, ⟨64221, 65536⟩, ⟨4501, 8192⟩), (⟨3, 16⟩, ⟨417, 1024⟩, ⟨31919, 32768⟩, ⟨1185, 2048⟩), (⟨7, 32⟩, ⟨207, 512⟩, ⟨63461, 65536⟩, ⟨39569, 65536⟩), (⟨1, 4⟩, ⟨205, 512⟩, ⟨63087, 65536⟩, ⟨20507, 32768⟩), (⟨9, 32⟩, ⟨203, 512⟩, ⟨31359, 32768⟩, ⟨21149, 32768⟩), (⟨5, 16⟩, ⟨401, 1024⟩, ⟨31175, 32768⟩, ⟨43447, 65536⟩), (⟨11, 32⟩, ⟨397, 1024⟩, ⟨7749, 8192⟩, ⟨44489, 65536⟩), (⟨3, 8⟩, ⟨49, 128⟩, ⟨30817, 32768⟩, ⟨11359, 16384⟩), (⟨13, 32⟩, ⟨387, 1024⟩, ⟨30641, 32768⟩, ⟨23151, 32768⟩), (⟨7, 16⟩, ⟨381, 1024⟩, ⟨60929, 65536⟩, ⟨47095, 65536⟩), (⟨15, 32⟩, ⟨47, 128⟩, ⟨30293, 32768⟩, ⟨47831, 65536⟩), (⟨1, 2⟩, ⟨371, 1024⟩, ⟨60247, 65536⟩, ⟨48513, 65536⟩), (⟨17, 32⟩, ⟨365, 1024⟩, ⟨59909, 65536⟩, ⟨49143, 65536⟩), (⟨9, 16⟩, ⟨45, 128⟩, ⟨59579, 65536⟩, ⟨24867, 32768⟩), (⟨19, 32⟩, ⟨177, 512⟩, ⟨29625, 32768⟩, ⟨25141, 32768⟩), (⟨5, 8⟩, ⟨349, 1024⟩, ⟨58929, 65536⟩, ⟨50799, 65536⟩), (⟨21, 32⟩, ⟨43, 128⟩, ⟨29307, 32768⟩, ⟨51285, 65536⟩), (⟨11, 16⟩, ⟨169, 512⟩, ⟨58297, 65536⟩, ⟨51737, 65536⟩), (⟨23, 32⟩, ⟨333, 1024⟩, ⟨28995, 32768⟩, ⟨26083, 32768⟩), (⟨3, 4⟩, ⟨41, 128⟩, ⟨7211, 8192⟩, ⟨52571, 65536⟩), (⟨25, 32⟩, ⟨323, 1024⟩, ⟨28695, 32768⟩, ⟨26477, 32768⟩), (⟨13, 16⟩, ⟨159, 512⟩, ⟨7137, 8192⟩, ⟨13329, 16384⟩), (⟨27, 32⟩, ⟨313, 1024⟩, ⟨28403, 32768⟩, ⟨26829, 32768⟩), (⟨7, 8⟩, ⟨77, 256⟩, ⟨56519, 65536⟩, ⟨53983, 65536⟩), (⟨15, 16⟩, ⟨303, 1024⟩, ⟨28149, 32768⟩, ⟨54611, 65536⟩), (⟨1, 1⟩, ⟨293, 1024⟩, ⟨13935, 16384⟩, ⟨55153, 65536⟩)]

theorem cert15_b0_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 151 250).toRat : ℝ) t ≤ (cert15_b0_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 151 250).toRat : ℝ) = (151 / 250 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert15_b0_Gp.toRat : ℝ) = (469 / 200 : ℝ) := by norm_num [cert15_b0_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (469 / 200 : ℝ) - gPoly (151 / 250 : ℝ) t =
      (413 / 60400 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (227 / 60400 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (35749 / 483200 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (162307 / 966400 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (1395303 / 15462400 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (413 / 60400 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (227 / 60400 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (35749 / 483200 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (162307 / 966400 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (1395303 / 15462400 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (469 / 200 : ℝ) - gPoly (151 / 250 : ℝ) t =
      (1395303 / 15462400 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (454191 / 483200 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (396531 / 120800 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (31269 / 7550 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (50019 / 30200 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (1395303 / 15462400 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (454191 / 483200 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (396531 / 120800 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (31269 / 7550 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (50019 / 30200 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert15_b0_hpair4_chk : checkHpair4QP (QPair.mkQ 151 250) (QPair.mkQ 543 500) cert15_b0_Gp cert15_b0_ymax cert15_b0_pair1 cert15_b0_non1 = true := by decide
theorem cert15_b0_valid : ∀ j < 14, (cert15_b0_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert15_b0_Bp (by decide) j
theorem cert15_b0_dual_chk : checkDualV2QP 15 (cOfBpQP cert15_b0_Bp) = true := by decide
theorem cert15_b0_B0 : (cert15_b0_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 15 1 :=
  toRat_le_flagB_of_leB (by omega) (cert15_b0_valid 0 (by omega)) (by decide)
theorem cert15_b0_Blast : (cert15_b0_Bp.getD 13 (QPair.ofNat 0)).toRat ≤ flagB 15 14 :=
  toRat_le_flagB_of_leB (by omega) (cert15_b0_valid 13 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_1 : checkL4StepQP 15 1 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_2 : checkL4StepQP 15 2 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_3 : checkL4StepQP 15 3 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_4 : checkL4StepQP 15 4 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_5 : checkL4StepQP 15 5 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_6 : checkL4StepQP 15 6 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_7 : checkL4StepQP 15 7 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_8 : checkL4StepQP 15 8 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_9 : checkL4StepQP 15 9 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_10 : checkL4StepQP 15 10 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_11 : checkL4StepQP 15 11 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_12 : checkL4StepQP 15 12 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b0_step_13 : checkL4StepQP 15 13 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD 13 []) = true := by decide
theorem cert15_b0_steps : ∀ r : Fin 14, 1 ≤ r.1 → checkL4StepQP 15 r.1 (fun j => cert15_b0_Bp.getD j (QPair.ofNat 0)) (cert15_b0_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 543 500) (cert15_b0_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert15_b0_step_1
  | 2 => exact cert15_b0_step_2
  | 3 => exact cert15_b0_step_3
  | 4 => exact cert15_b0_step_4
  | 5 => exact cert15_b0_step_5
  | 6 => exact cert15_b0_step_6
  | 7 => exact cert15_b0_step_7
  | 8 => exact cert15_b0_step_8
  | 9 => exact cert15_b0_step_9
  | 10 => exact cert15_b0_step_10
  | 11 => exact cert15_b0_step_11
  | 12 => exact cert15_b0_step_12
  | 13 => exact cert15_b0_step_13
  | _ + 14 => omega

theorem cert15_b0_pack (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 15} (hall_max : ∀ j : Fin 15, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 15, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (151 / 250 : ℝ)) :
    (∏ i : Fin 15, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 15, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 15 cert15_b0_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 151 250).toRat : ℝ) = (151 / 250 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 543 500) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert15_b0_valid cert15_b0_dual_chk cert15_b0_B0 cert15_b0_Blast cert15_b0_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert15_b0_hpair4_chk cert15_b0_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

/-! #### `cert15_b1` (`n = 15`, `S ≤ 311/500`, `M₄ = 11/10`, `Gp = 2369/1000`, gain `+2.8397` nats) -/
def cert15_b1_Bp : List QPair := [⟨1, 14400⟩, ⟨1, 3136⟩, ⟨9, 10816⟩, ⟨1, 576⟩, ⟨25, 7744⟩, ⟨9, 1600⟩, ⟨49, 5184⟩, ⟨129, 8192⟩, ⟨1715, 65536⟩, ⟨2885, 65536⟩, ⟨5013, 65536⟩, ⟨9, 64⟩, ⟨169, 576⟩, ⟨49, 64⟩]
def cert15_b1_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨339, 262144⟩, [(⟨133, 131072⟩, ⟨15, 4⟩, false), (⟨339, 262144⟩, ⟨73, 20⟩, false), (⟨1433, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1731, 1048576⟩, [(⟨621, 524288⟩, ⟨37, 10⟩, false), (⟨743, 524288⟩, ⟨15, 4⟩, false), (⟨1731, 1048576⟩, ⟨73, 20⟩, false), (⟨113, 65536⟩, ⟨37, 10⟩, true)]), (⟨959, 524288⟩, [(⟨665, 524288⟩, ⟨77, 20⟩, false), (⟨959, 524288⟩, ⟨37, 10⟩, false), (⟨1995, 1048576⟩, ⟨15, 4⟩, true)]), (⟨1053, 524288⟩, [(⟨355, 262144⟩, ⟨77, 20⟩, false), (⟨1053, 524288⟩, ⟨73, 20⟩, false), (⟨2183, 1048576⟩, ⟨73, 20⟩, true)]), (⟨155, 65536⟩, [(⟨399, 262144⟩, ⟨73, 20⟩, false), (⟨1019, 524288⟩, ⟨15, 4⟩, false), (⟨155, 65536⟩, ⟨37, 10⟩, false), (⟨2557, 1048576⟩, ⟨37, 10⟩, true)]), (⟨2855, 1048576⟩, [(⟨887, 524288⟩, ⟨15, 4⟩, false), (⟨2855, 1048576⟩, ⟨37, 10⟩, false), (⟨733, 262144⟩, ⟨15, 4⟩, false)]), (⟨901, 262144⟩, [(⟨1393, 1048576⟩, ⟨79, 20⟩, false), (⟨1065, 524288⟩, ⟨15, 4⟩, false), (⟨2867, 1048576⟩, ⟨15, 4⟩, false), (⟨901, 262144⟩, ⟨77, 20⟩, false), (⟨3681, 1048576⟩, ⟨81, 20⟩, false)]), (⟨4353, 1048576⟩, [(⟨2485, 1048576⟩, ⟨37, 10⟩, false), (⟨3419, 1048576⟩, ⟨39, 10⟩, false), (⟨1943, 524288⟩, ⟨39, 10⟩, false), (⟨4353, 1048576⟩, ⟨15, 4⟩, false), (⟨2215, 524288⟩, ⟨39, 10⟩, false)]), (⟨2551, 524288⟩, [(⟨855, 524288⟩, ⟨81, 20⟩, false), (⟨355, 131072⟩, ⟨15, 4⟩, false), (⟨3971, 1048576⟩, ⟨77, 20⟩, false), (⟨2551, 524288⟩, ⟨37, 10⟩, false), (⟨5179, 1048576⟩, ⟨23, 5⟩, true)]), (⟨5477, 1048576⟩, [(⟨1789, 1048576⟩, ⟨4, 1⟩, false), (⟨1509, 524288⟩, ⟨4, 1⟩, false), (⟨531, 131072⟩, ⟨39, 10⟩, false), (⟨5477, 1048576⟩, ⟨79, 20⟩, false), (⟨689, 131072⟩, ⟨117, 20⟩, true)]), (⟨1463, 262144⟩, [(⟨1689, 1048576⟩, ⟨21, 5⟩, false), (⟨1419, 524288⟩, ⟨81, 20⟩, false), (⟨997, 262144⟩, ⟨4, 1⟩, false), (⟨5137, 1048576⟩, ⟨81, 20⟩, false)]), (⟨6601, 1048576⟩, [(⟨2635, 1048576⟩, ⟨15, 4⟩, false), (⟨1849, 524288⟩, ⟨83, 20⟩, false), (⟨2381, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨1003, 524288⟩, [(⟨367, 262144⟩, ⟨73, 20⟩, false), (⟨1737, 1048576⟩, ⟨37, 10⟩, false), (⟨117, 65536⟩, ⟨73, 20⟩, false), (⟨1003, 524288⟩, ⟨18, 5⟩, false), (⟨555, 262144⟩, ⟨18, 5⟩, true)]), (⟨3281, 1048576⟩, [(⟨1041, 524288⟩, ⟨73, 20⟩, false), (⟨1191, 524288⟩, ⟨15, 4⟩, false), (⟨1341, 524288⟩, ⟨73, 20⟩, false), (⟨3281, 1048576⟩, ⟨73, 20⟩, false), (⟨847, 262144⟩, ⟨37, 10⟩, true), (⟨3495, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1139, 262144⟩, [(⟨883, 524288⟩, ⟨77, 20⟩, false), (⟨337, 131072⟩, ⟨37, 10⟩, false), (⟨3161, 1048576⟩, ⟨39, 10⟩, false), (⟨1813, 524288⟩, ⟨73, 20⟩, false), (⟨1139, 262144⟩, ⟨15, 4⟩, false), (⟨2385, 524288⟩, ⟨37, 10⟩, false)]), (⟨2915, 524288⟩, [(⟨3309, 1048576⟩, ⟨15, 4⟩, false), (⟨2285, 524288⟩, ⟨15, 4⟩, false), (⟨2915, 524288⟩, ⟨77, 20⟩, false), (⟨1511, 262144⟩, ⟨4, 1⟩, false)]), (⟨111, 16384⟩, [(⟨1961, 524288⟩, ⟨73, 20⟩, false), (⟨5513, 1048576⟩, ⟨77, 20⟩, false), (⟨1577, 262144⟩, ⟨79, 20⟩, false), (⟨111, 16384⟩, ⟨15, 4⟩, false), (⟨3659, 524288⟩, ⟨39, 10⟩, false)]), (⟨8379, 1048576⟩, [(⟨567, 131072⟩, ⟨37, 10⟩, false), (⟨3229, 524288⟩, ⟨77, 20⟩, false), (⟨8379, 1048576⟩, ⟨37, 10⟩, false), (⟨8593, 1048576⟩, ⟨23, 5⟩, true)]), (⟨1127, 131072⟩, [(⟨689, 262144⟩, ⟨21, 5⟩, false), (⟨4843, 1048576⟩, ⟨4, 1⟩, false), (⟨3465, 524288⟩, ⟨39, 10⟩, false), (⟨1127, 131072⟩, ⟨79, 20⟩, false), (⟨4575, 524288⟩, ⟨117, 20⟩, true)]), (⟨4827, 524288⟩, [(⟨2613, 1048576⟩, ⟨43, 10⟩, false), (⟨1145, 262144⟩, ⟨81, 20⟩, false), (⟨3273, 524288⟩, ⟨4, 1⟩, false), (⟨8513, 1048576⟩, ⟨81, 20⟩, false)]), (⟨683, 65536⟩, [(⟨1061, 262144⟩, ⟨77, 20⟩, false), (⟨1515, 262144⟩, ⟨83, 20⟩, false), (⟨7875, 1048576⟩, ⟨83, 20⟩, false)])],
  [(⟨783, 262144⟩, [(⟨783, 262144⟩, ⟨18, 5⟩, false), (⟨1761, 524288⟩, ⟨18, 5⟩, true)]), (⟨2679, 524288⟩, [(⟨1611, 524288⟩, ⟨18, 5⟩, false), (⟨2145, 524288⟩, ⟨18, 5⟩, false), (⟨2679, 524288⟩, ⟨73, 20⟩, false), (⟨1437, 262144⟩, ⟨73, 20⟩, true)]), (⟨7585, 1048576⟩, [(⟨2153, 524288⟩, ⟨18, 5⟩, false), (⟨2563, 524288⟩, ⟨77, 20⟩, false), (⟨173, 32768⟩, ⟨15, 4⟩, false), (⟨2973, 524288⟩, ⟨37, 10⟩, false), (⟨7585, 1048576⟩, ⟨15, 4⟩, false), (⟨7975, 1048576⟩, ⟨37, 10⟩, false)]), (⟨2453, 262144⟩, [(⟨5389, 1048576⟩, ⟨15, 4⟩, false), (⟨475, 65536⟩, ⟨77, 20⟩, false), (⟨2453, 262144⟩, ⟨77, 20⟩, false), (⟨5101, 524288⟩, ⟨4, 1⟩, false)]), (⟨12039, 1048576⟩, [(⟨809, 131072⟩, ⟨73, 20⟩, false), (⟨1157, 131072⟩, ⟨77, 20⟩, false), (⟨1331, 131072⟩, ⟨79, 20⟩, false), (⟨12039, 1048576⟩, ⟨15, 4⟩, false), (⟨12429, 1048576⟩, ⟨77, 20⟩, false)]), (⟨7133, 524288⟩, [(⟨1889, 262144⟩, ⟨37, 10⟩, false), (⟨10911, 1048576⟩, ⟨77, 20⟩, false), (⟨7133, 524288⟩, ⟨37, 10⟩, false), (⟨229, 16384⟩, ⟨93, 20⟩, true)]), (⟨14823, 1048576⟩, [(⟨541, 131072⟩, ⟨17, 4⟩, false), (⟨3913, 524288⟩, ⟨4, 1⟩, false), (⟨2831, 262144⟩, ⟨39, 10⟩, false), (⟨14823, 1048576⟩, ⟨79, 20⟩, false), (⟨15213, 1048576⟩, ⟨23, 4⟩, true)]), (⟨3845, 262144⟩, [(⟨2159, 524288⟩, ⟨43, 10⟩, false), (⟨1955, 262144⟩, ⟨81, 20⟩, false), (⟨5661, 524288⟩, ⟨79, 20⟩, false), (⟨14825, 1048576⟩, ⟨4, 1⟩, false)]), (⟨16493, 1048576⟩, [(⟨3763, 524288⟩, ⟨15, 4⟩, false), (⟨10897, 1048576⟩, ⟨4, 1⟩, false), (⟨3567, 262144⟩, ⟨81, 20⟩, false)]), (⟨585, 32768⟩, [(⟨1737, 262144⟩, ⟨39, 10⟩, false), (⟨2513, 262144⟩, ⟨83, 20⟩, false), (⟨13155, 1048576⟩, ⟨83, 20⟩, false)])],
  [(⟨1319, 262144⟩, [(⟨1319, 262144⟩, ⟨18, 5⟩, false), (⟨2911, 524288⟩, ⟨18, 5⟩, true)]), (⟨4693, 524288⟩, [(⟨1347, 262144⟩, ⟨37, 10⟩, false), (⟨7387, 1048576⟩, ⟨73, 20⟩, false), (⟨4693, 524288⟩, ⟨73, 20⟩, false), (⟨2483, 262144⟩, ⟨37, 10⟩, true)]), (⟨1687, 131072⟩, [(⟨3701, 524288⟩, ⟨73, 20⟩, false), (⟨4463, 524288⟩, ⟨39, 10⟩, false), (⟨10449, 1048576⟩, ⟨37, 10⟩, false), (⟨1687, 131072⟩, ⟨15, 4⟩, false), (⟨7021, 524288⟩, ⟨15, 4⟩, false)]), (⟨8803, 524288⟩, [(⟨1177, 131072⟩, ⟨15, 4⟩, false), (⟨13511, 1048576⟩, ⟨15, 4⟩, false), (⟨8803, 524288⟩, ⟨77, 20⟩, false), (⟨2269, 131072⟩, ⟨4, 1⟩, false)]), (⟨5429, 262144⟩, [(⟨5715, 524288⟩, ⟨73, 20⟩, false), (⟨16573, 1048576⟩, ⟨39, 10⟩, false), (⟨2393, 131072⟩, ⟨39, 10⟩, false), (⟨5429, 262144⟩, ⟨15, 4⟩, false), (⟨11131, 524288⟩, ⟨77, 20⟩, false)]), (⟨25827, 1048576⟩, [(⟨13445, 1048576⟩, ⟨73, 20⟩, false), (⟨4909, 262144⟩, ⟨15, 4⟩, false), (⟨5683, 262144⟩, ⟨77, 20⟩, false), (⟨25827, 1048576⟩, ⟨39, 10⟩, false), (⟨26373, 1048576⟩, ⟨97, 20⟩, true)]), (⟨6585, 262144⟩, [(⟨3687, 524288⟩, ⟨43, 10⟩, false), (⟨107, 8192⟩, ⟨81, 20⟩, false), (⟨10009, 524288⟩, ⟨39, 10⟩, false), (⟨6585, 262144⟩, ⟨4, 1⟩, false), (⟨13443, 524288⟩, ⟨6, 1⟩, true)]), (⟨13427, 524288⟩, [(⟨3695, 524288⟩, ⟨87, 20⟩, false), (⟨1717, 131072⟩, ⟨81, 20⟩, false), (⟨10041, 524288⟩, ⟨39, 10⟩, false), (⟨6607, 262144⟩, ⟨79, 20⟩, false)]), (⟨13941, 524288⟩, [(⟨7245, 1048576⟩, ⟨87, 20⟩, false), (⟨3367, 262144⟩, ⟨83, 20⟩, false), (⟨19691, 1048576⟩, ⟨79, 20⟩, false), (⟨12957, 524288⟩, ⟨79, 20⟩, false)]), (⟨14969, 524288⟩, [(⟨6467, 524288⟩, ⟨15, 4⟩, false), (⟨9455, 524288⟩, ⟨4, 1⟩, false), (⟨12443, 524288⟩, ⟨4, 1⟩, false)]), (⟨133, 4096⟩, [(⟨5937, 524288⟩, ⟨79, 20⟩, false), (⟨2169, 131072⟩, ⟨21, 5⟩, false), (⟨11415, 524288⟩, ⟨83, 20⟩, false)])],
  [],
  [],
  [],
]
def cert15_b1_ymax : QPair := ⟨467, 1024⟩
def cert15_b1_Gp : QPair := ⟨2369, 1000⟩
def cert15_b1_pair1 : List (QPair × QPair × QPair) := [(⟨467, 8192⟩, ⟨1, 1⟩, ⟨12133, 32768⟩), (⟨1401, 16384⟩, ⟨65447, 65536⟩, ⟨6883, 16384⟩), (⟨3269, 32768⟩, ⟨65345, 65536⟩, ⟨14429, 32768⟩), (⟨467, 4096⟩, ⟨32641, 32768⟩, ⟨15021, 32768⟩), (⟨4203, 32768⟩, ⟨65211, 65536⟩, ⟨31113, 65536⟩), (⟨8873, 65536⟩, ⟨32567, 32768⟩, ⟨7903, 16384⟩), (⟨2335, 16384⟩, ⟨65093, 65536⟩, ⟨16045, 32768⟩), (⟨9807, 65536⟩, ⟨32525, 32768⟩, ⟨32549, 65536⟩), (⟨5137, 32768⟩, ⟨32503, 32768⟩, ⟨16495, 32768⟩), (⟨21015, 131072⟩, ⟨1015, 1024⟩, ⟨8301, 16384⟩), (⟨10741, 65536⟩, ⟨64937, 65536⟩, ⟨16707, 32768⟩), (⟨21949, 131072⟩, ⟨64913, 65536⟩, ⟨8405, 16384⟩), (⟨1401, 8192⟩, ⟨64889, 65536⟩, ⟨16911, 32768⟩), (⟨45299, 262144⟩, ⟨64865, 65536⟩, ⟨16961, 32768⟩), (⟨22883, 131072⟩, ⟨16213, 16384⟩, ⟨34021, 65536⟩), (⟨46233, 262144⟩, ⟨8105, 8192⟩, ⟨34119, 65536⟩), (⟨11675, 65536⟩, ⟨64827, 65536⟩, ⟨4277, 8192⟩), (⟨47167, 262144⟩, ⟨64815, 65536⟩, ⟨34313, 65536⟩), (⟨23817, 131072⟩, ⟨32401, 32768⟩, ⟨4301, 8192⟩), (⟨48101, 262144⟩, ⟨64789, 65536⟩, ⟨34503, 65536⟩), (⟨6071, 32768⟩, ⟨8097, 8192⟩, ⟨34597, 65536⟩), (⟨49035, 262144⟩, ⟨16191, 16384⟩, ⟨17345, 32768⟩), (⟨98537, 524288⟩, ⟨64751, 65536⟩, ⟨2171, 4096⟩), (⟨24751, 131072⟩, ⟨8093, 8192⟩, ⟨17391, 32768⟩), (⟨99471, 524288⟩, ⟨64737, 65536⟩, ⟨8707, 16384⟩), (⟨49969, 262144⟩, ⟨64731, 65536⟩, ⟨17437, 32768⟩), (⟨100405, 524288⟩, ⟨16181, 16384⟩, ⟨4365, 8192⟩), (⟨12609, 65536⟩, ⟨32359, 32768⟩, ⟨34965, 65536⟩), (⟨101339, 524288⟩, ⟨64711, 65536⟩, ⟨17505, 32768⟩), (⟨50903, 262144⟩, ⟨1011, 1024⟩, ⟨35055, 65536⟩), (⟨102273, 524288⟩, ⟨32349, 32768⟩, ⟨8775, 16384⟩), (⟨25685, 131072⟩, ⟨64691, 65536⟩, ⟨4393, 8192⟩), (⟨103207, 524288⟩, ⟨16171, 16384⟩, ⟨35189, 65536⟩), (⟨51837, 262144⟩, ⟨32339, 32768⟩, ⟨35233, 65536⟩), (⟨104141, 524288⟩, ⟨64671, 65536⟩, ⟨35277, 65536⟩), (⟨3269, 16384⟩, ⟨8083, 8192⟩, ⟨35321, 65536⟩), (⟨105075, 524288⟩, ⟨64657, 65536⟩, ⟨35365, 65536⟩), (⟨52771, 262144⟩, ⟨32325, 32768⟩, ⟨2213, 4096⟩), (⟨211551, 1048576⟩, ⟨16161, 16384⟩, ⟨17715, 32768⟩), (⟨106009, 524288⟩, ⟨505, 512⟩, ⟨8863, 16384⟩), (⟨212485, 1048576⟩, ⟨64637, 65536⟩, ⟨35473, 65536⟩), (⟨26619, 131072⟩, ⟨64633, 65536⟩, ⟨35495, 65536⟩), (⟨213419, 1048576⟩, ⟨32315, 32768⟩, ⟨35517, 65536⟩), (⟨106943, 524288⟩, ⟨32313, 32768⟩, ⟨17769, 32768⟩), (⟨214353, 1048576⟩, ⟨64623, 65536⟩, ⟨35559, 65536⟩), (⟨53705, 262144⟩, ⟨16155, 16384⟩, ⟨35581, 65536⟩), (⟨215287, 1048576⟩, ⟨8077, 8192⟩, ⟨17801, 32768⟩), (⟨107877, 524288⟩, ⟨64613, 65536⟩, ⟨4453, 8192⟩), (⟨216221, 1048576⟩, ⟨64609, 65536⟩, ⟨35645, 65536⟩), (⟨13543, 65536⟩, ⟨32303, 32768⟩, ⟨17833, 32768⟩), (⟨217155, 1048576⟩, ⟨32301, 32768⟩, ⟨35687, 65536⟩), (⟨108811, 524288⟩, ⟨64599, 65536⟩, ⟨35709, 65536⟩), (⟨218089, 1048576⟩, ⟨64595, 65536⟩, ⟨17865, 32768⟩), (⟨54639, 262144⟩, ⟨4037, 4096⟩, ⟨35751, 65536⟩), (⟨219023, 1048576⟩, ⟨16147, 16384⟩, ⟨8943, 16384⟩), (⟨109745, 524288⟩, ⟨64585, 65536⟩, ⟨35793, 65536⟩), (⟨219957, 1048576⟩, ⟨64581, 65536⟩, ⟨17907, 32768⟩), (⟨27553, 131072⟩, ⟨32289, 32768⟩, ⟨35835, 65536⟩), (⟨220891, 1048576⟩, ⟨32287, 32768⟩, ⟨2241, 4096⟩), (⟨110679, 524288⟩, ⟨64571, 65536⟩, ⟨8969, 16384⟩), (⟨221825, 1048576⟩, ⟨64567, 65536⟩, ⟨35897, 65536⟩), (⟨55573, 262144⟩, ⟨16141, 16384⟩, ⟨17959, 32768⟩), (⟨222759, 1048576⟩, ⟨4035, 4096⟩, ⟨35939, 65536⟩), (⟨111613, 524288⟩, ⟨64557, 65536⟩, ⟨35959, 65536⟩), (⟨223693, 1048576⟩, ⟨64553, 65536⟩, ⟨8995, 16384⟩), (⟨7005, 32768⟩, ⟨32275, 32768⟩, ⟨36001, 65536⟩), (⟨224627, 1048576⟩, ⟨32273, 32768⟩, ⟨36021, 65536⟩), (⟨112547, 524288⟩, ⟨64543, 65536⟩, ⟨18021, 32768⟩), (⟨225561, 1048576⟩, ⟨64539, 65536⟩, ⟨18031, 32768⟩), (⟨56507, 262144⟩, ⟨64535, 65536⟩, ⟨36083, 65536⟩), (⟨226495, 1048576⟩, ⟨16133, 16384⟩, ⟨36103, 65536⟩), (⟨113481, 524288⟩, ⟨4033, 4096⟩, ⟨9031, 16384⟩), (⟨227429, 1048576⟩, ⟨64525, 65536⟩, ⟨2259, 4096⟩), (⟨28487, 131072⟩, ⟨64521, 65536⟩, ⟨9041, 16384⟩), (⟨228363, 1048576⟩, ⟨32259, 32768⟩, ⟨36185, 65536⟩), (⟨114415, 524288⟩, ⟨32257, 32768⟩, ⟨36205, 65536⟩), (⟨229297, 1048576⟩, ⟨32255, 32768⟩, ⟨36225, 65536⟩), (⟨57441, 262144⟩, ⟨64507, 65536⟩, ⟨36245, 65536⟩), (⟨230231, 1048576⟩, ⟨64503, 65536⟩, ⟨36265, 65536⟩), (⟨115349, 524288⟩, ⟨16125, 16384⟩, ⟨36285, 65536⟩), (⟨231165, 1048576⟩, ⟨4031, 4096⟩, ⟨36305, 65536⟩), (⟨14477, 65536⟩, ⟨16123, 16384⟩, ⟨36325, 65536⟩), (⟨232099, 1048576⟩, ⟨64489, 65536⟩, ⟨36345, 65536⟩), (⟨116283, 524288⟩, ⟨64485, 65536⟩, ⟨36365, 65536⟩), (⟨233033, 1048576⟩, ⟨32241, 32768⟩, ⟨36385, 65536⟩), (⟨58375, 262144⟩, ⟨32239, 32768⟩, ⟨36405, 65536⟩), (⟨233967, 1048576⟩, ⟨32237, 32768⟩, ⟨36425, 65536⟩), (⟨117217, 524288⟩, ⟨64471, 65536⟩, ⟨36445, 65536⟩), (⟨234901, 1048576⟩, ⟨64467, 65536⟩, ⟨36465, 65536⟩), (⟨29421, 131072⟩, ⟨64463, 65536⟩, ⟨9121, 16384⟩), (⟨235835, 1048576⟩, ⟨16115, 16384⟩, ⟨4563, 8192⟩), (⟨118151, 524288⟩, ⟨8057, 8192⟩, ⟨9131, 16384⟩), (⟨236769, 1048576⟩, ⟨16113, 16384⟩, ⟨36543, 65536⟩), (⟨59309, 262144⟩, ⟨64449, 65536⟩, ⟨36563, 65536⟩), (⟨237703, 1048576⟩, ⟨64445, 65536⟩, ⟨18291, 32768⟩), (⟨119085, 524288⟩, ⟨64441, 65536⟩, ⟨18301, 32768⟩), (⟨238637, 1048576⟩, ⟨32219, 32768⟩, ⟨36621, 65536⟩), (⟨467, 2048⟩, ⟨32217, 32768⟩, ⟨36641, 65536⟩), (⟨239571, 1048576⟩, ⟨32215, 32768⟩, ⟨9165, 16384⟩), (⟨120019, 524288⟩, ⟨64427, 65536⟩, ⟨4585, 8192⟩), (⟨240505, 1048576⟩, ⟨64423, 65536⟩, ⟨36699, 65536⟩), (⟨60243, 262144⟩, ⟨64419, 65536⟩, ⟨18359, 32768⟩), (⟨120953, 524288⟩, ⟨64415, 65536⟩, ⟨36757, 65536⟩), (⟨30355, 131072⟩, ⟨8051, 8192⟩, ⟨36795, 65536⟩), (⟨243307, 1048576⟩, ⟨64401, 65536⟩, ⟨18407, 32768⟩), (⟨121887, 524288⟩, ⟨64397, 65536⟩, ⟨36833, 65536⟩), (⟨61177, 262144⟩, ⟨64393, 65536⟩, ⟨36871, 65536⟩), (⟨122821, 524288⟩, ⟨32193, 32768⟩, ⟨36909, 65536⟩), (⟨15411, 65536⟩, ⟨32189, 32768⟩, ⟨36947, 65536⟩), (⟨123755, 524288⟩, ⟨64371, 65536⟩, ⟨36985, 65536⟩), (⟨62111, 262144⟩, ⟨64363, 65536⟩, ⟨18511, 32768⟩), (⟨124689, 524288⟩, ⟨16089, 16384⟩, ⟨9265, 16384⟩), (⟨31289, 131072⟩, ⟨16087, 16384⟩, ⟨37097, 65536⟩), (⟨125623, 524288⟩, ⟨16085, 16384⟩, ⟨18567, 32768⟩), (⟨63045, 262144⟩, ⟨64333, 65536⟩, ⟨37171, 65536⟩), (⟨126557, 524288⟩, ⟨64325, 65536⟩, ⟨4651, 8192⟩), (⟨7939, 32768⟩, ⟨32159, 32768⟩, ⟨37245, 65536⟩), (⟨127491, 524288⟩, ⟨32155, 32768⟩, ⟨18641, 32768⟩), (⟨63979, 262144⟩, ⟨32151, 32768⟩, ⟨18659, 32768⟩), (⟨128425, 524288⟩, ⟨64295, 65536⟩, ⟨37355, 65536⟩), (⟨32223, 131072⟩, ⟨64287, 65536⟩, ⟨37391, 65536⟩), (⟨64913, 262144⟩, ⟨64279, 65536⟩, ⟨37463, 65536⟩), (⟨16345, 65536⟩, ⟨8033, 8192⟩, ⟨37535, 65536⟩), (⟨65847, 262144⟩, ⟨8031, 8192⟩, ⟨18803, 32768⟩), (⟨33157, 131072⟩, ⟨64233, 65536⟩, ⟨37677, 65536⟩), (⟨66781, 262144⟩, ⟨64217, 65536⟩, ⟨9437, 16384⟩), (⟨4203, 16384⟩, ⟨64201, 65536⟩, ⟨18909, 32768⟩), (⟨67715, 262144⟩, ⟨64185, 65536⟩, ⟨37887, 65536⟩), (⟨34091, 131072⟩, ⟨64169, 65536⟩, ⟨9489, 16384⟩), (⟨68649, 262144⟩, ⟨64153, 65536⟩, ⟨38025, 65536⟩), (⟨17279, 65536⟩, ⟨64137, 65536⟩, ⟨38093, 65536⟩), (⟨35025, 131072⟩, ⟨64121, 65536⟩, ⟨9557, 16384⟩), (⟨8873, 32768⟩, ⟨64089, 65536⟩, ⟨38361, 65536⟩), (⟨35959, 131072⟩, ⟨64057, 65536⟩, ⟨9623, 16384⟩), (⟨18213, 65536⟩, ⟨8003, 8192⟩, ⟨19311, 32768⟩), (⟨36893, 131072⟩, ⟨63991, 65536⟩, ⟨38751, 65536⟩), (⟨2335, 8192⟩, ⟨63957, 65536⟩, ⟨19439, 32768⟩), (⟨19147, 65536⟩, ⟨15981, 16384⟩, ⟨39127, 65536⟩), (⟨9807, 32768⟩, ⟨3991, 4096⟩, ⟨19685, 32768⟩), (⟨20081, 65536⟩, ⟨63787, 65536⟩, ⟨4951, 8192⟩), (⟨5137, 16384⟩, ⟨63717, 65536⟩, ⟨1245, 2048⟩), (⟨21015, 65536⟩, ⟨63647, 65536⟩, ⟨40067, 65536⟩), (⟨10741, 32768⟩, ⟨63575, 65536⟩, ⟨20145, 32768⟩), (⟨1401, 4096⟩, ⟨63503, 65536⟩, ⟨2545, 4096⟩), (⟨11675, 32768⟩, ⟨63355, 65536⟩, ⟨41133, 65536⟩), (⟨6071, 16384⟩, ⟨15801, 16384⟩, ⟨41529, 65536⟩), (⟨3269, 8192⟩, ⟨31525, 32768⟩, ⟨42277, 65536⟩), (⟨7005, 16384⟩, ⟨62731, 65536⟩, ⟨21485, 32768⟩), (⟨467, 1024⟩, ⟨62399, 65536⟩, ⟨1363, 2048⟩)]
def cert15_b1_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨467, 1024⟩, ⟨4115, 4096⟩, ⟨2741, 8192⟩), (⟨1, 16⟩, ⟨467, 1024⟩, ⟨65455, 65536⟩, ⟨13677, 32768⟩), (⟨3, 32⟩, ⟨233, 512⟩, ⟨65075, 65536⟩, ⟨15505, 32768⟩), (⟨1, 8⟩, ⟨29, 64⟩, ⟨64699, 65536⟩, ⟨16905, 32768⟩), (⟨5, 32⟩, ⟨461, 1024⟩, ⟨64327, 65536⟩, ⟨18043, 32768⟩), (⟨3, 16⟩, ⟨229, 512⟩, ⟨31979, 32768⟩, ⟨9501, 16384⟩), (⟨7, 32⟩, ⟨227, 512⟩, ⟨7949, 8192⟩, ⟨19829, 32768⟩), (⟨1, 4⟩, ⟨225, 512⟩, ⟨63229, 65536⟩, ⟨10277, 16384⟩), (⟨9, 32⟩, ⟨445, 1024⟩, ⟨62867, 65536⟩, ⟨10599, 16384⟩), (⟨5, 16⟩, ⟨55, 128⟩, ⟨15627, 16384⟩, ⟨43551, 65536⟩), (⟨11, 32⟩, ⟨435, 1024⟩, ⟨31077, 32768⟩, ⟨11149, 16384⟩), (⟨3, 8⟩, ⟨215, 512⟩, ⟨15451, 16384⟩, ⟨11387, 16384⟩), (⟨13, 32⟩, ⟨53, 128⟩, ⟨61453, 65536⟩, ⟨23209, 32768⟩), (⟨7, 16⟩, ⟨209, 512⟩, ⟨30553, 32768⟩, ⟨47217, 65536⟩), (⟨15, 32⟩, ⟨413, 1024⟩, ⟨1899, 2048⟩, ⟨23979, 32768⟩), (⟨1, 2⟩, ⟨407, 1024⟩, ⟨30215, 32768⟩, ⟨24321, 32768⟩), (⟨17, 32⟩, ⟨401, 1024⟩, ⟨60095, 65536⟩, ⟨24639, 32768⟩), (⟨9, 16⟩, ⟨395, 1024⟩, ⟨59765, 65536⟩, ⟨49871, 65536⟩), (⟨19, 32⟩, ⟨389, 1024⟩, ⟨29719, 32768⟩, ⟨50425, 65536⟩), (⟨5, 8⟩, ⟨383, 1024⟩, ⟨14779, 16384⟩, ⟨199, 256⟩), (⟨21, 32⟩, ⟨377, 1024⟩, ⟨29399, 32768⟩, ⟨51431, 65536⟩), (⟨11, 16⟩, ⟨371, 1024⟩, ⟨14621, 16384⟩, ⟨3243, 4096⟩), (⟨23, 32⟩, ⟨365, 1024⟩, ⟨29087, 32768⟩, ⟨52319, 65536⟩), (⟨3, 4⟩, ⟨45, 128⟩, ⟨57873, 65536⟩, ⟨52729, 65536⟩), (⟨25, 32⟩, ⟨177, 512⟩, ⟨57571, 65536⟩, ⟨6639, 8192⟩), (⟨13, 16⟩, ⟨87, 256⟩, ⟨57273, 65536⟩, ⟨26737, 32768⟩), (⟨27, 32⟩, ⟨343, 1024⟩, ⟨56985, 65536⟩, ⟨53821, 65536⟩), (⟨7, 8⟩, ⟨337, 1024⟩, ⟨56695, 65536⟩, ⟨54145, 65536⟩), (⟨29, 32⟩, ⟨83, 256⟩, ⟨28207, 32768⟩, ⟨54457, 65536⟩), (⟨15, 16⟩, ⟨327, 1024⟩, ⟨56137, 65536⟩, ⟨54753, 65536⟩), (⟨31, 32⟩, ⟨161, 512⟩, ⟨55863, 65536⟩, ⟨55035, 65536⟩), (⟨1, 1⟩, ⟨317, 1024⟩, ⟨27797, 32768⟩, ⟨55303, 65536⟩)]

theorem cert15_b1_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 311 500).toRat : ℝ) t ≤ (cert15_b1_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 311 500).toRat : ℝ) = (311 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert15_b1_Gp.toRat : ℝ) = (2369 / 1000 : ℝ) := by norm_num [cert15_b1_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (2369 / 1000 : ℝ) - gPoly (311 / 500 : ℝ) t =
      (6143 / 622000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (2447 / 622000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (270739 / 4976000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (1397527 / 9952000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (12649233 / 159232000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (6143 / 622000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (2447 / 622000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (270739 / 4976000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (1397527 / 9952000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (12649233 / 159232000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (2369 / 1000 : ℝ) - gPoly (311 / 500 : ℝ) t =
      (12649233 / 159232000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (2114163 / 2488000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (237951 / 77750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (305259 / 77750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (492759 / 311000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (12649233 / 159232000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (2114163 / 2488000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (237951 / 77750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (305259 / 77750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (492759 / 311000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert15_b1_hpair4_chk : checkHpair4QP (QPair.mkQ 311 500) (QPair.mkQ 11 10) cert15_b1_Gp cert15_b1_ymax cert15_b1_pair1 cert15_b1_non1 = true := by decide
theorem cert15_b1_valid : ∀ j < 14, (cert15_b1_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert15_b1_Bp (by decide) j
theorem cert15_b1_dual_chk : checkDualV2QP 15 (cOfBpQP cert15_b1_Bp) = true := by decide
theorem cert15_b1_B0 : (cert15_b1_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 15 1 :=
  toRat_le_flagB_of_leB (by omega) (cert15_b1_valid 0 (by omega)) (by decide)
theorem cert15_b1_Blast : (cert15_b1_Bp.getD 13 (QPair.ofNat 0)).toRat ≤ flagB 15 14 :=
  toRat_le_flagB_of_leB (by omega) (cert15_b1_valid 13 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_1 : checkL4StepQP 15 1 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_2 : checkL4StepQP 15 2 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_3 : checkL4StepQP 15 3 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_4 : checkL4StepQP 15 4 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_5 : checkL4StepQP 15 5 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_6 : checkL4StepQP 15 6 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_7 : checkL4StepQP 15 7 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_8 : checkL4StepQP 15 8 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_9 : checkL4StepQP 15 9 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_10 : checkL4StepQP 15 10 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_11 : checkL4StepQP 15 11 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_12 : checkL4StepQP 15 12 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b1_step_13 : checkL4StepQP 15 13 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD 13 []) = true := by decide
theorem cert15_b1_steps : ∀ r : Fin 14, 1 ≤ r.1 → checkL4StepQP 15 r.1 (fun j => cert15_b1_Bp.getD j (QPair.ofNat 0)) (cert15_b1_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 11 10) (cert15_b1_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert15_b1_step_1
  | 2 => exact cert15_b1_step_2
  | 3 => exact cert15_b1_step_3
  | 4 => exact cert15_b1_step_4
  | 5 => exact cert15_b1_step_5
  | 6 => exact cert15_b1_step_6
  | 7 => exact cert15_b1_step_7
  | 8 => exact cert15_b1_step_8
  | 9 => exact cert15_b1_step_9
  | 10 => exact cert15_b1_step_10
  | 11 => exact cert15_b1_step_11
  | 12 => exact cert15_b1_step_12
  | 13 => exact cert15_b1_step_13
  | _ + 14 => omega

theorem cert15_b1_pack (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 15} (hall_max : ∀ j : Fin 15, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 15, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (311 / 500 : ℝ)) :
    (∏ i : Fin 15, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 15, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 15 cert15_b1_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 311 500).toRat : ℝ) = (311 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 11 10) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert15_b1_valid cert15_b1_dual_chk cert15_b1_B0 cert15_b1_Blast cert15_b1_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert15_b1_hpair4_chk cert15_b1_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

/-! #### `cert15_b2` (`n = 15`, `S ≤ 319/500`, `M₄ = 139/125`, `Gp = 2389/1000`, gain `+2.9533` nats) -/
def cert15_b2_Bp : List QPair := [⟨1, 14400⟩, ⟨1, 3136⟩, ⟨9, 10816⟩, ⟨1, 576⟩, ⟨25, 7744⟩, ⟨9, 1600⟩, ⟨49, 5184⟩, ⟨257, 16384⟩, ⟨855, 32768⟩, ⟨2877, 65536⟩, ⟨4995, 65536⟩, ⟨9, 64⟩, ⟨169, 576⟩, ⟨49, 64⟩]
def cert15_b2_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨337, 262144⟩, [(⟨265, 262144⟩, ⟨15, 4⟩, false), (⟨337, 262144⟩, ⟨18, 5⟩, false), (⟨1387, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1719, 1048576⟩, [(⟨309, 262144⟩, ⟨37, 10⟩, false), (⟨739, 524288⟩, ⟨15, 4⟩, false), (⟨1719, 1048576⟩, ⟨73, 20⟩, false), (⟨879, 524288⟩, ⟨37, 10⟩, true)]), (⟨119, 65536⟩, [(⟨331, 262144⟩, ⟨15, 4⟩, false), (⟨119, 65536⟩, ⟨37, 10⟩, false), (⟨1943, 1048576⟩, ⟨77, 20⟩, true)]), (⟨1045, 524288⟩, [(⟨353, 262144⟩, ⟨77, 20⟩, false), (⟨1045, 524288⟩, ⟨73, 20⟩, false), (⟨2129, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2831, 1048576⟩, [(⟨1763, 1048576⟩, ⟨73, 20⟩, false), (⟨1015, 524288⟩, ⟨15, 4⟩, false), (⟨2297, 1048576⟩, ⟨37, 10⟩, false), (⟨2831, 1048576⟩, ⟨37, 10⟩, false), (⟨1435, 524288⟩, ⟨15, 4⟩, false)]), (⟨893, 262144⟩, [(⟨693, 524288⟩, ⟨79, 20⟩, false), (⟨1057, 524288⟩, ⟨15, 4⟩, false), (⟨2843, 1048576⟩, ⟨15, 4⟩, false), (⟨893, 262144⟩, ⟨77, 20⟩, false), (⟨3611, 1048576⟩, ⟨81, 20⟩, false)]), (⟨4313, 1048576⟩, [(⟨1233, 524288⟩, ⟨37, 10⟩, false), (⟨1695, 524288⟩, ⟨39, 10⟩, false), (⟨963, 262144⟩, ⟨39, 10⟩, false), (⟨4313, 1048576⟩, ⟨15, 4⟩, false), (⟨17, 4096⟩, ⟨39, 10⟩, false)]), (⟨2527, 524288⟩, [(⟨425, 262144⟩, ⟨81, 20⟩, false), (⟨1409, 524288⟩, ⟨15, 4⟩, false), (⟨123, 32768⟩, ⟨77, 20⟩, false), (⟨2527, 524288⟩, ⟨37, 10⟩, false), (⟨5093, 1048576⟩, ⟨91, 20⟩, true)]), (⟨5425, 1048576⟩, [(⟨889, 524288⟩, ⟨4, 1⟩, false), (⟨1497, 524288⟩, ⟨4, 1⟩, false), (⟨2105, 524288⟩, ⟨39, 10⟩, false), (⟨5425, 1048576⟩, ⟨79, 20⟩, false), (⟨683, 131072⟩, ⟨23, 4⟩, true)]), (⟨1449, 262144⟩, [(⟨211, 131072⟩, ⟨83, 20⟩, false), (⟨1417, 524288⟩, ⟨81, 20⟩, false), (⟨995, 262144⟩, ⟨4, 1⟩, false), (⟨5125, 1048576⟩, ⟨81, 20⟩, false)]), (⟨6537, 1048576⟩, [(⟨2631, 1048576⟩, ⟨15, 4⟩, false), (⟨923, 262144⟩, ⟨81, 20⟩, false), (⟨2377, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨171, 131072⟩, [(⟨767, 524288⟩, ⟨73, 20⟩, false)]), (⟨501, 262144⟩, [(⟨1467, 1048576⟩, ⟨37, 10⟩, false), (⟨501, 262144⟩, ⟨18, 5⟩, false), (⟨1085, 524288⟩, ⟨37, 10⟩, true)]), (⟨3277, 1048576⟩, [(⟨65, 32768⟩, ⟨18, 5⟩, false), (⟨2379, 1048576⟩, ⟨15, 4⟩, false), (⟨1339, 524288⟩, ⟨18, 5⟩, false), (⟨3277, 1048576⟩, ⟨73, 20⟩, false), (⟨105, 32768⟩, ⟨37, 10⟩, true), (⟨3443, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1957, 524288⟩, [(⟨1193, 524288⟩, ⟨15, 4⟩, false), (⟨1575, 524288⟩, ⟨15, 4⟩, false), (⟨3341, 1048576⟩, ⟨15, 4⟩, false), (⟨883, 262144⟩, ⟨37, 10⟩, false), (⟨1957, 524288⟩, ⟨37, 10⟩, false), (⟨255, 65536⟩, ⟨37, 10⟩, true)]), (⟨2275, 524288⟩, [(⟨673, 262144⟩, ⟨73, 20⟩, false), (⟨2275, 524288⟩, ⟨37, 10⟩, false), (⟨1179, 262144⟩, ⟨15, 4⟩, false)]), (⟨2911, 524288⟩, [(⟨3305, 1048576⟩, ⟨37, 10⟩, false), (⟨1141, 262144⟩, ⟨15, 4⟩, false), (⟨2911, 524288⟩, ⟨15, 4⟩, false), (⟨1497, 262144⟩, ⟨4, 1⟩, false)]), (⟨3547, 524288⟩, [(⟨1959, 524288⟩, ⟨73, 20⟩, false), (⟨2753, 524288⟩, ⟨77, 20⟩, false), (⟨1575, 262144⟩, ⟨39, 10⟩, false), (⟨3547, 524288⟩, ⟨15, 4⟩, false), (⟨1815, 262144⟩, ⟨39, 10⟩, false)]), (⟨8367, 1048576⟩, [(⟨2265, 524288⟩, ⟨73, 20⟩, false), (⟨403, 65536⟩, ⟨77, 20⟩, false), (⟨8367, 1048576⟩, ⟨37, 10⟩, false), (⟨8533, 1048576⟩, ⟨23, 5⟩, true)]), (⟨2251, 262144⟩, [(⟨1377, 524288⟩, ⟨83, 20⟩, false), (⟨4837, 1048576⟩, ⟨4, 1⟩, false), (⟨865, 131072⟩, ⟨39, 10⟩, false), (⟨2251, 262144⟩, ⟨79, 20⟩, false), (⟨4541, 524288⟩, ⟨117, 20⟩, true)]), (⟨1205, 131072⟩, [(⟨649, 262144⟩, ⟨43, 10⟩, false), (⟨2273, 524288⟩, ⟨81, 20⟩, false), (⟨203, 32768⟩, ⟨4, 1⟩, false), (⟨8445, 1048576⟩, ⟨81, 20⟩, false)]), (⟨341, 32768⟩, [(⟨4209, 1048576⟩, ⟨77, 20⟩, false), (⟨6009, 1048576⟩, ⟨83, 20⟩, false), (⟨7809, 1048576⟩, ⟨83, 20⟩, false)])],
  [(⟨63, 32768⟩, [(⟨2329, 1048576⟩, ⟨18, 5⟩, false)]), (⟨1563, 524288⟩, [(⟨1563, 524288⟩, ⟨18, 5⟩, false), (⟨3439, 1048576⟩, ⟨73, 20⟩, true)]), (⟨2673, 524288⟩, [(⟨201, 65536⟩, ⟨18, 5⟩, false), (⟨4281, 1048576⟩, ⟨18, 5⟩, false), (⟨2673, 524288⟩, ⟨73, 20⟩, false), (⟨5659, 1048576⟩, ⟨73, 20⟩, true)]), (⟨807, 131072⟩, [(⟨939, 262144⟩, ⟨15, 4⟩, false), (⟨2553, 524288⟩, ⟨15, 4⟩, false), (⟨5781, 1048576⟩, ⟨37, 10⟩, false), (⟨807, 131072⟩, ⟨37, 10⟩, false), (⟨6769, 1048576⟩, ⟨37, 10⟩, true)]), (⟨7567, 1048576⟩, [(⟨537, 131072⟩, ⟨73, 20⟩, false), (⟨7567, 1048576⟩, ⟨73, 20⟩, false), (⟨985, 131072⟩, ⟨15, 4⟩, false)]), (⟨2447, 262144⟩, [(⟨5377, 1048576⟩, ⟨15, 4⟩, false), (⟨3791, 524288⟩, ⟨15, 4⟩, false), (⟨2447, 262144⟩, ⟨15, 4⟩, false), (⟨10101, 1048576⟩, ⟨4, 1⟩, false)]), (⟨5449, 524288⟩, [(⟨5917, 1048576⟩, ⟨73, 20⟩, false), (⟨5449, 524288⟩, ⟨15, 4⟩, false), (⟨11211, 1048576⟩, ⟨79, 20⟩, false)]), (⟨12009, 1048576⟩, [(⟨3229, 524288⟩, ⟨37, 10⟩, false), (⟨4617, 524288⟩, ⟨79, 20⟩, false), (⟨5311, 524288⟩, ⟨79, 20⟩, false), (⟨12009, 1048576⟩, ⟨77, 20⟩, false), (⟨6161, 524288⟩, ⟨79, 20⟩, false)]), (⟨7115, 524288⟩, [(⟨3769, 524288⟩, ⟨73, 20⟩, false), (⟨2721, 262144⟩, ⟨77, 20⟩, false), (⟨12557, 1048576⟩, ⟨77, 20⟩, false), (⟨7115, 524288⟩, ⟨39, 10⟩, false), (⟨14543, 1048576⟩, ⟨93, 20⟩, true)]), (⟨14785, 1048576⟩, [(⟨135, 32768⟩, ⟨17, 4⟩, false), (⟨61, 8192⟩, ⟨4, 1⟩, false), (⟨353, 32768⟩, ⟨39, 10⟩, false), (⟨14785, 1048576⟩, ⟨79, 20⟩, false), (⟨7549, 524288⟩, ⟨23, 4⟩, true)]), (⟨3835, 262144⟩, [(⟨539, 131072⟩, ⟨43, 10⟩, false), (⟨61, 8192⟩, ⟨81, 20⟩, false), (⟨1413, 131072⟩, ⟨39, 10⟩, false), (⟨14799, 1048576⟩, ⟨4, 1⟩, false)]), (⟨16451, 1048576⟩, [(⟨7515, 1048576⟩, ⟨37, 10⟩, false), (⟨85, 8192⟩, ⟨4, 1⟩, false), (⟨3561, 262144⟩, ⟨4, 1⟩, false)]), (⟨1167, 65536⟩, [(⟨867, 131072⟩, ⟨39, 10⟩, false), (⟨5017, 524288⟩, ⟨83, 20⟩, false), (⟨13133, 1048576⟩, ⟨83, 20⟩, false)])],
  [(⟨657, 131072⟩, [(⟨657, 131072⟩, ⟨18, 5⟩, false), (⟨2721, 524288⟩, ⟨73, 20⟩, true), (⟨5629, 1048576⟩, ⟨18, 5⟩, true)]), (⟨4673, 524288⟩, [(⟨671, 131072⟩, ⟨37, 10⟩, false), (⟨7357, 1048576⟩, ⟨73, 20⟩, false), (⟨4673, 524288⟩, ⟨73, 20⟩, false), (⟨9719, 1048576⟩, ⟨37, 10⟩, true)]), (⟨3359, 262144⟩, [(⟨7373, 1048576⟩, ⟨73, 20⟩, false), (⟨1111, 131072⟩, ⟨39, 10⟩, false), (⟨2601, 262144⟩, ⟨73, 20⟩, false), (⟨3359, 262144⟩, ⟨37, 10⟩, false), (⟨13809, 1048576⟩, ⟨15, 4⟩, false)]), (⟨8763, 524288⟩, [(⟨9377, 1048576⟩, ⟨15, 4⟩, false), (⟨3363, 262144⟩, ⟨15, 4⟩, false), (⟨8763, 524288⟩, ⟨77, 20⟩, false), (⟨17899, 1048576⟩, ⟨4, 1⟩, false)]), (⟨1351, 65536⟩, [(⟨5691, 524288⟩, ⟨73, 20⟩, false), (⟨16499, 1048576⟩, ⟨39, 10⟩, false), (⟨9529, 524288⟩, ⟨39, 10⟩, false), (⟨1351, 65536⟩, ⟨15, 4⟩, false), (⟨21989, 1048576⟩, ⟨77, 20⟩, false)]), (⟨25707, 1048576⟩, [(⟨3613, 524288⟩, ⟨81, 20⟩, false), (⟨6693, 524288⟩, ⟨15, 4⟩, false), (⟨9773, 524288⟩, ⟨15, 4⟩, false), (⟨11313, 524288⟩, ⟨77, 20⟩, false), (⟨25707, 1048576⟩, ⟨39, 10⟩, false), (⟨815, 32768⟩, ⟨24, 5⟩, true)]), (⟨13109, 524288⟩, [(⟨3673, 524288⟩, ⟨43, 10⟩, false), (⟨3409, 262144⟩, ⟨81, 20⟩, false), (⟨19927, 1048576⟩, ⟨39, 10⟩, false), (⟨13109, 524288⟩, ⟨79, 20⟩, false), (⟨26591, 1048576⟩, ⟨119, 20⟩, true)]), (⟨13365, 524288⟩, [(⟨3685, 524288⟩, ⟨87, 20⟩, false), (⟨6847, 524288⟩, ⟨81, 20⟩, false), (⟨10009, 524288⟩, ⟨39, 10⟩, false), (⟨13171, 524288⟩, ⟨79, 20⟩, false)]), (⟨3469, 131072⟩, [(⟨3613, 524288⟩, ⟨87, 20⟩, false), (⟨3357, 262144⟩, ⟨81, 20⟩, false), (⟨19629, 1048576⟩, ⟨79, 20⟩, false), (⟨12915, 524288⟩, ⟨79, 20⟩, false)]), (⟨14899, 524288⟩, [(⟨403, 32768⟩, ⟨15, 4⟩, false), (⟨4713, 262144⟩, ⟨4, 1⟩, false), (⟨3101, 131072⟩, ⟨4, 1⟩, false)]), (⟨1059, 32768⟩, [(⟨5919, 524288⟩, ⟨39, 10⟩, false), (⟨4325, 262144⟩, ⟨83, 20⟩, false), (⟨11381, 524288⟩, ⟨81, 20⟩, false)])],
  [],
  [],
  [],
]
def cert15_b2_ymax : QPair := ⟨251, 512⟩
def cert15_b2_Gp : QPair := ⟨2389, 1000⟩
def cert15_b2_pair1 : List (QPair × QPair × QPair) := [(⟨251, 4096⟩, ⟨1, 1⟩, ⟨25027, 65536⟩), (⟨753, 8192⟩, ⟨65435, 65536⟩, ⟨14189, 32768⟩), (⟨1757, 16384⟩, ⟨65319, 65536⟩, ⟨3717, 8192⟩), (⟨251, 2048⟩, ⟨2039, 2048⟩, ⟨30947, 65536⟩), (⟨2259, 16384⟩, ⟨4073, 4096⟩, ⟨16021, 32768⟩), (⟨4769, 32768⟩, ⟨65081, 65536⟩, ⟨32551, 65536⟩), (⟨1255, 8192⟩, ⟨65035, 65536⟩, ⟨33039, 65536⟩), (⟨5271, 32768⟩, ⟨64987, 65536⟩, ⟨33507, 65536⟩), (⟨10793, 65536⟩, ⟨32469, 32768⟩, ⟨16867, 32768⟩), (⟨2761, 16384⟩, ⟨4057, 4096⟩, ⟨8489, 16384⟩), (⟨11295, 65536⟩, ⟨64887, 65536⟩, ⟨17087, 32768⟩), (⟨5773, 32768⟩, ⟨64861, 65536⟩, ⟨8597, 16384⟩), (⟨11797, 65536⟩, ⟨32417, 32768⟩, ⟨17299, 32768⟩), (⟨753, 4096⟩, ⟨64807, 65536⟩, ⟨8701, 16384⟩), (⟨24347, 131072⟩, ⟨16195, 16384⟩, ⟨34905, 65536⟩), (⟨12299, 65536⟩, ⟨32383, 32768⟩, ⟨17503, 32768⟩), (⟨24849, 131072⟩, ⟨4047, 4096⟩, ⟨17553, 32768⟩), (⟨6275, 32768⟩, ⟨32369, 32768⟩, ⟨35205, 65536⟩), (⟨25351, 131072⟩, ⟨16181, 16384⟩, ⟨35303, 65536⟩), (⟨12801, 65536⟩, ⟨32355, 32768⟩, ⟨4425, 8192⟩), (⟨25853, 131072⟩, ⟨64695, 65536⟩, ⟨4437, 8192⟩), (⟨3263, 16384⟩, ⟨64681, 65536⟩, ⟨4449, 8192⟩), (⟨26355, 131072⟩, ⟨64667, 65536⟩, ⟨35687, 65536⟩), (⟨13303, 65536⟩, ⟨16163, 16384⟩, ⟨35781, 65536⟩), (⟨53463, 262144⟩, ⟨32319, 32768⟩, ⟨35827, 65536⟩), (⟨26857, 131072⟩, ⟨32315, 32768⟩, ⟨17937, 32768⟩), (⟨53965, 262144⟩, ⟨64623, 65536⟩, ⟨2245, 4096⟩), (⟨6777, 32768⟩, ⟨8077, 8192⟩, ⟨17983, 32768⟩), (⟨54467, 262144⟩, ⟨2019, 2048⟩, ⟨9003, 16384⟩), (⟨27359, 131072⟩, ⟨64601, 65536⟩, ⟨18029, 32768⟩), (⟨54969, 262144⟩, ⟨64593, 65536⟩, ⟨36103, 65536⟩), (⟨13805, 65536⟩, ⟨32293, 32768⟩, ⟨36149, 65536⟩), (⟨55471, 262144⟩, ⟨32289, 32768⟩, ⟨18097, 32768⟩), (⟨27861, 131072⟩, ⟨64571, 65536⟩, ⟨36239, 65536⟩), (⟨55973, 262144⟩, ⟨64563, 65536⟩, ⟨9071, 16384⟩), (⟨1757, 8192⟩, ⟨16139, 16384⟩, ⟨4541, 8192⟩), (⟨56475, 262144⟩, ⟨16137, 16384⟩, ⟨36373, 65536⟩), (⟨28363, 131072⟩, ⟨64541, 65536⟩, ⟨36417, 65536⟩), (⟨56977, 262144⟩, ⟨64533, 65536⟩, ⟨36461, 65536⟩), (⟨14307, 65536⟩, ⟨64525, 65536⟩, ⟨36505, 65536⟩), (⟨114707, 524288⟩, ⟨32259, 32768⟩, ⟨36527, 65536⟩), (⟨57479, 262144⟩, ⟨32257, 32768⟩, ⟨9137, 16384⟩), (⟨115209, 524288⟩, ⟨32255, 32768⟩, ⟨18285, 32768⟩), (⟨28865, 131072⟩, ⟨32253, 32768⟩, ⟨2287, 4096⟩), (⟨57981, 262144⟩, ⟨32251, 32768⟩, ⟨36635, 65536⟩), (⟨116213, 524288⟩, ⟨64495, 65536⟩, ⟨36657, 65536⟩), (⟨7279, 32768⟩, ⟨64491, 65536⟩, ⟨36679, 65536⟩), (⟨116715, 524288⟩, ⟨64487, 65536⟩, ⟨9175, 16384⟩), (⟨58483, 262144⟩, ⟨64483, 65536⟩, ⟨18361, 32768⟩), (⟨117217, 524288⟩, ⟨64479, 65536⟩, ⟨36743, 65536⟩), (⟨29367, 131072⟩, ⟨64475, 65536⟩, ⟨36765, 65536⟩), (⟨117719, 524288⟩, ⟨64471, 65536⟩, ⟨18393, 32768⟩), (⟨58985, 262144⟩, ⟨64467, 65536⟩, ⟨36807, 65536⟩), (⟨118221, 524288⟩, ⟨64463, 65536⟩, ⟨36829, 65536⟩), (⟨14809, 65536⟩, ⟨16115, 16384⟩, ⟨18425, 32768⟩), (⟨118723, 524288⟩, ⟨8057, 8192⟩, ⟨36871, 65536⟩), (⟨59487, 262144⟩, ⟨16113, 16384⟩, ⟨9223, 16384⟩), (⟨119225, 524288⟩, ⟨1007, 1024⟩, ⟨36913, 65536⟩), (⟨29869, 131072⟩, ⟨16111, 16384⟩, ⟨18467, 32768⟩), (⟨119727, 524288⟩, ⟨8055, 8192⟩, ⟨36955, 65536⟩), (⟨59989, 262144⟩, ⟨16109, 16384⟩, ⟨2311, 4096⟩), (⟨120229, 524288⟩, ⟨4027, 4096⟩, ⟨36997, 65536⟩), (⟨3765, 16384⟩, ⟨16107, 16384⟩, ⟨18509, 32768⟩), (⟨120731, 524288⟩, ⟨8053, 8192⟩, ⟨37039, 65536⟩), (⟨60491, 262144⟩, ⟨16105, 16384⟩, ⟨9265, 16384⟩), (⟨121233, 524288⟩, ⟨2013, 2048⟩, ⟨37081, 65536⟩), (⟨30371, 131072⟩, ⟨16103, 16384⟩, ⟨18551, 32768⟩), (⟨121735, 524288⟩, ⟨8051, 8192⟩, ⟨18561, 32768⟩), (⟨60993, 262144⟩, ⟨16101, 16384⟩, ⟨37143, 65536⟩), (⟨122237, 524288⟩, ⟨4025, 4096⟩, ⟨9291, 16384⟩), (⟨15311, 65536⟩, ⟨16099, 16384⟩, ⟨581, 1024⟩), (⟨122739, 524288⟩, ⟨8049, 8192⟩, ⟨37205, 65536⟩), (⟨61495, 262144⟩, ⟨16097, 16384⟩, ⟨37225, 65536⟩), (⟨123241, 524288⟩, ⟨503, 512⟩, ⟨18623, 32768⟩), (⟨30873, 131072⟩, ⟨16095, 16384⟩, ⟨18633, 32768⟩), (⟨123743, 524288⟩, ⟨8047, 8192⟩, ⟨37287, 65536⟩), (⟨61997, 262144⟩, ⟨16093, 16384⟩, ⟨37307, 65536⟩), (⟨124245, 524288⟩, ⟨4023, 4096⟩, ⟨37327, 65536⟩), (⟨7781, 32768⟩, ⟨16091, 16384⟩, ⟨9337, 16384⟩), (⟨124747, 524288⟩, ⟨8045, 8192⟩, ⟨4671, 8192⟩), (⟨62499, 262144⟩, ⟨16089, 16384⟩, ⟨9347, 16384⟩), (⟨125249, 524288⟩, ⟨2011, 2048⟩, ⟨1169, 2048⟩), (⟨31375, 131072⟩, ⟨16087, 16384⟩, ⟨37429, 65536⟩), (⟨125751, 524288⟩, ⟨8043, 8192⟩, ⟨37449, 65536⟩), (⟨63001, 262144⟩, ⟨16085, 16384⟩, ⟨37469, 65536⟩), (⟨126253, 524288⟩, ⟨4021, 4096⟩, ⟨37489, 65536⟩), (⟨15813, 65536⟩, ⟨16083, 16384⟩, ⟨37509, 65536⟩), (⟨126755, 524288⟩, ⟨8041, 8192⟩, ⟨37529, 65536⟩), (⟨63503, 262144⟩, ⟨16081, 16384⟩, ⟨37549, 65536⟩), (⟨127257, 524288⟩, ⟨1005, 1024⟩, ⟨37569, 65536⟩), (⟨31877, 131072⟩, ⟨16079, 16384⟩, ⟨9397, 16384⟩), (⟨127759, 524288⟩, ⟨8039, 8192⟩, ⟨4701, 8192⟩), (⟨64005, 262144⟩, ⟨64307, 65536⟩, ⟨9407, 16384⟩), (⟨251, 1024⟩, ⟨64303, 65536⟩, ⟨37667, 65536⟩), (⟨64507, 262144⟩, ⟨64295, 65536⟩, ⟨37707, 65536⟩), (⟨32379, 131072⟩, ⟨64287, 65536⟩, ⟨18873, 32768⟩), (⟨65009, 262144⟩, ⟨64279, 65536⟩, ⟨37785, 65536⟩), (⟨16315, 65536⟩, ⟨32135, 32768⟩, ⟨591, 1024⟩), (⟨65511, 262144⟩, ⟨32131, 32768⟩, ⟨37863, 65536⟩), (⟨32881, 131072⟩, ⟨32127, 32768⟩, ⟨37901, 65536⟩), (⟨66013, 262144⟩, ⟨32123, 32768⟩, ⟨9485, 16384⟩), (⟨8283, 32768⟩, ⟨64237, 65536⟩, ⟨18989, 32768⟩), (⟨66515, 262144⟩, ⟨64229, 65536⟩, ⟨297, 512⟩), (⟨33383, 131072⟩, ⟨16055, 16384⟩, ⟨19027, 32768⟩), (⟨67017, 262144⟩, ⟨16053, 16384⟩, ⟨9523, 16384⟩), (⟨16817, 65536⟩, ⟨16051, 16384⟩, ⟨19065, 32768⟩), (⟨67519, 262144⟩, ⟨64195, 65536⟩, ⟨4771, 8192⟩), (⟨33885, 131072⟩, ⟨64187, 65536⟩, ⟨38205, 65536⟩), (⟨68021, 262144⟩, ⟨32089, 32768⟩, ⟨38243, 65536⟩), (⟨4267, 16384⟩, ⟨32085, 32768⟩, ⟨4785, 8192⟩), (⟨34387, 131072⟩, ⟨64161, 65536⟩, ⟨19177, 32768⟩), (⟨17319, 65536⟩, ⟨4009, 4096⟩, ⟨9607, 16384⟩), (⟨34889, 131072⟩, ⟨64127, 65536⟩, ⟨38501, 65536⟩), (⟨8785, 32768⟩, ⟨32055, 32768⟩, ⟨19287, 32768⟩), (⟨35391, 131072⟩, ⟨64093, 65536⟩, ⟨19323, 32768⟩), (⟨17821, 65536⟩, ⟨64075, 65536⟩, ⟨19359, 32768⟩), (⟨35893, 131072⟩, ⟨32029, 32768⟩, ⟨38789, 65536⟩), (⟨2259, 8192⟩, ⟨8005, 8192⟩, ⟨9715, 16384⟩), (⟨36395, 131072⟩, ⟨64023, 65536⟩, ⟨19465, 32768⟩), (⟨18323, 65536⟩, ⟨64005, 65536⟩, ⟨4875, 8192⟩), (⟨9287, 32768⟩, ⟨63987, 65536⟩, ⟨19569, 32768⟩), (⟨18825, 65536⟩, ⟨3997, 4096⟩, ⟨19637, 32768⟩), (⟨4769, 16384⟩, ⟨15979, 16384⟩, ⟨39409, 65536⟩), (⟨19327, 65536⟩, ⟨7985, 8192⟩, ⟨19771, 32768⟩), (⟨9789, 32768⟩, ⟨63843, 65536⟩, ⟨19837, 32768⟩), (⟨19829, 65536⟩, ⟨63807, 65536⟩, ⟨39803, 65536⟩), (⟨1255, 4096⟩, ⟨31885, 32768⟩, ⟨39931, 65536⟩), (⟨10291, 32768⟩, ⟨15933, 16384⟩, ⟨40183, 65536⟩), (⟨5271, 16384⟩, ⟨63657, 65536⟩, ⟨40429, 65536⟩), (⟨10793, 32768⟩, ⟨63581, 65536⟩, ⟨40669, 65536⟩), (⟨2761, 8192⟩, ⟨63503, 65536⟩, ⟨40903, 65536⟩), (⟨5773, 16384⟩, ⟨63425, 65536⟩, ⟨10339, 16384⟩), (⟨753, 2048⟩, ⟨63265, 65536⟩, ⟨20895, 32768⟩), (⟨6275, 16384⟩, ⟨31551, 32768⟩, ⟨21103, 32768⟩), (⟨3263, 8192⟩, ⟨62935, 65536⟩, ⟨10651, 16384⟩), (⟨1757, 4096⟩, ⟨62763, 65536⟩, ⟨43355, 65536⟩), (⟨3765, 8192⟩, ⟨31205, 32768⟩, ⟨44051, 65536⟩), (⟨251, 512⟩, ⟨31021, 32768⟩, ⟨44699, 65536⟩)]
def cert15_b2_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨251, 512⟩, ⟨65863, 65536⟩, ⟨10979, 32768⟩), (⟨1, 16⟩, ⟨251, 512⟩, ⟨65497, 65536⟩, ⟨27391, 65536⟩), (⟨3, 32⟩, ⟨125, 256⟩, ⟨65133, 65536⟩, ⟨7763, 16384⟩), (⟨1, 8⟩, ⟨249, 512⟩, ⟨16193, 16384⟩, ⟨33857, 65536⟩), (⟨5, 32⟩, ⟨495, 1024⟩, ⟨64413, 65536⟩, ⟨36137, 65536⟩), (⟨3, 16⟩, ⟨123, 256⟩, ⟨8007, 8192⟩, ⟨38059, 65536⟩), (⟨7, 32⟩, ⟨61, 128⟩, ⟨15925, 16384⟩, ⟨39717, 65536⟩), (⟨1, 4⟩, ⟨483, 1024⟩, ⟨63343, 65536⟩, ⟨41171, 65536⟩), (⟨9, 32⟩, ⟨239, 512⟩, ⟨62989, 65536⟩, ⟨42463, 65536⟩), (⟨5, 16⟩, ⟨473, 1024⟩, ⟨31319, 32768⟩, ⟨43623, 65536⟩), (⟨11, 32⟩, ⟨467, 1024⟩, ⟨31143, 32768⟩, ⟨44671, 65536⟩), (⟨3, 8⟩, ⟨461, 1024⟩, ⟨61937, 65536⟩, ⟨45625, 65536⟩), (⟨13, 32⟩, ⟨455, 1024⟩, ⟨61591, 65536⟩, ⟨11625, 16384⟩), (⟨7, 16⟩, ⟨449, 1024⟩, ⟨61249, 65536⟩, ⟨5913, 8192⟩), (⟨15, 32⟩, ⟨443, 1024⟩, ⟨30455, 32768⟩, ⟨48047, 65536⟩), (⟨1, 2⟩, ⟨437, 1024⟩, ⟨60575, 65536⟩, ⟨1523, 2048⟩), (⟨17, 32⟩, ⟨215, 512⟩, ⟨60239, 65536⟩, ⟨24687, 32768⟩), (⟨35, 64⟩, ⟨53, 128⟩, ⟨59855, 65536⟩, ⟨24835, 32768⟩), (⟨9, 16⟩, ⟨421, 1024⟩, ⟨29847, 32768⟩, ⟨12491, 16384⟩), (⟨37, 64⟩, ⟨209, 512⟩, ⟨29767, 32768⟩, ⟨50247, 65536⟩), (⟨19, 32⟩, ⟨207, 512⟩, ⟨29685, 32768⟩, ⟨50519, 65536⟩), (⟨39, 64⟩, ⟨411, 1024⟩, ⟨14803, 16384⟩, ⟨1587, 2048⟩), (⟨5, 8⟩, ⟨51, 128⟩, ⟨59055, 65536⟩, ⟨51041, 65536⟩), (⟨41, 64⟩, ⟨405, 1024⟩, ⟨29449, 32768⟩, ⟨25645, 32768⟩), (⟨21, 32⟩, ⟨201, 512⟩, ⟨58743, 65536⟩, ⟨12883, 16384⟩), (⟨43, 64⟩, ⟨399, 1024⟩, ⟨58589, 65536⟩, ⟨25883, 32768⟩), (⟨11, 16⟩, ⟨99, 256⟩, ⟨58435, 65536⟩, ⟨51993, 65536⟩), (⟨45, 64⟩, ⟨49, 128⟩, ⟨58277, 65536⟩, ⟨26105, 32768⟩), (⟨23, 32⟩, ⟨389, 1024⟩, ⟨29063, 32768⟩, ⟨6553, 8192⟩), (⟨47, 64⟩, ⟨193, 512⟩, ⟨57975, 65536⟩, ⟨6579, 8192⟩), (⟨3, 4⟩, ⟨383, 1024⟩, ⟨57825, 65536⟩, ⟨52833, 65536⟩), (⟨49, 64⟩, ⟨95, 256⟩, ⟨14419, 16384⟩, ⟨53029, 65536⟩), (⟨25, 32⟩, ⟨377, 1024⟩, ⟨7191, 8192⟩, ⟨13305, 16384⟩), (⟨51, 64⟩, ⟨187, 512⟩, ⟨57381, 65536⟩, ⟨53405, 65536⟩), (⟨13, 16⟩, ⟨371, 1024⟩, ⟨57235, 65536⟩, ⟨53585, 65536⟩), (⟨53, 64⟩, ⟨23, 64⟩, ⟨28545, 32768⟩, ⟨53761, 65536⟩), (⟨27, 32⟩, ⟨365, 1024⟩, ⟨28473, 32768⟩, ⟨53931, 65536⟩), (⟨7, 8⟩, ⟨181, 512⟩, ⟨56835, 65536⟩, ⟨53, 64⟩), (⟨29, 32⟩, ⟨357, 1024⟩, ⟨28277, 32768⟩, ⟨54587, 65536⟩), (⟨15, 16⟩, ⟨351, 1024⟩, ⟨56273, 65536⟩, ⟨27441, 32768⟩), (⟨31, 32⟩, ⟨173, 512⟩, ⟨875, 1024⟩, ⟨55167, 65536⟩), (⟨1, 1⟩, ⟨85, 256⟩, ⟨55725, 65536⟩, ⟨27717, 32768⟩)]

theorem cert15_b2_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 319 500).toRat : ℝ) t ≤ (cert15_b2_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 319 500).toRat : ℝ) = (319 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert15_b2_Gp.toRat : ℝ) = (2389 / 1000 : ℝ) := by norm_num [cert15_b2_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (2389 / 1000 : ℝ) - gPoly (319 / 500 : ℝ) t =
      (7807 / 638000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (2103 / 638000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (187611 / 5104000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (108093 / 928000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (11458217 / 163328000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (7807 / 638000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (2103 / 638000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (187611 / 5104000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (108093 / 928000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (11458217 / 163328000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (2389 / 1000 : ℝ) - gPoly (319 / 500 : ℝ) t =
      (11458217 / 163328000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1972787 / 2552000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (114537 / 39875 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (298591 / 79750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (486091 / 319000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (11458217 / 163328000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1972787 / 2552000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (114537 / 39875 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (298591 / 79750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (486091 / 319000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert15_b2_hpair4_chk : checkHpair4QP (QPair.mkQ 319 500) (QPair.mkQ 139 125) cert15_b2_Gp cert15_b2_ymax cert15_b2_pair1 cert15_b2_non1 = true := by decide
theorem cert15_b2_valid : ∀ j < 14, (cert15_b2_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert15_b2_Bp (by decide) j
theorem cert15_b2_dual_chk : checkDualV2QP 15 (cOfBpQP cert15_b2_Bp) = true := by decide
theorem cert15_b2_B0 : (cert15_b2_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 15 1 :=
  toRat_le_flagB_of_leB (by omega) (cert15_b2_valid 0 (by omega)) (by decide)
theorem cert15_b2_Blast : (cert15_b2_Bp.getD 13 (QPair.ofNat 0)).toRat ≤ flagB 15 14 :=
  toRat_le_flagB_of_leB (by omega) (cert15_b2_valid 13 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_1 : checkL4StepQP 15 1 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_2 : checkL4StepQP 15 2 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_3 : checkL4StepQP 15 3 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_4 : checkL4StepQP 15 4 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_5 : checkL4StepQP 15 5 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_6 : checkL4StepQP 15 6 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_7 : checkL4StepQP 15 7 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_8 : checkL4StepQP 15 8 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_9 : checkL4StepQP 15 9 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_10 : checkL4StepQP 15 10 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_11 : checkL4StepQP 15 11 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_12 : checkL4StepQP 15 12 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert15_b2_step_13 : checkL4StepQP 15 13 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD 13 []) = true := by decide
theorem cert15_b2_steps : ∀ r : Fin 14, 1 ≤ r.1 → checkL4StepQP 15 r.1 (fun j => cert15_b2_Bp.getD j (QPair.ofNat 0)) (cert15_b2_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 139 125) (cert15_b2_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert15_b2_step_1
  | 2 => exact cert15_b2_step_2
  | 3 => exact cert15_b2_step_3
  | 4 => exact cert15_b2_step_4
  | 5 => exact cert15_b2_step_5
  | 6 => exact cert15_b2_step_6
  | 7 => exact cert15_b2_step_7
  | 8 => exact cert15_b2_step_8
  | 9 => exact cert15_b2_step_9
  | 10 => exact cert15_b2_step_10
  | 11 => exact cert15_b2_step_11
  | 12 => exact cert15_b2_step_12
  | 13 => exact cert15_b2_step_13
  | _ + 14 => omega

theorem cert15_b2_pack (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 15} (hall_max : ∀ j : Fin 15, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 15, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (319 / 500 : ℝ)) :
    (∏ i : Fin 15, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 15, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 15 cert15_b2_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 319 500).toRat : ℝ) = (319 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 139 125) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert15_b2_valid cert15_b2_dual_chk cert15_b2_B0 cert15_b2_Blast cert15_b2_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert15_b2_hpair4_chk cert15_b2_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

/-! #### Unconditional `L₄` Bound, Threshold & Assembler for `k = 16` (`n = 15`, `log B = 492.50`) -/

def effPow15 : ℚ :=
  ((1133 : ℚ) * flagKL4 15 cert15_b0_Bp) ^ 15

def effPow15QP : QPair :=
  QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat 1133) (flagKL4QP 15 cert15_b0_Bp))) 15

theorem effPow15QP_valid : effPow15QP.valid := by
  unfold effPow15QP
  exact QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 1133) (flagKL4QP_valid (n := 15) (by omega) cert15_b0_valid))) 15

theorem toRat_effPow15QP : effPow15QP.toRat = effPow15 := by
  unfold effPow15QP effPow15
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 1133) (flagKL4QP_valid (n := 15) (by omega) cert15_b0_valid)), QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKL4QP (n := 15) (by omega) cert15_b0_valid]; norm_num

theorem effPow15_nonneg : 0 ≤ effPow15 := by
  unfold effPow15
  have hk := le_of_lt (flagKL4_pos_of_check cert15_b0_valid cert15_b0_dual_chk)
  positivity

theorem effPow15_le_b1 : effPow15 ≤ ((2 * (151 / 250 : ℚ)) ^ 15 * (1327 : ℚ) ^ 12 * (19992331 : ℚ)) * (flagKL4 15 cert15_b1_Bp) ^ 15 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 151 125).valid) 15) (QPair.powNat_valid (QPair.ofNat_valid 1327) 12)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 19992331)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 15) (by omega) cert15_b1_valid) 15)
  refine le_of_qpair_le effPow15QP_valid (QPair.reduce_valid hv3) toRat_effPow15QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 15) (by omega) cert15_b1_valid]; norm_num

theorem effPow15_le_b2 : effPow15 ≤ ((2 * (311 / 500 : ℚ)) ^ 15 * (1327 : ℚ) ^ 12 * (19992331 : ℚ)) * (flagKL4 15 cert15_b2_Bp) ^ 15 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 311 250).valid) 15) (QPair.powNat_valid (QPair.ofNat_valid 1327) 12)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 19992331)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 15) (by omega) cert15_b2_valid) 15)
  refine le_of_qpair_le effPow15QP_valid (QPair.reduce_valid hv3) toRat_effPow15QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 15) (by omega) cert15_b2_valid]; norm_num

theorem effPow15_le_dc : effPow15 ≤ ((2 * (319 / 500 : ℚ)) ^ 15 * (1327 : ℚ) ^ 12 * (19992331 : ℚ)) * (flagKDual 15) ^ 15 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 319 250).valid) 15) (QPair.powNat_valid (QPair.ofNat_valid 1327) 12)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 19992331)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKDualQP_valid (n := 15) (by omega)) 15)
  refine le_of_qpair_le effPow15QP_valid (QPair.reduce_valid hv3) toRat_effPow15QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKDualQP (n := 15) (by omega)]; norm_num

/-- **UNCONDITIONAL `L₄ + 2D-Voronoi + DualCap` Speed-Product Bound for `k = 16` (`n = 15`):**
`log B = 492.50` (`−2.81` nats over Euclidean `495.30`), proved across all `v : Fin 15 → ℕ`
via the 4-bucket `S`-split using strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem ellipsoid_speed_product_bound_fifteen_l4
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPow15 < 1 := by
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, _hall_mid, hC1⟩ :=
    counterexample_interval_cut (by omega) hv_pos hce
  set S : ℝ := ∑ k : Fin 15, shapeW ((v k : ℝ) / (v i₁ : ℝ))
  by_cases h0 : S ≤ (151 / 250 : ℝ)
  · have hwf := cert15_b0_pack hprev hv_pos hprim hce hall_max h0
    exact ellipsoid_bound_of_fixed_H0 (n := 15) (K := 9) (p₁ := 119) (p₂ := 4) (pm := 1)
      (Cm := 70031722633168980542037331) (Cp := 154307806531156616568690494074802067540112106731255770572774) (H₀ := 1133)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (flagKL4_pos_of_check cert15_b0_valid cert15_b0_dual_chk)
      hmid_fifteen hpair_fifteen (by norm_num) hv_pos h12 h1n h2n hall_max hC1 hwf
  ·
    by_cases h1 : S ≤ (311 / 500 : ℝ)
    · have hwf := cert15_b1_pack hprev hv_pos hprim hce hall_max h1
      have hS_ge : ((151 / 250 : ℚ) : ℝ) ≤ S := by push_cast; linarith
      have hbd := ellipsoid_bound_of_S_ge (n := 15) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (flagKL4_pos_of_check cert15_b1_valid cert15_b1_dual_chk)
        hmid_k1_fifteen hpair_k1_fifteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
      exact bound_mono_const effPow15_le_b1 hbd
    ·
      by_cases h2 : S ≤ (319 / 500 : ℝ)
      · have hwf := cert15_b2_pack hprev hv_pos hprim hce hall_max h2
        have hS_ge : ((311 / 500 : ℚ) : ℝ) ≤ S := by push_cast; linarith
        have hbd := ellipsoid_bound_of_S_ge (n := 15) (by omega) (by norm_num) (by norm_num) (by norm_num)
          (flagKL4_pos_of_check cert15_b2_valid cert15_b2_dual_chk)
          hmid_k1_fifteen hpair_k1_fifteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
        exact bound_mono_const effPow15_le_b2 hbd
      ·
        have hwf := weighted_flag_bound_dual_v2_six_to_twentyone (n := 15) (by omega) (by omega)
          hprev hv_pos hprim hce (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
        have hS_ge : ((319 / 500 : ℚ) : ℝ) ≤ S := by push_cast; linarith
        have hbd := ellipsoid_bound_of_S_ge (n := 15) (by omega) (by norm_num) (by norm_num) (by norm_num)
          (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone 15 (by omega) (by omega)))
          hmid_k1_fifteen hpair_k1_fifteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
        exact bound_mono_const effPow15_le_dc hbd


theorem extSieveLcm_primesFifteen_pure :
    extSieveLcm 15 primesFifteen = modulusFifteen := by
  unfold extSieveLcm primesFifteen modulusFifteen
  rw [baseLcm_fifteen]
  decide

theorem flag_l4_threshold_fifteen :
    1 ≤ ((extSieveLcm 15 primesFifteen : ℚ) ^ 2) * effPow15 := by
  rw [extSieveLcm_primesFifteen_pure]
  exact threshold_of_qpair effPow15QP_valid toRat_effPow15QP (by decide)

theorem posInt_fifteen_l4_of_primeDivs
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesFifteen, ∀ v : Fin 15 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / ((15 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 15) (C := effPow15) (by omega) effPow15_nonneg
    primesFifteen hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_fifteen_l4 hprev hv_pos hprim hce)
    flag_l4_threshold_fifteen

/-! #### `cert16_b0` (`n = 16`, `S ≤ 303/500`, `M₄ = 136/125`, `Gp = 2347/1000`, gain `+3.3824` nats) -/
def cert16_b0_Bp : List QPair := [⟨1, 18496⟩, ⟨16, 65025⟩, ⟨9, 14161⟩, ⟨64, 48841⟩, ⟨25, 10404⟩, ⟨144, 34969⟩, ⟨223, 32768⟩, ⟨91, 8192⟩, ⟨293, 16384⟩, ⟨1897, 65536⟩, ⟨3121, 65536⟩, ⟨5329, 65536⟩, ⟨2409, 16384⟩, ⟨784, 2601⟩, ⟨225, 289⟩]
def cert16_b0_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨21, 32768⟩, [(⟨687, 1048576⟩, ⟨18, 5⟩, false)]), (⟨825, 1048576⟩, [(⟨105, 131072⟩, ⟨73, 20⟩, false)]), (⟨489, 524288⟩, [(⟨355, 524288⟩, ⟨37, 10⟩, false), (⟨211, 262144⟩, ⟨39, 10⟩, false), (⟨911, 1048576⟩, ⟨15, 4⟩, false), (⟨489, 524288⟩, ⟨37, 10⟩, false), (⟨993, 1048576⟩, ⟨73, 20⟩, true)]), (⟨283, 262144⟩, [(⟨391, 524288⟩, ⟨15, 4⟩, false), (⟨283, 262144⟩, ⟨37, 10⟩, false), (⟨1147, 1048576⟩, ⟨15, 4⟩, true)]), (⟨1285, 1048576⟩, [(⟨213, 262144⟩, ⟨39, 10⟩, false), (⟨267, 262144⟩, ⟨77, 20⟩, false), (⟨1285, 1048576⟩, ⟨15, 4⟩, false), (⟨325, 262144⟩, ⟨15, 4⟩, false)]), (⟨199, 131072⟩, [(⟨87, 131072⟩, ⟨79, 20⟩, false), (⟨995, 1048576⟩, ⟨77, 20⟩, false), (⟨143, 131072⟩, ⟨79, 20⟩, false), (⟨647, 524288⟩, ⟨15, 4⟩, false), (⟨199, 131072⟩, ⟨39, 10⟩, false), (⟨1607, 1048576⟩, ⟨81, 20⟩, false)]), (⟨1899, 1048576⟩, [(⟨569, 524288⟩, ⟨15, 4⟩, false), (⟨759, 524288⟩, ⟨39, 10⟩, false), (⟨427, 262144⟩, ⟨79, 20⟩, false), (⟨1899, 1048576⟩, ⟨77, 20⟩, false), (⟨957, 524288⟩, ⟨39, 10⟩, false)]), (⟨1103, 524288⟩, [(⟨817, 1048576⟩, ⟨79, 20⟩, false), (⟨5, 4096⟩, ⟨77, 20⟩, false), (⟨1743, 1048576⟩, ⟨77, 20⟩, false), (⟨1103, 524288⟩, ⟨15, 4⟩, false), (⟨2221, 1048576⟩, ⟨9, 2⟩, true)]), (⟨157, 65536⟩, [(⟨851, 1048576⟩, ⟨4, 1⟩, false), (⟨1371, 1048576⟩, ⟨4, 1⟩, false), (⟨1891, 1048576⟩, ⟨39, 10⟩, false), (⟨2411, 1048576⟩, ⟨79, 20⟩, false)]), (⟨2819, 1048576⟩, [(⟨151, 131072⟩, ⟨15, 4⟩, false), (⟨2105, 1048576⟩, ⟨15, 4⟩, false)])],
  [(⟨117, 131072⟩, [(⟨369, 524288⟩, ⟨15, 4⟩, false), (⟨117, 131072⟩, ⟨18, 5⟩, false), (⟨1045, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1191, 1048576⟩, [(⟨859, 1048576⟩, ⟨37, 10⟩, false), (⟨1025, 1048576⟩, ⟨15, 4⟩, false), (⟨1191, 1048576⟩, ⟨73, 20⟩, false), (⟨325, 262144⟩, ⟨37, 10⟩, true)]), (⟨659, 524288⟩, [(⟨115, 131072⟩, ⟨15, 4⟩, false), (⟨659, 524288⟩, ⟨37, 10⟩, false), (⟨1427, 1048576⟩, ⟨15, 4⟩, true)]), (⟨723, 524288⟩, [(⟨245, 262144⟩, ⟨77, 20⟩, false), (⟨723, 524288⟩, ⟨37, 10⟩, false), (⟨1473, 1048576⟩, ⟨37, 10⟩, true), (⟨375, 262144⟩, ⟨73, 20⟩, true), (⟨1555, 1048576⟩, ⟨37, 10⟩, true)]), (⟨851, 524288⟩, [(⟨551, 524288⟩, ⟨73, 20⟩, false), (⟨701, 524288⟩, ⟨15, 4⟩, false), (⟨851, 524288⟩, ⟨37, 10⟩, false), (⟨1811, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1957, 1048576⟩, [(⟨611, 524288⟩, ⟨37, 10⟩, false), (⟨1957, 1048576⟩, ⟨37, 10⟩, false), (⟨503, 262144⟩, ⟨15, 4⟩, false), (⟨1033, 524288⟩, ⟨15, 4⟩, false)]), (⟨617, 262144⟩, [(⟨1465, 1048576⟩, ⟨73, 20⟩, false), (⟨983, 524288⟩, ⟨15, 4⟩, false), (⟨617, 262144⟩, ⟨77, 20⟩, false), (⟨2577, 1048576⟩, ⟨4, 1⟩, false)]), (⟨2979, 1048576⟩, [(⟨1707, 1048576⟩, ⟨37, 10⟩, false), (⟨2343, 1048576⟩, ⟨39, 10⟩, false), (⟨2979, 1048576⟩, ⟨15, 4⟩, false), (⟨193, 65536⟩, ⟨39, 10⟩, false)]), (⟨1745, 524288⟩, [(⟨975, 524288⟩, ⟨37, 10⟩, false), (⟨85, 32768⟩, ⟨39, 10⟩, false), (⟨1745, 524288⟩, ⟨15, 4⟩, false), (⟨3599, 1048576⟩, ⟨9, 2⟩, true)]), (⟨4001, 1048576⟩, [(⟨39, 32768⟩, ⟨4, 1⟩, false), (⟨33, 16384⟩, ⟨79, 20⟩, false), (⟨93, 32768⟩, ⟨77, 20⟩, false), (⟨3841, 1048576⟩, ⟨39, 10⟩, false)]), (⟨141, 32768⟩, [(⟨231, 131072⟩, ⟨15, 4⟩, false), (⟨1665, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨661, 524288⟩, [(⟨977, 1048576⟩, ⟨73, 20⟩, false), (⟨575, 524288⟩, ⟨37, 10⟩, false), (⟨309, 262144⟩, ⟨37, 10⟩, false), (⟨1279, 1048576⟩, ⟨73, 20⟩, false), (⟨661, 524288⟩, ⟨18, 5⟩, false), (⟨1553, 1048576⟩, ⟨18, 5⟩, true)]), (⟨1735, 1048576⟩, [(⟨1735, 1048576⟩, ⟨18, 5⟩, false), (⟨983, 524288⟩, ⟨73, 20⟩, true)]), (⟨537, 262144⟩, [(⟨687, 524288⟩, ⟨37, 10⟩, false), (⟨537, 262144⟩, ⟨73, 20⟩, false), (⟨283, 131072⟩, ⟨15, 4⟩, true), (⟨2379, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1487, 524288⟩, [(⟨1171, 1048576⟩, ⟨39, 10⟩, false), (⟨443, 262144⟩, ⟨37, 10⟩, false), (⟨259, 131072⟩, ⟨77, 20⟩, false), (⟨2373, 1048576⟩, ⟨73, 20⟩, false), (⟨1487, 524288⟩, ⟨37, 10⟩, false), (⟨3205, 1048576⟩, ⟨37, 10⟩, false)]), (⟨475, 131072⟩, [(⟨1085, 524288⟩, ⟨15, 4⟩, false), (⟨2985, 1048576⟩, ⟨39, 10⟩, false), (⟨475, 131072⟩, ⟨15, 4⟩, false), (⟨4031, 1048576⟩, ⟨4, 1⟩, false)]), (⟨2313, 524288⟩, [(⟨769, 524288⟩, ⟨79, 20⟩, false), (⟨321, 131072⟩, ⟨39, 10⟩, false), (⟨3597, 1048576⟩, ⟨77, 20⟩, false), (⟨2313, 524288⟩, ⟨15, 4⟩, false), (⟨4857, 1048576⟩, ⟨39, 10⟩, false)]), (⟨1363, 262144⟩, [(⟨2965, 1048576⟩, ⟨15, 4⟩, false), (⟨263, 65536⟩, ⟨39, 10⟩, false), (⟨1363, 262144⟩, ⟨15, 4⟩, false), (⟨5683, 1048576⟩, ⟨89, 20⟩, true)]), (⟨3139, 524288⟩, [(⟨1877, 1048576⟩, ⟨83, 20⟩, false), (⟨1653, 524288⟩, ⟨79, 20⟩, false), (⟨4735, 1048576⟩, ⟨77, 20⟩, false), (⟨1541, 262144⟩, ⟨39, 10⟩, false)]), (⟨111, 16384⟩, [(⟨721, 262144⟩, ⟨77, 20⟩, false), (⟨2669, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨983, 524288⟩, [(⟨983, 524288⟩, ⟨18, 5⟩, false), (⟨519, 262144⟩, ⟨18, 5⟩, true), (⟨1093, 524288⟩, ⟨18, 5⟩, true), (⟨1203, 524288⟩, ⟨18, 5⟩, true)]), (⟨1671, 524288⟩, [(⟨1013, 524288⟩, ⟨73, 20⟩, false), (⟨671, 262144⟩, ⟨37, 10⟩, false), (⟨1671, 524288⟩, ⟨18, 5⟩, false), (⟨1781, 524288⟩, ⟨37, 10⟩, true), (⟨1891, 524288⟩, ⟨73, 20⟩, true)]), (⟨2359, 524288⟩, [(⟨337, 131072⟩, ⟨37, 10⟩, false), (⟨3707, 1048576⟩, ⟨37, 10⟩, false), (⟨2359, 524288⟩, ⟨37, 10⟩, false), (⟨2579, 524288⟩, ⟨37, 10⟩, false)]), (⟨3047, 524288⟩, [(⟨3365, 1048576⟩, ⟨37, 10⟩, false), (⟨2365, 524288⟩, ⟨77, 20⟩, false), (⟨5071, 1048576⟩, ⟨77, 20⟩, false), (⟨1353, 262144⟩, ⟨77, 20⟩, false), (⟨3047, 524288⟩, ⟨39, 10⟩, false), (⟨3267, 524288⟩, ⟨4, 1⟩, false)]), (⟨3735, 524288⟩, [(⟨579, 262144⟩, ⟨81, 20⟩, false), (⟨2017, 524288⟩, ⟨39, 10⟩, false), (⟨719, 131072⟩, ⟨77, 20⟩, false), (⟨3735, 524288⟩, ⟨15, 4⟩, false), (⟨3955, 524288⟩, ⟨39, 10⟩, false)]), (⟨8847, 1048576⟩, [(⟨147, 32768⟩, ⟨15, 4⟩, false), (⟨847, 131072⟩, ⟨39, 10⟩, false), (⟨8847, 1048576⟩, ⟨37, 10⟩, false), (⟨9287, 1048576⟩, ⟨9, 2⟩, true)]), (⟨639, 65536⟩, [(⟨2857, 1048576⟩, ⟨83, 20⟩, false), (⟨2595, 524288⟩, ⟨79, 20⟩, false), (⟨1881, 262144⟩, ⟨77, 20⟩, false), (⟨9857, 1048576⟩, ⟨39, 10⟩, false)]), (⟨725, 65536⟩, [(⟨2247, 524288⟩, ⟨39, 10⟩, false), (⟨6487, 1048576⟩, ⟨83, 20⟩, false), (⟨265, 32768⟩, ⟨83, 20⟩, false)])],
  [(⟨769, 262144⟩, [(⟨249, 131072⟩, ⟨73, 20⟩, false), (⟨769, 262144⟩, ⟨18, 5⟩, false), (⟨3423, 1048576⟩, ⟨18, 5⟩, true), (⟨1885, 524288⟩, ⟨18, 5⟩, true)]), (⟨2717, 524288⟩, [(⟨787, 262144⟩, ⟨37, 10⟩, false), (⟨4291, 1048576⟩, ⟨37, 10⟩, false), (⟨2717, 524288⟩, ⟨18, 5⟩, false), (⟨383, 65536⟩, ⟨73, 20⟩, true)]), (⟨487, 65536⟩, [(⟨269, 65536⟩, ⟨15, 4⟩, false), (⟨189, 32768⟩, ⟨37, 10⟩, false), (⟨487, 65536⟩, ⟨37, 10⟩, false), (⟨4243, 524288⟩, ⟨37, 10⟩, false)]), (⟨5075, 524288⟩, [(⟨5459, 1048576⟩, ⟨37, 10⟩, false), (⟨1951, 262144⟩, ⟨39, 10⟩, false), (⟨5075, 524288⟩, ⟨15, 4⟩, false), (⟨2711, 262144⟩, ⟨4, 1⟩, false)]), (⟨3127, 262144⟩, [(⟨917, 262144⟩, ⟨81, 20⟩, false), (⟨3307, 524288⟩, ⟨39, 10⟩, false), (⟨9561, 1048576⟩, ⟨77, 20⟩, false), (⟨3127, 262144⟩, ⟨15, 4⟩, false), (⟨6601, 524288⟩, ⟨39, 10⟩, false)]), (⟨14867, 1048576⟩, [(⟨3885, 524288⟩, ⟨15, 4⟩, false), (⟨5659, 524288⟩, ⟨39, 10⟩, false), (⟨14867, 1048576⟩, ⟨37, 10⟩, false), (⟨15561, 1048576⟩, ⟨23, 5⟩, true)]), (⟨8023, 524288⟩, [(⟨1125, 262144⟩, ⟨21, 5⟩, false), (⟨2087, 262144⟩, ⟨4, 1⟩, false), (⟨12197, 1048576⟩, ⟨39, 10⟩, false), (⟨8023, 524288⟩, ⟨79, 20⟩, false), (⟨16317, 1048576⟩, ⟨119, 20⟩, true)]), (⟨8613, 524288⟩, [(⟨3941, 524288⟩, ⟨15, 4⟩, false), (⟨5755, 524288⟩, ⟨4, 1⟩, false), (⟨7569, 524288⟩, ⟨81, 20⟩, false)]), (⟨153, 8192⟩, [(⟨455, 65536⟩, ⟨79, 20⟩, false), (⟨6979, 524288⟩, ⟨15, 4⟩, false)])],
  [(⟨2607, 524288⟩, [(⟨3183, 1048576⟩, ⟨73, 20⟩, false), (⟨2607, 524288⟩, ⟨73, 20⟩, false), (⟨2857, 524288⟩, ⟨73, 20⟩, true), (⟨6215, 1048576⟩, ⟨18, 5⟩, true)]), (⟨2379, 262144⟩, [(⟨2651, 524288⟩, ⟨37, 10⟩, false), (⟨7409, 1048576⟩, ⟨15, 4⟩, false), (⟨2379, 262144⟩, ⟨73, 20⟩, false), (⟨10517, 1048576⟩, ⟨37, 10⟩, true)]), (⟨6909, 524288⟩, [(⟨3711, 524288⟩, ⟨15, 4⟩, false), (⟨2655, 262144⟩, ⟨37, 10⟩, false), (⟨6909, 524288⟩, ⟨15, 4⟩, false), (⟨14819, 1048576⟩, ⟨37, 10⟩, false)]), (⟨2265, 131072⟩, [(⟨9541, 1048576⟩, ⟨15, 4⟩, false), (⟨6915, 524288⟩, ⟨77, 20⟩, false), (⟨2265, 131072⟩, ⟨77, 20⟩, false), (⟨19121, 1048576⟩, ⟨4, 1⟩, false)]), (⟨11211, 524288⟩, [(⟨2915, 262144⟩, ⟨73, 20⟩, false), (⟨17041, 1048576⟩, ⟨39, 10⟩, false), (⟨4933, 262144⟩, ⟨79, 20⟩, false), (⟨11211, 524288⟩, ⟨15, 4⟩, false), (⟨23423, 1048576⟩, ⟨77, 20⟩, false)]), (⟨6681, 262144⟩, [(⟨3445, 262144⟩, ⟨37, 10⟩, false), (⟨5063, 262144⟩, ⟨77, 20⟩, false), (⟨6681, 262144⟩, ⟨37, 10⟩, false), (⟨27725, 1048576⟩, ⟨24, 5⟩, true)]), (⟨3475, 131072⟩, [(⟨7155, 524288⟩, ⟨37, 10⟩, false), (⟨21055, 1048576⟩, ⟨39, 10⟩, false), (⟨3475, 131072⟩, ⟨4, 1⟩, false), (⟨7047, 262144⟩, ⟨6, 1⟩, true)]), (⟨28875, 1048576⟩, [(⟨6979, 524288⟩, ⟨15, 4⟩, false), (⟨20535, 1048576⟩, ⟨4, 1⟩, false), (⟨3389, 131072⟩, ⟨4, 1⟩, false)]), (⟨15513, 524288⟩, [(⟨3351, 262144⟩, ⟨77, 20⟩, false), (⟨2465, 131072⟩, ⟨81, 20⟩, false), (⟨26037, 1048576⟩, ⟨81, 20⟩, false)]), (⟨69, 2048⟩, [(⟨6155, 524288⟩, ⟨79, 20⟩, false), (⟨9049, 524288⟩, ⟨21, 5⟩, false), (⟨11943, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨4851, 524288⟩, [(⟨10231, 1048576⟩, ⟨73, 20⟩, false)]), (⟨1135, 65536⟩, [(⟨1227, 131072⟩, ⟨77, 20⟩, false), (⟨1135, 65536⟩, ⟨73, 20⟩, false), (⟨18689, 1048576⟩, ⟨77, 20⟩, true)]), (⟨26619, 1048576⟩, [(⟨875, 65536⟩, ⟨15, 4⟩, false), (⟨26619, 1048576⟩, ⟨37, 10⟩, false), (⟨6787, 262144⟩, ⟨15, 4⟩, false)]), (⟨17539, 524288⟩, [(⟨2273, 131072⟩, ⟨77, 20⟩, false), (⟨26631, 1048576⟩, ⟨77, 20⟩, false), (⟨17539, 524288⟩, ⟨79, 20⟩, false), (⟨35607, 1048576⟩, ⟨81, 20⟩, false)]), (⟨2721, 65536⟩, [(⟨11183, 524288⟩, ⟨37, 10⟩, false), (⟨32951, 1048576⟩, ⟨79, 20⟩, false), (⟨9561, 262144⟩, ⟨39, 10⟩, false), (⟨2721, 65536⟩, ⟨15, 4⟩, false), (⟨44065, 1048576⟩, ⟨39, 10⟩, false)]), (⟨23883, 524288⟩, [(⟨12229, 524288⟩, ⟨77, 20⟩, false), (⟨2257, 65536⟩, ⟨79, 20⟩, false), (⟨23883, 524288⟩, ⟨15, 4⟩, false), (⟨48295, 1048576⟩, ⟨24, 5⟩, true)]), (⟨51995, 1048576⟩, [(⟨13275, 524288⟩, ⟨37, 10⟩, false), (⟨4909, 131072⟩, ⟨39, 10⟩, false), (⟨51995, 1048576⟩, ⟨39, 10⟩, false), (⟨13131, 262144⟩, ⟨117, 20⟩, true)]), (⟨13263, 262144⟩, [(⟨26669, 1048576⟩, ⟨15, 4⟩, false), (⟨39457, 1048576⟩, ⟨79, 20⟩, false), (⟨52245, 1048576⟩, ⟨79, 20⟩, false)]), (⟨27055, 524288⟩, [(⟨13067, 524288⟩, ⟨15, 4⟩, false), (⟨38661, 1048576⟩, ⟨4, 1⟩, false), (⟨12797, 262144⟩, ⟨79, 20⟩, false)]), (⟨1757, 32768⟩, [(⟨12797, 524288⟩, ⟨15, 4⟩, false), (⟨18931, 524288⟩, ⟨4, 1⟩, false), (⟨25065, 524288⟩, ⟨4, 1⟩, false)]), (⟨30227, 524288⟩, [(⟨12257, 524288⟩, ⟨39, 10⟩, false), (⟨36265, 1048576⟩, ⟨81, 20⟩, false), (⟨3001, 65536⟩, ⟨81, 20⟩, false)]), (⟨4307, 65536⟩, [(⟨11179, 524288⟩, ⟨81, 20⟩, false), (⟨21893, 524288⟩, ⟨77, 20⟩, false)])],
  [],
  [],
]
def cert16_b0_ymax : QPair := ⟨215, 512⟩
def cert16_b0_Gp : QPair := ⟨2347, 1000⟩
def cert16_b0_pair1 : List (QPair × QPair × QPair) := [(⟨215, 4096⟩, ⟨1, 1⟩, ⟨2927, 8192⟩), (⟨645, 8192⟩, ⟨16365, 16384⟩, ⟨13293, 32768⟩), (⟨215, 2048⟩, ⟨65371, 65536⟩, ⟨7257, 16384⟩), (⟨1935, 16384⟩, ⟨65255, 65536⟩, ⟨30071, 65536⟩), (⟨4085, 32768⟩, ⟨65187, 65536⟩, ⟨30559, 65536⟩), (⟨1075, 8192⟩, ⟨65151, 65536⟩, ⟨31025, 65536⟩), (⟨4515, 32768⟩, ⟨32557, 32768⟩, ⟨31473, 65536⟩), (⟨2365, 16384⟩, ⟨65075, 65536⟩, ⟨997, 2048⟩), (⟨9675, 65536⟩, ⟨65035, 65536⟩, ⟨32113, 65536⟩), (⟨4945, 32768⟩, ⟨65015, 65536⟩, ⟨32319, 65536⟩), (⟨10105, 65536⟩, ⟨32497, 32768⟩, ⟨4065, 8192⟩), (⟨645, 4096⟩, ⟨64973, 65536⟩, ⟨16359, 32768⟩), (⟨10535, 65536⟩, ⟨64951, 65536⟩, ⟨32913, 65536⟩), (⟨21285, 131072⟩, ⟨64929, 65536⟩, ⟨33009, 65536⟩), (⟨5375, 32768⟩, ⟨32459, 32768⟩, ⟨2069, 4096⟩), (⟨21715, 131072⟩, ⟨64907, 65536⟩, ⟨33199, 65536⟩), (⟨10965, 65536⟩, ⟨507, 512⟩, ⟨8323, 16384⟩), (⟨22145, 131072⟩, ⟨64885, 65536⟩, ⟨33385, 65536⟩), (⟨2795, 16384⟩, ⟨32437, 32768⟩, ⟨33477, 65536⟩), (⟨22575, 131072⟩, ⟨32431, 32768⟩, ⟨1049, 2048⟩), (⟨11395, 65536⟩, ⟨64851, 65536⟩, ⟨33659, 65536⟩), (⟨23005, 131072⟩, ⟨64839, 65536⟩, ⟨33749, 65536⟩), (⟨46225, 262144⟩, ⟨16207, 16384⟩, ⟨33793, 65536⟩), (⟨5805, 32768⟩, ⟨32411, 32768⟩, ⟨16919, 32768⟩), (⟨46655, 262144⟩, ⟨4051, 4096⟩, ⟨16941, 32768⟩), (⟨23435, 131072⟩, ⟨32405, 32768⟩, ⟨16963, 32768⟩), (⟨47085, 262144⟩, ⟨16201, 16384⟩, ⟨16985, 32768⟩), (⟨11825, 65536⟩, ⟨32399, 32768⟩, ⟨17007, 32768⟩), (⟨47515, 262144⟩, ⟨64793, 65536⟩, ⟨34057, 65536⟩), (⟨23865, 131072⟩, ⟨64787, 65536⟩, ⟨34101, 65536⟩), (⟨47945, 262144⟩, ⟨64781, 65536⟩, ⟨1067, 2048⟩), (⟨1505, 8192⟩, ⟨64775, 65536⟩, ⟨34187, 65536⟩), (⟨48375, 262144⟩, ⟨64769, 65536⟩, ⟨17115, 32768⟩), (⟨24295, 131072⟩, ⟨64763, 65536⟩, ⟨34273, 65536⟩), (⟨48805, 262144⟩, ⟨64757, 65536⟩, ⟨34315, 65536⟩), (⟨12255, 65536⟩, ⟨64751, 65536⟩, ⟨17179, 32768⟩), (⟨49235, 262144⟩, ⟨64745, 65536⟩, ⟨1075, 2048⟩), (⟨98685, 524288⟩, ⟨64739, 65536⟩, ⟨34421, 65536⟩), (⟨24725, 131072⟩, ⟨2023, 2048⟩, ⟨17221, 32768⟩), (⟨99115, 524288⟩, ⟨64733, 65536⟩, ⟨34463, 65536⟩), (⟨49665, 262144⟩, ⟨64729, 65536⟩, ⟨8621, 16384⟩), (⟨6235, 32768⟩, ⟨32363, 32768⟩, ⟨17263, 32768⟩), (⟨99975, 524288⟩, ⟨4045, 4096⟩, ⟨17273, 32768⟩), (⟨50095, 262144⟩, ⟨64717, 65536⟩, ⟨34567, 65536⟩), (⟨100405, 524288⟩, ⟨32357, 32768⟩, ⟨8647, 16384⟩), (⟨25155, 131072⟩, ⟨64711, 65536⟩, ⟨34609, 65536⟩), (⟨100835, 524288⟩, ⟨16177, 16384⟩, ⟨34629, 65536⟩), (⟨50525, 262144⟩, ⟨64705, 65536⟩, ⟨17325, 32768⟩), (⟨101265, 524288⟩, ⟨32351, 32768⟩, ⟨17335, 32768⟩), (⟨12685, 65536⟩, ⟨64699, 65536⟩, ⟨34691, 65536⟩), (⟨101695, 524288⟩, ⟨8087, 8192⟩, ⟨34711, 65536⟩), (⟨50955, 262144⟩, ⟨64693, 65536⟩, ⟨8683, 16384⟩), (⟨102125, 524288⟩, ⟨32345, 32768⟩, ⟨543, 1024⟩), (⟨25585, 131072⟩, ⟨32343, 32768⟩, ⟨34773, 65536⟩), (⟨102555, 524288⟩, ⟨64683, 65536⟩, ⟨34793, 65536⟩), (⟨51385, 262144⟩, ⟨8085, 8192⟩, ⟨34813, 65536⟩), (⟨102985, 524288⟩, ⟨64677, 65536⟩, ⟨17417, 32768⟩), (⟨3225, 16384⟩, ⟨32337, 32768⟩, ⟨17427, 32768⟩), (⟨103415, 524288⟩, ⟨64671, 65536⟩, ⟨17437, 32768⟩), (⟨51815, 262144⟩, ⟨16167, 16384⟩, ⟨17447, 32768⟩), (⟨103845, 524288⟩, ⟨64665, 65536⟩, ⟨17457, 32768⟩), (⟨26015, 131072⟩, ⟨64661, 65536⟩, ⟨34935, 65536⟩), (⟨104275, 524288⟩, ⟨32329, 32768⟩, ⟨34955, 65536⟩), (⟨52245, 262144⟩, ⟨64655, 65536⟩, ⟨34975, 65536⟩), (⟨104705, 524288⟩, ⟨16163, 16384⟩, ⟨34995, 65536⟩), (⟨13115, 65536⟩, ⟨64649, 65536⟩, ⟨35015, 65536⟩), (⟨105135, 524288⟩, ⟨32323, 32768⟩, ⟨17517, 32768⟩), (⟨52675, 262144⟩, ⟨32321, 32768⟩, ⟨17527, 32768⟩), (⟨105565, 524288⟩, ⟨64639, 65536⟩, ⟨17537, 32768⟩), (⟨26445, 131072⟩, ⟨16159, 16384⟩, ⟨17547, 32768⟩), (⟨105995, 524288⟩, ⟨64633, 65536⟩, ⟨17557, 32768⟩), (⟨53105, 262144⟩, ⟨32315, 32768⟩, ⟨35133, 65536⟩), (⟨106425, 524288⟩, ⟨64627, 65536⟩, ⟨35153, 65536⟩), (⟨6665, 32768⟩, ⟨64623, 65536⟩, ⟨35173, 65536⟩), (⟨106855, 524288⟩, ⟨16155, 16384⟩, ⟨4399, 8192⟩), (⟨53535, 262144⟩, ⟨64617, 65536⟩, ⟨8803, 16384⟩), (⟨107285, 524288⟩, ⟨32307, 32768⟩, ⟨1101, 2048⟩), (⟨26875, 131072⟩, ⟨64611, 65536⟩, ⟨35251, 65536⟩), (⟨107715, 524288⟩, ⟨64607, 65536⟩, ⟨35271, 65536⟩), (⟨53965, 262144⟩, ⟨16151, 16384⟩, ⟨17645, 32768⟩), (⟨108145, 524288⟩, ⟨64601, 65536⟩, ⟨35309, 65536⟩), (⟨13545, 65536⟩, ⟨32299, 32768⟩, ⟨35329, 65536⟩), (⟨108575, 524288⟩, ⟨64595, 65536⟩, ⟨8837, 16384⟩), (⟨54395, 262144⟩, ⟨64591, 65536⟩, ⟨4421, 8192⟩), (⟨109005, 524288⟩, ⟨16147, 16384⟩, ⟨35387, 65536⟩), (⟨27305, 131072⟩, ⟨64585, 65536⟩, ⟨17703, 32768⟩), (⟨109435, 524288⟩, ⟨32291, 32768⟩, ⟨35425, 65536⟩), (⟨54825, 262144⟩, ⟨32289, 32768⟩, ⟨8861, 16384⟩), (⟨109865, 524288⟩, ⟨64575, 65536⟩, ⟨4433, 8192⟩), (⟨215, 1024⟩, ⟨16143, 16384⟩, ⟨35483, 65536⟩), (⟨110295, 524288⟩, ⟨64569, 65536⟩, ⟨17751, 32768⟩), (⟨55255, 262144⟩, ⟨64565, 65536⟩, ⟨35521, 65536⟩), (⟨110725, 524288⟩, ⟨32281, 32768⟩, ⟨8885, 16384⟩), (⟨27735, 131072⟩, ⟨64559, 65536⟩, ⟨35559, 65536⟩), (⟨111155, 524288⟩, ⟨16139, 16384⟩, ⟨17789, 32768⟩), (⟨55685, 262144⟩, ⟨8069, 8192⟩, ⟨35597, 65536⟩), (⟨13975, 65536⟩, ⟨64549, 65536⟩, ⟨17817, 32768⟩), (⟨56115, 262144⟩, ⟨32271, 32768⟩, ⟨4459, 8192⟩), (⟨28165, 131072⟩, ⟨8067, 8192⟩, ⟨35709, 65536⟩), (⟨56545, 262144⟩, ⟨64529, 65536⟩, ⟨35747, 65536⟩), (⟨7095, 32768⟩, ⟨64523, 65536⟩, ⟨4473, 8192⟩), (⟨56975, 262144⟩, ⟨16129, 16384⟩, ⟨35821, 65536⟩), (⟨28595, 131072⟩, ⟨64509, 65536⟩, ⟨17929, 32768⟩), (⟨57405, 262144⟩, ⟨64503, 65536⟩, ⟨35895, 65536⟩), (⟨14405, 65536⟩, ⟨4031, 4096⟩, ⟨35931, 65536⟩), (⟨57835, 262144⟩, ⟨64489, 65536⟩, ⟨281, 512⟩), (⟨29025, 131072⟩, ⟨64483, 65536⟩, ⟨9001, 16384⟩), (⟨58265, 262144⟩, ⟨16119, 16384⟩, ⟨36041, 65536⟩), (⟨3655, 16384⟩, ⟨64469, 65536⟩, ⟨36077, 65536⟩), (⟨58695, 262144⟩, ⟨32231, 32768⟩, ⟨36113, 65536⟩), (⟨29455, 131072⟩, ⟨8057, 8192⟩, ⟨36149, 65536⟩), (⟨59125, 262144⟩, ⟨64449, 65536⟩, ⟨36185, 65536⟩), (⟨14835, 65536⟩, ⟨32221, 32768⟩, ⟨36221, 65536⟩), (⟨59555, 262144⟩, ⟨64435, 65536⟩, ⟨1133, 2048⟩), (⟨29885, 131072⟩, ⟨16107, 16384⟩, ⟨9073, 16384⟩), (⟨7525, 32768⟩, ⟨64421, 65536⟩, ⟨18181, 32768⟩), (⟨30315, 131072⟩, ⟨8051, 8192⟩, ⟨36433, 65536⟩), (⟨15265, 65536⟩, ⟨32197, 32768⟩, ⟨18251, 32768⟩), (⟨30745, 131072⟩, ⟨16095, 16384⟩, ⟨9143, 16384⟩), (⟨1935, 8192⟩, ⟨32183, 32768⟩, ⟨1145, 2048⟩), (⟨31175, 131072⟩, ⟨2011, 2048⟩, ⟨36709, 65536⟩), (⟨15695, 65536⟩, ⟨32169, 32768⟩, ⟨36777, 65536⟩), (⟨31605, 131072⟩, ⟨16081, 16384⟩, ⟨9211, 16384⟩), (⟨7955, 32768⟩, ⟨32155, 32768⟩, ⟨36911, 65536⟩), (⟨32035, 131072⟩, ⟨8037, 8192⟩, ⟨18489, 32768⟩), (⟨16125, 65536⟩, ⟨64281, 65536⟩, ⟨9261, 16384⟩), (⟨4085, 16384⟩, ⟨64267, 65536⟩, ⟨4647, 8192⟩), (⟨16555, 65536⟩, ⟨32119, 32768⟩, ⟨37305, 65536⟩), (⟨8385, 32768⟩, ⟨64209, 65536⟩, ⟨18717, 32768⟩), (⟨16985, 65536⟩, ⟨16045, 16384⟩, ⟨4695, 8192⟩), (⟨1075, 4096⟩, ⟨32075, 32768⟩, ⟨37685, 65536⟩), (⟨17415, 65536⟩, ⟨64121, 65536⟩, ⟨37809, 65536⟩), (⟨8815, 32768⟩, ⟨64091, 65536⟩, ⟨37931, 65536⟩), (⟨4515, 16384⟩, ⟨64061, 65536⟩, ⟨38171, 65536⟩), (⟨9245, 32768⟩, ⟨125, 128⟩, ⟨19203, 32768⟩), (⟨2365, 8192⟩, ⟨31969, 32768⟩, ⟨9659, 16384⟩), (⟨9675, 32768⟩, ⟨63875, 65536⟩, ⟨9715, 16384⟩), (⟨4945, 16384⟩, ⟨15953, 16384⟩, ⟨4885, 8192⟩), (⟨645, 2048⟩, ⟨63747, 65536⟩, ⟨19753, 32768⟩), (⟨5375, 16384⟩, ⟨63617, 65536⟩, ⟨39915, 65536⟩), (⟨2795, 8192⟩, ⟨31741, 32768⟩, ⟨10077, 16384⟩), (⟨1505, 4096⟩, ⟨63345, 65536⟩, ⟨20525, 32768⟩), (⟨3225, 8192⟩, ⟨31531, 32768⟩, ⟨10435, 16384⟩), (⟨215, 512⟩, ⟨62767, 65536⟩, ⟨42383, 65536⟩)]
def cert16_b0_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 64⟩, ⟨215, 512⟩, ⟨32839, 32768⟩, ⟨17461, 65536⟩), (⟨1, 32⟩, ⟨215, 512⟩, ⟨65477, 65536⟩, ⟨171, 512⟩), (⟨1, 16⟩, ⟨215, 512⟩, ⟨32705, 32768⟩, ⟨27303, 65536⟩), (⟨3, 32⟩, ⟨429, 1024⟩, ⟨16253, 16384⟩, ⟨30953, 65536⟩), (⟨1, 8⟩, ⟨427, 1024⟩, ⟨64619, 65536⟩, ⟨16873, 32768⟩), (⟨5, 32⟩, ⟨425, 1024⟩, ⟨32117, 32768⟩, ⟨18009, 32768⟩), (⟨3, 16⟩, ⟨211, 512⟩, ⟨63853, 65536⟩, ⟨37931, 65536⟩), (⟨7, 32⟩, ⟨209, 512⟩, ⟨31737, 32768⟩, ⟨39579, 65536⟩), (⟨1, 4⟩, ⟨207, 512⟩, ⟨63101, 65536⟩, ⟨41025, 65536⟩), (⟨9, 32⟩, ⟨205, 512⟩, ⟨62733, 65536⟩, ⟨42309, 65536⟩), (⟨5, 16⟩, ⟨203, 512⟩, ⟨62371, 65536⟩, ⟨21731, 32768⟩), (⟨11, 32⟩, ⟨401, 1024⟩, ⟨62009, 65536⟩, ⟨22251, 32768⟩), (⟨3, 8⟩, ⟨99, 256⟩, ⟨61653, 65536⟩, ⟨45449, 65536⟩), (⟨13, 32⟩, ⟨391, 1024⟩, ⟨61301, 65536⟩, ⟨46315, 65536⟩), (⟨7, 16⟩, ⟨193, 512⟩, ⟨60953, 65536⟩, ⟨47113, 65536⟩), (⟨15, 32⟩, ⟨95, 256⟩, ⟨30303, 32768⟩, ⟨23923, 32768⟩), (⟨1, 2⟩, ⟨375, 1024⟩, ⟨15067, 16384⟩, ⟨3033, 4096⟩), (⟨17, 32⟩, ⟨369, 1024⟩, ⟨29965, 32768⟩, ⟨49159, 65536⟩), (⟨9, 16⟩, ⟨91, 256⟩, ⟨59601, 65536⟩, ⟨49751, 65536⟩), (⟨19, 32⟩, ⟨179, 512⟩, ⟨7409, 8192⟩, ⟨12575, 16384⟩), (⟨5, 8⟩, ⟨353, 1024⟩, ⟨7369, 8192⟩, ⟨50817, 65536⟩), (⟨21, 32⟩, ⟨347, 1024⟩, ⟨58631, 65536⟩, ⟨51299, 65536⟩), (⟨11, 16⟩, ⟨171, 512⟩, ⟨3645, 4096⟩, ⟨12939, 16384⟩), (⟨23, 32⟩, ⟨337, 1024⟩, ⟨29007, 32768⟩, ⟨26093, 32768⟩), (⟨3, 4⟩, ⟨331, 1024⟩, ⟨28853, 32768⟩, ⟨52587, 65536⟩), (⟨25, 32⟩, ⟨163, 512⟩, ⟨897, 1024⟩, ⟨26485, 32768⟩), (⟨13, 16⟩, ⟨321, 1024⟩, ⟨28557, 32768⟩, ⟨53333, 65536⟩), (⟨27, 32⟩, ⟨79, 256⟩, ⟨7103, 8192⟩, ⟨13419, 16384⟩), (⟨7, 8⟩, ⟨311, 1024⟩, ⟨28269, 32768⟩, ⟨54001, 65536⟩), (⟨15, 16⟩, ⟨153, 512⟩, ⟨56317, 65536⟩, ⟨54629, 65536⟩), (⟨1, 1⟩, ⟨297, 1024⟩, ⟨55765, 65536⟩, ⟨27589, 32768⟩)]

theorem cert16_b0_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 303 500).toRat : ℝ) t ≤ (cert16_b0_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 303 500).toRat : ℝ) = (303 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert16_b0_Gp.toRat : ℝ) = (2347 / 1000 : ℝ) := by norm_num [cert16_b0_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (2347 / 1000 : ℝ) - gPoly (303 / 500 : ℝ) t =
      (3907 / 606000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (503 / 606000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (326411 / 4848000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (523141 / 3232000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (13693817 / 155136000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (3907 / 606000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (503 / 606000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (326411 / 4848000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (523141 / 3232000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (13693817 / 155136000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (2347 / 1000 : ℝ) - gPoly (303 / 500 : ℝ) t =
      (13693817 / 155136000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (2246387 / 2424000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (82133 / 25250 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (311641 / 75750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (499141 / 303000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (13693817 / 155136000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (2246387 / 2424000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (82133 / 25250 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (311641 / 75750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (499141 / 303000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert16_b0_hpair4_chk : checkHpair4QP (QPair.mkQ 303 500) (QPair.mkQ 136 125) cert16_b0_Gp cert16_b0_ymax cert16_b0_pair1 cert16_b0_non1 = true := by decide
theorem cert16_b0_valid : ∀ j < 15, (cert16_b0_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert16_b0_Bp (by decide) j
theorem cert16_b0_dual_chk : checkDualV2QP 16 (cOfBpQP cert16_b0_Bp) = true := by decide
theorem cert16_b0_B0 : (cert16_b0_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 16 1 :=
  toRat_le_flagB_of_leB (by omega) (cert16_b0_valid 0 (by omega)) (by decide)
theorem cert16_b0_Blast : (cert16_b0_Bp.getD 14 (QPair.ofNat 0)).toRat ≤ flagB 16 15 :=
  toRat_le_flagB_of_leB (by omega) (cert16_b0_valid 14 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_1 : checkL4StepQP 16 1 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_2 : checkL4StepQP 16 2 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_3 : checkL4StepQP 16 3 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_4 : checkL4StepQP 16 4 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_5 : checkL4StepQP 16 5 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_6 : checkL4StepQP 16 6 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_7 : checkL4StepQP 16 7 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_8 : checkL4StepQP 16 8 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_9 : checkL4StepQP 16 9 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_10 : checkL4StepQP 16 10 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_11 : checkL4StepQP 16 11 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_12 : checkL4StepQP 16 12 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_13 : checkL4StepQP 16 13 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b0_step_14 : checkL4StepQP 16 14 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD 14 []) = true := by decide
theorem cert16_b0_steps : ∀ r : Fin 15, 1 ≤ r.1 → checkL4StepQP 16 r.1 (fun j => cert16_b0_Bp.getD j (QPair.ofNat 0)) (cert16_b0_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 136 125) (cert16_b0_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert16_b0_step_1
  | 2 => exact cert16_b0_step_2
  | 3 => exact cert16_b0_step_3
  | 4 => exact cert16_b0_step_4
  | 5 => exact cert16_b0_step_5
  | 6 => exact cert16_b0_step_6
  | 7 => exact cert16_b0_step_7
  | 8 => exact cert16_b0_step_8
  | 9 => exact cert16_b0_step_9
  | 10 => exact cert16_b0_step_10
  | 11 => exact cert16_b0_step_11
  | 12 => exact cert16_b0_step_12
  | 13 => exact cert16_b0_step_13
  | 14 => exact cert16_b0_step_14
  | _ + 15 => omega

theorem cert16_b0_pack (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 16} (hall_max : ∀ j : Fin 16, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 16, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (303 / 500 : ℝ)) :
    (∏ i : Fin 16, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 16, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 16 cert16_b0_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 303 500).toRat : ℝ) = (303 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 136 125) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert16_b0_valid cert16_b0_dual_chk cert16_b0_B0 cert16_b0_Blast cert16_b0_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert16_b0_hpair4_chk cert16_b0_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

/-! #### `cert16_b1` (`n = 16`, `S ≤ 63/100`, `M₄ = 553/500`, `Gp = 2379/1000`, gain `+3.4358` nats) -/
def cert16_b1_Bp : List QPair := [⟨1, 18496⟩, ⟨16, 65025⟩, ⟨9, 14161⟩, ⟨64, 48841⟩, ⟨25, 10404⟩, ⟨144, 34969⟩, ⟨49, 7225⟩, ⟨181, 16384⟩, ⟨1165, 65536⟩, ⟨59, 2048⟩, ⟨1555, 32768⟩, ⟨5307, 65536⟩, ⟨169, 1156⟩, ⟨784, 2601⟩, ⟨225, 289⟩]
def cert16_b1_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨931, 1048576⟩, [(⟨23, 32768⟩, ⟨37, 10⟩, false), (⟨931, 1048576⟩, ⟨18, 5⟩, false), (⟨501, 524288⟩, ⟨73, 20⟩, true)]), (⟨37, 32768⟩, [(⟨107, 131072⟩, ⟨37, 10⟩, false), (⟨255, 262144⟩, ⟨15, 4⟩, false), (⟨37, 32768⟩, ⟨73, 20⟩, false), (⟨1255, 1048576⟩, ⟨37, 10⟩, true)]), (⟨655, 524288⟩, [(⟨229, 262144⟩, ⟨15, 4⟩, false), (⟨655, 524288⟩, ⟨37, 10⟩, false), (⟨1381, 1048576⟩, ⟨15, 4⟩, true)]), (⟨1437, 1048576⟩, [(⟨61, 65536⟩, ⟨77, 20⟩, false), (⟨1437, 1048576⟩, ⟨73, 20⟩, false), (⟨23, 16384⟩, ⟨73, 20⟩, true), (⟨377, 262144⟩, ⟨73, 20⟩, true)]), (⟨1943, 1048576⟩, [(⟨19, 16384⟩, ⟨18, 5⟩, false), (⟨699, 524288⟩, ⟨15, 4⟩, false), (⟨395, 262144⟩, ⟨73, 20⟩, false), (⟨1943, 1048576⟩, ⟨37, 10⟩, false), (⟨1007, 524288⟩, ⟨37, 10⟩, false)]), (⟨2449, 1048576⟩, [(⟨91, 65536⟩, ⟨73, 20⟩, false), (⟨61, 32768⟩, ⟨15, 4⟩, false), (⟨2449, 1048576⟩, ⟨15, 4⟩, false), (⟨315, 131072⟩, ⟨4, 1⟩, false)]), (⟨2955, 1048576⟩, [(⟨53, 32768⟩, ⟨73, 20⟩, false), (⟨1163, 524288⟩, ⟨77, 20⟩, false), (⟨165, 65536⟩, ⟨79, 20⟩, false), (⟨2955, 1048576⟩, ⟨15, 4⟩, false), (⟨1513, 524288⟩, ⟨39, 10⟩, false)]), (⟨3461, 1048576⟩, [(⟨121, 65536⟩, ⟨73, 20⟩, false), (⟨1349, 524288⟩, ⟨39, 10⟩, false), (⟨3461, 1048576⟩, ⟨37, 10⟩, false), (⟨883, 262144⟩, ⟨9, 2⟩, true)]), (⟨3967, 1048576⟩, [(⟨155, 131072⟩, ⟨4, 1⟩, false), (⟨131, 65536⟩, ⟨79, 20⟩, false), (⟨2951, 1048576⟩, ⟨77, 20⟩, false), (⟨1903, 524288⟩, ⟨39, 10⟩, false)]), (⟨4473, 1048576⟩, [(⟨229, 131072⟩, ⟨15, 4⟩, false), (⟨1283, 524288⟩, ⟨81, 20⟩, false), (⟨825, 262144⟩, ⟨83, 20⟩, false)])],
  [(⟨453, 524288⟩, [(⟨535, 524288⟩, ⟨18, 5⟩, false)]), (⟨329, 262144⟩, [(⟨487, 524288⟩, ⟨37, 10⟩, false), (⟨329, 262144⟩, ⟨18, 5⟩, false), (⟨185, 131072⟩, ⟨73, 20⟩, true)]), (⟨267, 131072⟩, [(⟨171, 131072⟩, ⟨18, 5⟩, false), (⟨195, 131072⟩, ⟨15, 4⟩, false), (⟨207, 131072⟩, ⟨37, 10⟩, false), (⟨219, 131072⟩, ⟨18, 5⟩, false), (⟨267, 131072⟩, ⟨73, 20⟩, false), (⟨575, 262144⟩, ⟨73, 20⟩, true)]), (⟨1273, 524288⟩, [(⟨783, 524288⟩, ⟨15, 4⟩, false), (⟨257, 131072⟩, ⟨15, 4⟩, false), (⟨2301, 1048576⟩, ⟨37, 10⟩, false), (⟨1273, 524288⟩, ⟨37, 10⟩, false), (⟨1355, 524288⟩, ⟨73, 20⟩, true)]), (⟨739, 262144⟩, [(⟨441, 262144⟩, ⟨73, 20⟩, false), (⟨1031, 524288⟩, ⟨39, 10⟩, false), (⟨295, 131072⟩, ⟨37, 10⟩, false), (⟨739, 262144⟩, ⟨15, 4⟩, false), (⟨195, 65536⟩, ⟨15, 4⟩, false)]), (⟨59, 16384⟩, [(⟨1079, 524288⟩, ⟨37, 10⟩, false), (⟨2967, 1048576⟩, ⟨77, 20⟩, false), (⟨1585, 524288⟩, ⟨77, 20⟩, false), (⟨843, 262144⟩, ⟨77, 20⟩, false), (⟨59, 16384⟩, ⟨39, 10⟩, false), (⟨985, 262144⟩, ⟨4, 1⟩, false)]), (⟨1149, 262144⟩, [(⟨383, 262144⟩, ⟨79, 20⟩, false), (⟨2553, 1048576⟩, ⟨39, 10⟩, false), (⟨1787, 524288⟩, ⟨77, 20⟩, false), (⟨1149, 262144⟩, ⟨15, 4⟩, false), (⟨595, 131072⟩, ⟨39, 10⟩, false)]), (⟨677, 131072⟩, [(⟨737, 262144⟩, ⟨15, 4⟩, false), (⟨2091, 524288⟩, ⟨39, 10⟩, false), (⟨677, 131072⟩, ⟨15, 4⟩, false), (⟨1395, 262144⟩, ⟨89, 20⟩, true)]), (⟨2913, 524288⟩, [(⟨903, 524288⟩, ⟨21, 5⟩, false), (⟨1573, 524288⟩, ⟨79, 20⟩, false), (⟨2243, 524288⟩, ⟨39, 10⟩, false), (⟨2913, 524288⟩, ⟨39, 10⟩, false), (⟨2995, 524288⟩, ⟨11, 2⟩, true)]), (⟨1559, 262144⟩, [(⟨769, 262144⟩, ⟨37, 10⟩, false), (⟨2195, 524288⟩, ⟨4, 1⟩, false), (⟨5703, 1048576⟩, ⟨81, 20⟩, false)]), (⟨441, 65536⟩, [(⟨2861, 1048576⟩, ⟨77, 20⟩, false), (⟨4077, 1048576⟩, ⟨83, 20⟩, false), (⟨5293, 1048576⟩, ⟨83, 20⟩, false)])],
  [(⟨319, 262144⟩, [(⟨319, 262144⟩, ⟨73, 20⟩, false), (⟨815, 524288⟩, ⟨18, 5⟩, true)]), (⟨981, 524288⟩, [(⟨981, 524288⟩, ⟨18, 5⟩, false), (⟨579, 262144⟩, ⟨18, 5⟩, true)]), (⟨331, 131072⟩, [(⟨211, 131072⟩, ⟨37, 10⟩, false), (⟨331, 131072⟩, ⟨73, 20⟩, false), (⟨171, 65536⟩, ⟨73, 20⟩, true), (⟨2825, 1048576⟩, ⟨18, 5⟩, true), (⟨1501, 524288⟩, ⟨73, 20⟩, true)]), (⟨1667, 524288⟩, [(⟨1011, 524288⟩, ⟨73, 20⟩, false), (⟨1339, 524288⟩, ⟨37, 10⟩, false), (⟨1667, 524288⟩, ⟨37, 10⟩, false), (⟨461, 131072⟩, ⟨73, 20⟩, true)]), (⟨2353, 524288⟩, [(⟨1345, 524288⟩, ⟨73, 20⟩, false), (⟨1849, 524288⟩, ⟨73, 20⟩, false), (⟨2353, 524288⟩, ⟨73, 20⟩, false), (⟨1265, 262144⟩, ⟨37, 10⟩, false)]), (⟨3039, 524288⟩, [(⟨1679, 524288⟩, ⟨37, 10⟩, false), (⟨2359, 524288⟩, ⟨77, 20⟩, false), (⟨2529, 524288⟩, ⟨77, 20⟩, false), (⟨2699, 524288⟩, ⟨15, 4⟩, false), (⟨3039, 524288⟩, ⟨39, 10⟩, false), (⟨201, 32768⟩, ⟨4, 1⟩, false)]), (⟨3725, 524288⟩, [(⟨289, 131072⟩, ⟨4, 1⟩, false), (⟨503, 131072⟩, ⟨77, 20⟩, false), (⟨5737, 1048576⟩, ⟨77, 20⟩, false), (⟨3725, 524288⟩, ⟨15, 4⟩, false), (⟨1951, 262144⟩, ⟨77, 20⟩, false)]), (⟨8823, 1048576⟩, [(⟨1173, 262144⟩, ⟨37, 10⟩, false), (⟨3379, 524288⟩, ⟨39, 10⟩, false), (⟨8823, 1048576⟩, ⟨37, 10⟩, false), (⟨9177, 1048576⟩, ⟨9, 2⟩, true)]), (⟨4755, 524288⟩, [(⟨1393, 524288⟩, ⟨83, 20⟩, false), (⟨5027, 1048576⟩, ⟨79, 20⟩, false), (⟨1817, 262144⟩, ⟨39, 10⟩, false), (⟨4755, 524288⟩, ⟨39, 10⟩, false), (⟨9801, 1048576⟩, ⟨113, 20⟩, true)]), (⟨2549, 262144⟩, [(⟨1205, 262144⟩, ⟨15, 4⟩, false), (⟨6967, 1048576⟩, ⟨4, 1⟩, false), (⟨4557, 524288⟩, ⟨81, 20⟩, false)]), (⟨723, 65536⟩, [(⟨2233, 524288⟩, ⟨39, 10⟩, false), (⟨6447, 1048576⟩, ⟨83, 20⟩, false), (⟨2107, 262144⟩, ⟨83, 20⟩, false)])],
  [(⟨947, 524288⟩, [(⟨1241, 524288⟩, ⟨18, 5⟩, false)]), (⟨3, 1024⟩, [(⟨3, 1024⟩, ⟨18, 5⟩, false), (⟨915, 262144⟩, ⟨18, 5⟩, true)]), (⟨2713, 524288⟩, [(⟨393, 131072⟩, ⟨37, 10⟩, false), (⟨4285, 1048576⟩, ⟨37, 10⟩, false), (⟨2285, 524288⟩, ⟨18, 5⟩, false), (⟨607, 131072⟩, ⟨18, 5⟩, false), (⟨2713, 524288⟩, ⟨73, 20⟩, false), (⟨3007, 524288⟩, ⟨73, 20⟩, true)]), (⟨1945, 262144⟩, [(⟨2149, 524288⟩, ⟨37, 10⟩, false), (⟨6039, 1048576⟩, ⟨37, 10⟩, false), (⟨1945, 262144⟩, ⟨37, 10⟩, false), (⟨523, 65536⟩, ⟨37, 10⟩, false)]), (⟨5067, 524288⟩, [(⟨5451, 1048576⟩, ⟨37, 10⟩, false), (⟨487, 65536⟩, ⟨77, 20⟩, false), (⟨4189, 524288⟩, ⟨77, 20⟩, false), (⟨8963, 1048576⟩, ⟨77, 20⟩, false), (⟨5067, 524288⟩, ⟨39, 10⟩, false), (⟨5361, 524288⟩, ⟨4, 1⟩, false)]), (⟨1561, 131072⟩, [(⟨1831, 524288⟩, ⟨4, 1⟩, false), (⟨1651, 262144⟩, ⟨77, 20⟩, false), (⟨4773, 524288⟩, ⟨77, 20⟩, false), (⟨11017, 1048576⟩, ⟨79, 20⟩, false), (⟨1561, 131072⟩, ⟨15, 4⟩, false), (⟨3269, 262144⟩, ⟨77, 20⟩, false)]), (⟨14843, 1048576⟩, [(⟨7759, 1048576⟩, ⟨37, 10⟩, false), (⟨11301, 1048576⟩, ⟨39, 10⟩, false), (⟨14843, 1048576⟩, ⟨37, 10⟩, false), (⟨15431, 1048576⟩, ⟨91, 20⟩, true)]), (⟨4005, 262144⟩, [(⟨2247, 524288⟩, ⟨21, 5⟩, false), (⟨521, 65536⟩, ⟨79, 20⟩, false), (⟨6089, 524288⟩, ⟨39, 10⟩, false), (⟨4005, 262144⟩, ⟨79, 20⟩, false), (⟨16277, 1048576⟩, ⟨119, 20⟩, true)]), (⟨8599, 524288⟩, [(⟨983, 131072⟩, ⟨15, 4⟩, false), (⟨5741, 524288⟩, ⟨4, 1⟩, false), (⟨3775, 262144⟩, ⟨81, 20⟩, false)]), (⟨611, 32768⟩, [(⟨7261, 1048576⟩, ⟨39, 10⟩, false), (⟨331, 32768⟩, ⟨83, 20⟩, false), (⟨6961, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨649, 131072⟩, [(⟨793, 262144⟩, ⟨73, 20⟩, false), (⟨649, 131072⟩, ⟨18, 5⟩, false), (⟨5587, 1048576⟩, ⟨37, 10⟩, true), (⟨2991, 524288⟩, ⟨18, 5⟩, true)]), (⟨37, 4096⟩, [(⟨165, 32768⟩, ⟨37, 10⟩, false), (⟨461, 65536⟩, ⟨37, 10⟩, false), (⟨37, 4096⟩, ⟨18, 5⟩, false), (⟨5131, 524288⟩, ⟨37, 10⟩, true)]), (⟨1719, 131072⟩, [(⟨7389, 1048576⟩, ⟨15, 4⟩, false), (⟨5285, 524288⟩, ⟨73, 20⟩, false), (⟨1719, 131072⟩, ⟨37, 10⟩, false), (⟨7271, 524288⟩, ⟨37, 10⟩, false)]), (⟨1127, 65536⟩, [(⟨4749, 524288⟩, ⟨37, 10⟩, false), (⟨13765, 1048576⟩, ⟨77, 20⟩, false), (⟨1127, 65536⟩, ⟨77, 20⟩, false), (⟨9411, 524288⟩, ⟨4, 1⟩, false)]), (⟨2789, 131072⟩, [(⟨6253, 1048576⟩, ⟨81, 20⟩, false), (⟨5803, 524288⟩, ⟨39, 10⟩, false), (⟨16959, 1048576⟩, ⟨77, 20⟩, false), (⟨4909, 262144⟩, ⟨39, 10⟩, false), (⟨2789, 131072⟩, ⟨15, 4⟩, false), (⟨11551, 524288⟩, ⟨77, 20⟩, false)]), (⟨831, 32768⟩, [(⟨6857, 524288⟩, ⟨37, 10⟩, false), (⟨20153, 1048576⟩, ⟨77, 20⟩, false), (⟨5843, 262144⟩, ⟨77, 20⟩, false), (⟨831, 32768⟩, ⟨39, 10⟩, false), (⟨13691, 524288⟩, ⟨24, 5⟩, true)]), (⟨13831, 524288⟩, [(⟨1883, 262144⟩, ⟨17, 4⟩, false), (⟨7121, 524288⟩, ⟨4, 1⟩, false), (⟨2619, 131072⟩, ⟨39, 10⟩, false), (⟨13831, 524288⟩, ⟨79, 20⟩, false), (⟨1757, 65536⟩, ⟨119, 20⟩, true)]), (⟨7183, 262144⟩, [(⟨3481, 262144⟩, ⟨37, 10⟩, false), (⟨20483, 1048576⟩, ⟨79, 20⟩, false), (⟨13521, 524288⟩, ⟨4, 1⟩, false)]), (⟨3859, 131072⟩, [(⟨13373, 1048576⟩, ⟨15, 4⟩, false), (⟨2459, 131072⟩, ⟨4, 1⟩, false), (⟨6493, 262144⟩, ⟨4, 1⟩, false)]), (⟨2197, 65536⟩, [(⟨6141, 524288⟩, ⟨79, 20⟩, false), (⟨18057, 1048576⟩, ⟨83, 20⟩, false), (⟨2979, 131072⟩, ⟨83, 20⟩, false)])],
  [],
  [],
  [],
]
def cert16_b1_ymax : QPair := ⟨485, 1024⟩
def cert16_b1_Gp : QPair := ⟨2379, 1000⟩
def cert16_b1_pair1 : List (QPair × QPair × QPair) := [(⟨485, 8192⟩, ⟨1, 1⟩, ⟨6165, 16384⟩), (⟨1455, 16384⟩, ⟨65441, 65536⟩, ⟨27971, 65536⟩), (⟨3395, 32768⟩, ⟨16333, 16384⟩, ⟨14657, 32768⟩), (⟨485, 4096⟩, ⟨4079, 4096⟩, ⟨1907, 4096⟩), (⟨4365, 32768⟩, ⟨65189, 65536⟩, ⟨31595, 65536⟩), (⟨9215, 65536⟩, ⟨65107, 65536⟩, ⟨8025, 16384⟩), (⟨2425, 16384⟩, ⟨65063, 65536⟩, ⟨32583, 65536⟩), (⟨10185, 65536⟩, ⟨32509, 32768⟩, ⟨16523, 32768⟩), (⟨20855, 131072⟩, ⟨64971, 65536⟩, ⟨33271, 65536⟩), (⟨5335, 32768⟩, ⟨64947, 65536⟩, ⟨33491, 65536⟩), (⟨21825, 131072⟩, ⟨64923, 65536⟩, ⟨8427, 16384⟩), (⟨11155, 65536⟩, ⟨32449, 32768⟩, ⟨265, 512⟩), (⟨22795, 131072⟩, ⟨64873, 65536⟩, ⟨2133, 4096⟩), (⟨1455, 8192⟩, ⟨64847, 65536⟩, ⟨8583, 16384⟩), (⟨47045, 262144⟩, ⟨64821, 65536⟩, ⟨34433, 65536⟩), (⟨23765, 131072⟩, ⟨8101, 8192⟩, ⟨34533, 65536⟩), (⟨48015, 262144⟩, ⟨64795, 65536⟩, ⟨4329, 8192⟩), (⟨12125, 65536⟩, ⟨32391, 32768⟩, ⟨17365, 32768⟩), (⟨48985, 262144⟩, ⟨253, 256⟩, ⟨34827, 65536⟩), (⟨24735, 131072⟩, ⟨64755, 65536⟩, ⟨34923, 65536⟩), (⟨49955, 262144⟩, ⟨64741, 65536⟩, ⟨35019, 65536⟩), (⟨6305, 32768⟩, ⟨8091, 8192⟩, ⟨17557, 32768⟩), (⟨50925, 262144⟩, ⟨32357, 32768⟩, ⟨4401, 8192⟩), (⟨25705, 131072⟩, ⟨16175, 16384⟩, ⟨35301, 65536⟩), (⟨103305, 524288⟩, ⟨32343, 32768⟩, ⟨35347, 65536⟩), (⟨51895, 262144⟩, ⟨64679, 65536⟩, ⟨35393, 65536⟩), (⟨104275, 524288⟩, ⟨2021, 2048⟩, ⟨35439, 65536⟩), (⟨13095, 65536⟩, ⟨64665, 65536⟩, ⟨35485, 65536⟩), (⟨105245, 524288⟩, ⟨32329, 32768⟩, ⟨35531, 65536⟩), (⟨52865, 262144⟩, ⟨64651, 65536⟩, ⟨4447, 8192⟩), (⟨106215, 524288⟩, ⟨16161, 16384⟩, ⟨35621, 65536⟩), (⟨26675, 131072⟩, ⟨64637, 65536⟩, ⟨17833, 32768⟩), (⟨107185, 524288⟩, ⟨32315, 32768⟩, ⟨35711, 65536⟩), (⟨53835, 262144⟩, ⟨64623, 65536⟩, ⟨8939, 16384⟩), (⟨108155, 524288⟩, ⟨8077, 8192⟩, ⟨4475, 8192⟩), (⟨3395, 16384⟩, ⟨64609, 65536⟩, ⟨8961, 16384⟩), (⟨109125, 524288⟩, ⟨64601, 65536⟩, ⟨2243, 4096⟩), (⟨54805, 262144⟩, ⟨32297, 32768⟩, ⟨8983, 16384⟩), (⟨110095, 524288⟩, ⟨64587, 65536⟩, ⟨4497, 8192⟩), (⟨220675, 1048576⟩, ⟨16145, 16384⟩, ⟨17999, 32768⟩), (⟨27645, 131072⟩, ⟨1009, 1024⟩, ⟨9005, 16384⟩), (⟨221645, 1048576⟩, ⟨64573, 65536⟩, ⟨36041, 65536⟩), (⟨111065, 524288⟩, ⟨64569, 65536⟩, ⟨36063, 65536⟩), (⟨222615, 1048576⟩, ⟨64565, 65536⟩, ⟨36085, 65536⟩), (⟨55775, 262144⟩, ⟨32281, 32768⟩, ⟨18053, 32768⟩), (⟨223585, 1048576⟩, ⟨32279, 32768⟩, ⟨1129, 2048⟩), (⟨112035, 524288⟩, ⟨32277, 32768⟩, ⟨36149, 65536⟩), (⟨224555, 1048576⟩, ⟨64551, 65536⟩, ⟨36171, 65536⟩), (⟨14065, 65536⟩, ⟨64547, 65536⟩, ⟨1131, 2048⟩), (⟨225525, 1048576⟩, ⟨64543, 65536⟩, ⟨18107, 32768⟩), (⟨113005, 524288⟩, ⟨16135, 16384⟩, ⟨36235, 65536⟩), (⟨226495, 1048576⟩, ⟨8067, 8192⟩, ⟨1133, 2048⟩), (⟨56745, 262144⟩, ⟨16133, 16384⟩, ⟨36277, 65536⟩), (⟨227465, 1048576⟩, ⟨64529, 65536⟩, ⟨36299, 65536⟩), (⟨113975, 524288⟩, ⟨64525, 65536⟩, ⟨1135, 2048⟩), (⟨228435, 1048576⟩, ⟨64521, 65536⟩, ⟨36341, 65536⟩), (⟨28615, 131072⟩, ⟨64517, 65536⟩, ⟨18181, 32768⟩), (⟨229405, 1048576⟩, ⟨32257, 32768⟩, ⟨36383, 65536⟩), (⟨114945, 524288⟩, ⟨32255, 32768⟩, ⟨9101, 16384⟩), (⟨230375, 1048576⟩, ⟨32253, 32768⟩, ⟨36425, 65536⟩), (⟨57715, 262144⟩, ⟨64503, 65536⟩, ⟨18223, 32768⟩), (⟨231345, 1048576⟩, ⟨64499, 65536⟩, ⟨36467, 65536⟩), (⟨115915, 524288⟩, ⟨64495, 65536⟩, ⟨4561, 8192⟩), (⟨232315, 1048576⟩, ⟨64491, 65536⟩, ⟨36509, 65536⟩), (⟨7275, 32768⟩, ⟨8061, 8192⟩, ⟨36529, 65536⟩), (⟨233285, 1048576⟩, ⟨16121, 16384⟩, ⟨18275, 32768⟩), (⟨116885, 524288⟩, ⟨2015, 2048⟩, ⟨36571, 65536⟩), (⟨234255, 1048576⟩, ⟨16119, 16384⟩, ⟨2287, 4096⟩), (⟨58685, 262144⟩, ⟨64473, 65536⟩, ⟨9153, 16384⟩), (⟨235225, 1048576⟩, ⟨64469, 65536⟩, ⟨36633, 65536⟩), (⟨117855, 524288⟩, ⟨64465, 65536⟩, ⟨36653, 65536⟩), (⟨236195, 1048576⟩, ⟨64461, 65536⟩, ⟨18337, 32768⟩), (⟨29585, 131072⟩, ⟨64457, 65536⟩, ⟨18347, 32768⟩), (⟨237165, 1048576⟩, ⟨32227, 32768⟩, ⟨36715, 65536⟩), (⟨118825, 524288⟩, ⟨32225, 32768⟩, ⟨36735, 65536⟩), (⟨238135, 1048576⟩, ⟨32223, 32768⟩, ⟨36755, 65536⟩), (⟨59655, 262144⟩, ⟨32221, 32768⟩, ⟨4597, 8192⟩), (⟨239105, 1048576⟩, ⟨32219, 32768⟩, ⟨9199, 16384⟩), (⟨119795, 524288⟩, ⟨64435, 65536⟩, ⟨2301, 4096⟩), (⟨240075, 1048576⟩, ⟨64431, 65536⟩, ⟨9209, 16384⟩), (⟨15035, 65536⟩, ⟨64427, 65536⟩, ⟨36857, 65536⟩), (⟨241045, 1048576⟩, ⟨64423, 65536⟩, ⟨36877, 65536⟩), (⟨120765, 524288⟩, ⟨64419, 65536⟩, ⟨36897, 65536⟩), (⟨242015, 1048576⟩, ⟨64415, 65536⟩, ⟨36917, 65536⟩), (⟨60625, 262144⟩, ⟨16103, 16384⟩, ⟨36937, 65536⟩), (⟨242985, 1048576⟩, ⟨8051, 8192⟩, ⟨36957, 65536⟩), (⟨121735, 524288⟩, ⟨16101, 16384⟩, ⟨36977, 65536⟩), (⟨243955, 1048576⟩, ⟨4025, 4096⟩, ⟨36997, 65536⟩), (⟨30555, 131072⟩, ⟨16099, 16384⟩, ⟨37017, 65536⟩), (⟨244925, 1048576⟩, ⟨8049, 8192⟩, ⟨9259, 16384⟩), (⟨122705, 524288⟩, ⟨16097, 16384⟩, ⟨579, 1024⟩), (⟨245895, 1048576⟩, ⟨64385, 65536⟩, ⟨9269, 16384⟩), (⟨61595, 262144⟩, ⟨64381, 65536⟩, ⟨4637, 8192⟩), (⟨246865, 1048576⟩, ⟨64377, 65536⟩, ⟨37115, 65536⟩), (⟨123675, 524288⟩, ⟨64373, 65536⟩, ⟨37135, 65536⟩), (⟨247835, 1048576⟩, ⟨64369, 65536⟩, ⟨37155, 65536⟩), (⟨485, 2048⟩, ⟨64365, 65536⟩, ⟨18587, 32768⟩), (⟨124645, 524288⟩, ⟨64361, 65536⟩, ⟨37213, 65536⟩), (⟨62565, 262144⟩, ⟨64353, 65536⟩, ⟨9313, 16384⟩), (⟨250745, 1048576⟩, ⟨32173, 32768⟩, ⟨4659, 8192⟩), (⟨125615, 524288⟩, ⟨32171, 32768⟩, ⟨37291, 65536⟩), (⟨31525, 131072⟩, ⟨32169, 32768⟩, ⟨18665, 32768⟩), (⟨126585, 524288⟩, ⟨32165, 32768⟩, ⟨4671, 8192⟩), (⟨63535, 262144⟩, ⟨32161, 32768⟩, ⟨37407, 65536⟩), (⟨127555, 524288⟩, ⟨32157, 32768⟩, ⟨37445, 65536⟩), (⟨16005, 65536⟩, ⟨32153, 32768⟩, ⟨37483, 65536⟩), (⟨128525, 524288⟩, ⟨32149, 32768⟩, ⟨37521, 65536⟩), (⟨64505, 262144⟩, ⟨32145, 32768⟩, ⟨37559, 65536⟩), (⟨129495, 524288⟩, ⟨32141, 32768⟩, ⟨9399, 16384⟩), (⟨32495, 131072⟩, ⟨32137, 32768⟩, ⟨18817, 32768⟩), (⟨130465, 524288⟩, ⟨32133, 32768⟩, ⟨4709, 8192⟩), (⟨65475, 262144⟩, ⟨32129, 32768⟩, ⟨37709, 65536⟩), (⟨131435, 524288⟩, ⟨32125, 32768⟩, ⟨18873, 32768⟩), (⟨8245, 32768⟩, ⟨32121, 32768⟩, ⟨37783, 65536⟩), (⟨132405, 524288⟩, ⟨32117, 32768⟩, ⟨9455, 16384⟩), (⟨66445, 262144⟩, ⟨32113, 32768⟩, ⟨37857, 65536⟩), (⟨133375, 524288⟩, ⟨32109, 32768⟩, ⟨37893, 65536⟩), (⟨33465, 131072⟩, ⟨32105, 32768⟩, ⟨18965, 32768⟩), (⟨67415, 262144⟩, ⟨64201, 65536⟩, ⟨38003, 65536⟩), (⟨16975, 65536⟩, ⟨64185, 65536⟩, ⟨38075, 65536⟩), (⟨68385, 262144⟩, ⟨64169, 65536⟩, ⟨38147, 65536⟩), (⟨34435, 131072⟩, ⟨8019, 8192⟩, ⟨19109, 32768⟩), (⟨69355, 262144⟩, ⟨64135, 65536⟩, ⟨38289, 65536⟩), (⟨4365, 16384⟩, ⟨64119, 65536⟩, ⟨38359, 65536⟩), (⟨70325, 262144⟩, ⟨32051, 32768⟩, ⟨38429, 65536⟩), (⟨35405, 131072⟩, ⟨64085, 65536⟩, ⟨38499, 65536⟩), (⟨71295, 262144⟩, ⟨64069, 65536⟩, ⟨4821, 8192⟩), (⟨17945, 65536⟩, ⟨16013, 16384⟩, ⟨9659, 16384⟩), (⟨36375, 131072⟩, ⟨64035, 65536⟩, ⟨9693, 16384⟩), (⟨9215, 32768⟩, ⟨125, 128⟩, ⟨19453, 32768⟩), (⟨37345, 131072⟩, ⟨31983, 32768⟩, ⟨19519, 32768⟩), (⟨18915, 65536⟩, ⟨63931, 65536⟩, ⟨39169, 65536⟩), (⟨38315, 131072⟩, ⟨7987, 8192⟩, ⟨19649, 32768⟩), (⟨2425, 8192⟩, ⟨63861, 65536⟩, ⟨19713, 32768⟩), (⟨19885, 65536⟩, ⟨31913, 32768⟩, ⟨9919, 16384⟩), (⟨10185, 32768⟩, ⟨31877, 32768⟩, ⟨39921, 65536⟩), (⟨20855, 65536⟩, ⟨63681, 65536⟩, ⟨40159, 65536⟩), (⟨5335, 16384⟩, ⟨7951, 8192⟩, ⟨40393, 65536⟩), (⟨11155, 32768⟩, ⟨63533, 65536⟩, ⟨10211, 16384⟩), (⟨1455, 4096⟩, ⟨63381, 65536⟩, ⟨41277, 65536⟩), (⟨12125, 32768⟩, ⟨31613, 32768⟩, ⟨41691, 65536⟩), (⟨6305, 16384⟩, ⟨31533, 32768⟩, ⟨42089, 65536⟩), (⟨3395, 8192⟩, ⟨62903, 65536⟩, ⟨21419, 32768⟩), (⟨7275, 16384⟩, ⟨62567, 65536⟩, ⟨43533, 65536⟩), (⟨485, 1024⟩, ⟨7777, 8192⟩, ⟨11045, 16384⟩)]
def cert16_b1_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨485, 1024⟩, ⟨16463, 16384⟩, ⟨2743, 8192⟩), (⟨1, 16⟩, ⟨485, 1024⟩, ⟨16369, 16384⟩, ⟨13687, 32768⟩), (⟨3, 32⟩, ⟨483, 1024⟩, ⟨4069, 4096⟩, ⟨31033, 65536⟩), (⟨1, 8⟩, ⟨481, 1024⟩, ⟨2023, 2048⟩, ⟨33835, 65536⟩), (⟨5, 32⟩, ⟨239, 512⟩, ⟨32185, 32768⟩, ⟨36113, 65536⟩), (⟨3, 16⟩, ⟨475, 1024⟩, ⟨8001, 8192⟩, ⟨38033, 65536⟩), (⟨7, 32⟩, ⟨471, 1024⟩, ⟨31823, 32768⟩, ⟨39689, 65536⟩), (⟨1, 4⟩, ⟨467, 1024⟩, ⟨7911, 8192⟩, ⟨20571, 32768⟩), (⟨9, 32⟩, ⟨231, 512⟩, ⟨31465, 32768⟩, ⟨663, 1024⟩), (⟨5, 16⟩, ⟨457, 1024⟩, ⟨3911, 4096⟩, ⟨21795, 32768⟩), (⟨11, 32⟩, ⟨451, 1024⟩, ⟨62221, 65536⟩, ⟨44635, 65536⟩), (⟨3, 8⟩, ⟨223, 512⟩, ⟨61873, 65536⟩, ⟨45589, 65536⟩), (⟨13, 32⟩, ⟨55, 128⟩, ⟨61525, 65536⟩, ⟨46461, 65536⟩), (⟨7, 16⟩, ⟨217, 512⟩, ⟨61181, 65536⟩, ⟨47263, 65536⟩), (⟨15, 32⟩, ⟨107, 256⟩, ⟨7605, 8192⟩, ⟨12001, 16384⟩), (⟨1, 2⟩, ⟨211, 512⟩, ⟨60503, 65536⟩, ⟨48691, 65536⟩), (⟨17, 32⟩, ⟨13, 32⟩, ⟨30085, 32768⟩, ⟨49329, 65536⟩), (⟨9, 16⟩, ⟨205, 512⟩, ⟨59841, 65536⟩, ⟨12481, 16384⟩), (⟨19, 32⟩, ⟨403, 1024⟩, ⟨59511, 65536⟩, ⟨25239, 32768⟩), (⟨5, 8⟩, ⟨397, 1024⟩, ⟨29595, 32768⟩, ⟨50999, 65536⟩), (⟨21, 32⟩, ⟨391, 1024⟩, ⟨7359, 8192⟩, ⟨1609, 2048⟩), (⟨11, 16⟩, ⟨385, 1024⟩, ⟨58559, 65536⟩, ⟨51947, 65536⟩), (⟨23, 32⟩, ⟨379, 1024⟩, ⟨29125, 32768⟩, ⟨13095, 16384⟩), (⟨3, 4⟩, ⟨373, 1024⟩, ⟨57945, 65536⟩, ⟨13197, 16384⟩), (⟨25, 32⟩, ⟨367, 1024⟩, ⟨14411, 16384⟩, ⟨53173, 65536⟩), (⟨13, 16⟩, ⟨361, 1024⟩, ⟨28673, 32768⟩, ⟨53537, 65536⟩), (⟨27, 32⟩, ⟨89, 256⟩, ⟨28529, 32768⟩, ⟨26943, 32768⟩), (⟨7, 8⟩, ⟨175, 512⟩, ⟨887, 1024⟩, ⟨13553, 16384⟩), (⟨29, 32⟩, ⟨345, 1024⟩, ⟨7061, 8192⟩, ⟨27263, 32768⟩), (⟨15, 16⟩, ⟨339, 1024⟩, ⟨28103, 32768⟩, ⟨54819, 65536⟩), (⟨31, 32⟩, ⟨167, 512⟩, ⟨55933, 65536⟩, ⟨27551, 32768⟩), (⟨1, 1⟩, ⟨329, 1024⟩, ⟨55663, 65536⟩, ⟨13843, 16384⟩)]

theorem cert16_b1_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 63 100).toRat : ℝ) t ≤ (cert16_b1_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 63 100).toRat : ℝ) = (63 / 100 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert16_b1_Gp.toRat : ℝ) = (2379 / 1000 : ℝ) := by norm_num [cert16_b1_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (2379 / 1000 : ℝ) - gPoly (63 / 100 : ℝ) t =
      (197 / 18000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (391 / 126000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (45067 / 1008000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (85877 / 672000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (343807 / 4608000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (197 / 18000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (391 / 126000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (45067 / 1008000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (85877 / 672000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (343807 / 4608000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (2379 / 1000 : ℝ) - gPoly (63 / 100 : ℝ) t =
      (343807 / 4608000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (408439 / 504000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (31127 / 10500 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (60377 / 15750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (97877 / 63000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (343807 / 4608000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (408439 / 504000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (31127 / 10500 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (60377 / 15750 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (97877 / 63000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert16_b1_hpair4_chk : checkHpair4QP (QPair.mkQ 63 100) (QPair.mkQ 553 500) cert16_b1_Gp cert16_b1_ymax cert16_b1_pair1 cert16_b1_non1 = true := by decide
theorem cert16_b1_valid : ∀ j < 15, (cert16_b1_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert16_b1_Bp (by decide) j
theorem cert16_b1_dual_chk : checkDualV2QP 16 (cOfBpQP cert16_b1_Bp) = true := by decide
theorem cert16_b1_B0 : (cert16_b1_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 16 1 :=
  toRat_le_flagB_of_leB (by omega) (cert16_b1_valid 0 (by omega)) (by decide)
theorem cert16_b1_Blast : (cert16_b1_Bp.getD 14 (QPair.ofNat 0)).toRat ≤ flagB 16 15 :=
  toRat_le_flagB_of_leB (by omega) (cert16_b1_valid 14 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_1 : checkL4StepQP 16 1 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_2 : checkL4StepQP 16 2 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_3 : checkL4StepQP 16 3 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_4 : checkL4StepQP 16 4 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_5 : checkL4StepQP 16 5 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_6 : checkL4StepQP 16 6 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_7 : checkL4StepQP 16 7 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_8 : checkL4StepQP 16 8 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_9 : checkL4StepQP 16 9 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_10 : checkL4StepQP 16 10 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_11 : checkL4StepQP 16 11 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_12 : checkL4StepQP 16 12 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_13 : checkL4StepQP 16 13 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b1_step_14 : checkL4StepQP 16 14 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD 14 []) = true := by decide
theorem cert16_b1_steps : ∀ r : Fin 15, 1 ≤ r.1 → checkL4StepQP 16 r.1 (fun j => cert16_b1_Bp.getD j (QPair.ofNat 0)) (cert16_b1_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 553 500) (cert16_b1_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert16_b1_step_1
  | 2 => exact cert16_b1_step_2
  | 3 => exact cert16_b1_step_3
  | 4 => exact cert16_b1_step_4
  | 5 => exact cert16_b1_step_5
  | 6 => exact cert16_b1_step_6
  | 7 => exact cert16_b1_step_7
  | 8 => exact cert16_b1_step_8
  | 9 => exact cert16_b1_step_9
  | 10 => exact cert16_b1_step_10
  | 11 => exact cert16_b1_step_11
  | 12 => exact cert16_b1_step_12
  | 13 => exact cert16_b1_step_13
  | 14 => exact cert16_b1_step_14
  | _ + 15 => omega

theorem cert16_b1_pack (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 16} (hall_max : ∀ j : Fin 16, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 16, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (63 / 100 : ℝ)) :
    (∏ i : Fin 16, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 16, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 16 cert16_b1_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 63 100).toRat : ℝ) = (63 / 100 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 553 500) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert16_b1_valid cert16_b1_dual_chk cert16_b1_B0 cert16_b1_Blast cert16_b1_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert16_b1_hpair4_chk cert16_b1_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

/-! #### `cert16_b2` (`n = 16`, `S ≤ 13/20`, `M₄ = 28/25`, `Gp = 2403/1000`, gain `+3.5439` nats) -/
def cert16_b2_Bp : List QPair := [⟨1, 18496⟩, ⟨16, 65025⟩, ⟨9, 14161⟩, ⟨64, 48841⟩, ⟨25, 10404⟩, ⟨144, 34969⟩, ⟨49, 7225⟩, ⟨45, 4096⟩, ⟨1161, 65536⟩, ⟨1877, 65536⟩, ⟨387, 8192⟩, ⟨1321, 16384⟩, ⟨169, 1156⟩, ⟨784, 2601⟩, ⟨225, 289⟩]
def cert16_b2_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨923, 1048576⟩, [(⟨183, 262144⟩, ⟨37, 10⟩, false), (⟨923, 1048576⟩, ⟨18, 5⟩, false), (⟨955, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1421, 1048576⟩, [(⟨121, 131072⟩, ⟨37, 10⟩, false), (⟨1081, 1048576⟩, ⟨18, 5⟩, false), (⟨597, 524288⟩, ⟨73, 20⟩, false), (⟨1421, 1048576⟩, ⟨73, 20⟩, false), (⟨1453, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1919, 1048576⟩, [(⟨847, 1048576⟩, ⟨77, 20⟩, false), (⟨301, 262144⟩, ⟨15, 4⟩, false), (⟨1383, 1048576⟩, ⟨15, 4⟩, false), (⟨781, 524288⟩, ⟨73, 20⟩, false), (⟨1919, 1048576⟩, ⟨15, 4⟩, false), (⟨1951, 1048576⟩, ⟨15, 4⟩, false)]), (⟨2417, 1048576⟩, [(⟨45, 32768⟩, ⟨73, 20⟩, false), (⟨241, 131072⟩, ⟨15, 4⟩, false), (⟨2417, 1048576⟩, ⟨15, 4⟩, false), (⟨2449, 1048576⟩, ⟨4, 1⟩, false)]), (⟨2915, 1048576⟩, [(⟨1677, 1048576⟩, ⟨73, 20⟩, false), (⟨287, 131072⟩, ⟨77, 20⟩, false), (⟨2915, 1048576⟩, ⟨15, 4⟩, false), (⟨2947, 1048576⟩, ⟨39, 10⟩, false)]), (⟨3413, 1048576⟩, [(⟨1913, 1048576⟩, ⟨73, 20⟩, false), (⟨2663, 1048576⟩, ⟨39, 10⟩, false), (⟨3413, 1048576⟩, ⟨37, 10⟩, false), (⟨3445, 1048576⟩, ⟨89, 20⟩, true)]), (⟨3911, 1048576⟩, [(⟨619, 524288⟩, ⟨79, 20⟩, false), (⟨2089, 1048576⟩, ⟨79, 20⟩, false), (⟨735, 262144⟩, ⟨77, 20⟩, false), (⟨1895, 524288⟩, ⟨39, 10⟩, false)]), (⟨4409, 1048576⟩, [(⟨457, 262144⟩, ⟨15, 4⟩, false), (⟨5, 2048⟩, ⟨81, 20⟩, false), (⟨823, 262144⟩, ⟨83, 20⟩, false)])],
  [(⟨453, 524288⟩, [(⟨1031, 1048576⟩, ⟨18, 5⟩, false)]), (⟨329, 262144⟩, [(⟨487, 524288⟩, ⟨73, 20⟩, false), (⟨1145, 1048576⟩, ⟨15, 4⟩, false), (⟨329, 262144⟩, ⟨18, 5⟩, false), (⟨1441, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1521, 1048576⟩, [(⟨823, 524288⟩, ⟨18, 5⟩, false)]), (⟨863, 524288⟩, [(⟨293, 262144⟩, ⟨15, 4⟩, false), (⟨1449, 1048576⟩, ⟨15, 4⟩, false), (⟨397, 262144⟩, ⟨15, 4⟩, false), (⟨863, 524288⟩, ⟨73, 20⟩, false), (⟨1851, 1048576⟩, ⟨73, 20⟩, true)]), (⟨267, 131072⟩, [(⟨171, 131072⟩, ⟨73, 20⟩, false), (⟨267, 131072⟩, ⟨18, 5⟩, false), (⟨2261, 1048576⟩, ⟨37, 10⟩, true)]), (⟨1273, 524288⟩, [(⟨783, 524288⟩, ⟨15, 4⟩, false), (⟨257, 131072⟩, ⟨15, 4⟩, false), (⟨2301, 1048576⟩, ⟨37, 10⟩, false), (⟨1273, 524288⟩, ⟨73, 20⟩, false), (⟨2671, 1048576⟩, ⟨73, 20⟩, true)]), (⟨739, 262144⟩, [(⟨441, 262144⟩, ⟨73, 20⟩, false), (⟨1031, 524288⟩, ⟨39, 10⟩, false), (⟨295, 131072⟩, ⟨37, 10⟩, false), (⟨739, 262144⟩, ⟨15, 4⟩, false), (⟨3081, 1048576⟩, ⟨15, 4⟩, false)]), (⟨59, 16384⟩, [(⟨1079, 524288⟩, ⟨37, 10⟩, false), (⟨2967, 1048576⟩, ⟨77, 20⟩, false), (⟨1585, 524288⟩, ⟨15, 4⟩, false), (⟨843, 262144⟩, ⟨77, 20⟩, false), (⟨59, 16384⟩, ⟨39, 10⟩, false), (⟨3901, 1048576⟩, ⟨4, 1⟩, false)]), (⟨1149, 262144⟩, [(⟨383, 262144⟩, ⟨39, 10⟩, false), (⟨2553, 1048576⟩, ⟨77, 20⟩, false), (⟨1787, 524288⟩, ⟨77, 20⟩, false), (⟨1149, 262144⟩, ⟨15, 4⟩, false), (⟨4721, 1048576⟩, ⟨39, 10⟩, false)]), (⟨677, 131072⟩, [(⟨737, 262144⟩, ⟨37, 10⟩, false), (⟨2091, 524288⟩, ⟨39, 10⟩, false), (⟨677, 131072⟩, ⟨37, 10⟩, false), (⟨5541, 1048576⟩, ⟨89, 20⟩, true)]), (⟨2913, 524288⟩, [(⟨903, 524288⟩, ⟨83, 20⟩, false), (⟨1573, 524288⟩, ⟨79, 20⟩, false), (⟨2243, 524288⟩, ⟨39, 10⟩, false), (⟨2913, 524288⟩, ⟨39, 10⟩, false), (⟨5951, 1048576⟩, ⟨111, 20⟩, true)]), (⟨1559, 262144⟩, [(⟨761, 262144⟩, ⟨37, 10⟩, false), (⟨2171, 524288⟩, ⟨4, 1⟩, false), (⟨5639, 1048576⟩, ⟨81, 20⟩, false)]), (⟨441, 65536⟩, [(⟨707, 262144⟩, ⟨77, 20⟩, false), (⟨1007, 262144⟩, ⟨83, 20⟩, false), (⟨5229, 1048576⟩, ⟨83, 20⟩, false)])],
  [(⟨317, 262144⟩, [(⟨379, 262144⟩, ⟨18, 5⟩, false)]), (⟨487, 262144⟩, [(⟨487, 262144⟩, ⟨18, 5⟩, false), (⟨549, 262144⟩, ⟨18, 5⟩, true)]), (⟨2627, 1048576⟩, [(⟨839, 524288⟩, ⟨37, 10⟩, false), (⟨2627, 1048576⟩, ⟨73, 20⟩, false), (⟨2751, 1048576⟩, ⟨18, 5⟩, true), (⟨2875, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1653, 524288⟩, [(⟨2009, 1048576⟩, ⟨73, 20⟩, false), (⟨1329, 524288⟩, ⟨37, 10⟩, false), (⟨1653, 524288⟩, ⟨37, 10⟩, false), (⟨1777, 524288⟩, ⟨15, 4⟩, true)]), (⟨583, 131072⟩, [(⟨1335, 524288⟩, ⟨73, 20⟩, false), (⟨3667, 1048576⟩, ⟨73, 20⟩, false), (⟨583, 131072⟩, ⟨73, 20⟩, false), (⟨307, 65536⟩, ⟨15, 4⟩, false)]), (⟨3011, 524288⟩, [(⟨1665, 524288⟩, ⟨37, 10⟩, false), (⟨1169, 262144⟩, ⟨77, 20⟩, false), (⟨1253, 262144⟩, ⟨77, 20⟩, false), (⟨5349, 1048576⟩, ⟨15, 4⟩, false), (⟨3011, 524288⟩, ⟨39, 10⟩, false), (⟨3135, 524288⟩, ⟨4, 1⟩, false)]), (⟨1845, 262144⟩, [(⟨287, 131072⟩, ⟨4, 1⟩, false), (⟨1995, 524288⟩, ⟨77, 20⟩, false), (⟨5685, 1048576⟩, ⟨77, 20⟩, false), (⟨1845, 262144⟩, ⟨15, 4⟩, false), (⟨1907, 262144⟩, ⟨39, 10⟩, false)]), (⟨8739, 1048576⟩, [(⟨1163, 262144⟩, ⟨37, 10⟩, false), (⟨837, 131072⟩, ⟨39, 10⟩, false), (⟨8739, 1048576⟩, ⟨37, 10⟩, false), (⟨8987, 1048576⟩, ⟨9, 2⟩, true)]), (⟨4709, 524288⟩, [(⟨691, 262144⟩, ⟨83, 20⟩, false), (⟨2491, 524288⟩, ⟨79, 20⟩, false), (⟨225, 32768⟩, ⟨39, 10⟩, false), (⟨4709, 524288⟩, ⟨39, 10⟩, false), (⟨4833, 524288⟩, ⟨113, 20⟩, true)]), (⟨5049, 524288⟩, [(⟨4811, 1048576⟩, ⟨15, 4⟩, false), (⟨869, 131072⟩, ⟨4, 1⟩, false), (⟨4547, 524288⟩, ⟨81, 20⟩, false)]), (⟨179, 16384⟩, [(⟨2229, 524288⟩, ⟨39, 10⟩, false), (⟨1609, 262144⟩, ⟨83, 20⟩, false), (⟨4207, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨473, 262144⟩, [(⟨1173, 524288⟩, ⟨73, 20⟩, false)]), (⟨1533, 524288⟩, [(⟨1533, 524288⟩, ⟨18, 5⟩, false), (⟨55, 16384⟩, ⟨18, 5⟩, true)]), (⟨265, 65536⟩, [(⟨1281, 524288⟩, ⟨73, 20⟩, false), (⟨265, 65536⟩, ⟨73, 20⟩, false), (⟨4467, 1048576⟩, ⟨73, 20⟩, true), (⟨2347, 524288⟩, ⟨18, 5⟩, true)]), (⟨2707, 524288⟩, [(⟨1569, 524288⟩, ⟨15, 4⟩, false), (⟨1069, 262144⟩, ⟨15, 4⟩, false), (⟨2707, 524288⟩, ⟨73, 20⟩, false), (⟨1467, 262144⟩, ⟨15, 4⟩, true)]), (⟨3881, 524288⟩, [(⟨67, 16384⟩, ⟨37, 10⟩, false), (⟨6025, 1048576⟩, ⟨73, 20⟩, false), (⟨3881, 524288⟩, ⟨73, 20⟩, false), (⟨1027, 131072⟩, ⟨15, 4⟩, false)]), (⟨5055, 524288⟩, [(⟨85, 16384⟩, ⟨37, 10⟩, false), (⟨7775, 1048576⟩, ⟨77, 20⟩, false), (⟨4179, 524288⟩, ⟨15, 4⟩, false), (⟨4471, 524288⟩, ⟨77, 20⟩, false), (⟨5055, 524288⟩, ⟨39, 10⟩, false), (⟨2641, 262144⟩, ⟨4, 1⟩, false)]), (⟨6229, 524288⟩, [(⟨457, 131072⟩, ⟨4, 1⟩, false), (⟨3295, 524288⟩, ⟨77, 20⟩, false), (⟨2381, 262144⟩, ⟨77, 20⟩, false), (⟨10991, 1048576⟩, ⟨79, 20⟩, false), (⟨6229, 524288⟩, ⟨15, 4⟩, false), (⟨807, 65536⟩, ⟨77, 20⟩, false)]), (⟨14807, 1048576⟩, [(⟨7741, 1048576⟩, ⟨37, 10⟩, false), (⟨5637, 524288⟩, ⟨77, 20⟩, false), (⟨14807, 1048576⟩, ⟨37, 10⟩, false), (⟨15261, 1048576⟩, ⟨91, 20⟩, true)]), (⟨7991, 524288⟩, [(⟨1121, 262144⟩, ⟨83, 20⟩, false), (⟨8317, 1048576⟩, ⟨79, 20⟩, false), (⟨6075, 524288⟩, ⟨39, 10⟩, false), (⟨7991, 524288⟩, ⟨39, 10⟩, false), (⟨16153, 1048576⟩, ⟨119, 20⟩, true)]), (⟨4289, 262144⟩, [(⟨1951, 262144⟩, ⟨15, 4⟩, false), (⟨11391, 1048576⟩, ⟨4, 1⟩, false), (⟨7489, 524288⟩, ⟨81, 20⟩, false)]), (⟨1219, 65536⟩, [(⟨225, 32768⟩, ⟨39, 10⟩, false), (⟨5251, 524288⟩, ⟨83, 20⟩, false), (⟨3451, 262144⟩, ⟨83, 20⟩, false)])],
  [(⟨2587, 524288⟩, [(⟨3163, 1048576⟩, ⟨73, 20⟩, false), (⟨2587, 524288⟩, ⟨18, 5⟩, false), (⟨5743, 1048576⟩, ⟨18, 5⟩, true)]), (⟨7305, 1048576⟩, [(⟨4213, 1048576⟩, ⟨37, 10⟩, false), (⟨7305, 1048576⟩, ⟨73, 20⟩, false), (⟨3795, 524288⟩, ⟨37, 10⟩, true), (⟨3937, 524288⟩, ⟨73, 20⟩, true)]), (⟨2359, 262144⟩, [(⟨5263, 1048576⟩, ⟨15, 4⟩, false), (⟨2359, 262144⟩, ⟨18, 5⟩, false), (⟨10005, 1048576⟩, ⟨15, 4⟩, true)]), (⟨6849, 524288⟩, [(⟨3681, 524288⟩, ⟨37, 10⟩, false), (⟨5265, 524288⟩, ⟨73, 20⟩, false), (⟨6849, 524288⟩, ⟨37, 10⟩, false), (⟨14267, 1048576⟩, ⟨15, 4⟩, false)]), (⟨2245, 131072⟩, [(⟨4731, 524288⟩, ⟨37, 10⟩, false), (⟨13711, 1048576⟩, ⟨77, 20⟩, false), (⟨2245, 131072⟩, ⟨15, 4⟩, false), (⟨18529, 1048576⟩, ⟨4, 1⟩, false)]), (⟨20091, 1048576⟩, [(⟨657, 65536⟩, ⟨37, 10⟩, false), (⟨7651, 524288⟩, ⟨77, 20⟩, false), (⟨20091, 1048576⟩, ⟨77, 20⟩, false), (⟨5165, 262144⟩, ⟨39, 10⟩, false)]), (⟨11111, 524288⟩, [(⟨5781, 524288⟩, ⟨37, 10⟩, false), (⟨4223, 262144⟩, ⟨79, 20⟩, false), (⟨19557, 1048576⟩, ⟨79, 20⟩, false), (⟨11111, 524288⟩, ⟨77, 20⟩, false), (⟨22791, 1048576⟩, ⟨79, 20⟩, false)]), (⟨6621, 262144⟩, [(⟨6831, 524288⟩, ⟨73, 20⟩, false), (⟨20073, 1048576⟩, ⟨15, 4⟩, false), (⟨11639, 524288⟩, ⟨77, 20⟩, false), (⟨6621, 262144⟩, ⟨39, 10⟩, false), (⟨27053, 1048576⟩, ⟨24, 5⟩, true)]), (⟨13775, 524288⟩, [(⟨469, 65536⟩, ⟨17, 4⟩, false), (⟨7093, 524288⟩, ⟨4, 1⟩, false), (⟨5217, 262144⟩, ⟨39, 10⟩, false), (⟨13775, 524288⟩, ⟨79, 20⟩, false), (⟨7007, 262144⟩, ⟨119, 20⟩, true)]), (⟨28615, 1048576⟩, [(⟨13885, 1048576⟩, ⟨37, 10⟩, false), (⟨2553, 131072⟩, ⟨79, 20⟩, false), (⟨13481, 524288⟩, ⟨79, 20⟩, false)]), (⟨15373, 524288⟩, [(⟨1667, 131072⟩, ⟨15, 4⟩, false), (⟨613, 32768⟩, ⟨4, 1⟩, false), (⟨25897, 1048576⟩, ⟨4, 1⟩, false)]), (⟨547, 16384⟩, [(⟨12247, 1048576⟩, ⟨39, 10⟩, false), (⟨9003, 524288⟩, ⟨83, 20⟩, false), (⟨11883, 524288⟩, ⟨83, 20⟩, false)])],
  [],
  [],
  [],
]
def cert16_b2_ymax : QPair := ⟨527, 1024⟩
def cert16_b2_Gp : QPair := ⟨2403, 1000⟩
def cert16_b2_pair1 : List (QPair × QPair × QPair) := [(⟨527, 8192⟩, ⟨1, 1⟩, ⟨25549, 65536⟩), (⟨1581, 16384⟩, ⟨65425, 65536⟩, ⟨28957, 65536⟩), (⟨3689, 32768⟩, ⟨16325, 16384⟩, ⟨30337, 65536⟩), (⟨527, 4096⟩, ⟨65223, 65536⟩, ⟨15783, 32768⟩), (⟨4743, 32768⟩, ⟨65137, 65536⟩, ⟨32675, 65536⟩), (⟨10013, 65536⟩, ⟨65043, 65536⟩, ⟨4149, 8192⟩), (⟨2635, 16384⟩, ⟨64993, 65536⟩, ⟨16843, 32768⟩), (⟨11067, 65536⟩, ⟨64941, 65536⟩, ⟨2135, 4096⟩), (⟨22661, 131072⟩, ⟨8111, 8192⟩, ⟨17195, 32768⟩), (⟨5797, 32768⟩, ⟨16215, 16384⟩, ⟨34615, 65536⟩), (⟨23715, 131072⟩, ⟨64833, 65536⟩, ⟨34835, 65536⟩), (⟨12121, 65536⟩, ⟨16201, 16384⟩, ⟨8763, 16384⟩), (⟨24769, 131072⟩, ⟨8097, 8192⟩, ⟨551, 1024⟩), (⟨50065, 262144⟩, ⟨64747, 65536⟩, ⟨35369, 65536⟩), (⟨1581, 8192⟩, ⟨16183, 16384⟩, ⟨2217, 4096⟩), (⟨51119, 262144⟩, ⟨64717, 65536⟩, ⟨35575, 65536⟩), (⟨25823, 131072⟩, ⟨32351, 32768⟩, ⟨35677, 65536⟩), (⟨52173, 262144⟩, ⟨4043, 4096⟩, ⟨17889, 32768⟩), (⟨13175, 65536⟩, ⟨2021, 2048⟩, ⟨17939, 32768⟩), (⟨53227, 262144⟩, ⟨64657, 65536⟩, ⟨35977, 65536⟩), (⟨26877, 131072⟩, ⟨32321, 32768⟩, ⟨36075, 65536⟩), (⟨54281, 262144⟩, ⟨64627, 65536⟩, ⟨36173, 65536⟩), (⟨109089, 524288⟩, ⟨64611, 65536⟩, ⟨36221, 65536⟩), (⟨6851, 32768⟩, ⟨16151, 16384⟩, ⟨36269, 65536⟩), (⟨110143, 524288⟩, ⟨16149, 16384⟩, ⟨36317, 65536⟩), (⟨55335, 262144⟩, ⟨16147, 16384⟩, ⟨36365, 65536⟩), (⟨111197, 524288⟩, ⟨16145, 16384⟩, ⟨36413, 65536⟩), (⟨27931, 131072⟩, ⟨16143, 16384⟩, ⟨9115, 16384⟩), (⟨112251, 524288⟩, ⟨16141, 16384⟩, ⟨36507, 65536⟩), (⟨56389, 262144⟩, ⟨64557, 65536⟩, ⟨18277, 32768⟩), (⟨113305, 524288⟩, ⟨64549, 65536⟩, ⟨36601, 65536⟩), (⟨14229, 65536⟩, ⟨64541, 65536⟩, ⟨36647, 65536⟩), (⟨114359, 524288⟩, ⟨64533, 65536⟩, ⟨18347, 32768⟩), (⟨57443, 262144⟩, ⟨64525, 65536⟩, ⟨9185, 16384⟩), (⟨230299, 1048576⟩, ⟨64517, 65536⟩, ⟨36763, 65536⟩), (⟨115413, 524288⟩, ⟨64513, 65536⟩, ⟨18393, 32768⟩), (⟨231353, 1048576⟩, ⟨64509, 65536⟩, ⟨36809, 65536⟩), (⟨28985, 131072⟩, ⟨64505, 65536⟩, ⟨1151, 2048⟩), (⟨232407, 1048576⟩, ⟨64501, 65536⟩, ⟨36855, 65536⟩), (⟨116467, 524288⟩, ⟨64497, 65536⟩, ⟨36877, 65536⟩), (⟨233461, 1048576⟩, ⟨64493, 65536⟩, ⟨9225, 16384⟩), (⟨58497, 262144⟩, ⟨64489, 65536⟩, ⟨36923, 65536⟩), (⟨234515, 1048576⟩, ⟨16121, 16384⟩, ⟨36945, 65536⟩), (⟨117521, 524288⟩, ⟨2015, 2048⟩, ⟨4621, 8192⟩), (⟨235569, 1048576⟩, ⟨16119, 16384⟩, ⟨36991, 65536⟩), (⟨3689, 16384⟩, ⟨8059, 8192⟩, ⟨37013, 65536⟩), (⟨236623, 1048576⟩, ⟨16117, 16384⟩, ⟨37035, 65536⟩), (⟨118575, 524288⟩, ⟨4029, 4096⟩, ⟨18529, 32768⟩), (⟨237677, 1048576⟩, ⟨16115, 16384⟩, ⟨4635, 8192⟩), (⟨59551, 262144⟩, ⟨8057, 8192⟩, ⟨37103, 65536⟩), (⟨238731, 1048576⟩, ⟨16113, 16384⟩, ⟨37125, 65536⟩), (⟨119629, 524288⟩, ⟨1007, 1024⟩, ⟨37147, 65536⟩), (⟨239785, 1048576⟩, ⟨16111, 16384⟩, ⟨37169, 65536⟩), (⟨30039, 131072⟩, ⟨8055, 8192⟩, ⟨37191, 65536⟩), (⟨240839, 1048576⟩, ⟨64435, 65536⟩, ⟨37213, 65536⟩), (⟨120683, 524288⟩, ⟨64431, 65536⟩, ⟨9309, 16384⟩), (⟨241893, 1048576⟩, ⟨64427, 65536⟩, ⟨18629, 32768⟩), (⟨60605, 262144⟩, ⟨64423, 65536⟩, ⟨1165, 2048⟩), (⟨242947, 1048576⟩, ⟨64419, 65536⟩, ⟨37301, 65536⟩), (⟨486421, 2097152⟩, ⟨64415, 65536⟩, ⟨583, 1024⟩), (⟨121737, 524288⟩, ⟨64413, 65536⟩, ⟨37323, 65536⟩), (⟨487475, 2097152⟩, ⟨64411, 65536⟩, ⟨18667, 32768⟩), (⟨244001, 1048576⟩, ⟨64409, 65536⟩, ⟨37345, 65536⟩), (⟨15283, 65536⟩, ⟨32203, 32768⟩, ⟨37367, 65536⟩), (⟨489583, 2097152⟩, ⟨32201, 32768⟩, ⟨18689, 32768⟩), (⟨245055, 1048576⟩, ⟨4025, 4096⟩, ⟨37389, 65536⟩), (⟨490637, 2097152⟩, ⟨32199, 32768⟩, ⟨4675, 8192⟩), (⟨122791, 524288⟩, ⟨16099, 16384⟩, ⟨18705, 32768⟩), (⟨491691, 2097152⟩, ⟨32197, 32768⟩, ⟨37421, 65536⟩), (⟨246109, 1048576⟩, ⟨8049, 8192⟩, ⟨4679, 8192⟩), (⟨492745, 2097152⟩, ⟨32195, 32768⟩, ⟨37443, 65536⟩), (⟨61659, 262144⟩, ⟨16097, 16384⟩, ⟨18727, 32768⟩), (⟨493799, 2097152⟩, ⟨32193, 32768⟩, ⟨4683, 8192⟩), (⟨247163, 1048576⟩, ⟨503, 512⟩, ⟨37475, 65536⟩), (⟨494853, 2097152⟩, ⟨64381, 65536⟩, ⟨18743, 32768⟩), (⟨123845, 524288⟩, ⟨64379, 65536⟩, ⟨37497, 65536⟩), (⟨495907, 2097152⟩, ⟨64377, 65536⟩, ⟨9377, 16384⟩), (⟨248217, 1048576⟩, ⟨64375, 65536⟩, ⟨18759, 32768⟩), (⟨496961, 2097152⟩, ⟨64373, 65536⟩, ⟨37529, 65536⟩), (⟨31093, 131072⟩, ⟨64371, 65536⟩, ⟨9385, 16384⟩), (⟨498015, 2097152⟩, ⟨64369, 65536⟩, ⟨18775, 32768⟩), (⟨249271, 1048576⟩, ⟨64367, 65536⟩, ⟨37561, 65536⟩), (⟨499069, 2097152⟩, ⟨64365, 65536⟩, ⟨9393, 16384⟩), (⟨124899, 524288⟩, ⟨64363, 65536⟩, ⟨18791, 32768⟩), (⟨500123, 2097152⟩, ⟨8045, 8192⟩, ⟨37593, 65536⟩), (⟨250325, 1048576⟩, ⟨32179, 32768⟩, ⟨9401, 16384⟩), (⟨501177, 2097152⟩, ⟨16089, 16384⟩, ⟨18807, 32768⟩), (⟨62713, 262144⟩, ⟨32177, 32768⟩, ⟨37625, 65536⟩), (⟨502231, 2097152⟩, ⟨2011, 2048⟩, ⟨9409, 16384⟩), (⟨251379, 1048576⟩, ⟨32175, 32768⟩, ⟨18823, 32768⟩), (⟨503285, 2097152⟩, ⟨16087, 16384⟩, ⟨37657, 65536⟩), (⟨125953, 524288⟩, ⟨32173, 32768⟩, ⟨9417, 16384⟩), (⟨504339, 2097152⟩, ⟨8043, 8192⟩, ⟨18839, 32768⟩), (⟨252433, 1048576⟩, ⟨64341, 65536⟩, ⟨37689, 65536⟩), (⟨505393, 2097152⟩, ⟨64339, 65536⟩, ⟨37699, 65536⟩), (⟨7905, 32768⟩, ⟨64337, 65536⟩, ⟨18855, 32768⟩), (⟨506447, 2097152⟩, ⟨64335, 65536⟩, ⟨4715, 8192⟩), (⟨253487, 1048576⟩, ⟨64333, 65536⟩, ⟨37731, 65536⟩), (⟨507501, 2097152⟩, ⟨64331, 65536⟩, ⟨37741, 65536⟩), (⟨127007, 524288⟩, ⟨64329, 65536⟩, ⟨4719, 8192⟩), (⟨508555, 2097152⟩, ⟨64327, 65536⟩, ⟨18881, 32768⟩), (⟨254541, 1048576⟩, ⟨16081, 16384⟩, ⟨37773, 65536⟩), (⟨509609, 2097152⟩, ⟨32161, 32768⟩, ⟨37783, 65536⟩), (⟨63767, 262144⟩, ⟨1005, 1024⟩, ⟨18897, 32768⟩), (⟨510663, 2097152⟩, ⟨32159, 32768⟩, ⟨9451, 16384⟩), (⟨255595, 1048576⟩, ⟨16079, 16384⟩, ⟨37815, 65536⟩), (⟨511717, 2097152⟩, ⟨32157, 32768⟩, ⟨37825, 65536⟩), (⟨128061, 524288⟩, ⟨8039, 8192⟩, ⟨9459, 16384⟩), (⟨512771, 2097152⟩, ⟨64309, 65536⟩, ⟨18923, 32768⟩), (⟨256649, 1048576⟩, ⟨64307, 65536⟩, ⟨1183, 2048⟩), (⟨513825, 2097152⟩, ⟨64305, 65536⟩, ⟨37867, 65536⟩), (⟨32147, 131072⟩, ⟨64303, 65536⟩, ⟨37877, 65536⟩), (⟨514879, 2097152⟩, ⟨64301, 65536⟩, ⟨37, 64⟩), (⟨257703, 1048576⟩, ⟨64299, 65536⟩, ⟨18949, 32768⟩), (⟨515933, 2097152⟩, ⟨64297, 65536⟩, ⟨9477, 16384⟩), (⟨129115, 524288⟩, ⟨32147, 32768⟩, ⟨37919, 65536⟩), (⟨516987, 2097152⟩, ⟨16073, 16384⟩, ⟨37929, 65536⟩), (⟨258757, 1048576⟩, ⟨32145, 32768⟩, ⟨37939, 65536⟩), (⟨518041, 2097152⟩, ⟨2009, 2048⟩, ⟨18975, 32768⟩), (⟨64821, 262144⟩, ⟨32143, 32768⟩, ⟨4745, 8192⟩), (⟨519095, 2097152⟩, ⟨16071, 16384⟩, ⟨18985, 32768⟩), (⟨259811, 1048576⟩, ⟨32141, 32768⟩, ⟨37981, 65536⟩), (⟨520149, 2097152⟩, ⟨64279, 65536⟩, ⟨37991, 65536⟩), (⟨130169, 524288⟩, ⟨64277, 65536⟩, ⟨38001, 65536⟩), (⟨521203, 2097152⟩, ⟨64275, 65536⟩, ⟨38011, 65536⟩), (⟨260865, 1048576⟩, ⟨64273, 65536⟩, ⟨19011, 32768⟩), (⟨522257, 2097152⟩, ⟨64271, 65536⟩, ⟨2377, 4096⟩), (⟨16337, 65536⟩, ⟨64269, 65536⟩, ⟨19021, 32768⟩), (⟨261919, 1048576⟩, ⟨32133, 32768⟩, ⟨38063, 65536⟩), (⟨524365, 2097152⟩, ⟨32131, 32768⟩, ⟨38073, 65536⟩), (⟨131223, 524288⟩, ⟨16065, 16384⟩, ⟨38083, 65536⟩), (⟨525419, 2097152⟩, ⟨32129, 32768⟩, ⟨38093, 65536⟩), (⟨262973, 1048576⟩, ⟨251, 256⟩, ⟨38103, 65536⟩), (⟨65875, 262144⟩, ⟨64253, 65536⟩, ⟨9531, 16384⟩), (⟨264027, 1048576⟩, ⟨64249, 65536⟩, ⟨149, 256⟩), (⟨528581, 2097152⟩, ⟨64245, 65536⟩, ⟨19077, 32768⟩), (⟨132277, 524288⟩, ⟨64243, 65536⟩, ⟨9541, 16384⟩), (⟨265081, 1048576⟩, ⟨4015, 4096⟩, ⟨38185, 65536⟩), (⟨33201, 131072⟩, ⟨16059, 16384⟩, ⟨38205, 65536⟩), (⟨266135, 1048576⟩, ⟨8029, 8192⟩, ⟨38225, 65536⟩), (⟨133331, 524288⟩, ⟨64227, 65536⟩, ⟨38245, 65536⟩), (⟨267189, 1048576⟩, ⟨64223, 65536⟩, ⟨38265, 65536⟩), (⟨66929, 262144⟩, ⟨32109, 32768⟩, ⟨38285, 65536⟩), (⟨268243, 1048576⟩, ⟨32107, 32768⟩, ⟨38305, 65536⟩), (⟨134385, 524288⟩, ⟨32105, 32768⟩, ⟨38325, 65536⟩), (⟨269297, 1048576⟩, ⟨64205, 65536⟩, ⟨38345, 65536⟩), (⟨527, 2048⟩, ⟨64201, 65536⟩, ⟨38365, 65536⟩), (⟨270351, 1048576⟩, ⟨16049, 16384⟩, ⟨38385, 65536⟩), (⟨135439, 524288⟩, ⟨1003, 1024⟩, ⟨9601, 16384⟩), (⟨271405, 1048576⟩, ⟨16047, 16384⟩, ⟨4803, 8192⟩), (⟨67983, 262144⟩, ⟨64183, 65536⟩, ⟨9611, 16384⟩), (⟨272459, 1048576⟩, ⟨64179, 65536⟩, ⟨601, 1024⟩), (⟨136493, 524288⟩, ⟨32087, 32768⟩, ⟨38483, 65536⟩), (⟨273513, 1048576⟩, ⟨32085, 32768⟩, ⟨38503, 65536⟩), (⟨34255, 131072⟩, ⟨64165, 65536⟩, ⟨38523, 65536⟩), (⟨274567, 1048576⟩, ⟨64161, 65536⟩, ⟨19271, 32768⟩), (⟨137547, 524288⟩, ⟨64157, 65536⟩, ⟨19281, 32768⟩), (⟨275621, 1048576⟩, ⟨8019, 8192⟩, ⟨38581, 65536⟩), (⟨69037, 262144⟩, ⟨16037, 16384⟩, ⟨38601, 65536⟩), (⟨138601, 524288⟩, ⟨64143, 65536⟩, ⟨38639, 65536⟩), (⟨17391, 65536⟩, ⟨32067, 32768⟩, ⟨19339, 32768⟩), (⟨139655, 524288⟩, ⟨64125, 65536⟩, ⟨38717, 65536⟩), (⟨70091, 262144⟩, ⟨16029, 16384⟩, ⟨38755, 65536⟩), (⟨140709, 524288⟩, ⟨64107, 65536⟩, ⟨38793, 65536⟩), (⟨35309, 131072⟩, ⟨32049, 32768⟩, ⟨38831, 65536⟩), (⟨141763, 524288⟩, ⟨64089, 65536⟩, ⟨38869, 65536⟩), (⟨71145, 262144⟩, ⟨4005, 4096⟩, ⟨38907, 65536⟩), (⟨142817, 524288⟩, ⟨64071, 65536⟩, ⟨38945, 65536⟩), (⟨8959, 32768⟩, ⟨32031, 32768⟩, ⟨19491, 32768⟩), (⟨143871, 524288⟩, ⟨64053, 65536⟩, ⟨9755, 16384⟩), (⟨72199, 262144⟩, ⟨16011, 16384⟩, ⟨39057, 65536⟩), (⟨144925, 524288⟩, ⟨32017, 32768⟩, ⟨19547, 32768⟩), (⟨36363, 131072⟩, ⟨64025, 65536⟩, ⟨39131, 65536⟩), (⟨73253, 262144⟩, ⟨4001, 4096⟩, ⟨39205, 65536⟩), (⟨18445, 65536⟩, ⟨31999, 32768⟩, ⟨19639, 32768⟩), (⟨74307, 262144⟩, ⟨63979, 65536⟩, ⟨39351, 65536⟩), (⟨37417, 131072⟩, ⟨7995, 8192⟩, ⟨39423, 65536⟩), (⟨75361, 262144⟩, ⟨31971, 32768⟩, ⟨39495, 65536⟩), (⟨4743, 16384⟩, ⟨63923, 65536⟩, ⟨19783, 32768⟩), (⟨76415, 262144⟩, ⟨1997, 2048⟩, ⟨39637, 65536⟩), (⟨38471, 131072⟩, ⟨63885, 65536⟩, ⟨9927, 16384⟩), (⟨77469, 262144⟩, ⟨31933, 32768⟩, ⟨39777, 65536⟩), (⟨19499, 65536⟩, ⟨63847, 65536⟩, ⟨39847, 65536⟩), (⟨39525, 131072⟩, ⟨15957, 16384⟩, ⟨2499, 4096⟩), (⟨10013, 32768⟩, ⟨31895, 32768⟩, ⟨5015, 8192⟩), (⟨40579, 131072⟩, ⟨63751, 65536⟩, ⟨20127, 32768⟩), (⟨20553, 65536⟩, ⟨1991, 2048⟩, ⟨20193, 32768⟩), (⟨41633, 131072⟩, ⟨7959, 8192⟩, ⟨40517, 65536⟩), (⟨2635, 8192⟩, ⟨63633, 65536⟩, ⟨20323, 32768⟩), (⟨21607, 65536⟩, ⟨63593, 65536⟩, ⟨40899, 65536⟩), (⟨11067, 32768⟩, ⟨7939, 8192⟩, ⟨20573, 32768⟩), (⟨22661, 65536⟩, ⟨31715, 32768⟩, ⟨41387, 65536⟩), (⟨5797, 16384⟩, ⟨15837, 16384⟩, ⟨41623, 65536⟩), (⟨12121, 32768⟩, ⟨1977, 2048⟩, ⟨21039, 32768⟩), (⟨1581, 4096⟩, ⟨63093, 65536⟩, ⟨42513, 65536⟩), (⟨13175, 32768⟩, ⟨31459, 32768⟩, ⟨21465, 32768⟩), (⟨6851, 16384⟩, ⟨62739, 65536⟩, ⟨21665, 32768⟩), (⟨3689, 8192⟩, ⟨62555, 65536⟩, ⟨44083, 65536⟩), (⟨7905, 16384⟩, ⟨62177, 65536⟩, ⟨11195, 16384⟩), (⟨527, 1024⟩, ⟨61783, 65536⟩, ⟨11357, 16384⟩)]
def cert16_b2_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨527, 1024⟩, ⟨32939, 32768⟩, ⟨21981, 65536⟩), (⟨1, 16⟩, ⟨527, 1024⟩, ⟨32763, 32768⟩, ⟨6855, 16384⟩), (⟨3, 32⟩, ⟨525, 1024⟩, ⟨65175, 65536⟩, ⟨15543, 32768⟩), (⟨1, 8⟩, ⟨523, 1024⟩, ⟨64825, 65536⟩, ⟨33895, 65536⟩), (⟨5, 32⟩, ⟨65, 128⟩, ⟨64475, 65536⟩, ⟨9045, 16384⟩), (⟨3, 16⟩, ⟨129, 256⟩, ⟨64125, 65536⟩, ⟨38107, 65536⟩), (⟨7, 32⟩, ⟨1, 2⟩, ⟨1993, 2048⟩, ⟨4969, 8192⟩), (⟨1, 4⟩, ⟨507, 1024⟩, ⟨63425, 65536⟩, ⟨5151, 8192⟩), (⟨9, 32⟩, ⟨251, 512⟩, ⟨63077, 65536⟩, ⟨42503, 65536⟩), (⟨5, 16⟩, ⟨31, 64⟩, ⟨62727, 65536⟩, ⟨43665, 65536⟩), (⟨11, 32⟩, ⟨245, 512⟩, ⟨62379, 65536⟩, ⟨44717, 65536⟩), (⟨23, 64⟩, ⟨121, 256⟩, ⟨121, 128⟩, ⟨45203, 65536⟩), (⟨3, 8⟩, ⟨481, 1024⟩, ⟨61783, 65536⟩, ⟨45671, 65536⟩), (⟨25, 64⟩, ⟨239, 512⟩, ⟨61615, 65536⟩, ⟨23059, 32768⟩), (⟨13, 32⟩, ⟨475, 1024⟩, ⟨61447, 65536⟩, ⟨46547, 65536⟩), (⟨27, 64⟩, ⟨59, 128⟩, ⟨1915, 2048⟩, ⟨46959, 65536⟩), (⟨7, 16⟩, ⟨117, 256⟩, ⟨61109, 65536⟩, ⟨47353, 65536⟩), (⟨29, 64⟩, ⟨465, 1024⟩, ⟨3809, 4096⟩, ⟨47733, 65536⟩), (⟨15, 32⟩, ⟨231, 512⟩, ⟨60779, 65536⟩, ⟨24049, 32768⟩), (⟨31, 64⟩, ⟨229, 512⟩, ⟨30305, 32768⟩, ⟨48449, 65536⟩), (⟨1, 2⟩, ⟨455, 1024⟩, ⟨30223, 32768⟩, ⟨12197, 16384⟩), (⟨33, 64⟩, ⟨113, 256⟩, ⟨15071, 16384⟩, ⟨49115, 65536⟩), (⟨17, 32⟩, ⟨7, 16⟩, ⟨30059, 32768⟩, ⟨49429, 65536⟩), (⟨35, 64⟩, ⟨445, 1024⟩, ⟨14989, 16384⟩, ⟨24867, 32768⟩), (⟨9, 16⟩, ⟨221, 512⟩, ⟨14949, 16384⟩, ⟨50029, 65536⟩), (⟨37, 64⟩, ⟨219, 512⟩, ⟨3727, 4096⟩, ⟨6289, 8192⟩), (⟨19, 32⟩, ⟨435, 1024⟩, ⟨29737, 32768⟩, ⟨12647, 16384⟩), (⟨39, 64⟩, ⟨27, 64⟩, ⟨14829, 16384⟩, ⟨50855, 65536⟩), (⟨5, 8⟩, ⟨107, 256⟩, ⟨59155, 65536⟩, ⟨51111, 65536⟩), (⟨41, 64⟩, ⟨425, 1024⟩, ⟨58999, 65536⟩, ⟨51361, 65536⟩), (⟨21, 32⟩, ⟨211, 512⟩, ⟨14711, 16384⟩, ⟨12901, 16384⟩), (⟨43, 64⟩, ⟨209, 512⟩, ⟨58685, 65536⟩, ⟨51837, 65536⟩), (⟨11, 16⟩, ⟨415, 1024⟩, ⟨14633, 16384⟩, ⟨52065, 65536⟩), (⟨45, 64⟩, ⟨103, 256⟩, ⟨14595, 16384⟩, ⟨52287, 65536⟩), (⟨23, 32⟩, ⟨409, 1024⟩, ⟨58229, 65536⟩, ⟨26251, 32768⟩), (⟨47, 64⟩, ⟨405, 1024⟩, ⟨58073, 65536⟩, ⟨13177, 16384⟩), (⟨3, 4⟩, ⟨201, 512⟩, ⟨14481, 16384⟩, ⟨3307, 4096⟩), (⟨49, 64⟩, ⟨399, 1024⟩, ⟨57775, 65536⟩, ⟨53109, 65536⟩), (⟨25, 32⟩, ⟨99, 256⟩, ⟨14407, 16384⟩, ⟨53301, 65536⟩), (⟨51, 64⟩, ⟨393, 1024⟩, ⟨57481, 65536⟩, ⟨3343, 4096⟩), (⟨13, 16⟩, ⟨195, 512⟩, ⟨57335, 65536⟩, ⟨53669, 65536⟩), (⟨53, 64⟩, ⟨387, 1024⟩, ⟨28595, 32768⟩, ⟨26923, 32768⟩), (⟨27, 32⟩, ⟨3, 8⟩, ⟨28523, 32768⟩, ⟨27009, 32768⟩), (⟨55, 64⟩, ⟨381, 1024⟩, ⟨56903, 65536⟩, ⟨27093, 32768⟩), (⟨7, 8⟩, ⟨189, 512⟩, ⟨56761, 65536⟩, ⟨54349, 65536⟩), (⟨57, 64⟩, ⟨375, 1024⟩, ⟨56619, 65536⟩, ⟨54507, 65536⟩), (⟨29, 32⟩, ⟨93, 256⟩, ⟨56479, 65536⟩, ⟨27331, 32768⟩), (⟨59, 64⟩, ⟨369, 1024⟩, ⟨14085, 16384⟩, ⟨54813, 65536⟩), (⟨15, 16⟩, ⟨183, 512⟩, ⟨56201, 65536⟩, ⟨3435, 4096⟩), (⟨61, 64⟩, ⟨363, 1024⟩, ⟨56063, 65536⟩, ⟨55103, 65536⟩), (⟨31, 32⟩, ⟨45, 128⟩, ⟨55927, 65536⟩, ⟨27621, 32768⟩), (⟨63, 64⟩, ⟨357, 1024⟩, ⟨55791, 65536⟩, ⟨27689, 32768⟩), (⟨1, 1⟩, ⟨177, 512⟩, ⟨6957, 8192⟩, ⟨55511, 65536⟩)]

theorem cert16_b2_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 13 20).toRat : ℝ) t ≤ (cert16_b2_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 13 20).toRat : ℝ) = (13 / 20 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert16_b2_Gp.toRat : ℝ) = (2403 / 1000 : ℝ) := by norm_num [cert16_b2_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (2403 / 1000 : ℝ) - gPoly (13 / 20 : ℝ) t =
      (353 / 26000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (37 / 26000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (4569 / 208000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (40717 / 416000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (420243 / 6656000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (353 / 26000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (37 / 26000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (4569 / 208000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (40717 / 416000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (420243 / 6656000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (2403 / 1000 : ℝ) - gPoly (13 / 20 : ℝ) t =
      (420243 / 6656000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (74523 / 104000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (35559 / 13000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (903 / 250 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (19239 / 13000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (420243 / 6656000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (74523 / 104000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (35559 / 13000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (903 / 250 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (19239 / 13000 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert16_b2_hpair4_chk : checkHpair4QP (QPair.mkQ 13 20) (QPair.mkQ 28 25) cert16_b2_Gp cert16_b2_ymax cert16_b2_pair1 cert16_b2_non1 = true := by decide
theorem cert16_b2_valid : ∀ j < 15, (cert16_b2_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert16_b2_Bp (by decide) j
theorem cert16_b2_dual_chk : checkDualV2QP 16 (cOfBpQP cert16_b2_Bp) = true := by decide
theorem cert16_b2_B0 : (cert16_b2_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 16 1 :=
  toRat_le_flagB_of_leB (by omega) (cert16_b2_valid 0 (by omega)) (by decide)
theorem cert16_b2_Blast : (cert16_b2_Bp.getD 14 (QPair.ofNat 0)).toRat ≤ flagB 16 15 :=
  toRat_le_flagB_of_leB (by omega) (cert16_b2_valid 14 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_1 : checkL4StepQP 16 1 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_2 : checkL4StepQP 16 2 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_3 : checkL4StepQP 16 3 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_4 : checkL4StepQP 16 4 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_5 : checkL4StepQP 16 5 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_6 : checkL4StepQP 16 6 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_7 : checkL4StepQP 16 7 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_8 : checkL4StepQP 16 8 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_9 : checkL4StepQP 16 9 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_10 : checkL4StepQP 16 10 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_11 : checkL4StepQP 16 11 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_12 : checkL4StepQP 16 12 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_13 : checkL4StepQP 16 13 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b2_step_14 : checkL4StepQP 16 14 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD 14 []) = true := by decide
theorem cert16_b2_steps : ∀ r : Fin 15, 1 ≤ r.1 → checkL4StepQP 16 r.1 (fun j => cert16_b2_Bp.getD j (QPair.ofNat 0)) (cert16_b2_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 28 25) (cert16_b2_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert16_b2_step_1
  | 2 => exact cert16_b2_step_2
  | 3 => exact cert16_b2_step_3
  | 4 => exact cert16_b2_step_4
  | 5 => exact cert16_b2_step_5
  | 6 => exact cert16_b2_step_6
  | 7 => exact cert16_b2_step_7
  | 8 => exact cert16_b2_step_8
  | 9 => exact cert16_b2_step_9
  | 10 => exact cert16_b2_step_10
  | 11 => exact cert16_b2_step_11
  | 12 => exact cert16_b2_step_12
  | 13 => exact cert16_b2_step_13
  | 14 => exact cert16_b2_step_14
  | _ + 15 => omega

theorem cert16_b2_pack (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 16} (hall_max : ∀ j : Fin 16, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 16, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (13 / 20 : ℝ)) :
    (∏ i : Fin 16, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 16, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 16 cert16_b2_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 13 20).toRat : ℝ) = (13 / 20 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 28 25) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert16_b2_valid cert16_b2_dual_chk cert16_b2_B0 cert16_b2_Blast cert16_b2_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert16_b2_hpair4_chk cert16_b2_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

/-! #### `cert16_b3` (`n = 16`, `S ≤ 333/500`, `M₄ = 1131/1000`, `Gp = 1211/500`, gain `+3.6043` nats) -/
def cert16_b3_Bp : List QPair := [⟨1, 18496⟩, ⟨16, 65025⟩, ⟨9, 14161⟩, ⟨64, 48841⟩, ⟨25, 10404⟩, ⟨144, 34969⟩, ⟨49, 7225⟩, ⟨717, 65536⟩, ⟨1155, 65536⟩, ⟨1869, 65536⟩, ⟨3083, 65536⟩, ⟨2631, 32768⟩, ⟨169, 1156⟩, ⟨784, 2601⟩, ⟨225, 289⟩]
def cert16_b3_slices : List (List (QPair × List (QPair × QPair × Bool))) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(⟨917, 1048576⟩, [(⟨729, 1048576⟩, ⟨37, 10⟩, false), (⟨917, 1048576⟩, ⟨18, 5⟩, false), (⟨115, 131072⟩, ⟨73, 20⟩, true)]), (⟨1409, 1048576⟩, [(⟨481, 524288⟩, ⟨73, 20⟩, false), (⟨537, 524288⟩, ⟨18, 5⟩, false), (⟨593, 524288⟩, ⟨73, 20⟩, false), (⟨1409, 1048576⟩, ⟨73, 20⟩, false), (⟨353, 262144⟩, ⟨37, 10⟩, true)]), (⟨383, 262144⟩, [(⟨1021, 1048576⟩, ⟨15, 4⟩, false), (⟨319, 262144⟩, ⟨15, 4⟩, false), (⟨351, 262144⟩, ⟨15, 4⟩, false), (⟨383, 262144⟩, ⟨73, 20⟩, false), (⟨1535, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1655, 1048576⟩, [(⟨1079, 1048576⟩, ⟨73, 20⟩, false), (⟨1367, 1048576⟩, ⟨15, 4⟩, false), (⟨1655, 1048576⟩, ⟨37, 10⟩, false), (⟨829, 524288⟩, ⟨37, 10⟩, true)]), (⟨1901, 1048576⟩, [(⟨299, 262144⟩, ⟨37, 10⟩, false), (⟨1901, 1048576⟩, ⟨37, 10⟩, false), (⟨119, 65536⟩, ⟨77, 20⟩, false)]), (⟨2393, 1048576⟩, [(⟨1429, 1048576⟩, ⟨73, 20⟩, false), (⟨1911, 1048576⟩, ⟨15, 4⟩, false), (⟨2393, 1048576⟩, ⟨15, 4⟩, false), (⟨599, 262144⟩, ⟨4, 1⟩, false)]), (⟨2885, 1048576⟩, [(⟨831, 524288⟩, ⟨73, 20⟩, false), (⟨1137, 524288⟩, ⟨77, 20⟩, false), (⟨2885, 1048576⟩, ⟨15, 4⟩, false), (⟨361, 131072⟩, ⟨39, 10⟩, false)]), (⟨3377, 1048576⟩, [(⟨237, 131072⟩, ⟨37, 10⟩, false), (⟨659, 262144⟩, ⟨39, 10⟩, false), (⟨3377, 1048576⟩, ⟨37, 10⟩, false), (⟨845, 262144⟩, ⟨89, 20⟩, true)]), (⟨3869, 1048576⟩, [(⟨1237, 1048576⟩, ⟨79, 20⟩, false), (⟨521, 262144⟩, ⟨79, 20⟩, false), (⟨2931, 1048576⟩, ⟨77, 20⟩, false), (⟨1677, 524288⟩, ⟨81, 20⟩, false), (⟨1889, 524288⟩, ⟨79, 20⟩, false)]), (⟨4361, 1048576⟩, [(⟨913, 524288⟩, ⟨15, 4⟩, false), (⟨639, 262144⟩, ⟨81, 20⟩, false), (⟨1643, 524288⟩, ⟨81, 20⟩, false)])],
  [(⟨113, 131072⟩, [(⟨243, 262144⟩, ⟨18, 5⟩, false)]), (⟨655, 524288⟩, [(⟨971, 1048576⟩, ⟨37, 10⟩, false), (⟨285, 262144⟩, ⟨15, 4⟩, false), (⟨655, 524288⟩, ⟨18, 5⟩, false), (⟨689, 524288⟩, ⟨73, 20⟩, true)]), (⟨757, 524288⟩, [(⟨791, 524288⟩, ⟨18, 5⟩, false)]), (⟨1717, 1048576⟩, [(⟨1167, 1048576⟩, ⟨15, 4⟩, false), (⟨721, 524288⟩, ⟨15, 4⟩, false), (⟨395, 262144⟩, ⟨15, 4⟩, false), (⟨1717, 1048576⟩, ⟨73, 20⟩, false), (⟨1785, 1048576⟩, ⟨73, 20⟩, true)]), (⟨531, 262144⟩, [(⟨1363, 1048576⟩, ⟨73, 20⟩, false), (⟨531, 262144⟩, ⟨73, 20⟩, false), (⟨137, 65536⟩, ⟨15, 4⟩, true)]), (⟨2531, 1048576⟩, [(⟨1559, 1048576⟩, ⟨15, 4⟩, false), (⟨2045, 1048576⟩, ⟨15, 4⟩, false), (⟨143, 65536⟩, ⟨37, 10⟩, false), (⟨2531, 1048576⟩, ⟨73, 20⟩, false), (⟨2599, 1048576⟩, ⟨73, 20⟩, true)]), (⟨1469, 524288⟩, [(⟨1755, 1048576⟩, ⟨73, 20⟩, false), (⟨1025, 524288⟩, ⟨39, 10⟩, false), (⟨1173, 524288⟩, ⟨37, 10⟩, false), (⟨1469, 524288⟩, ⟨15, 4⟩, false), (⟨1503, 524288⟩, ⟨73, 20⟩, true)]), (⟨469, 131072⟩, [(⟨2147, 1048576⟩, ⟨37, 10⟩, false), (⟨1475, 524288⟩, ⟨77, 20⟩, false), (⟨1575, 524288⟩, ⟨15, 4⟩, false), (⟨3351, 1048576⟩, ⟨77, 20⟩, false), (⟨469, 131072⟩, ⟨39, 10⟩, false), (⟨955, 262144⟩, ⟨4, 1⟩, false)]), (⟨2283, 524288⟩, [(⟨381, 262144⟩, ⟨39, 10⟩, false), (⟨1269, 524288⟩, ⟨77, 20⟩, false), (⟨111, 32768⟩, ⟨77, 20⟩, false), (⟨2283, 524288⟩, ⟨15, 4⟩, false), (⟨2317, 524288⟩, ⟨39, 10⟩, false)]), (⟨1345, 262144⟩, [(⟨1465, 524288⟩, ⟨37, 10⟩, false), (⟨4155, 1048576⟩, ⟨39, 10⟩, false), (⟨1345, 262144⟩, ⟨15, 4⟩, false), (⟨681, 131072⟩, ⟨9, 2⟩, true)]), (⟨3097, 524288⟩, [(⟨459, 262144⟩, ⟨83, 20⟩, false), (⟨805, 262144⟩, ⟨79, 20⟩, false), (⟨1151, 262144⟩, ⟨77, 20⟩, false), (⟨5989, 1048576⟩, ⟨39, 10⟩, false)]), (⟨219, 32768⟩, [(⟨175, 65536⟩, ⟨77, 20⟩, false), (⟨997, 262144⟩, ⟨83, 20⟩, false), (⟨5175, 1048576⟩, ⟨83, 20⟩, false)])],
  [(⟨633, 524288⟩, [(⟨719, 524288⟩, ⟨73, 20⟩, false)]), (⟨243, 131072⟩, [(⟨243, 131072⟩, ⟨18, 5⟩, false), (⟨529, 262144⟩, ⟨18, 5⟩, true)]), (⟨2621, 1048576⟩, [(⟨419, 262144⟩, ⟨37, 10⟩, false), (⟨2621, 1048576⟩, ⟨73, 20⟩, false), (⟨2707, 1048576⟩, ⟨73, 20⟩, true), (⟨2793, 1048576⟩, ⟨18, 5⟩, true)]), (⟨1649, 524288⟩, [(⟨2005, 1048576⟩, ⟨73, 20⟩, false), (⟨663, 262144⟩, ⟨37, 10⟩, false), (⟨1649, 524288⟩, ⟨37, 10⟩, false), (⟨1735, 524288⟩, ⟨15, 4⟩, true)]), (⟨1163, 262144⟩, [(⟨333, 131072⟩, ⟨73, 20⟩, false), (⟨1829, 524288⟩, ⟨73, 20⟩, false), (⟨1163, 262144⟩, ⟨73, 20⟩, false), (⟨603, 131072⟩, ⟨73, 20⟩, true)]), (⟨3003, 524288⟩, [(⟨1661, 524288⟩, ⟨37, 10⟩, false), (⟨583, 131072⟩, ⟨77, 20⟩, false), (⟨625, 131072⟩, ⟨77, 20⟩, false), (⟨5335, 1048576⟩, ⟨15, 4⟩, false), (⟨3003, 524288⟩, ⟨39, 10⟩, false), (⟨3089, 524288⟩, ⟨4, 1⟩, false)]), (⟨115, 16384⟩, [(⟨573, 262144⟩, ⟨4, 1⟩, false), (⟨3981, 1048576⟩, ⟨77, 20⟩, false), (⟨2835, 524288⟩, ⟨77, 20⟩, false), (⟨115, 16384⟩, ⟨15, 4⟩, false), (⟨1883, 262144⟩, ⟨39, 10⟩, false)]), (⟨8715, 1048576⟩, [(⟨145, 32768⟩, ⟨37, 10⟩, false), (⟨3339, 524288⟩, ⟨39, 10⟩, false), (⟨8715, 1048576⟩, ⟨37, 10⟩, false), (⟨8887, 1048576⟩, ⟨9, 2⟩, true)]), (⟨587, 65536⟩, [(⟨1379, 524288⟩, ⟨83, 20⟩, false), (⟨2485, 524288⟩, ⟨79, 20⟩, false), (⟨7181, 1048576⟩, ⟨39, 10⟩, false), (⟨587, 65536⟩, ⟨39, 10⟩, false), (⟨2391, 262144⟩, ⟨57, 10⟩, true)]), (⟨5035, 524288⟩, [(⟨299, 65536⟩, ⟨15, 4⟩, false), (⟨27, 4096⟩, ⟨4, 1⟩, false), (⟨565, 65536⟩, ⟨81, 20⟩, false)]), (⟨357, 32768⟩, [(⟨4431, 1048576⟩, ⟨39, 10⟩, false), (⟨1599, 262144⟩, ⟨83, 20⟩, false), (⟨4181, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨191, 65536⟩, [(⟨991, 524288⟩, ⟨18, 5⟩, false), (⟨191, 65536⟩, ⟨18, 5⟩, false), (⟨805, 262144⟩, ⟨73, 20⟩, true), (⟨1651, 524288⟩, ⟨73, 20⟩, true), (⟨209, 65536⟩, ⟨18, 5⟩, true), (⟨3385, 1048576⟩, ⟨18, 5⟩, true)]), (⟨4225, 1048576⟩, [(⟨639, 262144⟩, ⟨73, 20⟩, false), (⟨4225, 1048576⟩, ⟨73, 20⟩, false), (⟨2195, 524288⟩, ⟨73, 20⟩, true), (⟨559, 131072⟩, ⟨73, 20⟩, true), (⟨2277, 524288⟩, ⟨18, 5⟩, true)]), (⟨2697, 524288⟩, [(⟨391, 131072⟩, ⟨15, 4⟩, false), (⟨4261, 1048576⟩, ⟨15, 4⟩, false), (⟨2697, 524288⟩, ⟨73, 20⟩, false), (⟨5723, 1048576⟩, ⟨15, 4⟩, true)]), (⟨1933, 262144⟩, [(⟨2137, 524288⟩, ⟨37, 10⟩, false), (⟨6003, 1048576⟩, ⟨73, 20⟩, false), (⟨1933, 262144⟩, ⟨73, 20⟩, false), (⟨8061, 1048576⟩, ⟨15, 4⟩, false)]), (⟨5035, 524288⟩, [(⟨1355, 262144⟩, ⟨73, 20⟩, false), (⟨7745, 1048576⟩, ⟨77, 20⟩, false), (⟨4163, 524288⟩, ⟨15, 4⟩, false), (⟨2227, 262144⟩, ⟨77, 20⟩, false), (⟨5035, 524288⟩, ⟨39, 10⟩, false), (⟨10399, 1048576⟩, ⟨4, 1⟩, false)]), (⟨1551, 131072⟩, [(⟨911, 262144⟩, ⟨4, 1⟩, false), (⟨3283, 524288⟩, ⟨77, 20⟩, false), (⟨9487, 1048576⟩, ⟨77, 20⟩, false), (⟨2737, 262144⟩, ⟨79, 20⟩, false), (⟨1551, 131072⟩, ⟨15, 4⟩, false), (⟨12737, 1048576⟩, ⟨77, 20⟩, false)]), (⟨14747, 1048576⟩, [(⟨241, 32768⟩, ⟨37, 10⟩, false), (⟨5615, 524288⟩, ⟨77, 20⟩, false), (⟨14747, 1048576⟩, ⟨37, 10⟩, false), (⟨3769, 262144⟩, ⟨91, 20⟩, true)]), (⟨3979, 262144⟩, [(⟨1117, 262144⟩, ⟨83, 20⟩, false), (⟨2071, 262144⟩, ⟨79, 20⟩, false), (⟨3025, 262144⟩, ⟨39, 10⟩, false), (⟨3979, 262144⟩, ⟨39, 10⟩, false), (⟨16101, 1048576⟩, ⟨119, 20⟩, true)]), (⟨8543, 524288⟩, [(⟨7781, 1048576⟩, ⟨15, 4⟩, false), (⟨2839, 262144⟩, ⟨4, 1⟩, false), (⟨3733, 262144⟩, ⟨81, 20⟩, false)]), (⟨607, 32768⟩, [(⟨3589, 524288⟩, ⟨39, 10⟩, false), (⟨5235, 524288⟩, ⟨83, 20⟩, false), (⟨6881, 524288⟩, ⟨83, 20⟩, false)])],
  [(⟨1289, 262144⟩, [(⟨1577, 524288⟩, ⟨73, 20⟩, false), (⟨1289, 262144⟩, ⟨18, 5⟩, false), (⟨2757, 524288⟩, ⟨73, 20⟩, true)]), (⟨3639, 524288⟩, [(⟨525, 131072⟩, ⟨37, 10⟩, false), (⟨3639, 524288⟩, ⟨73, 20⟩, false), (⟨1909, 262144⟩, ⟨73, 20⟩, true)]), (⟨1175, 131072⟩, [(⟨5245, 1048576⟩, ⟨15, 4⟩, false), (⟨3661, 524288⟩, ⟨15, 4⟩, false), (⟨1175, 131072⟩, ⟨37, 10⟩, false), (⟨4879, 524288⟩, ⟨77, 20⟩, true)]), (⟨3411, 262144⟩, [(⟨917, 131072⟩, ⟨37, 10⟩, false), (⟨5245, 524288⟩, ⟨73, 20⟩, false), (⟨3411, 262144⟩, ⟨37, 10⟩, false), (⟨7001, 524288⟩, ⟨15, 4⟩, false)]), (⟨559, 32768⟩, [(⟨4713, 524288⟩, ⟨37, 10⟩, false), (⟨13657, 1048576⟩, ⟨77, 20⟩, false), (⟨559, 32768⟩, ⟨15, 4⟩, false), (⟨9123, 524288⟩, ⟨81, 20⟩, false)]), (⟨10005, 524288⟩, [(⟨1309, 131072⟩, ⟨37, 10⟩, false), (⟨15241, 1048576⟩, ⟨77, 20⟩, false), (⟨10005, 524288⟩, ⟨77, 20⟩, false), (⟨1273, 65536⟩, ⟨79, 20⟩, false)]), (⟨5533, 262144⟩, [(⟨5759, 524288⟩, ⟨37, 10⟩, false), (⟨16825, 1048576⟩, ⟨79, 20⟩, false), (⟨9739, 524288⟩, ⟨79, 20⟩, false), (⟨5533, 262144⟩, ⟨77, 20⟩, false), (⟨11245, 524288⟩, ⟨79, 20⟩, false)]), (⟨3297, 131072⟩, [(⟨1701, 131072⟩, ⟨73, 20⟩, false), (⟨2499, 131072⟩, ⟨15, 4⟩, false), (⟨1449, 65536⟩, ⟨77, 20⟩, false), (⟨3297, 131072⟩, ⟨39, 10⟩, false), (⟨13367, 524288⟩, ⟨19, 4⟩, true)]), (⟨27437, 1048576⟩, [(⟨3739, 524288⟩, ⟨17, 4⟩, false), (⟨14131, 1048576⟩, ⟨4, 1⟩, false), (⟨1299, 65536⟩, ⟨39, 10⟩, false), (⟨27437, 1048576⟩, ⟨79, 20⟩, false), (⟨27795, 1048576⟩, ⟨119, 20⟩, true)]), (⟨14249, 524288⟩, [(⟨915, 131072⟩, ⟨43, 10⟩, false), (⟨6915, 524288⟩, ⟨81, 20⟩, false), (⟨5085, 262144⟩, ⟨79, 20⟩, false), (⟨26851, 1048576⟩, ⟨79, 20⟩, false)]), (⟨7655, 262144⟩, [(⟨3321, 262144⟩, ⟨15, 4⟩, false), (⟨19537, 1048576⟩, ⟨4, 1⟩, false), (⟨12895, 524288⟩, ⟨4, 1⟩, false)]), (⟨2179, 65536⟩, [(⟨3049, 262144⟩, ⟨39, 10⟩, false), (⟨4483, 262144⟩, ⟨83, 20⟩, false), (⟨5917, 262144⟩, ⟨81, 20⟩, false)])],
  [],
  [],
  [],
]
def cert16_b3_ymax : QPair := ⟨559, 1024⟩
def cert16_b3_Gp : QPair := ⟨1211, 500⟩
def cert16_b3_pair1 : List (QPair × QPair × QPair) := [(⟨559, 8192⟩, ⟨1, 1⟩, ⟨1637, 4096⟩), (⟨1677, 16384⟩, ⟨65413, 65536⟩, ⟨29669, 65536⟩), (⟨3913, 32768⟩, ⟨65275, 65536⟩, ⟨15537, 32768⟩), (⟨559, 4096⟩, ⟨32595, 32768⟩, ⟨32325, 65536⟩), (⟨5031, 32768⟩, ⟨65095, 65536⟩, ⟨33453, 65536⟩), (⟨10621, 65536⟩, ⟨2031, 2048⟩, ⟨16989, 32768⟩), (⟨2795, 16384⟩, ⟨64937, 65536⟩, ⟨2155, 4096⟩), (⟨11739, 65536⟩, ⟨64881, 65536⟩, ⟨2185, 4096⟩), (⟨24037, 131072⟩, ⟨32411, 32768⟩, ⟨35193, 65536⟩), (⟨6149, 32768⟩, ⟨8099, 8192⟩, ⟨35421, 65536⟩), (⟨25155, 131072⟩, ⟨32381, 32768⟩, ⟨35645, 65536⟩), (⟨12857, 65536⟩, ⟨64731, 65536⟩, ⟨4483, 8192⟩), (⟨26273, 131072⟩, ⟨16175, 16384⟩, ⟨2255, 4096⟩), (⟨53105, 262144⟩, ⟨16167, 16384⟩, ⟨18093, 32768⟩), (⟨1677, 8192⟩, ⟨16163, 16384⟩, ⟨36291, 65536⟩), (⟨54223, 262144⟩, ⟨16159, 16384⟩, ⟨36395, 65536⟩), (⟨27391, 131072⟩, ⟨16155, 16384⟩, ⟨18249, 32768⟩), (⟨55341, 262144⟩, ⟨64603, 65536⟩, ⟨4575, 8192⟩), (⟨13975, 65536⟩, ⟨64587, 65536⟩, ⟨18351, 32768⟩), (⟨56459, 262144⟩, ⟨32285, 32768⟩, ⟨18401, 32768⟩), (⟨113477, 524288⟩, ⟨32277, 32768⟩, ⟨9213, 16384⟩), (⟨28509, 131072⟩, ⟨64545, 65536⟩, ⟨36901, 65536⟩), (⟨114595, 524288⟩, ⟨64537, 65536⟩, ⟨36951, 65536⟩), (⟨57577, 262144⟩, ⟨4033, 4096⟩, ⟨4625, 8192⟩), (⟨115713, 524288⟩, ⟨8065, 8192⟩, ⟨37049, 65536⟩), (⟨7267, 32768⟩, ⟨64511, 65536⟩, ⟨18549, 32768⟩), (⟨116831, 524288⟩, ⟨64503, 65536⟩, ⟨18573, 32768⟩), (⟨58695, 262144⟩, ⟨32247, 32768⟩, ⟨37195, 65536⟩), (⟨117949, 524288⟩, ⟨32243, 32768⟩, ⟨37243, 65536⟩), (⟨29627, 131072⟩, ⟨64477, 65536⟩, ⟨37291, 65536⟩), (⟨119067, 524288⟩, ⟨64469, 65536⟩, ⟨37339, 65536⟩), (⟨59813, 262144⟩, ⟨16115, 16384⟩, ⟨18693, 32768⟩), (⟨239811, 1048576⟩, ⟨16113, 16384⟩, ⟨18705, 32768⟩), (⟨120185, 524288⟩, ⟨64447, 65536⟩, ⟨37433, 65536⟩), (⟨240929, 1048576⟩, ⟨64443, 65536⟩, ⟨37457, 65536⟩), (⟨15093, 65536⟩, ⟨64439, 65536⟩, ⟨4685, 8192⟩), (⟨242047, 1048576⟩, ⟨32217, 32768⟩, ⟨293, 512⟩), (⟨121303, 524288⟩, ⟨32215, 32768⟩, ⟨37527, 65536⟩), (⟨243165, 1048576⟩, ⟨64425, 65536⟩, ⟨37551, 65536⟩), (⟨60931, 262144⟩, ⟨64421, 65536⟩, ⟨18787, 32768⟩), (⟨244283, 1048576⟩, ⟨64417, 65536⟩, ⟨37597, 65536⟩), (⟨122421, 524288⟩, ⟨16103, 16384⟩, ⟨37621, 65536⟩), (⟨245401, 1048576⟩, ⟨8051, 8192⟩, ⟨9411, 16384⟩), (⟨30745, 131072⟩, ⟨16101, 16384⟩, ⟨37667, 65536⟩), (⟨246519, 1048576⟩, ⟨64399, 65536⟩, ⟨18845, 32768⟩), (⟨123539, 524288⟩, ⟨64395, 65536⟩, ⟨37713, 65536⟩), (⟨247637, 1048576⟩, ⟨32195, 32768⟩, ⟨4717, 8192⟩), (⟨62049, 262144⟩, ⟨32193, 32768⟩, ⟨37759, 65536⟩), (⟨248755, 1048576⟩, ⟨32191, 32768⟩, ⟨18891, 32768⟩), (⟨124657, 524288⟩, ⟨64377, 65536⟩, ⟨37805, 65536⟩), (⟨249873, 1048576⟩, ⟨64373, 65536⟩, ⟨9457, 16384⟩), (⟨3913, 16384⟩, ⟨4023, 4096⟩, ⟨18925, 32768⟩), (⟨501423, 2097152⟩, ⟨16091, 16384⟩, ⟨18931, 32768⟩), (⟨250991, 1048576⟩, ⟨32181, 32768⟩, ⟨37873, 65536⟩), (⟨125775, 524288⟩, ⟨64359, 65536⟩, ⟨4737, 8192⟩), (⟨503659, 2097152⟩, ⟨64355, 65536⟩, ⟨37907, 65536⟩), (⟨252109, 1048576⟩, ⟨64353, 65536⟩, ⟨18959, 32768⟩), (⟨504777, 2097152⟩, ⟨32175, 32768⟩, ⟨18965, 32768⟩), (⟨63167, 262144⟩, ⟨16087, 16384⟩, ⟨37941, 65536⟩), (⟨505895, 2097152⟩, ⟨32173, 32768⟩, ⟨593, 1024⟩), (⟨253227, 1048576⟩, ⟨8043, 8192⟩, ⟨37963, 65536⟩), (⟨507013, 2097152⟩, ⟨32171, 32768⟩, ⟨37975, 65536⟩), (⟨126893, 524288⟩, ⟨64339, 65536⟩, ⟨18993, 32768⟩), (⟨508131, 2097152⟩, ⟨64337, 65536⟩, ⟨37997, 65536⟩), (⟨254345, 1048576⟩, ⟨64335, 65536⟩, ⟨4751, 8192⟩), (⟨509249, 2097152⟩, ⟨64333, 65536⟩, ⟨9505, 16384⟩), (⟨31863, 131072⟩, ⟨32165, 32768⟩, ⟨38031, 65536⟩), (⟨510367, 2097152⟩, ⟨8041, 8192⟩, ⟨19021, 32768⟩), (⟨255463, 1048576⟩, ⟨32163, 32768⟩, ⟨38053, 65536⟩), (⟨511485, 2097152⟩, ⟨16081, 16384⟩, ⟨2379, 4096⟩), (⟨128011, 524288⟩, ⟨64321, 65536⟩, ⟨38075, 65536⟩), (⟨512603, 2097152⟩, ⟨64319, 65536⟩, ⟨19043, 32768⟩), (⟨256581, 1048576⟩, ⟨64317, 65536⟩, ⟨19049, 32768⟩), (⟨513721, 2097152⟩, ⟨64315, 65536⟩, ⟨38109, 65536⟩), (⟨64285, 262144⟩, ⟨8039, 8192⟩, ⟨4765, 8192⟩), (⟨514839, 2097152⟩, ⟨32155, 32768⟩, ⟨38131, 65536⟩), (⟨257699, 1048576⟩, ⟨16077, 16384⟩, ⟨19071, 32768⟩), (⟨515957, 2097152⟩, ⟨32153, 32768⟩, ⟨38153, 65536⟩), (⟨129129, 524288⟩, ⟨64303, 65536⟩, ⟨9541, 16384⟩), (⟨517075, 2097152⟩, ⟨64301, 65536⟩, ⟨38175, 65536⟩), (⟨258817, 1048576⟩, ⟨64299, 65536⟩, ⟨19093, 32768⟩), (⟨1035827, 4194304⟩, ⟨64297, 65536⟩, ⟨2387, 4096⟩), (⟨518193, 2097152⟩, ⟨64295, 65536⟩, ⟨38197, 65536⟩), (⟨16211, 65536⟩, ⟨32147, 32768⟩, ⟨597, 1024⟩), (⟨519311, 2097152⟩, ⟨16073, 16384⟩, ⟨38219, 65536⟩), (⟨1039181, 4194304⟩, ⟨32145, 32768⟩, ⟨38225, 65536⟩), (⟨259935, 1048576⟩, ⟨64289, 65536⟩, ⟨19115, 32768⟩), (⟨520429, 2097152⟩, ⟨64287, 65536⟩, ⟨38241, 65536⟩), (⟨130247, 524288⟩, ⟨64285, 65536⟩, ⟨9563, 16384⟩), (⟨521547, 2097152⟩, ⟨64283, 65536⟩, ⟨38263, 65536⟩), (⟨1043653, 4194304⟩, ⟨64281, 65536⟩, ⟨38269, 65536⟩), (⟨261053, 1048576⟩, ⟨64279, 65536⟩, ⟨19137, 32768⟩), (⟨522665, 2097152⟩, ⟨32139, 32768⟩, ⟨38285, 65536⟩), (⟨65403, 262144⟩, ⟨16069, 16384⟩, ⟨4787, 8192⟩), (⟨1047007, 4194304⟩, ⟨32137, 32768⟩, ⟨38301, 65536⟩), (⟨523783, 2097152⟩, ⟨64273, 65536⟩, ⟨38307, 65536⟩), (⟨1048125, 4194304⟩, ⟨4017, 4096⟩, ⟨4789, 8192⟩), (⟨262171, 1048576⟩, ⟨32135, 32768⟩, ⟨19159, 32768⟩), (⟨524901, 2097152⟩, ⟨64269, 65536⟩, ⟨38329, 65536⟩), (⟨1050361, 4194304⟩, ⟨64267, 65536⟩, ⟨19167, 32768⟩), (⟨131365, 524288⟩, ⟨32133, 32768⟩, ⟨38339, 65536⟩), (⟨1051479, 4194304⟩, ⟨64265, 65536⟩, ⟨38345, 65536⟩), (⟨526019, 2097152⟩, ⟨8033, 8192⟩, ⟨19175, 32768⟩), (⟨263289, 1048576⟩, ⟨32131, 32768⟩, ⟨38361, 65536⟩), (⟨1053715, 4194304⟩, ⟨16065, 16384⟩, ⟨38367, 65536⟩), (⟨527137, 2097152⟩, ⟨64259, 65536⟩, ⟨9593, 16384⟩), (⟨1054833, 4194304⟩, ⟨32129, 32768⟩, ⟨38377, 65536⟩), (⟨32981, 131072⟩, ⟨64257, 65536⟩, ⟨38383, 65536⟩), (⟨1055951, 4194304⟩, ⟨251, 256⟩, ⟨9597, 16384⟩), (⟨528255, 2097152⟩, ⟨32127, 32768⟩, ⟨19197, 32768⟩), (⟨264407, 1048576⟩, ⟨64253, 65536⟩, ⟨9601, 16384⟩), (⟨1058187, 4194304⟩, ⟨64251, 65536⟩, ⟨19205, 32768⟩), (⟨529373, 2097152⟩, ⟨32125, 32768⟩, ⟨38415, 65536⟩), (⟨1059305, 4194304⟩, ⟨64249, 65536⟩, ⟨38421, 65536⟩), (⟨132483, 524288⟩, ⟨64247, 65536⟩, ⟨19213, 32768⟩), (⟨530491, 2097152⟩, ⟨32123, 32768⟩, ⟨38437, 65536⟩), (⟨1061541, 4194304⟩, ⟨16061, 16384⟩, ⟨19221, 32768⟩), (⟨265525, 1048576⟩, ⟨64243, 65536⟩, ⟨2403, 4096⟩), (⟨1062659, 4194304⟩, ⟨32121, 32768⟩, ⟨38453, 65536⟩), (⟨531609, 2097152⟩, ⟨64241, 65536⟩, ⟨19229, 32768⟩), (⟨66521, 262144⟩, ⟨64239, 65536⟩, ⟨38469, 65536⟩), (⟨1064895, 4194304⟩, ⟨64237, 65536⟩, ⟨19237, 32768⟩), (⟨532727, 2097152⟩, ⟨16059, 16384⟩, ⟨2405, 4096⟩), (⟨1066013, 4194304⟩, ⟨64235, 65536⟩, ⟨38485, 65536⟩), (⟨266643, 1048576⟩, ⟨32117, 32768⟩, ⟨38491, 65536⟩), (⟨1067131, 4194304⟩, ⟨64233, 65536⟩, ⟨1203, 2048⟩), (⟨533845, 2097152⟩, ⟨64231, 65536⟩, ⟨38501, 65536⟩), (⟨1068249, 4194304⟩, ⟨32115, 32768⟩, ⟨38507, 65536⟩), (⟨133601, 524288⟩, ⟨64229, 65536⟩, ⟨2407, 4096⟩), (⟨1069367, 4194304⟩, ⟨16057, 16384⟩, ⟨38517, 65536⟩), (⟨534963, 2097152⟩, ⟨64227, 65536⟩, ⟨38523, 65536⟩), (⟨1070485, 4194304⟩, ⟨32113, 32768⟩, ⟨301, 512⟩), (⟨267761, 1048576⟩, ⟨2007, 2048⟩, ⟨38533, 65536⟩), (⟨536081, 2097152⟩, ⟨64223, 65536⟩, ⟨2409, 4096⟩), (⟨1072721, 4194304⟩, ⟨64221, 65536⟩, ⟨38549, 65536⟩), (⟨8385, 32768⟩, ⟨16055, 16384⟩, ⟨38555, 65536⟩), (⟨1073839, 4194304⟩, ⟨64219, 65536⟩, ⟨1205, 2048⟩), (⟨537199, 2097152⟩, ⟨32109, 32768⟩, ⟨38565, 65536⟩), (⟨268879, 1048576⟩, ⟨8027, 8192⟩, ⟨2411, 4096⟩), (⟨1076075, 4194304⟩, ⟨32107, 32768⟩, ⟨38581, 65536⟩), (⟨538317, 2097152⟩, ⟨64213, 65536⟩, ⟨38587, 65536⟩), (⟨1077193, 4194304⟩, ⟨16053, 16384⟩, ⟨603, 1024⟩), (⟨134719, 524288⟩, ⟨64211, 65536⟩, ⟨38597, 65536⟩), (⟨539435, 2097152⟩, ⟨64209, 65536⟩, ⟨2413, 4096⟩), (⟨1079429, 4194304⟩, ⟨64207, 65536⟩, ⟨38613, 65536⟩), (⟨269997, 1048576⟩, ⟨32103, 32768⟩, ⟨19309, 32768⟩), (⟨1080547, 4194304⟩, ⟨64205, 65536⟩, ⟨1207, 2048⟩), (⟨540553, 2097152⟩, ⟨16051, 16384⟩, ⟨38629, 65536⟩), (⟨67639, 262144⟩, ⟨32101, 32768⟩, ⟨2415, 4096⟩), (⟨541671, 2097152⟩, ⟨8025, 8192⟩, ⟨19325, 32768⟩), (⟨1083901, 4194304⟩, ⟨32099, 32768⟩, ⟨38655, 65536⟩), (⟨271115, 1048576⟩, ⟨64197, 65536⟩, ⟨38661, 65536⟩), (⟨542789, 2097152⟩, ⟨64195, 65536⟩, ⟨38671, 65536⟩), (⟨135837, 524288⟩, ⟨64193, 65536⟩, ⟨19341, 32768⟩), (⟨1087255, 4194304⟩, ⟨64191, 65536⟩, ⟨38687, 65536⟩), (⟨543907, 2097152⟩, ⟨32095, 32768⟩, ⟨9673, 16384⟩), (⟨272233, 1048576⟩, ⟨16047, 16384⟩, ⟨38703, 65536⟩), (⟨545025, 2097152⟩, ⟨32093, 32768⟩, ⟨38713, 65536⟩), (⟨1090609, 4194304⟩, ⟨8023, 8192⟩, ⟨38719, 65536⟩), (⟨34099, 131072⟩, ⟨64183, 65536⟩, ⟨9681, 16384⟩), (⟨546143, 2097152⟩, ⟨64181, 65536⟩, ⟨19367, 32768⟩), (⟨273351, 1048576⟩, ⟨64179, 65536⟩, ⟨38745, 65536⟩), (⟨1093963, 4194304⟩, ⟨64177, 65536⟩, ⟨19375, 32768⟩), (⟨547261, 2097152⟩, ⟨4011, 4096⟩, ⟨38755, 65536⟩), (⟨136955, 524288⟩, ⟨32087, 32768⟩, ⟨19383, 32768⟩), (⟨548379, 2097152⟩, ⟨16043, 16384⟩, ⟨4847, 8192⟩), (⟨1097317, 4194304⟩, ⟨32085, 32768⟩, ⟨38781, 65536⟩), (⟨274469, 1048576⟩, ⟨64169, 65536⟩, ⟨38787, 65536⟩), (⟨549497, 2097152⟩, ⟨64167, 65536⟩, ⟨38797, 65536⟩), (⟨68757, 262144⟩, ⟨64165, 65536⟩, ⟨4851, 8192⟩), (⟨550615, 2097152⟩, ⟨64163, 65536⟩, ⟨19409, 32768⟩), (⟨275587, 1048576⟩, ⟨2005, 2048⟩, ⟨9707, 16384⟩), (⟨551733, 2097152⟩, ⟨32079, 32768⟩, ⟨38839, 65536⟩), (⟨138073, 524288⟩, ⟨16039, 16384⟩, ⟨38849, 65536⟩), (⟨552851, 2097152⟩, ⟨64153, 65536⟩, ⟨9715, 16384⟩), (⟨276705, 1048576⟩, ⟨64151, 65536⟩, ⟨19435, 32768⟩), (⟨553969, 2097152⟩, ⟨64149, 65536⟩, ⟨1215, 2048⟩), (⟨17329, 65536⟩, ⟨32073, 32768⟩, ⟨38891, 65536⟩), (⟨555087, 2097152⟩, ⟨4009, 4096⟩, ⟨38901, 65536⟩), (⟨277823, 1048576⟩, ⟨32071, 32768⟩, ⟨38911, 65536⟩), (⟨556205, 2097152⟩, ⟨64139, 65536⟩, ⟨19461, 32768⟩), (⟨139191, 524288⟩, ⟨64137, 65536⟩, ⟨9733, 16384⟩), (⟨557323, 2097152⟩, ⟨32067, 32768⟩, ⟨19471, 32768⟩), (⟨278941, 1048576⟩, ⟨16033, 16384⟩, ⟨4869, 8192⟩), (⟨558441, 2097152⟩, ⟨32065, 32768⟩, ⟨38963, 65536⟩), (⟨69875, 262144⟩, ⟨64127, 65536⟩, ⟨38973, 65536⟩), (⟨559559, 2097152⟩, ⟨64125, 65536⟩, ⟨38983, 65536⟩), (⟨280059, 1048576⟩, ⟨64123, 65536⟩, ⟨38993, 65536⟩), (⟨560677, 2097152⟩, ⟨8015, 8192⟩, ⟨9751, 16384⟩), (⟨140309, 524288⟩, ⟨32059, 32768⟩, ⟨19507, 32768⟩), (⟨561795, 2097152⟩, ⟨16029, 16384⟩, ⟨2439, 4096⟩), (⟨281177, 1048576⟩, ⟨64113, 65536⟩, ⟨19517, 32768⟩), (⟨562913, 2097152⟩, ⟨64111, 65536⟩, ⟨9761, 16384⟩), (⟨35217, 131072⟩, ⟨16027, 16384⟩, ⟨39055, 65536⟩), (⟨564031, 2097152⟩, ⟨32053, 32768⟩, ⟨39065, 65536⟩), (⟨282295, 1048576⟩, ⟨8013, 8192⟩, ⟨39075, 65536⟩), (⟨565149, 2097152⟩, ⟨64101, 65536⟩, ⟨39085, 65536⟩), (⟨141427, 524288⟩, ⟨64099, 65536⟩, ⟨39095, 65536⟩), (⟨283413, 1048576⟩, ⟨2003, 2048⟩, ⟨9779, 16384⟩), (⟨567385, 2097152⟩, ⟨16023, 16384⟩, ⟨19563, 32768⟩), (⟨70993, 262144⟩, ⟨64089, 65536⟩, ⟨1223, 2048⟩), (⟨284531, 1048576⟩, ⟨64087, 65536⟩, ⟨9789, 16384⟩), (⟨142545, 524288⟩, ⟨32041, 32768⟩, ⟨4897, 8192⟩), (⟨285649, 1048576⟩, ⟨64077, 65536⟩, ⟨9799, 16384⟩), (⟨559, 2048⟩, ⟨64073, 65536⟩, ⟨2451, 4096⟩), (⟨286767, 1048576⟩, ⟨16017, 16384⟩, ⟨9809, 16384⟩), (⟨143663, 524288⟩, ⟨64063, 65536⟩, ⟨4907, 8192⟩), (⟨287885, 1048576⟩, ⟨32029, 32768⟩, ⟨9819, 16384⟩), (⟨72111, 262144⟩, ⟨64053, 65536⟩, ⟨307, 512⟩), (⟨289003, 1048576⟩, ⟨64049, 65536⟩, ⟨9829, 16384⟩), (⟨144781, 524288⟩, ⟨16011, 16384⟩, ⟨4917, 8192⟩), (⟨290121, 1048576⟩, ⟨64039, 65536⟩, ⟨9839, 16384⟩), (⟨36335, 131072⟩, ⟨32017, 32768⟩, ⟨2461, 4096⟩), (⟨291239, 1048576⟩, ⟨64029, 65536⟩, ⟨39395, 65536⟩), (⟨145899, 524288⟩, ⟨8003, 8192⟩, ⟨39415, 65536⟩), (⟨292357, 1048576⟩, ⟨64019, 65536⟩, ⟨39435, 65536⟩), (⟨73229, 262144⟩, ⟨64015, 65536⟩, ⟨19727, 32768⟩), (⟨293475, 1048576⟩, ⟨32005, 32768⟩, ⟨19737, 32768⟩), (⟨147017, 524288⟩, ⟨64005, 65536⟩, ⟨19747, 32768⟩), (⟨294593, 1048576⟩, ⟨125, 128⟩, ⟨39513, 65536⟩), (⟨18447, 65536⟩, ⟨63995, 65536⟩, ⟨39533, 65536⟩), (⟨148135, 524288⟩, ⟨31995, 32768⟩, ⟨39571, 65536⟩), (⟨74347, 262144⟩, ⟨15995, 16384⟩, ⟨19805, 32768⟩), (⟨149253, 524288⟩, ⟨63971, 65536⟩, ⟨39649, 65536⟩), (⟨37453, 131072⟩, ⟨63961, 65536⟩, ⟨39687, 65536⟩), (⟨150371, 524288⟩, ⟨63951, 65536⟩, ⟨19863, 32768⟩), (⟨75465, 262144⟩, ⟨63941, 65536⟩, ⟨9941, 16384⟩), (⟨151489, 524288⟩, ⟨63931, 65536⟩, ⟨19901, 32768⟩), (⟨9503, 32768⟩, ⟨63921, 65536⟩, ⟨1245, 2048⟩), (⟨152607, 524288⟩, ⟨63911, 65536⟩, ⟨39877, 65536⟩), (⟨76583, 262144⟩, ⟨63901, 65536⟩, ⟨39915, 65536⟩), (⟨153725, 524288⟩, ⟨63891, 65536⟩, ⟨39953, 65536⟩), (⟨38571, 131072⟩, ⟨63881, 65536⟩, ⟨19995, 32768⟩), (⟨77701, 262144⟩, ⟨63871, 65536⟩, ⟨313, 512⟩), (⟨19565, 65536⟩, ⟨63851, 65536⟩, ⟨20069, 32768⟩), (⟨78819, 262144⟩, ⟨63831, 65536⟩, ⟨10053, 16384⟩), (⟨39689, 131072⟩, ⟨63811, 65536⟩, ⟨10071, 16384⟩), (⟨79937, 262144⟩, ⟨63791, 65536⟩, ⟨40357, 65536⟩), (⟨5031, 16384⟩, ⟨31885, 32768⟩, ⟨40429, 65536⟩), (⟨81055, 262144⟩, ⟨31875, 32768⟩, ⟨10125, 16384⟩), (⟨40807, 131072⟩, ⟨63729, 65536⟩, ⟨40571, 65536⟩), (⟨82173, 262144⟩, ⟨63709, 65536⟩, ⟨40641, 65536⟩), (⟨20683, 65536⟩, ⟨7961, 8192⟩, ⟨40711, 65536⟩), (⟨41925, 131072⟩, ⟨63667, 65536⟩, ⟨20425, 32768⟩), (⟨10621, 32768⟩, ⟨63625, 65536⟩, ⟨20493, 32768⟩), (⟨43043, 131072⟩, ⟨63583, 65536⟩, ⟨41121, 65536⟩), (⟨21801, 65536⟩, ⟨63541, 65536⟩, ⟨20627, 32768⟩), (⟨44161, 131072⟩, ⟨31749, 32768⟩, ⟨20693, 32768⟩), (⟨2795, 8192⟩, ⟨63455, 65536⟩, ⟨10379, 16384⟩), (⟨22919, 65536⟩, ⟨63411, 65536⟩, ⟨20885, 32768⟩), (⟨11739, 32768⟩, ⟨15831, 16384⟩, ⟨42019, 65536⟩), (⟨24037, 65536⟩, ⟨63235, 65536⟩, ⟨42261, 65536⟩), (⟨6149, 16384⟩, ⟨63145, 65536⟩, ⟨21249, 32768⟩), (⟨12857, 32768⟩, ⟨31527, 32768⟩, ⟨10739, 16384⟩), (⟨1677, 4096⟩, ⟨15717, 16384⟩, ⟨43393, 65536⟩), (⟨13975, 32768⟩, ⟨31339, 32768⟩, ⟨43811, 65536⟩), (⟨7267, 16384⟩, ⟨15621, 16384⟩, ⟨11053, 16384⟩), (⟨3913, 8192⟩, ⟨62285, 65536⟩, ⟨44967, 65536⟩), (⟨8385, 16384⟩, ⟨61875, 65536⟩, ⟨1427, 2048⟩), (⟨559, 1024⟩, ⟨61447, 65536⟩, ⟨46311, 65536⟩)]
def cert16_b3_non1 : List (QPair × QPair × QPair × QPair) := [(⟨1, 32⟩, ⟨559, 1024⟩, ⟨65899, 65536⟩, ⟨21995, 65536⟩), (⟨1, 16⟩, ⟨559, 1024⟩, ⟨16391, 16384⟩, ⟨13719, 32768⟩), (⟨3, 32⟩, ⟨557, 1024⟩, ⟨16307, 16384⟩, ⟨31107, 65536⟩), (⟨1, 8⟩, ⟨555, 1024⟩, ⟨16223, 16384⟩, ⟨33917, 65536⟩), (⟨5, 32⟩, ⟨551, 1024⟩, ⟨8069, 8192⟩, ⟨9051, 16384⟩), (⟨3, 16⟩, ⟨547, 1024⟩, ⟨16053, 16384⟩, ⟨9533, 16384⟩), (⟨7, 32⟩, ⟨543, 1024⟩, ⟨63871, 65536⟩, ⟨9949, 16384⟩), (⟨1, 4⟩, ⟨269, 512⟩, ⟨63529, 65536⟩, ⟨20629, 32768⟩), (⟨9, 32⟩, ⟨133, 256⟩, ⟨3949, 4096⟩, ⟨21279, 32768⟩), (⟨19, 64⟩, ⟨263, 512⟩, ⟨7843, 8192⟩, ⟨21579, 32768⟩), (⟨5, 16⟩, ⟨523, 1024⟩, ⟨3911, 4096⟩, ⟨43727, 65536⟩), (⟨21, 64⟩, ⟨65, 128⟩, ⟨7801, 8192⟩, ⟨44269, 65536⟩), (⟨11, 32⟩, ⟨517, 1024⟩, ⟨1945, 2048⟩, ⟨22393, 32768⟩), (⟨23, 64⟩, ⟨257, 512⟩, ⟨62073, 65536⟩, ⟨1415, 2048⟩), (⟨3, 8⟩, ⟨255, 512⟩, ⟨30951, 32768⟩, ⟨11431, 16384⟩), (⟨25, 64⟩, ⟨507, 1024⟩, ⟨61735, 65536⟩, ⟨23087, 32768⟩), (⟨13, 32⟩, ⟨63, 128⟩, ⟨61569, 65536⟩, ⟨46605, 65536⟩), (⟨27, 64⟩, ⟨125, 256⟩, ⟨7675, 8192⟩, ⟨23509, 32768⟩), (⟨7, 16⟩, ⟨497, 1024⟩, ⟨61235, 65536⟩, ⟨47415, 65536⟩), (⟨29, 64⟩, ⟨493, 1024⟩, ⟨61067, 65536⟩, ⟨47795, 65536⟩), (⟨15, 32⟩, ⟨245, 512⟩, ⟨60903, 65536⟩, ⟨48163, 65536⟩), (⟨31, 64⟩, ⟨243, 512⟩, ⟨949, 1024⟩, ⟨12129, 16384⟩), (⟨1, 2⟩, ⟨483, 1024⟩, ⟨60573, 65536⟩, ⟨48857, 65536⟩), (⟨33, 64⟩, ⟨479, 1024⟩, ⟨7551, 8192⟩, ⟨1537, 2048⟩), (⟨17, 32⟩, ⟨119, 256⟩, ⟨60247, 65536⟩, ⟨24751, 32768⟩), (⟨35, 64⟩, ⟨59, 128⟩, ⟨30041, 32768⟩, ⟨49807, 65536⟩), (⟨9, 16⟩, ⟨469, 1024⟩, ⟨59923, 65536⟩, ⟨6263, 8192⟩), (⟨37, 64⟩, ⟨465, 1024⟩, ⟨3735, 4096⟩, ⟨50389, 65536⟩), (⟨19, 32⟩, ⟨461, 1024⟩, ⟨29799, 32768⟩, ⟨50665, 65536⟩), (⟨39, 64⟩, ⟨229, 512⟩, ⟨59441, 65536⟩, ⟨25467, 32768⟩), (⟨5, 8⟩, ⟨227, 512⟩, ⟨3705, 4096⟩, ⟨6399, 8192⟩), (⟨81, 128⟩, ⟨451, 1024⟩, ⟨59101, 65536⟩, ⟨12829, 16384⟩), (⟨41, 64⟩, ⟨449, 1024⟩, ⟨59021, 65536⟩, ⟨3215, 4096⟩), (⟨83, 128⟩, ⟨447, 1024⟩, ⟨29471, 32768⟩, ⟨25781, 32768⟩), (⟨21, 32⟩, ⟨223, 512⟩, ⟨14717, 16384⟩, ⟨12921, 16384⟩), (⟨85, 128⟩, ⟨111, 256⟩, ⟨58789, 65536⟩, ⟨51803, 65536⟩), (⟨43, 64⟩, ⟨221, 512⟩, ⟨58711, 65536⟩, ⟨51919, 65536⟩), (⟨87, 128⟩, ⟨55, 128⟩, ⟨58633, 65536⟩, ⟨26017, 32768⟩), (⟨11, 16⟩, ⟨439, 1024⟩, ⟨58559, 65536⟩, ⟨52149, 65536⟩), (⟨89, 128⟩, ⟨437, 1024⟩, ⟨58481, 65536⟩, ⟨52261, 65536⟩), (⟨45, 64⟩, ⟨435, 1024⟩, ⟨14601, 16384⟩, ⟨26185, 32768⟩), (⟨91, 128⟩, ⟨217, 512⟩, ⟨58331, 65536⟩, ⟨52481, 65536⟩), (⟨23, 32⟩, ⟨27, 64⟩, ⟨29127, 32768⟩, ⟨52587, 65536⟩), (⟨93, 128⟩, ⟨215, 512⟩, ⟨58177, 65536⟩, ⟨13173, 16384⟩), (⟨47, 64⟩, ⟨107, 256⟩, ⟨14525, 16384⟩, ⟨52795, 65536⟩), (⟨95, 128⟩, ⟨427, 1024⟩, ⟨14507, 16384⟩, ⟨13225, 16384⟩), (⟨3, 4⟩, ⟨425, 1024⟩, ⟨1811, 2048⟩, ⟨6625, 8192⟩), (⟨97, 128⟩, ⟨423, 1024⟩, ⟨14469, 16384⟩, ⟨53099, 65536⟩), (⟨49, 64⟩, ⟨211, 512⟩, ⟨14451, 16384⟩, ⟨53199, 65536⟩), (⟨99, 128⟩, ⟨105, 256⟩, ⟨57729, 65536⟩, ⟨53295, 65536⟩), (⟨25, 32⟩, ⟨209, 512⟩, ⟨28827, 32768⟩, ⟨26695, 32768⟩), (⟨101, 128⟩, ⟨417, 1024⟩, ⟨57583, 65536⟩, ⟨26743, 32768⟩), (⟨51, 64⟩, ⟨415, 1024⟩, ⟨14377, 16384⟩, ⟨26789, 32768⟩), (⟨103, 128⟩, ⟨413, 1024⟩, ⟨57433, 65536⟩, ⟨53669, 65536⟩), (⟨13, 16⟩, ⟨103, 256⟩, ⟨57363, 65536⟩, ⟨53761, 65536⟩), (⟨105, 128⟩, ⟨205, 512⟩, ⟨57289, 65536⟩, ⟨53849, 65536⟩), (⟨53, 64⟩, ⟨409, 1024⟩, ⟨57219, 65536⟩, ⟨53939, 65536⟩), (⟨107, 128⟩, ⟨407, 1024⟩, ⟨57145, 65536⟩, ⟨54025, 65536⟩), (⟨27, 32⟩, ⟨405, 1024⟩, ⟨3567, 4096⟩, ⟨27055, 32768⟩), (⟨109, 128⟩, ⟨101, 256⟩, ⟨57003, 65536⟩, ⟨13549, 16384⟩), (⟨55, 64⟩, ⟨201, 512⟩, ⟨28465, 32768⟩, ⟨54279, 65536⟩), (⟨111, 128⟩, ⟨401, 1024⟩, ⟨56861, 65536⟩, ⟨54363, 65536⟩), (⟨7, 8⟩, ⟨399, 1024⟩, ⟨14197, 16384⟩, ⟨54443, 65536⟩), (⟨113, 128⟩, ⟨397, 1024⟩, ⟨14179, 16384⟩, ⟨27261, 32768⟩), (⟨57, 64⟩, ⟨99, 256⟩, ⟨7081, 8192⟩, ⟨54603, 65536⟩), (⟨115, 128⟩, ⟨197, 512⟩, ⟨221, 256⟩, ⟨6835, 8192⟩), (⟨29, 32⟩, ⟨393, 1024⟩, ⟨14127, 16384⟩, ⟨6845, 8192⟩), (⟨117, 128⟩, ⟨391, 1024⟩, ⟨56437, 65536⟩, ⟨27417, 32768⟩), (⟨59, 64⟩, ⟨195, 512⟩, ⟨28185, 32768⟩, ⟨429, 512⟩), (⟨119, 128⟩, ⟨97, 256⟩, ⟨56299, 65536⟩, ⟨54985, 65536⟩), (⟨15, 16⟩, ⟨387, 1024⟩, ⟨7029, 8192⟩, ⟨13765, 16384⟩), (⟨121, 128⟩, ⟨385, 1024⟩, ⟨56161, 65536⟩, ⟨55131, 65536⟩), (⟨61, 64⟩, ⟨383, 1024⟩, ⟨56091, 65536⟩, ⟨55201, 65536⟩), (⟨123, 128⟩, ⟨191, 512⟩, ⟨56025, 65536⟩, ⟨27637, 32768⟩), (⟨31, 32⟩, ⟨95, 256⟩, ⟨55955, 65536⟩, ⟨27671, 32768⟩), (⟨125, 128⟩, ⟨379, 1024⟩, ⟨27945, 32768⟩, ⟨55413, 65536⟩), (⟨63, 64⟩, ⟨189, 512⟩, ⟨3489, 4096⟩, ⟨55483, 65536⟩), (⟨127, 128⟩, ⟨47, 128⟩, ⟨55755, 65536⟩, ⟨55549, 65536⟩), (⟨1, 1⟩, ⟨375, 1024⟩, ⟨27845, 32768⟩, ⟨55617, 65536⟩)]

theorem cert16_b3_Gp_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → gPoly ((QPair.mkQ 333 500).toRat : ℝ) t ≤ (cert16_b3_Gp.toRat : ℝ) := by
  have hShi : ((QPair.mkQ 333 500).toRat : ℝ) = (333 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  have hGp : (cert16_b3_Gp.toRat : ℝ) = (1211 / 500 : ℝ) := by norm_num [cert16_b3_Gp, QPair.toRat]
  rw [hShi, hGp]
  refine gPoly_le_of_split (by norm_num) (by unfold gPoly shapeQ; norm_num) ?_ ?_
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ 8 * (t - 1 / 2) := by linarith
    have hv : (0 : ℝ) ≤ 8 * (5 / 8 - t) := by linarith
    have hid : (1211 / 500 : ℝ) - gPoly (333 / 500 : ℝ) t =
      (10927 / 666000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (2333 / 666000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (52121 / 5328000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (279151 / 3552000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (9427187 / 170496000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (10927 / 666000 : ℝ) * (8 * (5 / 8 - t)) ^ 4 +
      (2333 / 666000 : ℝ) * (8 * (5 / 8 - t)) ^ 3 * (8 * (t - 1 / 2)) +
      (52121 / 5328000 : ℝ) * (8 * (5 / 8 - t)) ^ 2 * (8 * (t - 1 / 2)) ^ 2 +
      (279151 / 3552000 : ℝ) * (8 * (5 / 8 - t)) * (8 * (t - 1 / 2)) ^ 3 +
      (9427187 / 170496000 : ℝ) * (8 * (t - 1 / 2)) ^ 4 := by positivity
    linarith
  · intro t ht1 ht2
    have hu : (0 : ℝ) ≤ (8 / 3 : ℝ) * (t - 5 / 8) := by linarith
    have hv : (0 : ℝ) ≤ (8 / 3 : ℝ) * (1 - t) := by linarith
    have hid : (1211 / 500 : ℝ) - gPoly (333 / 500 : ℝ) t =
      (9427187 / 170496000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1728707 / 2664000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (284927 / 111000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (143513 / 41625 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (237263 / 166500 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by unfold gPoly shapeQ; ring
    have hnn : (0 : ℝ) ≤ (9427187 / 170496000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 4 +
      (1728707 / 2664000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 3 * ((8 / 3 : ℝ) * (t - 5 / 8)) +
      (284927 / 111000 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) ^ 2 * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 2 +
      (143513 / 41625 : ℝ) * ((8 / 3 : ℝ) * (1 - t)) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 3 +
      (237263 / 166500 : ℝ) * ((8 / 3 : ℝ) * (t - 5 / 8)) ^ 4 := by positivity
    linarith

theorem cert16_b3_hpair4_chk : checkHpair4QP (QPair.mkQ 333 500) (QPair.mkQ 1131 1000) cert16_b3_Gp cert16_b3_ymax cert16_b3_pair1 cert16_b3_non1 = true := by decide
theorem cert16_b3_valid : ∀ j < 15, (cert16_b3_Bp.getD j (QPair.ofNat 0)).valid :=
  fun j _ => bp_valid_of_all cert16_b3_Bp (by decide) j
theorem cert16_b3_dual_chk : checkDualV2QP 16 (cOfBpQP cert16_b3_Bp) = true := by decide
theorem cert16_b3_B0 : (cert16_b3_Bp.getD 0 (QPair.ofNat 0)).toRat ≤ flagB 16 1 :=
  toRat_le_flagB_of_leB (by omega) (cert16_b3_valid 0 (by omega)) (by decide)
theorem cert16_b3_Blast : (cert16_b3_Bp.getD 14 (QPair.ofNat 0)).toRat ≤ flagB 16 15 :=
  toRat_le_flagB_of_leB (by omega) (cert16_b3_valid 14 (by omega)) (by decide)
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_1 : checkL4StepQP 16 1 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 1 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 1 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_2 : checkL4StepQP 16 2 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 2 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 2 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_3 : checkL4StepQP 16 3 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 3 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 3 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_4 : checkL4StepQP 16 4 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 4 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 4 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_5 : checkL4StepQP 16 5 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 5 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 5 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_6 : checkL4StepQP 16 6 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 6 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 6 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_7 : checkL4StepQP 16 7 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 7 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 7 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_8 : checkL4StepQP 16 8 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 8 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 8 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_9 : checkL4StepQP 16 9 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 9 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 9 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_10 : checkL4StepQP 16 10 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 10 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 10 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_11 : checkL4StepQP 16 11 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 11 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 11 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_12 : checkL4StepQP 16 12 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 12 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 12 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_13 : checkL4StepQP 16 13 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 13 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 13 []) = true := by decide
set_option maxHeartbeats 2000000 in
theorem cert16_b3_step_14 : checkL4StepQP 16 14 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD 14 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD 14 []) = true := by decide
theorem cert16_b3_steps : ∀ r : Fin 15, 1 ≤ r.1 → checkL4StepQP 16 r.1 (fun j => cert16_b3_Bp.getD j (QPair.ofNat 0)) (cert16_b3_Bp.getD r.1 (QPair.ofNat 0)) (QPair.mkQ 1131 1000) (cert16_b3_slices.getD r.1 []) = true := by
  intro r hr1; rcases r with ⟨rv, hrv⟩; match rv with
  | 0 => dsimp at hr1; omega
  | 1 => exact cert16_b3_step_1
  | 2 => exact cert16_b3_step_2
  | 3 => exact cert16_b3_step_3
  | 4 => exact cert16_b3_step_4
  | 5 => exact cert16_b3_step_5
  | 6 => exact cert16_b3_step_6
  | 7 => exact cert16_b3_step_7
  | 8 => exact cert16_b3_step_8
  | 9 => exact cert16_b3_step_9
  | 10 => exact cert16_b3_step_10
  | 11 => exact cert16_b3_step_11
  | 12 => exact cert16_b3_step_12
  | 13 => exact cert16_b3_step_13
  | 14 => exact cert16_b3_step_14
  | _ + 15 => omega

theorem cert16_b3_pack (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {i₁ : Fin 16} (hall_max : ∀ j : Fin 16, v j ≤ v i₁)
    (hS_le : ∑ k : Fin 16, shapeW ((v k : ℝ) / (v i₁ : ℝ)) ≤ (333 / 500 : ℝ)) :
    (∏ i : Fin 16, shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (∑ i : Fin 16, (v i : ℝ) ^ 2 / shapeQ ((v i : ℝ) / (v i₁ : ℝ))) *
      (flagKL4 16 cert16_b3_Bp : ℝ) < 1 := by
  have hShi : ((QPair.mkQ 333 500).toRat : ℝ) = (333 / 500 : ℝ) := by norm_num [QPair.toRat, QPair.mkQ]
  exact weighted_flag_bound_l4_of_cert (M4 := QPair.mkQ 1131 1000) (by decide) (by norm_num [QPair.toRat, QPair.mkQ])
    cert16_b3_valid cert16_b3_dual_chk cert16_b3_B0 cert16_b3_Blast cert16_b3_steps hprev hv_pos hprim hce
    (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
    (hpair4_of_S_le_cert (by omega) cert16_b3_hpair4_chk cert16_b3_Gp_all hv_pos hall_max (hShi.symm ▸ hS_le))

/-! #### Unconditional `L₄` Bound, Threshold & Assembler for `k = 17` (`n = 16`, `log B = 582.44`) -/

def effPow16 : ℚ :=
  ((1320 : ℚ) * flagKL4 16 cert16_b0_Bp) ^ 16

def effPow16QP : QPair :=
  QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat 1320) (flagKL4QP 16 cert16_b0_Bp))) 16

theorem effPow16QP_valid : effPow16QP.valid := by
  unfold effPow16QP
  exact QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 1320) (flagKL4QP_valid (n := 16) (by omega) cert16_b0_valid))) 16

theorem toRat_effPow16QP : effPow16QP.toRat = effPow16 := by
  unfold effPow16QP effPow16
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 1320) (flagKL4QP_valid (n := 16) (by omega) cert16_b0_valid)), QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKL4QP (n := 16) (by omega) cert16_b0_valid]; norm_num

theorem effPow16_nonneg : 0 ≤ effPow16 := by
  unfold effPow16
  have hk := le_of_lt (flagKL4_pos_of_check cert16_b0_valid cert16_b0_dual_chk)
  positivity

theorem effPow16_le_b1 : effPow16 ≤ ((2 * (303 / 500 : ℚ)) ^ 16 * (1534 : ℚ) ^ 13 * (31048256 : ℚ)) * (flagKL4 16 cert16_b1_Bp) ^ 16 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 303 250).valid) 16) (QPair.powNat_valid (QPair.ofNat_valid 1534) 13)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 31048256)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 16) (by omega) cert16_b1_valid) 16)
  refine le_of_qpair_le effPow16QP_valid (QPair.reduce_valid hv3) toRat_effPow16QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 16) (by omega) cert16_b1_valid]; norm_num

theorem effPow16_le_b2 : effPow16 ≤ ((2 * (63 / 100 : ℚ)) ^ 16 * (1534 : ℚ) ^ 13 * (31048256 : ℚ)) * (flagKL4 16 cert16_b2_Bp) ^ 16 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 63 50).valid) 16) (QPair.powNat_valid (QPair.ofNat_valid 1534) 13)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 31048256)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 16) (by omega) cert16_b2_valid) 16)
  refine le_of_qpair_le effPow16QP_valid (QPair.reduce_valid hv3) toRat_effPow16QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 16) (by omega) cert16_b2_valid]; norm_num

theorem effPow16_le_b3 : effPow16 ≤ ((2 * (13 / 20 : ℚ)) ^ 16 * (1534 : ℚ) ^ 13 * (31048256 : ℚ)) * (flagKL4 16 cert16_b3_Bp) ^ 16 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 13 10).valid) 16) (QPair.powNat_valid (QPair.ofNat_valid 1534) 13)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 31048256)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKL4QP_valid (n := 16) (by omega) cert16_b3_valid) 16)
  refine le_of_qpair_le effPow16QP_valid (QPair.reduce_valid hv3) toRat_effPow16QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKL4QP (n := 16) (by omega) cert16_b3_valid]; norm_num

theorem effPow16_le_dc : effPow16 ≤ ((2 * (333 / 500 : ℚ)) ^ 16 * (1534 : ℚ) ^ 13 * (31048256 : ℚ)) * (flagKDual 16) ^ 16 := by
  have hv1 := QPair.mul_valid (QPair.powNat_valid (by decide : (QPair.mkQ 333 250).valid) 16) (QPair.powNat_valid (QPair.ofNat_valid 1534) 13)
  have hv2 := QPair.mul_valid (QPair.reduce_valid hv1) (QPair.ofNat_valid 31048256)
  have hv3 := QPair.mul_valid (QPair.reduce_valid hv2) (QPair.powNat_valid (flagKDualQP_valid (n := 16) (by omega)) 16)
  refine le_of_qpair_le effPow16QP_valid (QPair.reduce_valid hv3) toRat_effPow16QP ?_ (by decide)
  rw [QPair.toRat_reduce hv3, QPair.toRat_mul, QPair.toRat_reduce hv2, QPair.toRat_mul,
    QPair.toRat_reduce hv1, QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_powNat, QPair.toRat_powNat,
    QPair.toRat_mkQ, QPair.toRat_ofNat, QPair.toRat_ofNat, toRat_flagKDualQP (n := 16) (by omega)]; norm_num

/-- **UNCONDITIONAL `L₄ + 2D-Voronoi + DualCap` Speed-Product Bound for `k = 17` (`n = 16`):**
`log B = 582.44` (`−3.38` nats over Euclidean `585.83`), proved across all `v : Fin 16 → ℕ`
via the 5-bucket `S`-split using strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem ellipsoid_speed_product_bound_sixteen_l4
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPow16 < 1 := by
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, _hall_mid, hC1⟩ :=
    counterexample_interval_cut (by omega) hv_pos hce
  set S : ℝ := ∑ k : Fin 16, shapeW ((v k : ℝ) / (v i₁ : ℝ))
  by_cases h0 : S ≤ (303 / 500 : ℝ)
  · have hwf := cert16_b0_pack hprev hv_pos hprim hce hall_max h0
    exact ellipsoid_bound_of_fixed_H0 (n := 16) (K := 9) (p₁ := 127) (p₂ := 4) (pm := 1)
      (Cm := 220798552032138245004479671) (Cp := 3871327305132546708101277280948640813810843034618190713463998) (H₀ := 1320)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (flagKL4_pos_of_check cert16_b0_valid cert16_b0_dual_chk)
      hmid_sixteen hpair_sixteen (by norm_num) hv_pos h12 h1n h2n hall_max hC1 hwf
  ·
    by_cases h1 : S ≤ (63 / 100 : ℝ)
    · have hwf := cert16_b1_pack hprev hv_pos hprim hce hall_max h1
      have hS_ge : ((303 / 500 : ℚ) : ℝ) ≤ S := by push_cast; linarith
      have hbd := ellipsoid_bound_of_S_ge (n := 16) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (flagKL4_pos_of_check cert16_b1_valid cert16_b1_dual_chk)
        hmid_k1_sixteen hpair_k1_sixteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
      exact bound_mono_const effPow16_le_b1 hbd
    ·
      by_cases h2 : S ≤ (13 / 20 : ℝ)
      · have hwf := cert16_b2_pack hprev hv_pos hprim hce hall_max h2
        have hS_ge : ((63 / 100 : ℚ) : ℝ) ≤ S := by push_cast; linarith
        have hbd := ellipsoid_bound_of_S_ge (n := 16) (by omega) (by norm_num) (by norm_num) (by norm_num)
          (flagKL4_pos_of_check cert16_b2_valid cert16_b2_dual_chk)
          hmid_k1_sixteen hpair_k1_sixteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
        exact bound_mono_const effPow16_le_b2 hbd
      ·
        by_cases h3 : S ≤ (333 / 500 : ℝ)
        · have hwf := cert16_b3_pack hprev hv_pos hprim hce hall_max h3
          have hS_ge : ((13 / 20 : ℚ) : ℝ) ≤ S := by push_cast; linarith
          have hbd := ellipsoid_bound_of_S_ge (n := 16) (by omega) (by norm_num) (by norm_num) (by norm_num)
            (flagKL4_pos_of_check cert16_b3_valid cert16_b3_dual_chk)
            hmid_k1_sixteen hpair_k1_sixteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
          exact bound_mono_const effPow16_le_b3 hbd
        ·
          have hwf := weighted_flag_bound_dual_v2_six_to_twentyone (n := 16) (by omega) (by omega)
            hprev hv_pos hprim hce (shapeQ_ge1_of_max hv_pos hall_max) (shapeQ_pw_of_max hv_pos hall_max)
          have hS_ge : ((333 / 500 : ℚ) : ℝ) ≤ S := by push_cast; linarith
          have hbd := ellipsoid_bound_of_S_ge (n := 16) (by omega) (by norm_num) (by norm_num) (by norm_num)
            (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone 16 (by omega) (by omega)))
            hmid_k1_sixteen hpair_k1_sixteen hv_pos h12 h1n h2n hall_max hC1 hS_ge hwf
          exact bound_mono_const effPow16_le_dc hbd


theorem flag_l4_threshold_sixteen :
    1 ≤ ((extSieveLcm 16 primesSixteenDual : ℚ) ^ 2) * effPow16 := by
  rw [extSieveLcm_primesSixteenDual]
  exact threshold_of_qpair effPow16QP_valid toRat_effPow16QP (by decide)

theorem posInt_sixteen_l4_of_primeDivs
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesSixteenDual, ∀ v : Fin 16 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / ((16 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 16) (C := effPow16) (by omega) effPow16_nonneg
    primesSixteenDual hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_sixteen_l4 hprev hv_pos hprim hce)
    flag_l4_threshold_sixteen

end UnconditionalL4Instances

end LonelyRunner
