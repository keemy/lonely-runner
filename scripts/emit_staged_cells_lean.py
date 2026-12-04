#!/usr/bin/env python3
"""
Emit /Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCells.lean
from /Users/negative/workspace/lonely-runner/scripts/staged_cells_data.json.

Produces clean, readable, purely kernel-checked (`decide +kernel`, 0 `sorry`,
0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`) Lean 4
definitions and theorems for Wave 3 Phase 3B (`k = 16..21`, `n = 15..20`).
"""

from __future__ import annotations

import argparse
import json
import os
import textwrap
from fractions import Fraction
from typing import Any, Dict, List, Sequence, Tuple

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_JSON = os.path.join(ROOT, "scripts", "staged_cells_data.json")
DEFAULT_LEAN = os.path.join(ROOT, "LonelyRunner", "Sieve", "StagedCells.lean")

NWORD = {
    15: "Fifteen",
    16: "Sixteen",
    17: "Seventeen",
    18: "Eighteen",
    19: "Nineteen",
    20: "Twenty",
}

NLOWER = {
    15: "fifteen",
    16: "sixteen",
    17: "seventeen",
    18: "eighteen",
    19: "nineteen",
    20: "twenty",
}

BASE_PRIMES = {
    15: [2, 3, 5, 7, 11, 13],
    16: [2, 3, 5, 7, 11, 13, 17],
    17: [2, 3, 5, 7, 11, 13, 17],
    18: [2, 3, 5, 7, 11, 13, 17, 19],
    19: [2, 3, 5, 7, 11, 13, 17, 19],
    20: [2, 3, 5, 7, 11, 13, 17, 19],
}

TIERB_BRIDGES = {
    15: ("fifteen", "116331 / 250", 930, 18, "81 / 125"),
    16: ("sixteen", "27669 / 50", 1106, 18, "19 / 25"),
    17: ("seventeen", "130013 / 200", 1300, 18, "13 / 100"),
    18: ("eighteen", "94449 / 125", 1511, 18, "23 / 125"),
}


def fmt_rat(num: Any, den: Any) -> str:
    n = int(num)
    d = int(den)
    if d == 1:
        return f"({n} : ℚ)"
    return f"({n} : ℚ) / {d}"


def fmt_rat_pair(pair: Sequence[Any]) -> str:
    return fmt_rat(pair[0], pair[1])


def fmt_cell_row(c: Dict[str, Any], indent: str = "  ") -> str:
    fs_s = ", ".join(fmt_rat_pair(x) for x in c["Fs"])
    ds_s = ", ".join(fmt_rat_pair(x) for x in c["ds"])
    x_s = fmt_rat_pair(c["X"])
    bp_s = fmt_rat_pair(c["B_prime"])
    cm, ct, cr = c["cert"]
    cert_s = f"⟨{cm}, {ct}, {fmt_rat_pair(cr)}⟩"
    return f"{indent}⟨{c['r']}, {c['m']}, {c['D_cell']}, {x_s}, [{fs_s}], [{ds_s}], {bp_s}, {cert_s}⟩"


def fmt_pd_witness(w: Dict[str, Any], indent: str = "  ") -> str:
    gp = fmt_rat_pair(w["G_p"])
    um, ut, ur = w["u_cert"]
    ucert = f"⟨{um}, {ut}, {fmt_rat_pair(ur)}⟩"
    mpd, kpd, cpd, dpd = w["pd_cert"]
    return f"{indent}⟨{w['j']}, {w['k']}, {w['a']}, {gp}, {ucert}, {mpd}, {kpd}, {cpd}, {dpd}⟩"


def fmt_dmax_witness(w: Dict[str, Any], indent: str = "  ") -> str:
    f_s = fmt_rat_pair(w["F"])
    eta_s = fmt_rat_pair(w["etaSq"])
    um, ut, ur = w["u_cert"]
    ucert = f"⟨{um}, {ut}, {fmt_rat_pair(ur)}⟩"
    return f"{indent}⟨{w['j']}, {w['k']}, {w['a']}, {w['Dmax']}, {f_s}, {eta_s}, {ucert}⟩"


def fmt_lam_list(lam_list: Sequence[Any]) -> str:
    items = [f"({int(r)}, {fmt_rat_pair(pair)})" for r, pair in lam_list]
    return "[" + ", ".join(items) + "]"


def fmt_list_wrapped(items: Sequence[int], per_line: int = 16, indent: str = "  ") -> str:
    if not items:
        return "[]"
    lines = []
    for i in range(0, len(items), per_line):
        chunk = ", ".join(str(x) for x in items[i : i + per_line])
        lines.append(indent + chunk)
    return "[\n" + ",\n".join(lines) + "]"


def p_tag(plist_key: str, primes: Sequence[int]) -> str:
    return f"B{primes[0]}"


def emit_preamble() -> str:
    return textwrap.dedent("""\
    module

    public import Mathlib
    public import LonelyRunner.Sieve.StagedClosure
    public import LonelyRunner.Sieve.TorusRppClosure
    public import LonelyRunner.Sieve.BudgetTablesExt
    public import LonelyRunner.Sieve.FlagGeometry
    public import LonelyRunner.Sieve.RelationRankSchur
    public import LonelyRunner.Sieve.RelationRankTierB
    public import LonelyRunner.Sieve.ForcedPrimePowers
    public import LonelyRunner.Sieve.Bounds20_21
    public import LonelyRunner.Sieve.TightOrbitAssembly
    public import LonelyRunner.Sieve.GcdShiftGen

    @[expose] public section

    /-!
    # Staged Cell-Table Certificates, Extended Schur AM-GM Bounds, PD Closure & Prime Thresholds (`k = 16..21`)

    Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
    (Zenodo `10.5281/zenodo.24662550`), specifically `ProductionNumerics.lean`, `StagedBounds.lean`,
    `RppBound.lean`, and `Master.lean`, extended across `n = 15..20` (`k = 16..21`) using strictly
    `[propext, Classical.choice, Quot.sound]`, zero `sorry`, and zero `native_decide`.

    Generated deterministically from `scripts/staged_cells_data.json` by
    `scripts/emit_staged_cells_lean.py`.

    Contains:
    * **§1 Pure-Kernel `log_bound_of_cert_sub` (`ProductionNumerics.lean` port):** rational and integer
      logarithmic lower-bound certificates via `Real.exp_one_lt_d9` and `Real.add_one_le_exp`, plus
      `speedProd` prime-sieve contradiction helpers.
    * **§2 Fast Structural Prime-List & `BasePDPrimes` Checkers:** `O(L)` strict-sorted `Nodup` and
      bounded odd trial division `isPrimeFast` (400x faster than `Nat.decidablePrime` in kernel).
    * **§3 Cell Tables, `PDWitness`, `heavy_class_closed_PD` & Two-Stage Closure Wrappers:**
      computable `CellRow`, `checkCellRow`, `checkPDWitnessH0Free`, and bridges into
      `Staged.checkCellFinal`, `FlagGeometry.log_prod_le_U_bound_of_projected_covol_amgm`,
      `Staged.heavy_class_closed_PD_speedProd`, `TorusRpp.staged_cells_pb_pd_closure`,
      and `TorusRpp.lonelyRunnerPosInt_of_staged_cells_pb_pd`.
    * **§4 Extended Schur `H(n, r)` Certificates, `rieszDelta` Lower Bounds (`n = 19, 20`) & Tier B Bridges:**
      all 18 extended `schur_H_*` certificates (`n = 15..18, r = 9` and `n = 19, 20, r = 3..9`).
    * **§5 Stage-1 Prime-Free Cell Tables (`unshiftedCells_{15..20}` & `allokCells_{15..20}`):**
      verified by `decide +kernel`.
    * **§6 Stage-2 `PB → PD` Cell Tables (`strictPdCells_{15..20}` & `allokPdCells_{15..20}`):**
      verified by `decide +kernel` for both `baseLcm` and `D_forced`, plus per-stage `H₀`-free T8 trace pools (`checkPool` & `invGKn`).
    * **§7 Tightened Prime Lists, `log_bound_of_cert_sub` Thresholds & `PDWitness` Verification:**
      all tightened Track A & Track B prime lists (`p > n+1` and `p ≥ p_min`) across `k = 16..21`.
    * **§8 Concrete Two-Stage `PB → PD` Endpoints (`pb_pd_closure_*` & `lonelyRunnerPosInt_*`).**
    -/

    namespace LonelyRunner.StagedCells

    open scoped BigOperators Matrix
    open LonelyRunner.Staged
    open LonelyRunner.TorusRpp

    set_option exponentiation.threshold 2048

    /-! ## §1  Pure-Kernel `log_bound_of_cert_sub` & `speedProd` Contradiction Helpers -/

    section LogCertSub

    /-- Pure-kernel rational logarithmic lower bound (`ProductionNumerics.lean` port):
    if `0 < d`, `0 < Nnum`, `0 < Nden`, `B + (k * c : ℚ) / d ≤ m`, and
    `13591409143 ^ m * d ^ k * Nden < Nnum * 5000000000 ^ m * (c + d) ^ k`,
    then `(B : ℝ) < Real.log ((Nnum : ℝ) / (Nden : ℝ))`. -/
    theorem log_rat_gt_of_cert_sub (m k c d Nnum Nden : ℕ) (B : ℚ)
        (hd : 0 < d) (hNnum : 0 < Nnum) (hNden : 0 < Nden)
        (hB : B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ))
        (hpow : 13591409143 ^ m * d ^ k * Nden < Nnum * 5000000000 ^ m * (c + d) ^ k) :
        (B : ℝ) < Real.log ((Nnum : ℝ) / (Nden : ℝ)) := by
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hNnumR : (0 : ℝ) < (Nnum : ℝ) := Nat.cast_pos.mpr hNnum
      have hNdenR : (0 : ℝ) < (Nden : ℝ) := Nat.cast_pos.mpr hNden
      have hcdR : (0 : ℝ) < (c : ℝ) + (d : ℝ) := by positivity
      have he_lt : Real.exp 1 < (13591409143 : ℝ) / 5000000000 := by
        have hd9 := Real.exp_one_lt_d9
        linarith
      have hm_le : Real.exp (m : ℝ) ≤ ((13591409143 : ℝ) / 5000000000) ^ m := by
        calc
          Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_natCast_mul, mul_one]
          _ ≤ ((13591409143 : ℝ) / 5000000000) ^ m :=
            pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le m
      have h1c_le : ((c : ℝ) + (d : ℝ)) / (d : ℝ) ≤ Real.exp ((c : ℝ) / (d : ℝ)) := by
        have hadd := Real.add_one_le_exp ((c : ℝ) / (d : ℝ))
        have heq : (c : ℝ) / (d : ℝ) + 1 = ((c : ℝ) + (d : ℝ)) / (d : ℝ) := by
          field_simp [hdR.ne']
        linarith
      have hcdk_le :
          ((c : ℝ) + (d : ℝ)) ^ k ≤ (d : ℝ) ^ k * Real.exp ((k : ℝ) * ((c : ℝ) / (d : ℝ))) := by
        have hpow_le : (((c : ℝ) + (d : ℝ)) / (d : ℝ)) ^ k ≤ (Real.exp ((c : ℝ) / (d : ℝ))) ^ k :=
          pow_le_pow_left₀ (div_nonneg hcdR.le hdR.le) h1c_le k
        rw [div_pow, ← Real.exp_natCast_mul, div_le_iff₀ (pow_pos hdR k), mul_comm] at hpow_le
        exact hpow_le
      have hBR : (B : ℝ) + (k : ℝ) * ((c : ℝ) / (d : ℝ)) ≤ (m : ℝ) := by
        have hq := Rat.cast_le (K := ℝ).mpr hB
        push_cast at hq
        rw [← mul_div_assoc]
        exact hq
      have hpowR : (13591409143 : ℝ) ^ m * (d : ℝ) ^ k * (Nden : ℝ) <
          (Nnum : ℝ) * (5000000000 : ℝ) ^ m * ((c : ℝ) + (d : ℝ)) ^ k := by
        exact_mod_cast hpow
      have h5_pos : (0 : ℝ) < (5000000000 : ℝ) ^ m := by positivity
      have hchain :
          Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k * (Nden : ℝ) <
            (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by
        have hstep1 :
            Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k ≤
              (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m := by
          calc
            Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k
                ≤ Real.exp (B : ℝ) * ((d : ℝ) ^ k * Real.exp ((k : ℝ) * ((c : ℝ) / (d : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hcdk_le (Real.exp_pos _).le
            _ = (d : ℝ) ^ k * Real.exp ((B : ℝ) + (k : ℝ) * ((c : ℝ) / (d : ℝ))) := by
                  rw [Real.exp_add]; ring
            _ ≤ (d : ℝ) ^ k * Real.exp (m : ℝ) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBR) (pow_nonneg hdR.le k)
            _ ≤ (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m :=
                  mul_le_mul_of_nonneg_left hm_le (pow_nonneg hdR.le k)
        have hstep2 :
            (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m * (Nden : ℝ) <
              (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by
          calc
            (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m * (Nden : ℝ)
                = ((13591409143 : ℝ) ^ m * (d : ℝ) ^ k * (Nden : ℝ)) / (5000000000 : ℝ) ^ m := by
                    rw [div_pow]; ring
            _ < ((Nnum : ℝ) * (5000000000 : ℝ) ^ m * ((c : ℝ) + (d : ℝ)) ^ k) /
                  (5000000000 : ℝ) ^ m :=
                div_lt_div_of_pos_right hpowR h5_pos
            _ = (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by
                field_simp [h5_pos.ne']
        have hstep1' := mul_le_mul_of_nonneg_right hstep1 hNdenR.le
        exact lt_of_le_of_lt hstep1' hstep2
      have hexp_lt : Real.exp (B : ℝ) < (Nnum : ℝ) / (Nden : ℝ) := by
        have hpos_ck : (0 : ℝ) < ((c : ℝ) + (d : ℝ)) ^ k := pow_pos hcdR k
        rw [lt_div_iff₀ hNdenR]
        nlinarith
      exact (Real.lt_log_iff_exp_lt (div_pos hNnumR hNdenR)).mpr hexp_lt

    /-- Rational-valued variant of `log_rat_gt_of_cert_sub`. -/
    theorem log_rat_gt_of_cert_sub_rat (m k c d : ℕ) (B Nq : ℚ)
        (hd : 0 < d) (hNq : 0 < Nq)
        (hB : B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ))
        (hpow :
          (13591409143 : ℚ) ^ m * (d : ℚ) ^ k <
            Nq * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k) :
        (B : ℝ) < Real.log (Nq : ℝ) := by
      have hNnum : 0 < Nq.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hNq).ne'
      have hNnum_eq : (Nq.num.natAbs : ℤ) = Nq.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hNq).le
      have hNq_q : ((Nq.num.natAbs : ℚ) / (Nq.den : ℚ)) = Nq := by
        have hnum : (Nq.num.natAbs : ℚ) = (Nq.num : ℚ) := by
          have : ((Nq.num.natAbs : ℤ) : ℚ) = (Nq.num : ℚ) := by exact_mod_cast hNnum_eq
          simpa using this
        rw [hnum, Rat.num_div_den]
      have hNq_eq : ((Nq.num.natAbs : ℝ) / (Nq.den : ℝ)) = (Nq : ℝ) := by
        have hq : (((Nq.num.natAbs : ℚ) / (Nq.den : ℚ) : ℚ) : ℝ) = (Nq : ℝ) := by
          exact_mod_cast hNq_q
        simpa using hq
      rw [← hNq_eq]
      refine log_rat_gt_of_cert_sub m k c d Nq.num.natAbs Nq.den B hd hNnum Nq.den_pos hB ?_
      have hpowQ : ((13591409143 ^ m * d ^ k * Nq.den : ℕ) : ℚ) <
          ((Nq.num.natAbs * 5000000000 ^ m * (c + d) ^ k : ℕ) : ℚ) := by
        have hden_pos : (0 : ℚ) < (Nq.den : ℚ) := Nat.cast_pos.mpr Nq.den_pos
        have hmul := mul_lt_mul_of_pos_right hpow hden_pos
        have hnd : Nq * (Nq.den : ℚ) = (Nq.num.natAbs : ℚ) := by
          calc
            Nq * (Nq.den : ℚ) = ((Nq.num : ℚ) / (Nq.den : ℚ)) * (Nq.den : ℚ) := by
              conv_lhs => left; rw [← Rat.num_div_den Nq]
            _ = (Nq.num : ℚ) := div_mul_cancel₀ _ hden_pos.ne'
            _ = (Nq.num.natAbs : ℚ) := by
              have : ((Nq.num.natAbs : ℤ) : ℚ) = (Nq.num : ℚ) := by exact_mod_cast hNnum_eq
              simpa using this.symm
        have hrhs : Nq * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k * (Nq.den : ℚ) =
            (Nq.num.natAbs : ℚ) * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k := by
          calc
            Nq * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k * (Nq.den : ℚ)
                = (Nq * (Nq.den : ℚ)) * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k := by ring
            _ = (Nq.num.natAbs : ℚ) * (5000000000 : ℚ) ^ m * ((c + d : ℕ) : ℚ) ^ k := by rw [hnd]
        rw [hrhs] at hmul
        push_cast at hmul ⊢
        exact hmul
      exact_mod_cast hpowQ

    /-- **Pure-Kernel `log_bound_of_cert_sub` (`ProductionNumerics.lean` port):**
    If `0 < d`, `0 < N`, `B + (k * c : ℚ) / d ≤ m`, and
    `13591409143 ^ m * d ^ k < N * 5000000000 ^ m * (c + d) ^ k`,
    then `(B : ℝ) < Real.log (N : ℝ)`. -/
    theorem log_bound_of_cert_sub (m k c d N : ℕ) (B : ℚ)
        (hd : 0 < d) (hN : 0 < N)
        (hB : B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ))
        (hpow : 13591409143 ^ m * d ^ k < N * 5000000000 ^ m * (c + d) ^ k) :
        (B : ℝ) < Real.log (N : ℝ) := by
      have h := log_rat_gt_of_cert_sub m k c d N 1 B hd hN one_pos hB (by simpa using hpow)
      simpa using h

    /-- `Finset`-product lower bound from `log_bound_of_cert_sub`. -/
    theorem log_mul_prod_gt_of_cert_sub {D N : ℕ} {P : Finset ℕ} {B : ℚ}
        (m k c d : ℕ) (hN_eq : D * ∏ q ∈ P, q = N)
        (hd : 0 < d) (hN : 0 < N)
        (hB : B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ))
        (hpow : 13591409143 ^ m * d ^ k < N * 5000000000 ^ m * (c + d) ^ k) :
        (B : ℝ) < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) := by
      rw [hN_eq]
      exact log_bound_of_cert_sub m k c d N B hd hN hB hpow

    /-- Prime-sieve contradiction helper combining `(D * ∏ q ∈ P, q) ∣ speedProd v`,
    `Real.log (speedProd v : ℝ) < B`, and `log_bound_of_cert_sub`. -/
    theorem speedProd_contradiction_of_cert_sub {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
        {D N : ℕ} {P : Finset ℕ} {B : ℚ} (m k c d : ℕ)
        (hD : 0 < D) (hP : ∀ q ∈ P, q.Prime) (hdvd : (D * ∏ q ∈ P, q) ∣ speedProd v)
        (hlog : Real.log (speedProd v : ℝ) < (B : ℝ))
        (hN_eq : D * ∏ q ∈ P, q = N) (hd : 0 < d) (hN : 0 < N)
        (hB : B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ))
        (hpow : 13591409143 ^ m * d ^ k < N * 5000000000 ^ m * (c + d) ^ k) :
        False := by
      have hprod_pos : 0 < D * ∏ q ∈ P, q :=
        Nat.mul_pos hD (Finset.prod_pos fun q hq => (hP q hq).pos)
      have hsp_pos : 0 < speedProd v := by
        rw [speedProd_eq_prod]
        exact Finset.prod_pos fun i _ => hv i
      have hle : D * ∏ q ∈ P, q ≤ speedProd v := Nat.le_of_dvd hsp_pos hdvd
      have hlog_le : Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (by exact_mod_cast hle)
      have hgt := log_mul_prod_gt_of_cert_sub m k c d hN_eq hd hN hB hpow
      linarith

    end LogCertSub

    /-! ## §2  Fast Structural Prime-List & `BasePDPrimes` Checkers -/

    section FastPrimeCheck

    /-- `O(L)` strict-increasing check for `List ℕ` (`Nodup` without quadratic `decide`). -/
    def isStrictSorted : List ℕ → Bool
      | [] => true
      | [_] => true
      | a :: b :: t => decide (a < b) && isStrictSorted (b :: t)

    theorem isStrictSorted_head_lt {a : ℕ} {t : List ℕ}
        (h : isStrictSorted (a :: t) = true) : ∀ x ∈ t, a < x := by
      induction t generalizing a with
      | nil => intro x hx; simp at hx
      | cons b t ih =>
        simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact h.1
        · exact lt_trans h.1 (ih h.2 x hxt)

    theorem isStrictSorted_nodup {xs : List ℕ} (h : isStrictSorted xs = true) : xs.Nodup := by
      induction xs with
      | nil => exact List.nodup_nil
      | cons a t ih =>
        refine List.nodup_cons.mpr ⟨fun ha => ?_, ih ?_⟩
        · exact Nat.lt_irrefl a (isStrictSorted_head_lt h a ha)
        · cases t with
          | nil => rfl
          | cons b t' =>
            simp only [isStrictSorted, Bool.and_eq_true] at h
            exact h.2

    /-- Structural bounded odd trial division for fast pure-kernel primality verification. -/
    def primeOddLoop (q d fuel : ℕ) : Bool :=
      match fuel with
      | 0 => false
      | fuel + 1 =>
        if q < d * d then true
        else if q % d == 0 then false
        else primeOddLoop q (d + 2) fuel

    /-- Fast structural primality check in `ℕ`. -/
    def isPrimeFast (q : ℕ) : Bool :=
      if q = 2 then true
      else if q < 2 ∨ q % 2 = 0 then false
      else primeOddLoop q 3 q

    theorem primeOddLoop_sound {q d fuel : ℕ} (hq : 3 ≤ q) (hodd : q % 2 ≠ 0) (hd_odd : d % 2 = 1)
        (hinv : ∀ m, 2 ≤ m → m < d → ¬ m ∣ q)
        (h : primeOddLoop q d fuel = true) : Nat.Prime q := by
      induction fuel generalizing d with
      | zero => simp [primeOddLoop] at h
      | succ fuel ih =>
        unfold primeOddLoop at h
        split_ifs at h with hlt hdiv
        · rw [Nat.prime_def_lt']
          refine ⟨by omega, fun m hm2 hmq => ?_⟩
          by_contra hdvd
          obtain ⟨k, hqk⟩ := hdvd
          have hk2 : 2 ≤ k := by nlinarith
          by_cases hmd : m < d
          · exact hinv m hm2 hmd ⟨k, hqk⟩
          · by_cases hkd : k < d
            · exact hinv k hk2 hkd ⟨m, by rw [hqk, mul_comm]⟩
            · have hm_ge : d ≤ m := Nat.le_of_not_lt hmd
              have hk_ge : d ≤ k := Nat.le_of_not_lt hkd
              have hsq : d * d ≤ m * k := Nat.mul_le_mul hm_ge hk_ge
              omega
        · refine ih (by omega) ?_ h
          intro m hm2 hm_lt hdvd
          by_cases hmd : m < d
          · exact hinv m hm2 hmd hdvd
          · have hmod : q % d ≠ 0 := by simpa [beq_iff_eq] using hdiv
            have hd_ndvd : ¬ d ∣ q := fun hd' => hmod (Nat.mod_eq_zero_of_dvd hd')
            have hd1_ndvd : ¬ (d + 1) ∣ q := by
              intro h2
              have htwo : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
              exact hodd (Nat.mod_eq_zero_of_dvd (htwo.trans h2))
            have hm_cases : m = d ∨ m = d + 1 := by omega
            rcases hm_cases with rfl | rfl
            · exact hd_ndvd hdvd
            · exact hd1_ndvd hdvd

    theorem isPrimeFast_sound {q : ℕ} (h : isPrimeFast q = true) : Nat.Prime q := by
      unfold isPrimeFast at h
      split_ifs at h with h2 hbad
      · subst h2; exact Nat.prime_two
      · have hge3 : 3 ≤ q := by omega
        have hmod2 : q % 2 ≠ 0 := by omega
        exact primeOddLoop_sound hge3 hmod2 (by decide) (fun m hm2 hm3 => by
          have hm_eq : m = 2 := by omega
          subst hm_eq
          exact Nat.dvd_iff_mod_eq_zero.not.mpr hmod2) h

    /-- Fast pure-kernel check for a prime-list threshold certificate `(D, B, primes, m, k, c, d, N)`. -/
    def checkPrimeCert (D : ℕ) (B : ℚ) (primes : List ℕ) (m k c d N : ℕ) : Bool :=
      decide (0 < D ∧ 0 < d ∧ 0 < N) &&
      isStrictSorted primes &&
      primes.all (fun q => isPrimeFast q && decide (¬ q ∣ D)) &&
      decide (D * primes.prod = N) &&
      decide (B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ)) &&
      decide (13591409143 ^ m * d ^ k < N * 5000000000 ^ m * (c + d) ^ k)

    theorem checkPrimeCert_sound (D : ℕ) (B : ℚ) (primes : List ℕ) (m k c d N : ℕ)
        (h : checkPrimeCert D B primes m k c d N = true) :
        primes.Nodup ∧
        (∀ q ∈ primes.toFinset, Nat.Prime q ∧ ¬ q ∣ D) ∧
        D * ∏ q ∈ primes.toFinset, q = N ∧
        (B : ℝ) < Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) := by
      unfold checkPrimeCert at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨_, hd, hN⟩, hsort⟩, hall⟩, hprod⟩, hB⟩, hpow⟩
      rw [List.all_eq_true] at hall
      have hnodup : primes.Nodup := isStrictSorted_nodup hsort
      have hP : ∀ q ∈ primes.toFinset, Nat.Prime q ∧ ¬ q ∣ D := by
        intro q hq
        have hmem : q ∈ primes := List.mem_toFinset.mp hq
        have hq' := hall q hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
        exact ⟨isPrimeFast_sound hq'.1, hq'.2⟩
      have hfinprod : (∏ q ∈ primes.toFinset, q) = primes.prod := by
        simpa using List.prod_toFinset id hnodup
      have hNeq : D * ∏ q ∈ primes.toFinset, q = N := by rw [hfinprod]; exact hprod
      refine ⟨hnodup, hP, hNeq, ?_⟩
      exact log_mul_prod_gt_of_cert_sub m k c d hNeq hd hN hB hpow

    /-- Pure-kernel check that `basePrimes ++ tailPrimes` is strictly sorted, every `q ∈ basePrimes`
    is prime dividing `D`, and the full squarefree product equals `Nsqf`. -/
    def checkBasePDPrimes (D : ℕ) (basePrimes tailPrimes : List ℕ) (Nsqf : ℕ) : Bool :=
      isStrictSorted (basePrimes ++ tailPrimes) &&
      basePrimes.all (fun q => isPrimeFast q && decide (q ∣ D)) &&
      decide ((basePrimes ++ tailPrimes).prod = Nsqf)

    theorem checkBasePDPrimes_sound {n : ℕ} {v : Fin n → ℕ}
        {D : ℕ} {B : ℚ} {basePrimes tailPrimes : List ℕ} {m k c d N Nsqf : ℕ}
        (hp : checkPrimeCert D B tailPrimes m k c d N = true)
        (hb : checkBasePDPrimes D basePrimes tailPrimes Nsqf = true)
        (hD : D ∣ speedProd v)
        (htail : ∀ q ∈ tailPrimes.toFinset, q ∣ speedProd v) :
        (∀ q ∈ (basePrimes ++ tailPrimes).toFinset, q.Prime ∧ q ∣ speedProd v) ∧
        (∏ q ∈ (basePrimes ++ tailPrimes).toFinset, q) = Nsqf := by
      unfold checkBasePDPrimes at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with ⟨⟨hsort, hall_b⟩, hprod⟩
      rw [List.all_eq_true] at hall_b
      have hnodup := isStrictSorted_nodup hsort
      have hP_tail := (checkPrimeCert_sound D B tailPrimes m k c d N hp).2.1
      refine ⟨fun q hq => ?_, ?_⟩
      · have hmem : q ∈ basePrimes ++ tailPrimes := List.mem_toFinset.mp hq
        rcases List.mem_append.mp hmem with hb_mem | ht_mem
        · have hqb := hall_b q hb_mem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hqb
          exact ⟨isPrimeFast_sound hqb.1, hqb.2.trans hD⟩
        · have hqt := List.mem_toFinset.mpr ht_mem
          exact ⟨(hP_tail q hqt).1, htail q hqt⟩
      · have hfp : (∏ q ∈ (basePrimes ++ tailPrimes).toFinset, q) = (basePrimes ++ tailPrimes).prod := by
          simpa using List.prod_toFinset id hnodup
        rw [hfp]
        exact hprod

    end FastPrimeCheck

    /-! ## §3  Cell Tables, `PDWitness`, `heavy_class_closed_PD` & Two-Stage Closure Wrappers -/

    section CellAndPDInfra

    /-- Compact staged cell row matching `Staged.checkCellFinal` and cell-coupled rank-`r` bounds. -/
    structure CellRow where
      r : ℕ
      m : ℕ
      Dcell : ℕ
      X : ℚ
      Fs : List ℚ
      ds : List ℚ
      B' : ℚ
      cert : RatLogCert
      deriving DecidableEq, Repr

    /-- Index `List ℚ` as `Fin m → ℚ`. -/
    def listToFin (m : ℕ) (xs : List ℚ) : Fin m → ℚ :=
      fun i => xs.getD i.1 0

    /-- Computable row checker wrapping `Staged.checkCellFinal`. -/
    def checkCellRow (n : ℕ) (B : ℚ) (row : CellRow) : Bool :=
      decide (row.Fs.length = row.m ∧ row.ds.length = row.m) &&
      Staged.checkCellFinal n row.r row.m row.X
        (listToFin row.m row.Fs) (listToFin row.m row.ds) row.B' B row.cert

    theorem checkCellRow_iff (n : ℕ) (B : ℚ) (row : CellRow) :
        checkCellRow n B row = true ↔
          row.Fs.length = row.m ∧ row.ds.length = row.m ∧
          Staged.checkCellFinal n row.r row.m row.X
            (listToFin row.m row.Fs) (listToFin row.m row.ds) row.B' B row.cert = true := by
      unfold checkCellRow
      simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

    theorem forall_checkCellFinal_of_all {n : ℕ} {B : ℚ} {rows : List CellRow}
        (h : rows.all (checkCellRow n B) = true) :
        ∀ c ∈ rows,
          Staged.checkCellFinal n c.r c.m c.X
            (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' B c.cert = true := by
      rw [List.all_eq_true] at h
      intro c hc
      exact ((checkCellRow_iff n B c).mp (h c hc)).2.2

    /-- Split helper keeping individual `decide +kernel` cell-list checks fast. -/
    theorem list_all_of_split {α : Type*} (k : ℕ) (xs : List α) (p : α → Bool)
        (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) :
        xs.all p = true := by
      rw [← List.take_append_drop k xs, List.all_append, Bool.and_eq_true]
      exact ⟨h1, h2⟩

    /-- Computable product of a list of rationals. -/
    def listProd : List ℚ → ℚ := fun xs => xs.foldl (· * ·) 1

    private theorem list_foldl_mul (acc : ℚ) (xs : List ℚ) :
        xs.foldl (· * ·) acc = acc * xs.prod := by
      induction xs generalizing acc with
      | nil => simp
      | cons x xs ih => simp [List.foldl_cons, List.prod_cons, ih, mul_assoc]

    theorem listProd_eq_fin_prod (m : ℕ) (xs : List ℚ) (hlen : xs.length = m) :
        listProd xs = ∏ i : Fin m, listToFin m xs i := by
      have hprod : ∀ (k : ℕ) (ys : List ℚ), ys.length = k → ys.prod = ∏ i : Fin k, listToFin k ys i := by
        intro k ys hk
        induction ys generalizing k with
        | nil =>
          simp only [List.length_nil] at hk
          subst hk
          simp
        | cons y ys ih =>
          simp only [List.length_cons] at hk
          subst hk
          rw [List.prod_cons, Fin.prod_univ_succ]
          exact congrArg (y * ·) (ih ys.length rfl)
      rw [listProd, list_foldl_mul, one_mul]
      exact hprod m xs hlen

    /-- Verify `Dcell`, `ds` length, and `(Dcell / ∏ ds) ≤ lam` against a per-rank table `lamList`. -/
    def checkCellLambdaRow (lamList : List (ℕ × ℚ)) (row : CellRow) : Bool :=
      decide ((row.r = 0 → row.Dcell = 1) ∧ 0 < row.Dcell ∧ row.ds.length = row.m) &&
      lamList.any (fun p => decide (p.1 = row.r ∧ (row.Dcell : ℚ) / listProd row.ds ≤ p.2))

    /-- Batch verifier for `checkCellLambdaRow`. -/
    def checkCellLambda (lamList : List (ℕ × ℚ)) (rows : List CellRow) : Bool :=
      rows.all (checkCellLambdaRow lamList)

    theorem mem_lamList_of_checkCellLambda {lamList : List (ℕ × ℚ)} {rows : List CellRow}
        (hchk : checkCellLambda lamList rows = true) {row : CellRow} (hrow : row ∈ rows) :
        (row.r = 0 → row.Dcell = 1) ∧ 0 < row.Dcell ∧ row.ds.length = row.m ∧
          ∃ lam : ℚ, (row.r, lam) ∈ lamList ∧
            (row.Dcell : ℚ) / (∏ i : Fin row.m, listToFin row.m row.ds i) ≤ lam := by
      unfold checkCellLambda at hchk
      rw [List.all_eq_true] at hchk
      have hr := hchk row hrow
      unfold checkCellLambdaRow at hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hr
      rcases hr with ⟨⟨hzero, hpos, hlen⟩, ⟨p, hp_mem, hp_dec⟩⟩
      rcases hp_dec with ⟨hpr, hle⟩
      refine ⟨hzero, hpos, hlen, p.2, ?_, ?_⟩
      · have hp_eq : p = (row.r, p.2) := Prod.ext hpr rfl
        rwa [← hp_eq]
      · rwa [← listProd_eq_fin_prod row.m row.ds hlen]

    theorem checkPool_of_checkCellRow_all {n : ℕ} {B : ℚ} {rows : List CellRow}
        (h : rows.all (checkCellRow n B) = true) {row : CellRow} (hrow : row ∈ rows) :
        Staged.checkPool (listToFin row.m row.Fs) (listToFin row.m row.ds) = true := by
      have hfin := forall_checkCellFinal_of_all h row hrow
      unfold Staged.checkCellFinal at hfin
      simp only [Bool.and_eq_true] at hfin
      exact hfin.1.1

    /-- Valid KZ-reduced rank-`m` projected flag plus integer relation complement `h : Fin r → (Fin n → ℤ)`
    satisfying Gram-determinant bound `det(H Hᵀ) ≤ Dcell`. -/
    def HasValidCellFlag {n r m : ℕ} (_hmr : m + r = n - 1)
        (v : Fin n → ℕ) (k₀ : Fin n)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        (Fs : Fin m → ℚ) (h : Fin r → (Fin n → ℤ)) (Dcell : ℕ) : Prop :=
      |(FlagGeometry.borderedBasis (fun i => (v i : ℝ)) (fun i s => (z i s : ℝ))).det| = 1 ∧
      (∀ ⦃i l : Fin (n - 1)⦄, i < l →
        WeightedRounding.wInner
          (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
          (bStar i) (bStar l) = 0) ∧
      (∀ l : Fin (n - 1),
        WeightedRounding.wProjOff
            (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
          Submodule.span ℝ ((fun i =>
            WeightedRounding.wProjOff
              (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
              (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l})) ∧
      (∀ (i : Fin m) (hi : i.val + 1 < m),
        3 * WeightedRounding.wNormSq
            (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (bStar ⟨i.1, by omega⟩) ≤
          4 * WeightedRounding.wNormSq
            (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (bStar ⟨i.1 + 1, by omega⟩)) ∧
      (∀ i : Fin m,
        (Fs i : ℝ) ≤ ∑ s ∈ Finset.Iic i,
          WeightedRounding.wNormSq
            (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (bStar ⟨s.1, by omega⟩)) ∧
      LinearIndependent ℝ (fun a : Fin r => fun s : Fin n => (h a s : ℝ)) ∧
      (∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0) ∧
      (∀ (a : Fin r) (l : Fin m), ∑ s : Fin n, h a s * z ⟨l.1, by omega⟩ s = 0) ∧
      0 < Dcell ∧
      (r = 0 → Dcell = 1) ∧
      ((Matrix.of fun a s => (h a s : ℝ)) *
        (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (Dcell : ℝ)

    /-- Cell-coupled row checker wrapping `GcdShiftGen.checkDmaxWitnessCellSharp`. -/
    def checkDmaxWitnessCellRow (n : ℕ) (tab : List ℕ) (Mn B_tgt : ℚ)
        (lamList : List (ℕ × ℚ)) (w : GcdShiftGen.DmaxWitness) : Bool :=
      decide (n - w.k < tab.length ∧ w.Dmax = tab.getD (n - w.k) 1 ∧
        w.F = flagFdelta n w.j w.a ∧ w.etaSq = 1) &&
      GcdShiftGen.checkDmaxWitnessCellSharp n w.j w.k w.Dmax Mn w.F w.etaSq B_tgt lamList w.uCert

    /-- Cell-coupled wrapper around `GcdShiftGen.heavy_class_closed_Dmax_of_cell_table`. -/
    theorem heavy_class_closed_Dmax_of_cell_row {n : ℕ} (hn6 : 6 ≤ n) (hn20 : n ≤ 20)
        (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
        (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        {row : CellRow} (hmr : row.m + row.r = n - 1)
        (hpool : Staged.checkPool (listToFin row.m row.Fs) (listToFin row.m row.ds) = true)
        (h : Fin row.r → (Fin n → ℤ))
        (hcell : HasValidCellFlag hmr v k₀ z bStar (listToFin row.m row.Fs) h row.Dcell)
        {Mn B_tgt : ℚ} {lamList : List (ℕ × ℚ)} {cells : List CellRow}
        (hrow : row ∈ cells)
        (hlam_ok : checkCellLambda lamList cells = true)
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
        {w : GcdShiftGen.DmaxWitness}
        (hw : checkDmaxWitnessCellRow n (GcdShiftGen.dmaxTable n) Mn B_tgt lamList w = true)
        (C : Finset (Fin n)) (hk_eq : C.card = w.k)
        (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
        (hprior : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
        (t_sub : Fin w.j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
        (hsum_sub : ∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ))
        (hprod_sub : (2 : ℝ) ^ (-(w.j : ℤ)) *
            Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
          ∏ i : Fin w.j, t_sub i) :
        False := by
      rcases hcell with ⟨hdet, horth, hgs, ht_kz, hsat, hh_li, hh_v, hh_z, hD_pos, hD_zero, hD_le⟩
      rcases mem_lamList_of_checkCellLambda hlam_ok hrow with ⟨_, _, _, lam, hlam_mem, hlam_le⟩
      unfold checkDmaxWitnessCellRow at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      rcases hw with ⟨⟨he, hDmax, hF, heta⟩, hw'⟩
      rw [hDmax, hF, heta] at hw'
      exact GcdShiftGen.heavy_class_closed_Dmax_of_cell_table hprev v hv hprim hce k₀ hmax z hdet
        bStar horth hgs hmr ht_kz (listToFin row.m row.Fs) (listToFin row.m row.ds) hpool hsat
        h hh_li hh_v hh_z hD_pos hD_zero hD_le
        (GcdShiftGen.checkDmaxTable_of_mem_Icc hn6 hn20) he hlam_mem hlam_le hMn_bound hw'
        C hk_eq d_div hd hdiv hprior t_sub ht_sub hsum_sub (by simpa using hprod_sub)

    /-- Witness for `Staged.heavy_class_closed_PD` on failing class `(j, k)` with shift `a`. -/
    structure PDWitness where
      j : ℕ
      k : ℕ
      a : ℕ
      Gp : ℚ
      uCert : RatLogCert
      mPd : ℕ
      kPd : ℕ
      cPd : ℕ
      dPd : ℕ
      deriving DecidableEq, Repr

    /-- Exact rational `H₀`-free `W`-cancelled verifier for `PDWitness`:
    checks `G_p^2 * th2 < 1`, `U_bound ≤ B₀` via `RatLogCert` against
    `prefPowN = invGammaKnPowN / (2^(n-1) * (n-k)^n)` (discharged directly from
    `FlagGeometry.log_prod_le_U_bound_of_projected_covol_amgm`), and
    `B₀ < log(N_sqf) + (k - 1) * log G_p` via `E_HI` rational power certificate. -/
    def checkPDWitnessH0Free (n : ℕ) (B0 invGammaKnPowN : ℚ) (Nsqf : ℕ) (w : PDWitness) : Bool :=
      let Fj := flagFdelta n w.j w.a
      let th2 := (2 : ℚ) ^ w.j * (Fj / (w.j : ℚ)) ^ w.j
      let gp2th2 := w.Gp ^ 2 * th2
      let inner := ((n - w.k : ℕ) : ℚ) * gp2th2 / ((w.k : ℚ) * (1 - gp2th2))
      let prefPowN := invGammaKnPowN / ((2 : ℚ) ^ (n - 1) * ((n - w.k : ℕ) : ℚ) ^ n)
      let Xu := prefPowN * inner ^ w.k
      decide (0 < w.Gp ∧ 0 < invGammaKnPowN ∧ 0 < Fj ∧ 1 ≤ w.j ∧ 2 ≤ w.k ∧ w.k < n ∧
        gp2th2 < 1 ∧ 0 < inner ∧ 0 < Nsqf ∧ 0 < w.dPd ∧
        B0 + ((w.kPd * w.cPd : ℕ) : ℚ) / (w.dPd : ℚ) ≤ (w.mPd : ℚ) ∧
        (13591409143 : ℚ) ^ w.mPd * (w.dPd : ℚ) ^ w.kPd <
          (Nsqf : ℚ) * w.Gp ^ (w.k - 1) * (5000000000 : ℚ) ^ w.mPd *
            ((w.cPd + w.dPd : ℕ) : ℚ) ^ w.kPd) &&
      checkRatLogCert 1 Xu B0 w.uCert

    private theorem flagK_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (Staged.flagK n : ℝ) := by
      have hKn := Staged.flagK_eq_prod_flagC_mul_flagTau (n := n) (m := n - 1) (r := 0) hn (by omega)
      have hτ : Staged.flagTau n 0 = 1 := by
        unfold Staged.flagTau
        have he : Finset.Icc (n - 0) (n - 1) = ∅ := by
          ext x; simp only [Finset.mem_Icc, Nat.sub_zero, Finset.notMem_empty, iff_false]; omega
        rw [he, Finset.prod_empty]
      rw [hτ, mul_one] at hKn
      have hKnR : (Staged.flagK n : ℝ) = ∏ j : Fin (n - 1), (Staged.flagC n (j.val + 1) : ℝ) := by
        exact_mod_cast hKn
      rw [hKnR]
      exact Finset.prod_pos fun j _ => Staged.flagC_pos (Nat.succ_pos _) (by omega)

    private theorem gammaFromPool_pos_of_checkPool {n : ℕ} (hn : 1 ≤ n)
        {Fs ds : Fin (n - 1) → ℚ} (hpool : Staged.checkPool Fs ds = true) :
        (0 : ℝ) < (Staged.gammaFromPool n (n - 1) ds : ℝ) := by
      rcases (Staged.checkPool_iff Fs ds).mp hpool with ⟨hds_pos, _, _⟩
      unfold Staged.gammaFromPool
      push_cast
      refine Finset.prod_pos fun j _ => div_pos (hds_pos j) (Staged.flagC_pos (Nat.succ_pos _) (by omega))

    theorem checkPDWitnessH0Free_sound {n : ℕ} {B0 invGammaKnPowN gammaPrev : ℚ}
        {Nsqf : ℕ} {w : PDWitness}
        (hγ : 0 < (gammaPrev : ℝ))
        (hinv : (invGammaKnPowN : ℝ) = (1 / ((gammaPrev : ℝ) * (Staged.flagK n : ℝ))) ^ n)
        (hw : checkPDWitnessH0Free n B0 invGammaKnPowN Nsqf w = true) :
        let K_n : ℝ := (Staged.flagK n : ℝ)
        let pref : ℝ := 4 * (n : ℝ) ^ 2 /
          ((gammaPrev : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) - (w.k : ℝ)))
        let th2 : ℝ := (2 : ℝ) ^ w.j * ((flagFdelta n w.j w.a : ℚ) / (w.j : ℝ)) ^ w.j
        1 ≤ w.j ∧ 2 ≤ w.k ∧ w.k < n ∧ 0 < ((flagFdelta n w.j w.a : ℚ) : ℝ) ∧
        0 < pref ∧ 0 < K_n ∧ 0 < th2 ∧ (0 : ℝ) < (w.Gp : ℝ) ∧
        (w.Gp : ℝ) ^ 2 * th2 < 1 ∧
        U_bound n w.k pref K_n th2 (w.Gp : ℝ) ≤ (B0 : ℝ) ∧
        (B0 : ℝ) ≤ Real.log (Nsqf : ℝ) + ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ) := by
      unfold checkPDWitnessH0Free at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      rcases hw with ⟨⟨hGp, hinv_pos, hFj, hj1, hk2, hkn, hgp2, hinner, hNsqf, hdPd, hBpd, hpow⟩, hu⟩
      have hn1 : 1 ≤ n := by omega
      have hn_pos : 0 < n := by omega
      have hKn_pos : (0 : ℝ) < (Staged.flagK n : ℝ) := flagK_pos_of_pos hn1
      set FjQ : ℚ := flagFdelta n w.j w.a
      set th2Q : ℚ := (2 : ℚ) ^ w.j * (FjQ / (w.j : ℚ)) ^ w.j
      set gp2th2Q : ℚ := w.Gp ^ 2 * th2Q
      set innerQ : ℚ := ((n - w.k : ℕ) : ℚ) * gp2th2Q / ((w.k : ℚ) * (1 - gp2th2Q))
      set prefPowNQ : ℚ := invGammaKnPowN / ((2 : ℚ) ^ (n - 1) * ((n - w.k : ℕ) : ℚ) ^ n)
      set XuQ : ℚ := prefPowNQ * innerQ ^ w.k
      set th2R : ℝ := (2 : ℝ) ^ w.j * ((FjQ : ℝ) / (w.j : ℝ)) ^ w.j
      have hth2_eq : (th2Q : ℝ) = th2R := by
        simp only [th2Q, th2R]; push_cast; rfl
      have hGpR : (0 : ℝ) < (w.Gp : ℝ) := by exact_mod_cast hGp
      have hjR : (0 : ℝ) < (w.j : ℝ) := Nat.cast_pos.mpr hj1
      have hFjR : (0 : ℝ) < (FjQ : ℝ) := by exact_mod_cast hFj
      have hth2_pos : 0 < th2R := by positivity
      have hgp2_eq : (gp2th2Q : ℝ) = (w.Gp : ℝ) ^ 2 * th2R := by
        simp only [gp2th2Q]; push_cast [hth2_eq]; rfl
      have hgp2_lt : (w.Gp : ℝ) ^ 2 * th2R < 1 := by
        rw [← hgp2_eq]; exact_mod_cast hgp2
      have hnk_cast : ((n - w.k : ℕ) : ℝ) = (n : ℝ) - (w.k : ℝ) := Nat.cast_sub hkn.le
      have hinner_eq : (innerQ : ℝ) =
          ((n : ℝ) - (w.k : ℝ)) * ((w.Gp : ℝ) ^ 2 * th2R) /
            ((w.k : ℝ) * (1 - (w.Gp : ℝ) ^ 2 * th2R)) := by
        simp only [innerQ]; push_cast [hnk_cast, hgp2_eq]; rfl
      have hinner_pos : (0 : ℝ) < (innerQ : ℝ) := by exact_mod_cast hinner
      have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hnk_pos : (0 : ℝ) < (n : ℝ) - (w.k : ℝ) := by
        have : (w.k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
        linarith
      have h2r_pos : 0 < (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      let prefR : ℝ := 4 * (n : ℝ) ^ 2 /
        ((gammaPrev : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) - (w.k : ℝ)))
      have hpref_pos : 0 < prefR := by
        dsimp only [prefR]
        exact div_pos (by positivity) (mul_pos (mul_pos hγ h2r_pos) hnk_pos)
      let ratioPref : ℝ := prefR / (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))
      have hratioPref_pos : 0 < ratioPref := by
        dsimp only [ratioPref]
        exact div_pos hpref_pos (by positivity)
      have hratioPref_pow : ratioPref ^ n = (prefPowNQ : ℝ) := by
        have h2r_pow : ((2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ n = (2 : ℝ) ^ (n - 1) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) n,
            ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hn_posR.ne',
            ← Real.rpow_natCast (2 : ℝ) (n - 1), Nat.cast_sub hn_pos]
          simp
        have hratio_simp : ratioPref =
            (1 / ((gammaPrev : ℝ) * (Staged.flagK n : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) *
              ((n : ℝ) - (w.k : ℝ)))) := by
          dsimp only [ratioPref, prefR]
          field_simp [hn_posR.ne', hγ.ne', hKn_pos.ne', h2r_pos.ne', hnk_pos.ne']
        have hpp_R : (prefPowNQ : ℝ) =
            (invGammaKnPowN : ℝ) / ((2 : ℝ) ^ (n - 1) * ((n - w.k : ℕ) : ℝ) ^ n) := by
          simp only [prefPowNQ]; push_cast; rfl
        rw [hpp_R, hinv, hratio_simp, div_pow, one_pow, mul_pow, mul_pow, mul_pow, h2r_pow,
          ← hnk_cast]
        ring
      have hXu_log := half_mul_log_lt_of_checkRatLogCert hu
      have hXu_eq : ((1 : ℝ) / 2) * Real.log (XuQ : ℝ) =
          U_bound n w.k prefR (Staged.flagK n : ℝ) th2R (w.Gp : ℝ) := by
        have hXuR : (XuQ : ℝ) = ratioPref ^ n * (innerQ : ℝ) ^ w.k := by
          have h1 : (XuQ : ℝ) = (prefPowNQ : ℝ) * (innerQ : ℝ) ^ w.k := by
            simp only [XuQ]; push_cast; rfl
          rw [h1, hratioPref_pow]
        have hrpow : (ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ))) ^ (n : ℝ) = (XuQ : ℝ) := by
          rw [hXuR, Real.mul_rpow hratioPref_pos.le (Real.rpow_nonneg hinner_pos.le _),
            ← Real.rpow_mul hinner_pos.le, div_mul_cancel₀ _ hn_posR.ne',
            Real.rpow_natCast, Real.rpow_natCast]
        have hlhs_pos : 0 < ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ)) :=
          mul_pos hratioPref_pos (Real.rpow_pos_of_pos hinner_pos _)
        have harg_eq : ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ)) =
            prefR * (((n : ℝ) - (w.k : ℝ)) * ((w.Gp : ℝ) ^ 2 * th2R) /
              ((w.k : ℝ) * (1 - (w.Gp : ℝ) ^ 2 * th2R))) ^ ((w.k : ℝ) / (n : ℝ)) /
              (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by
          dsimp only [ratioPref]
          rw [← hinner_eq]
          ring
        unfold U_bound
        calc ((1 : ℝ) / 2) * Real.log (XuQ : ℝ)
            = ((1 : ℝ) / 2) * Real.log
                ((ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ))) ^ (n : ℝ)) := by rw [hrpow]
          _ = ((1 : ℝ) / 2) *
                ((n : ℝ) * Real.log (ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ)))) := by
                rw [Real.log_rpow hlhs_pos]
          _ = ((n : ℝ) / 2) * Real.log (ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ))) := by ring
          _ = ((n : ℝ) / 2) * _ := by rw [harg_eq]
      have hU_le : U_bound n w.k prefR (Staged.flagK n : ℝ) th2R (w.Gp : ℝ) ≤ (B0 : ℝ) := by
        rw [← hXu_eq]; simpa using hXu_log.le
      have hNq_pos : (0 : ℚ) < (Nsqf : ℚ) * w.Gp ^ (w.k - 1) := by positivity
      have hlog_pd := log_rat_gt_of_cert_sub_rat w.mPd w.kPd w.cPd w.dPd B0
        ((Nsqf : ℚ) * w.Gp ^ (w.k - 1)) hdPd hNq_pos hBpd hpow
      have hlog_pd_eq :
          Real.log (((Nsqf : ℚ) * w.Gp ^ (w.k - 1) : ℚ) : ℝ) =
            Real.log (Nsqf : ℝ) + ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ) := by
        have hNsqfR : (0 : ℝ) < (Nsqf : ℝ) := Nat.cast_pos.mpr hNsqf
        push_cast
        rw [Real.log_mul hNsqfR.ne' (pow_pos hGpR _).ne', Real.log_pow]
        have hk1 : ((w.k - 1 : ℕ) : ℝ) = (w.k : ℝ) - 1 := by
          simpa using Nat.cast_sub (Nat.one_le_of_lt hk2)
        rw [hk1]
      refine ⟨hj1, hk2, hkn, hFjR, hpref_pos, hKn_pos, hth2_pos, hGpR, hgp2_lt, hU_le, ?_⟩
      rw [← hlog_pd_eq]
      exact hlog_pd.le

    /-- Unconditionally discharged `heavy_class_closed_PD_speedProd` bridge from `checkBasePDPrimes`,
    `checkPDWitnessH0Free`, `checkPool`, and `FlagGeometry.log_prod_le_U_bound_of_projected_covol_amgm`.
    Zero undischarged `ratioScen` or `U_bound` hypotheses! -/
    theorem heavy_class_closed_PD_of_witness_H0Free {n : ℕ}
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
        (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ))
        (hdet : |(FlagGeometry.borderedBasis (fun i => (v i : ℝ))
          (fun i m => (z i m : ℝ))).det| = 1)
        (bStar : Fin (n - 1) → (Fin n → ℝ))
        (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
          WeightedRounding.wInner
            (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (bStar i) (bStar l) = 0)
        (hgs : ∀ l : Fin (n - 1),
          WeightedRounding.wProjOff
              (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
              (fun m => (v m : ℝ)) (fun m => (z l m : ℝ)) - bStar l ∈
            Submodule.span ℝ ((fun i =>
              WeightedRounding.wProjOff
                (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
                (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < l}))
        (ht_kz : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
          3 * WeightedRounding.wNormSq
              (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
            4 * WeightedRounding.wNormSq
              (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
              (bStar ⟨i.1 + 1, h⟩))
        (Fs ds : Fin (n - 1) → ℚ)
        (hpool : Staged.checkPool Fs ds = true)
        (hsat : ∀ r : Fin (n - 1),
          (Fs r : ℝ) ≤ ∑ i ∈ Finset.Iic r,
            WeightedRounding.wNormSq
              (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i))
        {D Nsqf : ℕ} {B_cert : ℚ} {basePrimes tailPrimes : List ℕ} {m k c d N : ℕ}
        {B0 invGammaKnPowN : ℚ} {w : PDWitness}
        (hp : checkPrimeCert D B_cert tailPrimes m k c d N = true)
        (hb : checkBasePDPrimes D basePrimes tailPrimes Nsqf = true)
        (hinv : invGammaKnPowN = (1 / (Staged.gammaFromPool n (n - 1) ds * Staged.flagK n)) ^ n)
        (hw : checkPDWitnessH0Free n B0 invGammaKnPowN Nsqf w = true)
        (hD : D ∣ speedProd v)
        (htail : ∀ q ∈ tailPrimes.toFinset, q ∣ speedProd v)
        (C : Finset (Fin n)) (hk_eq : C.card = w.k)
        (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
        (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
        (t_sub : Fin w.j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
        (hsum_sub : ∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ))
        (hprod_sub : (2 : ℝ) ^ (-(w.j : ℤ)) *
            Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
          ∏ i : Fin w.j, t_sub i) :
        False := by
      rcases checkBasePDPrimes_sound hp hb hD htail with ⟨hP, hNsqf_eq⟩
      have hn_pos : 0 < n := by
        unfold checkPDWitnessH0Free at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        omega
      have hγ_pos : (0 : ℝ) < (Staged.gammaFromPool n (n - 1) ds : ℝ) :=
        gammaFromPool_pos_of_checkPool hn_pos hpool
      have hinvR : (invGammaKnPowN : ℝ) =
          (1 / ((Staged.gammaFromPool n (n - 1) ds : ℝ) * (Staged.flagK n : ℝ))) ^ n := by
        exact_mod_cast hinv
      rcases checkPDWitnessH0Free_sound hγ_pos hinvR hw with
        ⟨hj1, hk2, hkn, hFj_pos, hpref_pos, hKn_pos, hth2_pos, hGp_pos, hgp2_lt, hU_Gp, hPD_Gp⟩
      have hU_le :
          (d_div : ℝ) ^ 2 * ((2 : ℝ) ^ w.j * ((flagFdelta n w.j w.a : ℚ) / (w.j : ℝ)) ^ w.j) < 1 →
            Real.log (speedProd v : ℝ) ≤
              U_bound n w.k
                (4 * (n : ℝ) ^ 2 /
                  ((Staged.gammaFromPool n (n - 1) ds : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) *
                    ((n : ℝ) - (w.k : ℝ))))
                (Staged.flagK n : ℝ)
                ((2 : ℝ) ^ w.j * ((flagFdelta n w.j w.a : ℚ) / (w.j : ℝ)) ^ w.j) (d_div : ℝ) := by
        intro hd_lt
        have hd_pos : (0 : ℝ) < (d_div : ℝ) := Nat.cast_pos.mpr hd
        have hth2_eq :
            ((2 : ℝ) ^ w.j * ((flagFdelta n w.j w.a : ℚ) / (w.j : ℝ)) ^ w.j) =
              (2 : ℝ) ^ w.j * ((flagFdelta n w.j w.a : ℝ) / (w.j : ℝ)) ^ w.j / (1 : ℝ) := by
          simp
        exact (FlagGeometry.log_prod_le_U_bound_of_projected_covol_amgm hn_pos
          (by omega : 0 < w.k) hkn hj1 v hv k₀ hmax z hdet bStar horth hgs ht_kz
          Fs ds hpool hsat C hk_eq t_sub ht_sub hFj_pos zero_lt_one hd_pos hth2_eq hd_lt
          hsum_sub (by simpa using hprod_sub)).2
      exact heavy_class_closed_PD_speedProd hk2 hkn v hv
        (basePrimes ++ tailPrimes).toFinset hP C hk_eq d_div hd hdiv
        (logNL := Real.log (Nsqf : ℝ))
        (by rw [hNsqf_eq]) hpref_pos hKn_pos hth2_pos hGp_pos hprior hPD_Gp hgp2_lt hU_Gp hU_le

    /-- Sharp `Cᶜ` `H₀`-free `W`-cancelled verifier for `PDWitness`:
    uses `prefPowN = invGammaKnPowN * Mn ^ (n - k - 1) / (2^k * (n - k)^k)` when `gp2th2 < 1 / n`
    (discharged via `FlagGeometry.log_prod_le_U_bound_of_projected_covol_sharp`), and falls back to
    `invGammaKnPowN / (2^(n-1) * (n - k)^n)` when `1 / n ≤ gp2th2 < 1`. -/
    def checkPDWitnessH0FreeSharp (n : ℕ) (B0 invGammaKnPowN Mn : ℚ) (Nsqf : ℕ) (w : PDWitness) : Bool :=
      let Fj := flagFdelta n w.j w.a
      let th2 := (2 : ℚ) ^ w.j * (Fj / (w.j : ℚ)) ^ w.j
      let gp2th2 := w.Gp ^ 2 * th2
      let inner := ((n - w.k : ℕ) : ℚ) * gp2th2 / ((w.k : ℚ) * (1 - gp2th2))
      let prefPowN :=
        if gp2th2 < 1 / (n : ℚ) then
          invGammaKnPowN * Mn ^ (n - w.k - 1) / ((2 : ℚ) ^ w.k * ((n - w.k : ℕ) : ℚ) ^ w.k)
        else
          invGammaKnPowN / ((2 : ℚ) ^ (n - 1) * ((n - w.k : ℕ) : ℚ) ^ n)
      let Xu := prefPowN * inner ^ w.k
      decide (0 < w.Gp ∧ 0 < invGammaKnPowN ∧ 0 < Mn ∧ 0 < Fj ∧ 1 ≤ w.j ∧ 2 ≤ w.k ∧ w.k < n ∧
        gp2th2 < 1 ∧ 0 < inner ∧ 0 < Nsqf ∧ 0 < w.dPd ∧
        B0 + ((w.kPd * w.cPd : ℕ) : ℚ) / (w.dPd : ℚ) ≤ (w.mPd : ℚ) ∧
        (13591409143 : ℚ) ^ w.mPd * (w.dPd : ℚ) ^ w.kPd <
          (Nsqf : ℚ) * w.Gp ^ (w.k - 1) * (5000000000 : ℚ) ^ w.mPd *
            ((w.cPd + w.dPd : ℕ) : ℚ) ^ w.kPd) &&
      checkRatLogCert 1 Xu B0 w.uCert

    theorem checkPDWitnessH0FreeSharp_sound {n : ℕ} {B0 invGammaKnPowN Mn gammaPrev : ℚ}
        {Nsqf : ℕ} {w : PDWitness}
        (hγ : 0 < (gammaPrev : ℝ))
        (hinv : (invGammaKnPowN : ℝ) = (1 / ((gammaPrev : ℝ) * (Staged.flagK n : ℝ))) ^ n)
        (hw : checkPDWitnessH0FreeSharp n B0 invGammaKnPowN Mn Nsqf w = true) :
        let K_n : ℝ := (Staged.flagK n : ℝ)
        let th2 : ℝ := (2 : ℝ) ^ w.j * ((flagFdelta n w.j w.a : ℚ) / (w.j : ℝ)) ^ w.j
        let pref : ℝ :=
          if (w.Gp : ℝ) ^ 2 * th2 < 1 / (n : ℝ) then
            4 * (n : ℝ) ^ 2 * (Mn : ℝ) ^ (((n - w.k - 1 : ℕ) : ℝ) / (n : ℝ)) /
              ((gammaPrev : ℝ) * (2 : ℝ) ^ ((w.k : ℝ) / (n : ℝ)) *
                ((n : ℝ) - (w.k : ℝ)) ^ ((w.k : ℝ) / (n : ℝ)))
          else
            4 * (n : ℝ) ^ 2 /
              ((gammaPrev : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) - (w.k : ℝ)))
        1 ≤ w.j ∧ 2 ≤ w.k ∧ w.k < n ∧ 0 < ((flagFdelta n w.j w.a : ℚ) : ℝ) ∧
        0 < pref ∧ 0 < K_n ∧ 0 < th2 ∧ (0 : ℝ) < (w.Gp : ℝ) ∧
        (w.Gp : ℝ) ^ 2 * th2 < 1 ∧
        U_bound n w.k pref K_n th2 (w.Gp : ℝ) ≤ (B0 : ℝ) ∧
        (B0 : ℝ) ≤ Real.log (Nsqf : ℝ) + ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ) := by
      unfold checkPDWitnessH0FreeSharp at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      rcases hw with ⟨⟨hGp, hinv_pos, hMn, hFj, hj1, hk2, hkn, hgp2, hinner, hNsqf, hdPd, hBpd, hpow⟩, hu⟩
      have hn1 : 1 ≤ n := by omega
      have hn_pos : 0 < n := by omega
      have hKn_pos : (0 : ℝ) < (Staged.flagK n : ℝ) := flagK_pos_of_pos hn1
      set FjQ : ℚ := flagFdelta n w.j w.a
      set th2Q : ℚ := (2 : ℚ) ^ w.j * (FjQ / (w.j : ℚ)) ^ w.j
      set gp2th2Q : ℚ := w.Gp ^ 2 * th2Q
      set innerQ : ℚ := ((n - w.k : ℕ) : ℚ) * gp2th2Q / ((w.k : ℚ) * (1 - gp2th2Q))
      set prefPowNQ : ℚ :=
        if gp2th2Q < 1 / (n : ℚ) then
          invGammaKnPowN * Mn ^ (n - w.k - 1) / ((2 : ℚ) ^ w.k * ((n - w.k : ℕ) : ℚ) ^ w.k)
        else
          invGammaKnPowN / ((2 : ℚ) ^ (n - 1) * ((n - w.k : ℕ) : ℚ) ^ n)
      set XuQ : ℚ := prefPowNQ * innerQ ^ w.k
      set th2R : ℝ := (2 : ℝ) ^ w.j * ((FjQ : ℝ) / (w.j : ℝ)) ^ w.j
      have hth2_eq : (th2Q : ℝ) = th2R := by
        simp only [th2Q, th2R]; push_cast; rfl
      have hGpR : (0 : ℝ) < (w.Gp : ℝ) := by exact_mod_cast hGp
      have hMnR : (0 : ℝ) < (Mn : ℝ) := by exact_mod_cast hMn
      have hjR : (0 : ℝ) < (w.j : ℝ) := Nat.cast_pos.mpr hj1
      have hFjR : (0 : ℝ) < (FjQ : ℝ) := by exact_mod_cast hFj
      have hth2_pos : 0 < th2R := by positivity
      have hgp2_eq : (gp2th2Q : ℝ) = (w.Gp : ℝ) ^ 2 * th2R := by
        simp only [gp2th2Q]; push_cast [hth2_eq]; rfl
      have hgp2_lt : (w.Gp : ℝ) ^ 2 * th2R < 1 := by
        rw [← hgp2_eq]; exact_mod_cast hgp2
      have hnk_cast : ((n - w.k : ℕ) : ℝ) = (n : ℝ) - (w.k : ℝ) := Nat.cast_sub hkn.le
      have hinner_eq : (innerQ : ℝ) =
          ((n : ℝ) - (w.k : ℝ)) * ((w.Gp : ℝ) ^ 2 * th2R) /
            ((w.k : ℝ) * (1 - (w.Gp : ℝ) ^ 2 * th2R)) := by
        simp only [innerQ]; push_cast [hnk_cast, hgp2_eq]; rfl
      have hinner_pos : (0 : ℝ) < (innerQ : ℝ) := by exact_mod_cast hinner
      have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hnk_pos : (0 : ℝ) < (n : ℝ) - (w.k : ℝ) := by
        have : (w.k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
        linarith
      let prefR : ℝ :=
        if (w.Gp : ℝ) ^ 2 * th2R < 1 / (n : ℝ) then
          4 * (n : ℝ) ^ 2 * (Mn : ℝ) ^ (((n - w.k - 1 : ℕ) : ℝ) / (n : ℝ)) /
            ((gammaPrev : ℝ) * (2 : ℝ) ^ ((w.k : ℝ) / (n : ℝ)) *
              ((n : ℝ) - (w.k : ℝ)) ^ ((w.k : ℝ) / (n : ℝ)))
        else
          4 * (n : ℝ) ^ 2 /
            ((gammaPrev : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) - (w.k : ℝ)))
      have hsharp_iff : ((w.Gp : ℝ) ^ 2 * th2R < 1 / (n : ℝ)) ↔ gp2th2Q < 1 / (n : ℚ) := by
        have hinvn : ((1 / (n : ℚ) : ℚ) : ℝ) = 1 / (n : ℝ) := by push_cast; rfl
        rw [← hgp2_eq, ← hinvn]
        exact Rat.cast_lt (K := ℝ)
      have hpref_pos : 0 < prefR := by
        dsimp only [prefR]
        split_ifs
        · have hM_rp : 0 < (Mn : ℝ) ^ (((n - w.k - 1 : ℕ) : ℝ) / (n : ℝ)) :=
            Real.rpow_pos_of_pos hMnR _
          have h2_rp : 0 < (2 : ℝ) ^ ((w.k : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
          have hnk_rp : 0 < ((n : ℝ) - (w.k : ℝ)) ^ ((w.k : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hnk_pos _
          exact div_pos (by positivity) (mul_pos (mul_pos hγ h2_rp) hnk_rp)
        · have h2_rp : 0 < (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
          exact div_pos (by positivity) (mul_pos (mul_pos hγ h2_rp) hnk_pos)
      let ratioPref : ℝ := prefR / (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))
      have hratioPref_pos : 0 < ratioPref := by
        dsimp only [ratioPref]
        exact div_pos hpref_pos (by positivity)
      have hratioPref_pow : ratioPref ^ n = (prefPowNQ : ℝ) := by
        by_cases hsh : gp2th2Q < 1 / (n : ℚ)
        · have hshR : (w.Gp : ℝ) ^ 2 * th2R < 1 / (n : ℝ) := hsharp_iff.mpr hsh
          have hMn_pow : ((Mn : ℝ) ^ (((n - w.k - 1 : ℕ) : ℝ) / (n : ℝ))) ^ n =
              (Mn : ℝ) ^ (n - w.k - 1) := by
            rw [← Real.rpow_natCast ((Mn : ℝ) ^ (((n - w.k - 1 : ℕ) : ℝ) / (n : ℝ))) n,
              ← Real.rpow_mul hMnR.le, div_mul_cancel₀ _ hn_posR.ne', Real.rpow_natCast]
          have h2k_pow : ((2 : ℝ) ^ ((w.k : ℝ) / (n : ℝ))) ^ n = (2 : ℝ) ^ w.k := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ ((w.k : ℝ) / (n : ℝ))) n,
              ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hn_posR.ne', Real.rpow_natCast]
          have hnk_pow : (((n : ℝ) - (w.k : ℝ)) ^ ((w.k : ℝ) / (n : ℝ))) ^ n =
              ((n - w.k : ℕ) : ℝ) ^ w.k := by
            rw [← Real.rpow_natCast (((n : ℝ) - (w.k : ℝ)) ^ ((w.k : ℝ) / (n : ℝ))) n,
              ← Real.rpow_mul hnk_pos.le, div_mul_cancel₀ _ hn_posR.ne', Real.rpow_natCast, hnk_cast]
          have h2_rp_ne : (2 : ℝ) ^ ((w.k : ℝ) / (n : ℝ)) ≠ 0 :=
            (Real.rpow_pos_of_pos (by norm_num) _).ne'
          have hnk_rp_ne : ((n : ℝ) - (w.k : ℝ)) ^ ((w.k : ℝ) / (n : ℝ)) ≠ 0 :=
            (Real.rpow_pos_of_pos hnk_pos _).ne'
          have hratio_simp : ratioPref =
              ((Mn : ℝ) ^ (((n - w.k - 1 : ℕ) : ℝ) / (n : ℝ)) /
                ((gammaPrev : ℝ) * (Staged.flagK n : ℝ) * (2 : ℝ) ^ ((w.k : ℝ) / (n : ℝ)) *
                  ((n : ℝ) - (w.k : ℝ)) ^ ((w.k : ℝ) / (n : ℝ)))) := by
            dsimp only [ratioPref, prefR]
            split_ifs
            field_simp [hn_posR.ne', hγ.ne', hKn_pos.ne', h2_rp_ne, hnk_rp_ne]
          have hpp_R : (prefPowNQ : ℝ) =
              (invGammaKnPowN : ℝ) * (Mn : ℝ) ^ (n - w.k - 1) /
                ((2 : ℝ) ^ w.k * ((n - w.k : ℕ) : ℝ) ^ w.k) := by
            dsimp only [prefPowNQ]
            split_ifs
            push_cast
            rfl
          rw [hpp_R, hinv, hratio_simp, div_pow, hMn_pow, mul_pow, mul_pow, mul_pow,
            h2k_pow, hnk_pow]
          ring
        · have hshR : ¬ ((w.Gp : ℝ) ^ 2 * th2R < 1 / (n : ℝ)) := by
            intro hc; exact hsh (hsharp_iff.mp hc)
          have h2r_pos : 0 < (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
            Real.rpow_pos_of_pos (by norm_num) _
          have h2r_pow : ((2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ n = (2 : ℝ) ^ (n - 1) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) n,
              ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hn_posR.ne',
              ← Real.rpow_natCast (2 : ℝ) (n - 1), Nat.cast_sub hn_pos]
            simp
          have hratio_simp : ratioPref =
              (1 / ((gammaPrev : ℝ) * (Staged.flagK n : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) *
                ((n : ℝ) - (w.k : ℝ)))) := by
            dsimp only [ratioPref, prefR]
            split_ifs
            field_simp [hn_posR.ne', hγ.ne', hKn_pos.ne', h2r_pos.ne', hnk_pos.ne']
          have hpp_R : (prefPowNQ : ℝ) =
              (invGammaKnPowN : ℝ) / ((2 : ℝ) ^ (n - 1) * ((n - w.k : ℕ) : ℝ) ^ n) := by
            dsimp only [prefPowNQ]
            split_ifs
            push_cast
            rfl
          rw [hpp_R, hinv, hratio_simp, div_pow, one_pow, mul_pow, mul_pow, mul_pow, h2r_pow,
            ← hnk_cast]
          ring
      have hXu_log := half_mul_log_lt_of_checkRatLogCert hu
      have hXu_eq : ((1 : ℝ) / 2) * Real.log (XuQ : ℝ) =
          U_bound n w.k prefR (Staged.flagK n : ℝ) th2R (w.Gp : ℝ) := by
        have hXuR : (XuQ : ℝ) = ratioPref ^ n * (innerQ : ℝ) ^ w.k := by
          have h1 : (XuQ : ℝ) = (prefPowNQ : ℝ) * (innerQ : ℝ) ^ w.k := by
            simp only [XuQ]; push_cast; rfl
          rw [h1, hratioPref_pow]
        have hrpow : (ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ))) ^ (n : ℝ) = (XuQ : ℝ) := by
          rw [hXuR, Real.mul_rpow hratioPref_pos.le (Real.rpow_nonneg hinner_pos.le _),
            ← Real.rpow_mul hinner_pos.le, div_mul_cancel₀ _ hn_posR.ne',
            Real.rpow_natCast, Real.rpow_natCast]
        have hlhs_pos : 0 < ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ)) :=
          mul_pos hratioPref_pos (Real.rpow_pos_of_pos hinner_pos _)
        have harg_eq : ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ)) =
            prefR * (((n : ℝ) - (w.k : ℝ)) * ((w.Gp : ℝ) ^ 2 * th2R) /
              ((w.k : ℝ) * (1 - (w.Gp : ℝ) ^ 2 * th2R))) ^ ((w.k : ℝ) / (n : ℝ)) /
              (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by
          dsimp only [ratioPref]
          rw [← hinner_eq]
          ring
        unfold U_bound
        calc ((1 : ℝ) / 2) * Real.log (XuQ : ℝ)
            = ((1 : ℝ) / 2) * Real.log
                ((ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ))) ^ (n : ℝ)) := by rw [hrpow]
          _ = ((1 : ℝ) / 2) *
                ((n : ℝ) * Real.log (ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ)))) := by
                rw [Real.log_rpow hlhs_pos]
          _ = ((n : ℝ) / 2) * Real.log (ratioPref * (innerQ : ℝ) ^ ((w.k : ℝ) / (n : ℝ))) := by ring
          _ = ((n : ℝ) / 2) * _ := by rw [harg_eq]
      have hU_le : U_bound n w.k prefR (Staged.flagK n : ℝ) th2R (w.Gp : ℝ) ≤ (B0 : ℝ) := by
        rw [← hXu_eq]; simpa using hXu_log.le
      have hNq_pos : (0 : ℚ) < (Nsqf : ℚ) * w.Gp ^ (w.k - 1) := by positivity
      have hlog_pd := log_rat_gt_of_cert_sub_rat w.mPd w.kPd w.cPd w.dPd B0
        ((Nsqf : ℚ) * w.Gp ^ (w.k - 1)) hdPd hNq_pos hBpd hpow
      have hlog_pd_eq :
          Real.log (((Nsqf : ℚ) * w.Gp ^ (w.k - 1) : ℚ) : ℝ) =
            Real.log (Nsqf : ℝ) + ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ) := by
        have hNsqfR : (0 : ℝ) < (Nsqf : ℝ) := Nat.cast_pos.mpr hNsqf
        push_cast
        rw [Real.log_mul hNsqfR.ne' (pow_pos hGpR _).ne', Real.log_pow]
        have hk1 : ((w.k - 1 : ℕ) : ℝ) = (w.k : ℝ) - 1 := by
          simpa using Nat.cast_sub (Nat.one_le_of_lt hk2)
        rw [hk1]
      refine ⟨hj1, hk2, hkn, hFjR, hpref_pos, hKn_pos, hth2_pos, hGpR, hgp2_lt, hU_le, ?_⟩
      rw [← hlog_pd_eq]
      exact hlog_pd.le

    /-- Unconditionally discharged `heavy_class_closed_PD_speedProd` bridge using
    `checkPDWitnessH0FreeSharp`: dispatches to `FlagGeometry.log_prod_le_U_bound_of_projected_covol_sharp`
    when `w.Gp ^ 2 * th2 < 1 / n` (since any smaller `d_div < w.Gp` also satisfies `d_div ^ 2 * th2 < 1 / n`)
    and falls back to `FlagGeometry.log_prod_le_U_bound_of_projected_covol_amgm` otherwise. -/
    theorem heavy_class_closed_PD_of_witness_H0FreeSharp {n : ℕ}
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
        (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ))
        (hdet : |(FlagGeometry.borderedBasis (fun i => (v i : ℝ))
          (fun i m => (z i m : ℝ))).det| = 1)
        (bStar : Fin (n - 1) → (Fin n → ℝ))
        (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
          WeightedRounding.wInner
            (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (bStar i) (bStar l) = 0)
        (hgs : ∀ l : Fin (n - 1),
          WeightedRounding.wProjOff
              (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
              (fun m => (v m : ℝ)) (fun m => (z l m : ℝ)) - bStar l ∈
            Submodule.span ℝ ((fun i =>
              WeightedRounding.wProjOff
                (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
                (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < l}))
        (ht_kz : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
          3 * WeightedRounding.wNormSq
              (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
            4 * WeightedRounding.wNormSq
              (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
              (bStar ⟨i.1 + 1, h⟩))
        (Fs ds : Fin (n - 1) → ℚ)
        (hpool : Staged.checkPool Fs ds = true)
        (hsat : ∀ r : Fin (n - 1),
          (Fs r : ℝ) ≤ ∑ i ∈ Finset.Iic r,
            WeightedRounding.wNormSq
              (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i))
        {D Nsqf : ℕ} {B_cert : ℚ} {basePrimes tailPrimes : List ℕ} {m k c d N : ℕ}
        {B0 invGammaKnPowN Mn : ℚ} {w : PDWitness}
        (hp : checkPrimeCert D B_cert tailPrimes m k c d N = true)
        (hb : checkBasePDPrimes D basePrimes tailPrimes Nsqf = true)
        (hinv : invGammaKnPowN = (1 / (Staged.gammaFromPool n (n - 1) ds * Staged.flagK n)) ^ n)
        (hMn_pos : 0 < (Mn : ℝ))
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
        (hw : checkPDWitnessH0FreeSharp n B0 invGammaKnPowN Mn Nsqf w = true)
        (hD : D ∣ speedProd v)
        (htail : ∀ q ∈ tailPrimes.toFinset, q ∣ speedProd v)
        (C : Finset (Fin n)) (hk_eq : C.card = w.k)
        (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
        (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
        (t_sub : Fin w.j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
        (hsum_sub : ∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ))
        (hprod_sub : (2 : ℝ) ^ (-(w.j : ℤ)) *
            Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
          ∏ i : Fin w.j, t_sub i) :
        False := by
      rcases checkBasePDPrimes_sound hp hb hD htail with ⟨hP, hNsqf_eq⟩
      have hn_pos : 0 < n := by
        unfold checkPDWitnessH0FreeSharp at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        omega
      have hγ_pos : (0 : ℝ) < (Staged.gammaFromPool n (n - 1) ds : ℝ) :=
        gammaFromPool_pos_of_checkPool hn_pos hpool
      have hinvR : (invGammaKnPowN : ℝ) =
          (1 / ((Staged.gammaFromPool n (n - 1) ds : ℝ) * (Staged.flagK n : ℝ))) ^ n := by
        exact_mod_cast hinv
      rcases checkPDWitnessH0FreeSharp_sound hγ_pos hinvR hw with
        ⟨hj1, hk2, hkn, hFj_pos, hpref_pos, hKn_pos, hth2_pos, hGp_pos, hgp2_lt, hU_Gp, hPD_Gp⟩
      set th2 : ℝ := (2 : ℝ) ^ w.j * ((flagFdelta n w.j w.a : ℚ) / (w.j : ℝ)) ^ w.j
      have hth2_eq : th2 = (2 : ℝ) ^ w.j * ((flagFdelta n w.j w.a : ℝ) / (w.j : ℝ)) ^ w.j / (1 : ℝ) := by
        dsimp [th2]; simp
      have hd_pos : (0 : ℝ) < (d_div : ℝ) := Nat.cast_pos.mpr hd
      by_cases hsharp : (w.Gp : ℝ) ^ 2 * th2 < 1 / (n : ℝ)
      · split_ifs at hpref_pos hU_Gp
        by_cases hcmp : (w.Gp : ℝ) ≤ (d_div : ℝ)
        · have hP_prod : ∀ q ∈ (basePrimes ++ tailPrimes).toFinset, q.Prime ∧ q ∣ ∏ i : Fin n, v i :=
            fun q hq => by simpa [Staged.speedProd_eq_prod] using hP q hq
          have hm1 : 1 ≤ C.card := by omega
          have hwaste := Staged.waste_log v hv (basePrimes ++ tailPrimes).toFinset hP_prod
            d_div hd C hdiv hm1
          have hP_eq : ((∏ q ∈ (basePrimes ++ tailPrimes).toFinset, q : ℕ) : ℝ) = (Nsqf : ℝ) := by
            exact_mod_cast hNsqf_eq
          rw [hk_eq, hP_eq] at hwaste
          have hlog_le : Real.log (w.Gp : ℝ) ≤ Real.log (d_div : ℝ) := Real.log_le_log hGp_pos hcmp
          have hk1_nn : (0 : ℝ) ≤ (w.k : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (w.k : ℝ) := Nat.ofNat_le_cast.mpr hk2
            linarith
          have hmul_le : ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ) ≤ ((w.k : ℝ) - 1) * Real.log (d_div : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le hk1_nn
          rw [← Staged.speedProd_eq_prod] at hwaste
          linarith
        · push Not at hcmp
          have hd_sq_lt : (d_div : ℝ) ^ 2 < (w.Gp : ℝ) ^ 2 :=
            pow_lt_pow_left₀ hcmp hd_pos.le (by decide)
          have hd_lt_inv_n : (d_div : ℝ) ^ 2 * th2 < 1 / (n : ℝ) :=
            (mul_lt_mul_of_pos_right hd_sq_lt hth2_pos).trans hsharp
          have hU_le :
              (d_div : ℝ) ^ 2 * th2 < 1 →
                Real.log (speedProd v : ℝ) ≤
                  U_bound n w.k
                    (4 * (n : ℝ) ^ 2 * (Mn : ℝ) ^ (((n - w.k - 1 : ℕ) : ℝ) / (n : ℝ)) /
                      ((Staged.gammaFromPool n (n - 1) ds : ℝ) * (2 : ℝ) ^ ((w.k : ℝ) / (n : ℝ)) *
                        ((n : ℝ) - (w.k : ℝ)) ^ ((w.k : ℝ) / (n : ℝ))))
                    (Staged.flagK n : ℝ) th2 (d_div : ℝ) := by
            intro _
            exact (FlagGeometry.log_prod_le_U_bound_of_projected_covol_sharp hn_pos
              (by omega : 0 < w.k) hkn hj1 v hv k₀ hmax z hdet bStar horth hgs ht_kz
              Fs ds hpool hsat C hk_eq t_sub ht_sub hMn_pos hMn_bound hFj_pos zero_lt_one hd_pos
              hth2_eq hd_lt_inv_n hsum_sub (by simpa using hprod_sub)).2
          exact heavy_class_closed_PD_speedProd hk2 hkn v hv
            (basePrimes ++ tailPrimes).toFinset hP C hk_eq d_div hd hdiv
            (logNL := Real.log (Nsqf : ℝ))
            (by rw [hNsqf_eq]) hpref_pos hKn_pos hth2_pos hGp_pos hprior hPD_Gp hgp2_lt hU_Gp hU_le
      · split_ifs at hpref_pos hU_Gp
        have hU_le :
            (d_div : ℝ) ^ 2 * th2 < 1 →
              Real.log (speedProd v : ℝ) ≤
                U_bound n w.k
                  (4 * (n : ℝ) ^ 2 /
                    ((Staged.gammaFromPool n (n - 1) ds : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) *
                      ((n : ℝ) - (w.k : ℝ))))
                  (Staged.flagK n : ℝ) th2 (d_div : ℝ) := by
          intro hd_lt
          exact (FlagGeometry.log_prod_le_U_bound_of_projected_covol_amgm hn_pos
            (by omega : 0 < w.k) hkn hj1 v hv k₀ hmax z hdet bStar horth hgs ht_kz
            Fs ds hpool hsat C hk_eq t_sub ht_sub hFj_pos zero_lt_one hd_pos hth2_eq hd_lt
            hsum_sub (by simpa using hprod_sub)).2
        exact heavy_class_closed_PD_speedProd hk2 hkn v hv
          (basePrimes ++ tailPrimes).toFinset hP C hk_eq d_div hd hdiv
          (logNL := Real.log (Nsqf : ℝ))
          (by rw [hNsqf_eq]) hpref_pos hKn_pos hth2_pos hGp_pos hprior hPD_Gp hgp2_lt hU_Gp hU_le

    /-- Bundled KZ-reduced dual-basis hypothesis for `borderedBasis` used across Stage-1/Stage-2
    `Dmax` and `PD` closure lemmas. -/
    def HasValidKzFlag {n : ℕ} (v : Fin n → ℕ) (k₀ : Fin n)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        (Fs : Fin (n - 1) → ℚ) : Prop :=
      |(FlagGeometry.borderedBasis (fun i => (v i : ℝ)) (fun i m => (z i m : ℝ))).det| = 1 ∧
      (∀ ⦃i l : Fin (n - 1)⦄, i < l →
        WeightedRounding.wInner
          (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
          (bStar i) (bStar l) = 0) ∧
      (∀ l : Fin (n - 1),
        WeightedRounding.wProjOff
            (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z l m : ℝ)) - bStar l ∈
          Submodule.span ℝ ((fun i =>
            WeightedRounding.wProjOff
              (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
              (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < l})) ∧
      (∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
        3 * WeightedRounding.wNormSq
            (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
          4 * WeightedRounding.wNormSq
            (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (bStar ⟨i.1 + 1, h⟩)) ∧
      (∀ r : Fin (n - 1),
        (Fs r : ℝ) ≤ ∑ i ∈ Finset.Iic r,
          WeightedRounding.wNormSq
            (fun m => WeightedRounding.speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i))

    /-- Compact `HasValidKzFlag`-bundled wrapper for `heavy_class_closed_PD_of_witness_H0FreeSharp`. -/
    theorem heavy_class_closed_PD_of_row {n : ℕ}
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
        (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        (Fs ds : Fin (n - 1) → ℚ)
        (hpool : Staged.checkPool Fs ds = true)
        (hkz : HasValidKzFlag v k₀ z bStar Fs)
        {D Nsqf : ℕ} {B_cert : ℚ} {basePrimes tailPrimes : List ℕ} {m k c d N : ℕ}
        {B0 invGammaKnPowN Mn : ℚ} {w : PDWitness}
        (hp : checkPrimeCert D B_cert tailPrimes m k c d N = true)
        (hb : checkBasePDPrimes D basePrimes tailPrimes Nsqf = true)
        (hinv : invGammaKnPowN = (1 / (Staged.gammaFromPool n (n - 1) ds * Staged.flagK n)) ^ n)
        (hMn_pos : 0 < (Mn : ℝ))
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
        (hw : checkPDWitnessH0FreeSharp n B0 invGammaKnPowN Mn Nsqf w = true)
        (hD : D ∣ speedProd v)
        (htail : ∀ q ∈ tailPrimes.toFinset, q ∣ speedProd v)
        (C : Finset (Fin n)) (hk_eq : C.card = w.k)
        (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
        (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
        (t_sub : Fin w.j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
        (hsum_sub : ∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ))
        (hprod_sub : (2 : ℝ) ^ (-(w.j : ℤ)) *
            Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
          ∏ i : Fin w.j, t_sub i) :
        False := by
      rcases hkz with ⟨hdet, horth, hgs, ht_kz, hsat⟩
      exact heavy_class_closed_PD_of_witness_H0FreeSharp v hv k₀ hmax z hdet bStar horth hgs
        ht_kz Fs ds hpool hsat hp hb hinv hMn_pos hMn_bound hw hD htail C hk_eq d_div hd hdiv
        hprior t_sub ht_sub hsum_sub hprod_sub

    /-- Row checker for `GcdShiftGen.DmaxWitness` verifying `Dmax = (dmaxTable n).getD (n - k) 1`,
    `F = flagFdelta n j a`, `etaSq = 1`, and `GcdShiftGen.checkDmaxWitness`. -/
    def checkDmaxWitnessRow (n : ℕ) (tab : List ℕ) (Mn invGammaKnPowN B_tgt : ℚ)
        (w : GcdShiftGen.DmaxWitness) : Bool :=
      decide (n - w.k < tab.length ∧ w.Dmax = tab.getD (n - w.k) 1 ∧
        w.F = flagFdelta n w.j w.a ∧ w.etaSq = 1) &&
      GcdShiftGen.checkDmaxWitness n Mn invGammaKnPowN B_tgt w

    /-- Prime-free `Dmax` closure wrapper from `checkDmaxWitnessRow` and `GcdShiftGen.heavy_class_closed_Dmax_of_table`. -/
    theorem heavy_class_closed_Dmax_of_row {n : ℕ} (hn6 : 6 ≤ n) (hn20 : n ≤ 20)
        (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
        (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        (Fs ds : Fin (n - 1) → ℚ)
        (hpool : Staged.checkPool Fs ds = true)
        (hkz : HasValidKzFlag v k₀ z bStar Fs)
        {invGammaKnPowN Mn B_tgt : ℚ} {w : GcdShiftGen.DmaxWitness}
        (hinv : invGammaKnPowN = (1 / (Staged.gammaFromPool n (n - 1) ds * Staged.flagK n)) ^ n)
        (hMn_pos : 0 < (Mn : ℝ))
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
        (hw : checkDmaxWitnessRow n (GcdShiftGen.dmaxTable n) Mn invGammaKnPowN B_tgt w = true)
        (C : Finset (Fin n)) (hk_eq : C.card = w.k)
        (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
        (hprior : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
        (t_sub : Fin w.j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
        (hsum_sub : ∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ))
        (hprod_sub : (2 : ℝ) ^ (-(w.j : ℤ)) *
            Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
          ∏ i : Fin w.j, t_sub i) :
        False := by
      rcases hkz with ⟨hdet, horth, hgs, ht_kz, hsat⟩
      unfold checkDmaxWitnessRow at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      rcases hw with ⟨⟨he, hDmax, hF, heta⟩, hw'⟩
      unfold GcdShiftGen.checkDmaxWitness at hw'
      rw [hDmax, hF, heta] at hw'
      exact GcdShiftGen.heavy_class_closed_Dmax_of_table hprev v hv hprim hce k₀ hmax z hdet
        bStar horth hgs ht_kz Fs ds hpool hsat
        (GcdShiftGen.checkDmaxTable_of_mem_Icc hn6 hn20) he hinv hMn_pos hMn_bound hw'
        C hk_eq d_div hd hdiv hprior t_sub ht_sub hsum_sub (by simpa using hprod_sub)

    /-- Cell-coupled sharp/AM-GM `PDWitness` verifier matching `verify_pd_witness_cell_sharp`. -/
    def checkPDWitnessCellSharp (n : ℕ) (B0 Mn : ℚ) (lamList : List (ℕ × ℚ))
        (Nsqf : ℕ) (w : PDWitness) : Bool :=
      let Fj := flagFdelta n w.j w.a
      let th2 := (2 : ℚ) ^ w.j * (Fj / (w.j : ℚ)) ^ w.j
      let gp2th2 := w.Gp ^ 2 * th2
      let isSharp := decide (gp2th2 < 1 / (n : ℚ))
      let inner := ((n - w.k : ℕ) : ℚ) * gp2th2 / ((w.k : ℚ) * (1 - gp2th2))
      let prefPowN := GcdShiftGen.maxCellPrefPowN n w.k Mn isSharp lamList
      let Xu := prefPowN * inner ^ w.k
      decide (0 < w.Gp ∧ 0 < Mn ∧ 2 * Mn ≤ 1 ∧ 0 < Fj ∧ 1 ≤ w.j ∧ 2 ≤ w.k ∧ w.k < n ∧
        gp2th2 < 1 ∧ 0 < inner ∧ 0 < prefPowN ∧ 0 < Nsqf ∧ 0 < w.dPd ∧
        B0 + ((w.kPd * w.cPd : ℕ) : ℚ) / (w.dPd : ℚ) ≤ (w.mPd : ℚ) ∧
        (13591409143 : ℚ) ^ w.mPd * (w.dPd : ℚ) ^ w.kPd <
          (Nsqf : ℚ) * w.Gp ^ (w.k - 1) * (5000000000 : ℚ) ^ w.mPd *
            ((w.cPd + w.dPd : ℕ) : ℚ) ^ w.kPd) &&
      checkRatLogCert 1 Xu B0 w.uCert

    private lemma half_mul_log_eq_U_bound {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k < n)
        {prefQ th2 x : ℝ} (hprefQ : 0 < prefQ) (hth2 : 0 < th2) (hx : 0 < x) (hx_lt : x ^ 2 * th2 < 1) :
        ((1 : ℝ) / 2) *
            Real.log (prefQ * (((n - k : ℕ) : ℝ) * (x ^ 2 * th2) / ((k : ℝ) * (1 - x ^ 2 * th2))) ^ k) =
          U_bound n k (4 * (n : ℝ) ^ 2 * prefQ ^ ((1 : ℝ) / (n : ℝ))) 1 th2 x := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
      have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
        have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
        linarith
      have h1_sub_pos : 0 < 1 - x ^ 2 * th2 := sub_pos.mpr hx_lt
      let inner : ℝ := ((n : ℝ) - (k : ℝ)) * (x ^ 2 * th2) / ((k : ℝ) * (1 - x ^ 2 * th2))
      have hinner_pos : 0 < inner := by dsimp [inner]; positivity
      have hpref_rp_pos : 0 < prefQ ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hprefQ _
      have harg_pos : 0 < prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ)) :=
        mul_pos hpref_rp_pos (Real.rpow_pos_of_pos hinner_pos _)
      have hrpow : (prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ))) ^ (n : ℝ) =
          prefQ * inner ^ k := by
        rw [Real.mul_rpow hpref_rp_pos.le (Real.rpow_nonneg hinner_pos.le _),
          ← Real.rpow_mul hprefQ.le, ← Real.rpow_mul hinner_pos.le,
          div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne',
          Real.rpow_one, Real.rpow_natCast]
      have hfrac : 4 * (n : ℝ) ^ 2 * prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ)) /
          (4 * (n : ℝ) ^ 2 * 1) = prefQ ^ ((1 : ℝ) / (n : ℝ)) * inner ^ ((k : ℝ) / (n : ℝ)) := by
        field_simp [hn_pos.ne']
      unfold U_bound
      dsimp only [inner] at hrpow harg_pos hfrac
      conv_lhs => rw [hnk_cast]
      rw [← hrpow, Real.log_rpow harg_pos, hfrac]
      ring

    /-- Cell-coupled `PDWitness` closure theorem combining `checkBasePDPrimes_sound`,
    `Staged.waste_log`, `FlagGeometry.log_prod_le_cell_{sharp,amgm}`, and
    `Staged.heavy_class_closed_PD_speedProd`. -/
    theorem heavy_class_closed_PD_of_cell_table {n : ℕ}
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
        (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        {row : CellRow} (hmr : row.m + row.r = n - 1)
        (hpool : Staged.checkPool (listToFin row.m row.Fs) (listToFin row.m row.ds) = true)
        (h : Fin row.r → (Fin n → ℤ))
        (hcell : HasValidCellFlag hmr v k₀ z bStar (listToFin row.m row.Fs) h row.Dcell)
        {D Nsqf : ℕ} {B_cert : ℚ} {basePrimes tailPrimes : List ℕ} {m k c d N : ℕ}
        {B0 Mn : ℚ} {lamList : List (ℕ × ℚ)} {cells : List CellRow}
        (hp : checkPrimeCert D B_cert tailPrimes m k c d N = true)
        (hb : checkBasePDPrimes D basePrimes tailPrimes Nsqf = true)
        (hrow : row ∈ cells)
        (hlam_ok : checkCellLambda lamList cells = true)
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
        {w : PDWitness}
        (hw : checkPDWitnessCellSharp n B0 Mn lamList Nsqf w = true)
        (hD : D ∣ speedProd v)
        (htail : ∀ q ∈ tailPrimes.toFinset, q ∣ speedProd v)
        (C : Finset (Fin n)) (hk_eq : C.card = w.k)
        (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
        (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
        (t_sub : Fin w.j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
        (hsum_sub : ∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ))
        (hprod_sub : (2 : ℝ) ^ (-(w.j : ℤ)) *
            Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
          ∏ i : Fin w.j, t_sub i) :
        False := by
      rcases checkBasePDPrimes_sound hp hb hD htail with ⟨hP, hNsqf_eq⟩
      rcases hcell with ⟨hdet, horth, hgs, ht_kz, hsat, hh_li, hh_v, hh_z, hD_pos, hD_zero, hD_le⟩
      rcases mem_lamList_of_checkCellLambda hlam_ok hrow with ⟨_, _, _, lam, hlam_mem, hlam_le⟩
      unfold checkPDWitnessCellSharp at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      rcases hw with ⟨⟨hGp, hMn, hMn2, hFj, hj1, hk2, hkn, hgp2, hinner, _hpref_posQ, hNsqf, hdPd, hBpd, hpow⟩, hu⟩
      have hn_pos : 0 < n := by omega
      have hk1 : 0 < w.k := by omega
      set FjQ : ℚ := flagFdelta n w.j w.a
      set th2Q : ℚ := (2 : ℚ) ^ w.j * (FjQ / (w.j : ℚ)) ^ w.j
      set gp2th2Q : ℚ := w.Gp ^ 2 * th2Q
      set isSharp : Bool := decide (gp2th2Q < 1 / (n : ℚ))
      set innerQ : ℚ := ((n - w.k : ℕ) : ℚ) * gp2th2Q / ((w.k : ℚ) * (1 - gp2th2Q))
      set XuQ : ℚ := GcdShiftGen.maxCellPrefPowN n w.k Mn isSharp lamList * innerQ ^ w.k
      set th2R : ℝ := (2 : ℝ) ^ w.j * ((FjQ : ℝ) / (w.j : ℝ)) ^ w.j
      have hth2_eq : (th2Q : ℝ) = th2R := by simp only [th2Q, th2R]; push_cast; rfl
      have hGpR : (0 : ℝ) < (w.Gp : ℝ) := by exact_mod_cast hGp
      have hMnR : (0 : ℝ) < (Mn : ℝ) := by exact_mod_cast hMn
      have hMn2R : 2 * (Mn : ℝ) ≤ 1 := by exact_mod_cast hMn2
      have hjR : (0 : ℝ) < (w.j : ℝ) := Nat.cast_pos.mpr hj1
      have hFjR : (0 : ℝ) < (FjQ : ℝ) := by exact_mod_cast hFj
      have hth2_pos : 0 < th2R := by positivity
      have hgp2_eq : (gp2th2Q : ℝ) = (w.Gp : ℝ) ^ 2 * th2R := by simp only [gp2th2Q]; push_cast [hth2_eq]; rfl
      have hgp2_lt : (w.Gp : ℝ) ^ 2 * th2R < 1 := by rw [← hgp2_eq]; exact_mod_cast hgp2
      have hinner_eq : (innerQ : ℝ) =
          ((n - w.k : ℕ) : ℝ) * ((w.Gp : ℝ) ^ 2 * th2R) / ((w.k : ℝ) * (1 - (w.Gp : ℝ) ^ 2 * th2R)) := by
        simp only [innerQ]; push_cast [hgp2_eq]; rfl
      have hinner_pos : (0 : ℝ) < (innerQ : ℝ) := by exact_mod_cast hinner
      have hlam_geR : (row.Dcell : ℝ) / (∏ i : Fin row.m, (listToFin row.m row.ds i : ℝ)) ≤ (lam : ℝ) := by
        have h1 : (((row.Dcell : ℚ) / (∏ i : Fin row.m, listToFin row.m row.ds i) : ℚ) : ℝ) ≤ (lam : ℝ) := by
          exact_mod_cast hlam_le
        simpa using h1
      rcases (Staged.checkPool_iff (listToFin row.m row.Fs) (listToFin row.m row.ds)).mp hpool with ⟨hds_pos, _, _⟩
      have hds_prod_pos : (0 : ℝ) < ∏ i : Fin row.m, (listToFin row.m row.ds i : ℝ) :=
        Finset.prod_pos fun i _ => hds_pos i
      have hlam_pos : (0 : ℝ) < (lam : ℝ) :=
        lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hD_pos) hds_prod_pos) hlam_geR
      have hlamQ_pos : (0 : ℚ) < lam := by exact_mod_cast hlam_pos
      have hNq_pos : (0 : ℚ) < (Nsqf : ℚ) * w.Gp ^ (w.k - 1) := by positivity
      have hlog_pd := log_rat_gt_of_cert_sub_rat w.mPd w.kPd w.cPd w.dPd B0
        ((Nsqf : ℚ) * w.Gp ^ (w.k - 1)) hdPd hNq_pos hBpd hpow
      have hPD_Gp : (B0 : ℝ) ≤ Real.log (Nsqf : ℝ) + ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ) := by
        have hNsqfR : (0 : ℝ) < (Nsqf : ℝ) := Nat.cast_pos.mpr hNsqf
        have hlog_pd_eq : Real.log (((Nsqf : ℚ) * w.Gp ^ (w.k - 1) : ℚ) : ℝ) =
            Real.log (Nsqf : ℝ) + ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ) := by
          push_cast
          rw [Real.log_mul hNsqfR.ne' (pow_pos hGpR _).ne', Real.log_pow]
          have hk1' : ((w.k - 1 : ℕ) : ℝ) = (w.k : ℝ) - 1 := by
            simpa using Nat.cast_sub (Nat.one_le_of_lt hk2)
          rw [hk1']
        rw [← hlog_pd_eq]
        exact hlog_pd.le
      have hXu_log := Staged.half_mul_log_lt_of_checkRatLogCert hu
      have hXu_log' : ((1 : ℝ) / 2) * Real.log (XuQ : ℝ) < (B0 : ℝ) := by simpa using hXu_log
      have hth2_div : th2R = (2 : ℝ) ^ w.j * ((FjQ : ℝ) / (w.j : ℝ)) ^ w.j / (1 : ℝ) := by
        dsimp [th2R]; simp
      have hd_pos : (0 : ℝ) < (d_div : ℝ) := Nat.cast_pos.mpr hd
      let prefQ : ℚ := GcdShiftGen.rankPrefPowN n w.k Mn isSharp row.r lam
      have hprefQ_pos : 0 < prefQ := by
        dsimp [prefQ, GcdShiftGen.rankPrefPowN]
        have he_posQ : (0 : ℚ) < ((n - w.k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have hk_posQ : (0 : ℚ) < (w.k : ℚ) := Nat.cast_pos.mpr hk1
        split_ifs <;> positivity
      have hprefR_pos : (0 : ℝ) < (prefQ : ℝ) := by exact_mod_cast hprefQ_pos
      have hpref_leQ : prefQ ≤ GcdShiftGen.maxCellPrefPowN n w.k Mn isSharp lamList :=
        GcdShiftGen.rankPrefPowN_le_maxCellPrefPowN hlam_mem
      let prefR : ℝ := 4 * (n : ℝ) ^ 2 * (prefQ : ℝ) ^ ((1 : ℝ) / (n : ℝ))
      have hprefR_val_pos : 0 < prefR := by
        dsimp [prefR]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos hprefR_pos _)
      have hGp_U : U_bound n w.k prefR 1 th2R (w.Gp : ℝ) ≤ (B0 : ℝ) := by
        rw [← half_mul_log_eq_U_bound hn_pos hk1 hkn hprefR_pos hth2_pos hGpR hgp2_lt]
        have hpref_leR : (prefQ : ℝ) ≤ (GcdShiftGen.maxCellPrefPowN n w.k Mn isSharp lamList : ℝ) := by
          exact_mod_cast hpref_leQ
        have harg_le : (prefQ : ℝ) * (innerQ : ℝ) ^ w.k ≤ (XuQ : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hpref_leR (pow_nonneg hinner_pos.le w.k)
          refine h1.trans_eq ?_
          simp only [XuQ]; push_cast; rfl
        have hlhs_pos : 0 < (prefQ : ℝ) * (innerQ : ℝ) ^ w.k :=
          mul_pos hprefR_pos (pow_pos hinner_pos w.k)
        have hlog_le : ((1 : ℝ) / 2) * Real.log ((prefQ : ℝ) * (innerQ : ℝ) ^ w.k) ≤
            ((1 : ℝ) / 2) * Real.log (XuQ : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hlhs_pos harg_le) (by norm_num)
        have hfin := hlog_le.trans hXu_log'.le
        simpa [hinner_eq] using hfin
      by_cases hsharp : gp2th2Q < 1 / (n : ℚ)
      · have hsh_true : isSharp = true := decide_eq_true hsharp
        have hgp2_inv_n : (w.Gp : ℝ) ^ 2 * th2R < 1 / (n : ℝ) := by
          have h1 : ((1 / (n : ℚ) : ℚ) : ℝ) = 1 / (n : ℝ) := by push_cast; rfl
          rw [← hgp2_eq, ← h1]; exact_mod_cast hsharp
        by_cases hcmp : (w.Gp : ℝ) ≤ (d_div : ℝ)
        · have hP_prod : ∀ q ∈ (basePrimes ++ tailPrimes).toFinset, q.Prime ∧ q ∣ ∏ i : Fin n, v i :=
            fun q hq => by simpa [Staged.speedProd_eq_prod] using hP q hq
          have hm1 : 1 ≤ C.card := by omega
          have hwaste := Staged.waste_log v hv (basePrimes ++ tailPrimes).toFinset hP_prod d_div hd C hdiv hm1
          have hP_eqR : ((∏ q ∈ (basePrimes ++ tailPrimes).toFinset, q : ℕ) : ℝ) = (Nsqf : ℝ) := by
            exact_mod_cast hNsqf_eq
          rw [hk_eq, hP_eqR] at hwaste
          have hlog_le : Real.log (w.Gp : ℝ) ≤ Real.log (d_div : ℝ) := Real.log_le_log hGpR hcmp
          have hk1_nn : (0 : ℝ) ≤ (w.k : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (w.k : ℝ) := Nat.ofNat_le_cast.mpr hk2
            linarith
          have hmul_le : ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ) ≤ ((w.k : ℝ) - 1) * Real.log (d_div : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le hk1_nn
          rw [← Staged.speedProd_eq_prod] at hwaste
          linarith
        · push Not at hcmp
          have hd_sq_lt : (d_div : ℝ) ^ 2 < (w.Gp : ℝ) ^ 2 :=
            pow_lt_pow_left₀ hcmp hd_pos.le (by decide)
          have hd_lt_inv_n : (d_div : ℝ) ^ 2 * th2R < 1 / (n : ℝ) :=
            (mul_lt_mul_of_pos_right hd_sq_lt hth2_pos).trans hgp2_inv_n
          have hd_lt1 : (d_div : ℝ) ^ 2 * th2R < 1 :=
            (mul_lt_mul_of_pos_right hd_sq_lt hth2_pos).trans hgp2_lt
          have hU_le : (d_div : ℝ) ^ 2 * th2R < 1 →
              Real.log (speedProd v : ℝ) ≤ U_bound n w.k prefR 1 th2R (d_div : ℝ) := by
            intro _
            have hbound_sh := FlagGeometry.log_prod_le_cell_sharp hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
              hdet bStar horth hgs ht_kz (listToFin row.m row.Fs) (listToFin row.m row.ds) hpool hsat
              h hh_li hh_v hh_z hD_pos hD_zero hD_le hlam_geR C hk_eq t_sub ht_sub hMnR hMn2R hMn_bound
              hFjR zero_lt_one hd_pos hth2_div hd_lt_inv_n hsum_sub (by simpa using hprod_sub)
            have hbound_am := FlagGeometry.log_prod_le_cell_amgm hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
              hdet bStar horth hgs ht_kz (listToFin row.m row.Fs) (listToFin row.m row.ds) hpool hsat
              h hh_li hh_v hh_z hD_pos hD_zero hD_le hlam_geR C hk_eq t_sub ht_sub
              hFjR zero_lt_one hd_pos hth2_div hd_lt1 hsum_sub (by simpa using hprod_sub)
            rw [← half_mul_log_eq_U_bound hn_pos hk1 hkn hprefR_pos hth2_pos hd_pos hd_lt1]
            by_cases hr0 : row.r = 0
            · set shR : ℝ := (lam : ℝ) ^ n * (Mn : ℝ) ^ ((n - w.k) - 1) / ((2 : ℝ) ^ w.k * ((n - w.k : ℕ) : ℝ) ^ w.k)
              set amR : ℝ := (lam : ℝ) ^ n / ((2 : ℝ) ^ (n - 1) * ((n - w.k : ℕ) : ℝ) ^ n)
              have hpref_min : (prefQ : ℝ) = min shR amR := by
                dsimp only [prefQ, GcdShiftGen.rankPrefPowN]
                simp only [hr0, ↓reduceIte, hsh_true, Rat.cast_min]
                push_cast [shR, amR]; rfl
              rw [hpref_min]
              rcases min_choice shR amR with hmin | hmin
              · rw [hmin]; simpa [shR, hr0] using hbound_sh
              · rw [hmin]; simpa [amR, hr0] using hbound_am
            · set shR : ℝ := (lam : ℝ) ^ n * (2 : ℝ) ^ ((n - w.k) + row.r - min row.r (n - w.k)) *
                  (Mn : ℝ) ^ ((n - w.k) - min row.r (n - w.k)) / ((n - w.k : ℕ) : ℝ) ^ w.k
              set amR : ℝ := (lam : ℝ) ^ n * (2 : ℝ) ^ row.r / ((n - w.k : ℕ) : ℝ) ^ n
              have hpref_min : (prefQ : ℝ) = min shR amR := by
                dsimp only [prefQ, GcdShiftGen.rankPrefPowN]
                simp only [hr0, ↓reduceIte, hsh_true, Rat.cast_min]
                push_cast [shR, amR]; rfl
              rw [hpref_min]
              rcases min_choice shR amR with hmin | hmin
              · rw [hmin]; simpa [shR, hr0] using hbound_sh
              · rw [hmin]; simpa [amR, hr0] using hbound_am
          exact heavy_class_closed_PD_speedProd hk2 hkn v hv (basePrimes ++ tailPrimes).toFinset hP
            C hk_eq d_div hd hdiv (logNL := Real.log (Nsqf : ℝ)) (by rw [hNsqf_eq])
            hprefR_val_pos zero_lt_one hth2_pos hGpR hprior hPD_Gp hgp2_lt hGp_U hU_le
      · have hsh_false : isSharp = false := decide_eq_false hsharp
        have hU_le : (d_div : ℝ) ^ 2 * th2R < 1 →
            Real.log (speedProd v : ℝ) ≤ U_bound n w.k prefR 1 th2R (d_div : ℝ) := by
          intro hd_lt
          have hbound_am := FlagGeometry.log_prod_le_cell_amgm hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
            hdet bStar horth hgs ht_kz (listToFin row.m row.Fs) (listToFin row.m row.ds) hpool hsat
            h hh_li hh_v hh_z hD_pos hD_zero hD_le hlam_geR C hk_eq t_sub ht_sub
            hFjR zero_lt_one hd_pos hth2_div hd_lt hsum_sub (by simpa using hprod_sub)
          rw [← half_mul_log_eq_U_bound hn_pos hk1 hkn hprefR_pos hth2_pos hd_pos hd_lt]
          have hpref_eqR : (prefQ : ℝ) =
              if row.r = 0 then (lam : ℝ) ^ n / ((2 : ℝ) ^ (n - 1) * ((n - w.k : ℕ) : ℝ) ^ n)
              else (lam : ℝ) ^ n * (2 : ℝ) ^ row.r / ((n - w.k : ℕ) : ℝ) ^ n := by
            dsimp only [prefQ, GcdShiftGen.rankPrefPowN]
            by_cases hr0 : row.r = 0 <;> simp [hr0, hsh_false]
          rw [hpref_eqR]
          exact hbound_am
        exact heavy_class_closed_PD_speedProd hk2 hkn v hv (basePrimes ++ tailPrimes).toFinset hP
          C hk_eq d_div hd hdiv (logNL := Real.log (Nsqf : ℝ)) (by rw [hNsqf_eq])
          hprefR_val_pos zero_lt_one hth2_pos hGpR hprior hPD_Gp hgp2_lt hGp_U hU_le

    /-- Two-stage cell-table closure wrapper connecting verified `List CellRow` tables directly into
    `TorusRpp.staged_cells_pb_pd_closure`. -/
    theorem pb_pd_closure_of_tables {n S₁ S₂ : ℕ}
        (cells₁ cells₂ : List CellRow)
        (B_PB B_target B_scen : ℚ) (D : ℕ) (P : Finset ℕ)
        (hfinal₁ : cells₁.all (checkCellRow n B_PB) = true)
        (hfinal₂ : cells₂.all (checkCellRow n B_scen) = true)
        (hnum_tgt : (B_target : ℝ) ≤ Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ))
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
        (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin n, v i)
        (F₁_stage : ℕ → ∀ c : { c : CellRow // c ∈ cells₁ }, Fin c.1.m → ℚ)
        (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
        (B_prior : ℝ) (hprior : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior)
        (hcell₁ : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior →
          ∃ (c : { c : CellRow // c ∈ cells₁ }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
              (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
        (F₂_stage : ℕ → ∀ c : { c : CellRow // c ∈ cells₂ }, Fin c.1.m → ℚ)
        (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
        (hcell₂ : Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) →
          (∀ q ∈ P, q ∣ ∏ i : Fin n, v i) →
          ∃ (c : { c : CellRow // c ∈ cells₂ }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂, (B_target : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
              (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
        Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) ∧
          Real.log (∏ i : Fin n, (v i : ℝ)) < max (B_scen : ℝ) (B_target : ℝ) := by
      have hfin₁ := forall_checkCellFinal_of_all hfinal₁
      have hfin₂ := forall_checkCellFinal_of_all hfinal₂
      exact TorusRpp.staged_cells_pb_pd_closure v hv D P hdvd
        (fun (c : { c : CellRow // c ∈ cells₁ }) => c.1.r)
        (fun (c : { c : CellRow // c ∈ cells₁ }) => c.1.m)
        (fun (c : { c : CellRow // c ∈ cells₁ }) => c.1.X)
        F₁_stage (fun c => listToFin c.1.m c.1.ds) (fun c => c.1.B') B_PB (fun c => c.1.cert)
        B_prior hprior hcell₁ (fun c => by rw [hF₁_end c]; exact hfin₁ c.1 c.2)
        (fun (c : { c : CellRow // c ∈ cells₂ }) => c.1.r)
        (fun (c : { c : CellRow // c ∈ cells₂ }) => c.1.m)
        (fun (c : { c : CellRow // c ∈ cells₂ }) => c.1.X)
        F₂_stage (fun c => listToFin c.1.m c.1.ds) (fun c => c.1.B') B_target B_scen (fun c => c.1.cert)
        hnum_tgt hcell₂ (fun c => by rw [hF₂_end c]; exact hfin₂ c.1 c.2)

    /-- End-to-end `LonelyRunnerPosInt` endpoint wrapper using verified Stage-1 & Stage-2 `CellRow`
    tables and a verified prime-list threshold. -/
    theorem lonelyRunnerPosInt_of_tables {n S₁ S₂ : ℕ}
        (cells₁ cells₂ : List CellRow)
        (B_PB B_target B_scen : ℚ)
        (D : ℕ) (B_cert : ℚ) (primes : List ℕ) (m_c k_c c_c d_c N_c : ℕ)
        (hp : checkPrimeCert D B_cert primes m_c k_c c_c d_c N_c = true)
        (hB_tgt : B_target ≤ B_cert)
        (hscen_le : B_scen ≤ B_target)
        (hfinal₁ : cells₁.all (checkCellRow n B_PB) = true)
        (hfinal₂ : cells₂.all (checkCellRow n B_scen) = true)
        (hD : ∀ v : Fin n → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
        (hq : ∀ v : Fin n → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes.toFinset, q ∣ speedProd v)
        (F₁_stage : ℕ → ∀ c : { c : CellRow // c ∈ cells₁ }, Fin c.1.m → ℚ)
        (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
        (B_prior : ℝ)
        (hprior : ∀ v : Fin n → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            Real.log (speedProd v : ℝ) < B_prior)
        (hcell₁ : ∀ v : Fin n → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          Real.log (speedProd v : ℝ) < B_prior →
          ∃ (c : { c : CellRow // c ∈ cells₁ }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
        (F₂_stage : ℕ → ∀ c : { c : CellRow // c ∈ cells₂ }, Fin c.1.m → ℚ)
        (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
        (hcell₂ : ∀ v : Fin n → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          Real.log (speedProd v : ℝ) < (B_PB : ℝ) →
          (∀ q ∈ primes.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ cells₂ }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
      rcases checkPrimeCert_sound D B_cert primes m_c k_c c_c d_c N_c hp with ⟨_, hP, _, hgt⟩
      have hfin₁ := forall_checkCellFinal_of_all hfinal₁
      have hfin₂ := forall_checkCellFinal_of_all hfinal₂
      have hmax : max (B_scen : ℝ) (B_target : ℝ) <
          Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) := by
        have hs : (B_scen : ℝ) ≤ (B_target : ℝ) := by exact_mod_cast hscen_le
        have ht : (B_target : ℝ) ≤ (B_cert : ℝ) := by exact_mod_cast hB_tgt
        rw [max_eq_right hs]
        exact lt_of_le_of_lt ht hgt
      exact TorusRpp.lonelyRunnerPosInt_of_staged_cells_pb_pd D primes.toFinset hP hD hq
        (fun (c : { c : CellRow // c ∈ cells₁ }) => c.1.r)
        (fun (c : { c : CellRow // c ∈ cells₁ }) => c.1.m)
        (fun (c : { c : CellRow // c ∈ cells₁ }) => c.1.X)
        F₁_stage (fun c => listToFin c.1.m c.1.ds) (fun c => c.1.B') B_PB (fun c => c.1.cert)
        B_prior hprior hcell₁ (fun c => by rw [hF₁_end c]; exact hfin₁ c.1 c.2)
        (fun (c : { c : CellRow // c ∈ cells₂ }) => c.1.r)
        (fun (c : { c : CellRow // c ∈ cells₂ }) => c.1.m)
        (fun (c : { c : CellRow // c ∈ cells₂ }) => c.1.X)
        F₂_stage (fun c => listToFin c.1.m c.1.ds) (fun c => c.1.B') B_target B_scen (fun c => c.1.cert)
        hcell₂ (fun c => by rw [hF₂_end c]; exact hfin₂ c.1 c.2) hmax

    /-- Stage-2 contradiction wrapper given a verified `Real.log (speedProd v : ℝ) < (B_PB : ℝ)` prior. -/
    theorem staged_pd_closure_of_table {n S₂ : ℕ}
        (cells₂ : List CellRow)
        (B_PB B_target B_scen : ℚ)
        (D : ℕ) (B_cert : ℚ) (primes : List ℕ) (m_c k_c c_c d_c N_c : ℕ)
        (hp : checkPrimeCert D B_cert primes m_c k_c c_c d_c N_c = true)
        (hB_tgt : B_target ≤ B_cert)
        (hscen_le : B_scen ≤ B_target)
        (hfinal₂ : cells₂.all (checkCellRow n B_scen) = true)
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
        (hdvd : (D * ∏ q ∈ primes.toFinset, q) ∣ speedProd v)
        (hPB : Real.log (speedProd v : ℝ) < (B_PB : ℝ))
        (F₂_stage : ℕ → ∀ c : { c : CellRow // c ∈ cells₂ }, Fin c.1.m → ℚ)
        (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
        (hcell₂ : Real.log (speedProd v : ℝ) < (B_PB : ℝ) →
          (∀ q ∈ primes.toFinset, q ∣ speedProd v) →
          ∃ (c : { c : CellRow // c ∈ cells₂ }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
        False := by
      classical
      rcases checkPrimeCert_sound D B_cert primes m_c k_c c_c d_c N_c hp with ⟨_, _, _, hgt⟩
      have hfin₂ := forall_checkCellFinal_of_all hfinal₂
      have hdvd_prod : (D * ∏ q ∈ primes.toFinset, q) ∣ ∏ i : Fin n, v i := by
        simpa [Staged.speedProd_eq_prod] using hdvd
      have hP_dvd : ∀ q ∈ primes.toFinset, q ∣ speedProd v := by
        intro q hq
        have h1 := (TorusRpp.dvd_and_mem_dvd_of_mul_prod_dvd hdvd_prod).2 q hq
        simpa [Staged.speedProd_eq_prod] using h1
      rcases hcell₂ hPB hP_dvd with ⟨c, tSum, hsec, h0_uncond, hstep_S⟩
      set L : ℝ := Real.log (speedProd v : ℝ)
      let Sat : (Fin c.1.m → ℝ) → Prop := fun G => ∀ j : Fin c.1.m, G j ≤ tSum j
      let F : ℕ → Fin c.1.m → ℝ := fun s j => (F₂_stage (min s S₂) c j : ℝ)
      let Bound : (Fin c.1.m → ℝ) → ℝ :=
        fun G => if ∀ j : Fin c.1.m, (F₂_stage S₂ c j : ℝ) ≤ G j then (c.1.B' : ℝ) else L + 1
      have h0 : (B_target : ℝ) ≤ L → Sat (F 0) := by
        intro _ j
        change (F₂_stage (min 0 S₂) c j : ℝ) ≤ tSum j
        rw [Nat.zero_min]
        exact h0_uncond j
      have hstep : ∀ s : ℕ, (B_target : ℝ) ≤ L → Sat (F s) → Sat (F (s + 1)) := by
        intro s hBL hsat
        by_cases hs : s < S₂
        · have hmin1 : min s S₂ = s := Nat.min_eq_left hs.le
          have hmin2 : min (s + 1) S₂ = s + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hs)
          intro j
          change (F₂_stage (min (s + 1) S₂) c j : ℝ) ≤ tSum j
          rw [hmin2]
          refine hstep_S s hs hBL (fun i => ?_) j
          have hi := hsat i
          change (F₂_stage (min s S₂) c i : ℝ) ≤ tSum i at hi
          rwa [hmin1] at hi
        · have hmin_eq : min (s + 1) S₂ = min s S₂ := by
            have hle : S₂ ≤ s := Nat.le_of_not_lt hs
            rw [Nat.min_eq_right hle, Nat.min_eq_right (hle.trans (Nat.le_succ s))]
          intro j
          change (F₂_stage (min (s + 1) S₂) c j : ℝ) ≤ tSum j
          rw [hmin_eq]
          exact hsat j
      have hbound : ∀ G : Fin c.1.m → ℝ, Sat G → L < Bound G := by
        intro G hG
        dsimp only [Bound]
        split_ifs with hFG
        · have hsatS : ∀ j : Fin c.1.m, (F₂_stage S₂ c j : ℝ) ≤ tSum j :=
            fun j => (hFG j).trans (hG j)
          have hchk : Staged.checkCellFinal n c.1.r c.1.m c.1.X (F₂_stage S₂ c)
              (listToFin c.1.m c.1.ds) c.1.B' B_scen c.1.cert = true := by
            rw [hF₂_end c]; exact hfin₂ c.1 c.2
          simpa [L, Staged.cast_speedProd_eq_prod] using
            (Staged.log_prod_lt_of_checkCellFinal v hsec hsatS hchk).1
        · linarith
      have hclosure := Staged.staged_closure L (B_target : ℝ) Sat F Bound h0 hstep hbound S₂
      have hFS : Bound (F S₂) = (c.1.B' : ℝ) := by
        dsimp only [Bound, F]
        have htriv : ∀ j : Fin c.1.m, (F₂_stage S₂ c j : ℝ) ≤ (F₂_stage (min S₂ S₂) c j : ℝ) := by
          intro j; rw [Nat.min_self]
        split_ifs
        rfl
      rw [hFS] at hclosure
      have hB'B : (c.1.B' : ℝ) ≤ (B_scen : ℝ) := by
        have hchk := hfin₂ c.1 c.2
        unfold Staged.checkCellFinal at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        exact_mod_cast hchk.1.2
      have hmax_lt : max (B_scen : ℝ) (B_target : ℝ) <
          Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) := by
        have hs : (B_scen : ℝ) ≤ (B_target : ℝ) := by exact_mod_cast hscen_le
        have ht : (B_target : ℝ) ≤ (B_cert : ℝ) := by exact_mod_cast hB_tgt
        rw [max_eq_right hs]
        exact lt_of_le_of_lt ht hgt
      have hlog_le : Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) ≤ L := by
        have hle := (TorusRpp.log_mul_prod_le_log_prod v hv D primes.toFinset hdvd_prod).2
        simpa [L, Staged.cast_speedProd_eq_prod] using hle
      have hL_lt : L < max (B_scen : ℝ) (B_target : ℝ) := by
        rw [max_comm]
        exact lt_of_lt_of_le hclosure (max_le_max (le_refl (B_target : ℝ)) hB'B)
      linarith

    end CellAndPDInfra

    end LonelyRunner.StagedCells
    """)


def emit_section4_schur_riesz(meta: Dict[str, Any], cases_to_emit: Sequence[int]) -> str:
    out: List[str] = []
    out.append("/-! ## §4  Extended Schur AM-GM `H(n, r)` Certificates, `rieszDelta` Bounds & Tier B Bridges -/")
    out.append("")
    out.append("namespace LonelyRunner")
    out.append("")
    out.append("section ExtendedSchurAMGM")
    out.append("")
    out.append("open scoped BigOperators")
    out.append("set_option exponentiation.threshold 2048")
    out.append("")

    certs = meta["schur_amgm_certs_extended"]
    for key, p in certs.items():
        n, r = int(p["n"]), int(p["r"])
        m = n - 1 - r
        thm_name = f"schur_H_{NLOWER[n]}_r{r}"
        out.append(textwrap.dedent(f"""\
        /-- Extended Schur AM-GM certificate for `H({n}, {r}) ≥ {p['Hnum']} / {p['Hden']}` (`K = {p['K']}`). -/
        theorem {thm_name} : ∀ (u : Fin {n} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
            (((({p['Hnum']} : ℚ) / {p['Hden']} : ℚ) : ℝ)) * (∏ i : Fin {n}, u i) ^ ((2 : ℝ) / {n}) ≤
              (∑ i : Fin {n}, u i ^ 2) * ∏ j : Fin {m}, shapeQ (u ⟨{r + 1} + j.1, by omega⟩) := by
          intro u hu0 hu
          exact schur_amgm_cert (n := {n}) (r := {r}) (K := {p['K']}) (Hnum := {p['Hnum']}) (Hden := {p['Hden']})
            (Lnum := {p['Lnum']}) (Lden := {p['Lden']}) (Unum := {p['Unum']}) (Uden := {p['Uden']})
            (qLnum := {p['qLnum']}) (qLden := {p['qLden']})
            (Bnum := {p['Bnum']}) (Bden := {p['Bden']}) (Bmnum := {p['Bmnum']}) (Bmden := {p['Bmden']})
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by decide) (by decide) (by decide) u hu0 hu
        """))

    out.append(textwrap.dedent("""\
    /-- Rational lower bound `rieszDelta 19 ≥ 10431 / 1000` (`k = 20`). -/
    theorem rieszDelta_nineteen_ge : (((10431 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 19 := by
      refine rieszDelta_ge_of_hi (n := 19) (x_hi := 6283186 / 20000000) (d_lo := 10431 / 1000) (by omega)
        (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
      have hpi := Real.pi_lt_d6
      push_cast; linarith

    /-- Rational lower bound `rieszDelta 20 ≥ 12008 / 1000` (`k = 21`). -/
    theorem rieszDelta_twenty_ge : (((12008 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 20 := by
      refine rieszDelta_ge_of_hi (n := 20) (x_hi := 6283186 / 21000000) (d_lo := 12008 / 1000) (by omega)
        (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
      have hpi := Real.pi_lt_d6
      push_cast; linarith

    /-- Universal `scaled171` clearance margin (`n ≥ 15`) imported from `FlagGeometry`. -/
    abbrev scaled_clearance_ge_quarter_margin_of_ge_15 :=
      @FlagGeometry.scaled_clearance_ge_quarter_margin_of_ge_15
    """))

    out.append(r"""
private lemma rpow_div_nat_pow_nat {x : ℝ} (hx : 0 ≤ x) (e D : ℕ) (hD : D ≠ 0) :
    (x ^ ((e : ℝ) / (D : ℝ))) ^ D = x ^ e := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, div_mul_cancel₀ _ hD_pos.ne', Real.rpow_natCast]

private lemma finset_prod_rpow_nn {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma shapeQ_le_two {z : ℝ} : shapeQ z ≤ 2 := by
  unfold shapeQ
  nlinarith [sq_nonneg (1 - z)]
private lemma shapeQ_pos_of_unit {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 < shapeQ z := by
  unfold shapeQ; nlinarith
private lemma shapeQ_mono_of_unit {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    shapeQ a ≤ shapeQ b := by
  unfold shapeQ; nlinarith

private lemma sum_fin4_step {n : ℕ} (hn : 5 ≤ n) (f : Fin n → ℝ) :
    ∑ k : Fin 4, f ⟨k.1 + 1, by omega⟩ =
      f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
  rw [Fin.sum_univ_four]; rfl

private lemma prod_fin4_step {n : ℕ} (hn : 5 ≤ n) (f : Fin n → ℝ) :
    ∏ k : Fin 4, f ⟨k.1 + 1, by omega⟩ =
      f ⟨1, by omega⟩ * f ⟨2, by omega⟩ * f ⟨3, by omega⟩ * f ⟨4, by omega⟩ := by
  rw [Fin.prod_univ_four]; rfl

private lemma sum_fin5_zero {n : ℕ} (hn : 5 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin 5, f ⟨i.1, by omega⟩ =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
  rw [Fin.sum_univ_five]; rfl

private lemma prod_fin5_zero {n : ℕ} (hn : 5 ≤ n) (f : Fin n → ℝ) :
    ∏ i : Fin 5, f ⟨i.1, by omega⟩ =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * f ⟨2, by omega⟩ * f ⟨3, by omega⟩ * f ⟨4, by omega⟩ := by
  rw [Fin.prod_univ_five]; rfl

def shapeQRat (z : ℚ) : ℚ := 1 + 2 * z - z * z

private lemma rat_cast_shapeQRat (q : ℚ) : ((shapeQRat q : ℚ) : ℝ) = shapeQ (q : ℝ) := by
  simp only [shapeQRat, Rat.cast_sub, Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat]
  unfold shapeQ; ring

structure R4Sum1Cert where
  n : ℕ
  Hlo_num : ℕ
  Hlo_den : ℕ
  dmul : ℕ
  k0 : ℕ
  k12 : ℕ
  kt : ℕ
  L_num : ℕ
  L_den : ℕ
  U_num : ℕ
  U_den : ℕ
  B_num : ℕ
  B_den : ℕ
  C1_num : ℕ
  C1_den : ℕ
  C2_num : ℕ
  C2_den : ℕ
  deriving DecidableEq, Repr

def checkR4Sum1Cert (c : R4Sum1Cert) : Bool :=
  let D := c.n * c.dmul
  let D2 := D / 2
  let m := c.n - 5
  let Hlo : ℚ := c.Hlo_num / c.Hlo_den
  let L : ℚ := c.L_num / c.L_den
  let U : ℚ := c.U_num / c.U_den
  let B : ℚ := c.B_num / c.B_den
  let C1 : ℚ := c.C1_num / c.C1_den
  let C2 : ℚ := c.C2_num / c.C2_den
  let p : ℚ := (2 * c.dmul - 2 * c.kt : ℚ) / D
  let qL := shapeQRat L
  (6 ≤ c.n) && (0 < c.Hlo_den) && (0 < c.Hlo_num) &&
  (0 < c.dmul) && (D % 2 == 0) &&
  (2 * c.dmul ≤ c.k12) && (1 ≤ c.kt) && (c.kt < c.dmul) && (0 < c.k0) &&
  (c.k0 + c.k12 + 2 * c.dmul + m * c.kt == D) &&
  (0 < c.L_den) && (0 < c.U_den) && (0 < c.B_den) && (0 < c.C1_den) && (0 < c.C2_den) &&
  decide (0 < p) && decide (p < 1) &&
  decide (0 < L) && decide (L < U) && decide (U < 1) &&
  decide (0 < (2 - p) * L ^ 2 - 2 * (1 - p) * L + p) &&
  decide ((2 - p) * U ^ 2 - 2 * (1 - p) * U + p < 0) &&
  decide ((2 - p) * U ≤ 1 - p) &&
  decide ((1 : ℚ) / 2 ≤ B) &&
  decide (U ^ (2 * c.dmul - 2 * c.kt) ≤ (B * qL) ^ D) &&
  decide (B ^ m ≤ C1) &&
  decide ((Hlo * C1) ^ 2 ≤ C2) &&
  decide (C2 ^ D2 * ((c.k0 : ℚ) / D) ^ c.k0 * ((2 * c.k12 : ℚ) / D) ^ c.k12 *
    ((c.kt : ℚ) / D) ^ (m * c.kt) ≤ (2 : ℚ) ^ (4 * c.dmul) * (c.n : ℚ) ^ (2 * c.dmul))

private lemma r4_sum1_pair_bound (u1 u2 dR dmulR k12R nR : ℝ)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hsum : 1 ≤ u1 + u2)
    (hdR : 0 < dR) (hdmulR : 0 < dmulR) (hk12R : 0 < k12R) (hnR : 0 < nR)
    (hdR_eq : dR = nR * dmulR) (hk_le : 2 * dmulR ≤ k12R) :
    (dR / (2 * k12R)) ^ (k12R / dR) * (2 : ℝ) ^ ((4 * dmulR) / dR) *
      (u1 * u2) ^ ((2 : ℝ) / nR) ≤
    ((u1 ^ 2 + u2 ^ 2) / (k12R / dR)) ^ (k12R / dR) := by
  let p2n : ℝ := (2 : ℝ) / nR
  have hp2n_nn : 0 ≤ p2n := by positivity
  let s := (u1 + u2) / 2
  have hs_ge : (1 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hu12_sq : 2 * s ^ 2 ≤ u1 ^ 2 + u2 ^ 2 := by
    dsimp only [s]; nlinarith [sq_nonneg (u1 - u2)]
  have hu12_prod : u1 * u2 ≤ s ^ 2 := by
    dsimp only [s]; nlinarith [sq_nonneg (u1 - u2)]
  have h1 : (2 * s ^ 2 / (k12R / dR)) ^ (k12R / dR) ≤
      ((u1 ^ 2 + u2 ^ 2) / (k12R / dR)) ^ (k12R / dR) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hu12_sq (by positivity)) (by positivity)
  have h2 : (u1 * u2) ^ p2n ≤ (s ^ 2) ^ p2n :=
    Real.rpow_le_rpow (mul_nonneg hu1 hu2) hu12_prod hp2n_nn
  have h3 : (2 * s ^ 2 / (k12R / dR)) ^ (k12R / dR) =
      (dR / (2 * k12R)) ^ (k12R / dR) * (2 * s) ^ ((2 * k12R) / dR) := by
    rw [show 2 * s ^ 2 / (k12R / dR) = (dR / (2 * k12R)) * (2 * s) ^ (2 : ℝ) by
      rw [Real.rpow_two]; field_simp [hk12R.ne', hdR.ne']]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have h4 : (s ^ 2) ^ p2n = (1 / 2 : ℝ) ^ (2 * p2n) * (2 * s) ^ (2 * p2n) := by
    rw [show s ^ 2 = (1 / 2 : ℝ) ^ (2 : ℝ) * (2 * s) ^ (2 : ℝ) by rw [Real.rpow_two, Real.rpow_two]; ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), mul_comm (2 : ℝ) p2n]
  have h2p2n : 2 * p2n = (4 * dmulR) / dR := by
    dsimp only [p2n]
    rw [show (2 : ℝ) * (2 / nR) = 4 / nR by ring, hdR_eq, ← mul_div_mul_right (4 : ℝ) nR hdmulR.ne']
  have h5 : (2 * s) ^ ((4 * dmulR) / dR) ≤ (2 * s) ^ ((2 * k12R) / dR) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith)
      (div_le_div_of_nonneg_right (by linarith) hdR.le)
  have hinv2 : (2 : ℝ) ^ ((4 * dmulR) / dR) * (1 / 2 : ℝ) ^ ((4 * dmulR) / dR) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  calc (dR / (2 * k12R)) ^ (k12R / dR) * (2 : ℝ) ^ ((4 * dmulR) / dR) * (u1 * u2) ^ p2n
      ≤ (dR / (2 * k12R)) ^ (k12R / dR) * (2 : ℝ) ^ ((4 * dmulR) / dR) * (s ^ 2) ^ p2n :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (dR / (2 * k12R)) ^ (k12R / dR) *
          ((2 : ℝ) ^ ((4 * dmulR) / dR) * (1 / 2 : ℝ) ^ ((4 * dmulR) / dR)) *
          (2 * s) ^ ((4 * dmulR) / dR) := by rw [h4, h2p2n]; ring
    _ = (dR / (2 * k12R)) ^ (k12R / dR) * (2 * s) ^ ((4 * dmulR) / dR) := by rw [hinv2, mul_one]
    _ ≤ (dR / (2 * k12R)) ^ (k12R / dR) * (2 * s) ^ ((2 * k12R) / dR) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ ≤ ((u1 ^ 2 + u2 ^ 2) / (k12R / dR)) ^ (k12R / dR) := h3 ▸ h1

private lemma r4_sum1_prod_split (n : ℕ) [NeZero n] (hn6 : 6 ≤ n) (u : Fin n → ℝ)
    (hu0 : u 0 = 1) (hu_nn : ∀ i, 0 ≤ u i) :
    (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (u ⟨1, by omega⟩ * u ⟨2, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)) *
        u ⟨3, by omega⟩ ^ ((2 : ℝ) / (n : ℝ)) * u ⟨4, by omega⟩ ^ ((2 : ℝ) / (n : ℝ)) *
        ∏ j : Fin (n - 5), u ⟨5 + j.1, by omega⟩ ^ ((2 : ℝ) / (n : ℝ)) := by
  let m : ℕ := n - 5
  have hsp : (∏ i : Fin n, u i) =
      (u ⟨1, by omega⟩ * u ⟨2, by omega⟩) * u ⟨3, by omega⟩ * u ⟨4, by omega⟩ *
        ∏ j : Fin m, u ⟨5 + j.1, by omega⟩ := by
    have heq := Fintype.prod_equiv (finCongr (show n = 5 + m by omega))
      u (fun x => u ⟨x.1, by omega⟩) (fun _ => rfl)
    rw [heq, Fin.prod_univ_add]
    have hh : ∏ i : Fin 5, u ⟨i.1, by omega⟩ =
        (u ⟨1, by omega⟩ * u ⟨2, by omega⟩) * u ⟨3, by omega⟩ * u ⟨4, by omega⟩ := by
      rw [prod_fin5_zero (by omega) u]
      have hi0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
      rw [hi0, hu0, one_mul]
    have hh' : ∏ i : Fin 5, u ⟨(Fin.castAdd m i).1, by omega⟩ =
        ∏ i : Fin 5, u ⟨i.1, by omega⟩ :=
      Finset.prod_congr rfl fun i _ => congrArg u (Fin.ext (by simp [Fin.val_castAdd]))
    have ht' : ∏ j : Fin m, u ⟨(Fin.natAdd 5 j).1, by omega⟩ =
        ∏ j : Fin m, u ⟨5 + j.1, by omega⟩ :=
      Finset.prod_congr rfl fun j _ => congrArg u (Fin.ext (by simp [Fin.val_natAdd]))
    rw [hh', ht', hh]
  rw [hsp, Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg (hu_nn _) (hu_nn _)) (hu_nn _)) (hu_nn _))
      (Finset.prod_nonneg fun _ _ => hu_nn _),
    Real.mul_rpow (mul_nonneg (mul_nonneg (hu_nn _) (hu_nn _)) (hu_nn _)) (hu_nn _),
    Real.mul_rpow (mul_nonneg (hu_nn _) (hu_nn _)) (hu_nn _),
    finset_prod_rpow_nn _ _ _ (fun _ _ => hu_nn _)]

private lemma r4_sum1_const_bound (n D D2 m dmul k0 k12 kt : ℕ)
    (Hlo B C1 C2 : ℝ)
    (hn_pos : 0 < (n : ℝ)) (hD_pos : 0 < (D : ℝ)) (hD_ne : D ≠ 0) (hD_eq2 : D = 2 * D2)
    (hk0_pos : 0 < (k0 : ℝ)) (hk12_pos : 0 < (k12 : ℝ)) (hkt_pos : 0 < (kt : ℝ))
    (hHlo_pos : 0 < Hlo) (hB_pos : 0 < B)
    (hC1 : B ^ m ≤ C1) (hC2 : (Hlo * C1) ^ 2 ≤ C2)
    (hH : C2 ^ D2 * ((k0 : ℝ) / (D : ℝ)) ^ k0 * (2 * (k12 : ℝ) / (D : ℝ)) ^ k12 *
      ((kt : ℝ) / (D : ℝ)) ^ (m * kt) ≤ (2 : ℝ) ^ (4 * dmul) * (n : ℝ) ^ (2 * dmul)) :
    Hlo ≤
      ((D : ℝ) / (k0 : ℝ)) ^ ((k0 : ℝ) / (D : ℝ)) *
      (((D : ℝ) / (2 * (k12 : ℝ))) ^ ((k12 : ℝ) / (D : ℝ)) * (2 : ℝ) ^ ((4 * (dmul : ℝ)) / (D : ℝ))) *
      (n : ℝ) ^ ((dmul : ℝ) / (D : ℝ)) * (n : ℝ) ^ ((dmul : ℝ) / (D : ℝ)) *
      (((D : ℝ) / (kt : ℝ)) ^ ((kt : ℝ) / (D : ℝ)) / B) ^ m := by
  let dR : ℝ := (D : ℝ)
  let dmulR : ℝ := (dmul : ℝ)
  let k0R : ℝ := (k0 : ℝ)
  let k12R : ℝ := (k12 : ℝ)
  let ktR : ℝ := (kt : ℝ)
  let nR : ℝ := (n : ℝ)
  have hk0_d : 0 < k0R / dR := div_pos hk0_pos hD_pos
  have hd_k0 : 0 < dR / k0R := div_pos hD_pos hk0_pos
  have hk12_d : 0 < 2 * k12R / dR := div_pos (mul_pos (by norm_num) hk12_pos) hD_pos
  have hd_k12 : 0 < dR / (2 * k12R) := div_pos hD_pos (mul_pos (by norm_num) hk12_pos)
  have hkt_d : 0 < ktR / dR := div_pos hkt_pos hD_pos
  have hd_kt : 0 < dR / ktR := div_pos hD_pos hkt_pos
  have hnum_pos : 0 < (k0R / dR) ^ (k0R / dR) * (2 * k12R / dR) ^ (k12R / dR) *
      (ktR / dR) ^ ((m : ℝ) * ktR / dR) * B ^ m :=
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hk0_d _) (Real.rpow_pos_of_pos hk12_d _))
      (Real.rpow_pos_of_pos hkt_d _)) (pow_pos hB_pos m)
  rw [← mul_le_mul_iff_right₀ hnum_pos]
  have hinv_k0 : (k0R / dR) ^ (k0R / dR) * (dR / k0R) ^ (k0R / dR) = 1 := by
    rw [← Real.mul_rpow hk0_d.le hd_k0.le,
      show (k0R / dR) * (dR / k0R) = 1 by dsimp only [k0R, dR]; field_simp [hk0_pos.ne', hD_pos.ne'],
      Real.one_rpow]
  have hinv_k12 : (2 * k12R / dR) ^ (k12R / dR) * (dR / (2 * k12R)) ^ (k12R / dR) = 1 := by
    rw [← Real.mul_rpow hk12_d.le hd_k12.le,
      show (2 * k12R / dR) * (dR / (2 * k12R)) = 1 by dsimp only [k12R, dR]; field_simp [hk12_pos.ne', hD_pos.ne'],
      Real.one_rpow]
  have hinv_kt : (ktR / dR) ^ ((m : ℝ) * ktR / dR) * ((dR / ktR) ^ (ktR / dR) / B) ^ m * B ^ m = 1 := by
    rw [div_pow, mul_div_assoc', div_mul_cancel₀ _ (pow_pos hB_pos m).ne',
      ← Real.rpow_natCast ((dR / ktR) ^ (ktR / dR)) m,
      ← Real.rpow_mul hd_kt.le,
      show (ktR / dR) * (m : ℝ) = (m : ℝ) * ktR / dR by ring,
      ← Real.mul_rpow hkt_d.le hd_kt.le,
      show (ktR / dR) * (dR / ktR) = 1 by dsimp only [ktR, dR]; field_simp [hkt_pos.ne', hD_pos.ne'],
      Real.one_rpow]
  have hLHS_pow : (((k0R / dR) ^ (k0R / dR) * (2 * k12R / dR) ^ (k12R / dR) *
      (ktR / dR) ^ ((m : ℝ) * ktR / dR) * B ^ m) * Hlo) ^ D ≤
      (2 : ℝ) ^ (4 * dmul) * nR ^ (2 * dmul) := by
    conv_lhs => simp only [mul_pow]
    rw [rpow_div_nat_pow_nat hk0_d.le k0 D hD_ne,
      rpow_div_nat_pow_nat hk12_d.le k12 D hD_ne,
      show (m : ℝ) * ktR / dR = (((m * kt : ℕ) : ℝ) / dR) by dsimp only [ktR]; push_cast; ring,
      rpow_div_nat_pow_nat hkt_d.le (m * kt) D hD_ne]
    have hB_C2 : (B ^ m) ^ D * Hlo ^ D ≤ C2 ^ D2 := by
      calc (B ^ m) ^ D * Hlo ^ D = (Hlo * B ^ m) ^ D := by ring
        _ ≤ (Hlo * C1) ^ D :=
            pow_le_pow_left₀ (mul_nonneg hHlo_pos.le (pow_nonneg hB_pos.le m))
              (mul_le_mul_of_nonneg_left hC1 hHlo_pos.le) D
        _ = ((Hlo * C1) ^ 2) ^ D2 := by rw [hD_eq2, pow_mul]
        _ ≤ C2 ^ D2 := pow_le_pow_left₀ (sq_nonneg _) hC2 D2
    calc (k0R / dR) ^ k0 * (2 * k12R / dR) ^ k12 * (ktR / dR) ^ (m * kt) *
          (B ^ m) ^ D * Hlo ^ D
        = ((B ^ m) ^ D * Hlo ^ D) * (k0R / dR) ^ k0 *
            (2 * k12R / dR) ^ k12 * (ktR / dR) ^ (m * kt) := by ring
      _ ≤ C2 ^ D2 * (k0R / dR) ^ k0 * (2 * k12R / dR) ^ k12 * (ktR / dR) ^ (m * kt) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hB_C2 (pow_nonneg hk0_d.le k0))
              (pow_nonneg hk12_d.le k12))
            (pow_nonneg hkt_d.le (m * kt))
      _ ≤ (2 : ℝ) ^ (4 * dmul) * nR ^ (2 * dmul) := hH
  have hRHS_eq : ((k0R / dR) ^ (k0R / dR) * (2 * k12R / dR) ^ (k12R / dR) *
      (ktR / dR) ^ ((m : ℝ) * ktR / dR) * B ^ m) *
      ((dR / k0R) ^ (k0R / dR) *
        ((dR / (2 * k12R)) ^ (k12R / dR) * (2 : ℝ) ^ ((4 * dmulR) / dR)) *
        nR ^ (dmulR / dR) * nR ^ (dmulR / dR) *
        ((dR / ktR) ^ (ktR / dR) / B) ^ m) =
      (2 : ℝ) ^ (((4 * dmul : ℕ) : ℝ) / dR) * (nR ^ (dmulR / dR) * nR ^ (dmulR / dR)) := by
    calc _ = ((k0R / dR) ^ (k0R / dR) * (dR / k0R) ^ (k0R / dR)) *
          ((2 * k12R / dR) ^ (k12R / dR) * (dR / (2 * k12R)) ^ (k12R / dR)) *
          ((ktR / dR) ^ ((m : ℝ) * ktR / dR) * ((dR / ktR) ^ (ktR / dR) / B) ^ m * B ^ m) *
          ((2 : ℝ) ^ (((4 * dmul : ℕ) : ℝ) / dR) * (nR ^ (dmulR / dR) * nR ^ (dmulR / dR))) := by
            dsimp only [dmulR]; push_cast; ring
      _ = (2 : ℝ) ^ (((4 * dmul : ℕ) : ℝ) / dR) * (nR ^ (dmulR / dR) * nR ^ (dmulR / dR)) := by
            rw [hinv_k0, hinv_k12, hinv_kt, one_mul, one_mul, one_mul]
  rw [hRHS_eq]
  refine le_of_pow_le_pow_left₀ hD_ne
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _))) ?_
  conv_rhs => simp only [mul_pow]
  rw [rpow_div_nat_pow_nat (by norm_num) (4 * dmul) D hD_ne,
    rpow_div_nat_pow_nat hn_pos.le dmul D hD_ne,
    show nR ^ dmul * nR ^ dmul = nR ^ (2 * dmul) by rw [← pow_add]; congr 1; ring]
  exact hLHS_pow

private lemma r4_sum1_amgm (n D m dmul k0 k12 kt : ℕ) [NeZero n]
    (hn6 : 6 ≤ n) (hm_eq : m = n - 5) (hD_pos : 0 < D) (hdmul_pos : 0 < dmul)
    (hk0_pos : 0 < k0) (hk12_pos : 0 < k12) (hkt_pos : 0 < kt)
    (hsum_k : k0 + k12 + 2 * dmul + m * kt = D)
    (u : Fin n → ℝ) (hu0 : u 0 = 1) :
    ((D : ℝ) / (k0 : ℝ)) ^ ((k0 : ℝ) / (D : ℝ)) *
      ((u ⟨1, by omega⟩ ^ 2 + u ⟨2, by omega⟩ ^ 2) / ((k12 : ℝ) / (D : ℝ))) ^ ((k12 : ℝ) / (D : ℝ)) *
      (u ⟨3, by omega⟩ ^ 2 / ((dmul : ℝ) / (D : ℝ))) ^ ((dmul : ℝ) / (D : ℝ)) *
      (u ⟨4, by omega⟩ ^ 2 / ((dmul : ℝ) / (D : ℝ))) ^ ((dmul : ℝ) / (D : ℝ)) *
      ∏ j : Fin m, (u ⟨5 + j.1, by omega⟩ ^ 2 / ((kt : ℝ) / (D : ℝ))) ^ ((kt : ℝ) / (D : ℝ)) ≤
    ∑ i : Fin n, u i ^ 2 := by
  subst hm_eq
  let dR : ℝ := (D : ℝ)
  let dmulR : ℝ := (dmul : ℝ)
  let k0R : ℝ := (k0 : ℝ)
  let k12R : ℝ := (k12 : ℝ)
  let ktR : ℝ := (kt : ℝ)
  have hdR_pos : 0 < dR := Nat.cast_pos.mpr hD_pos
  have hdmulR_pos : 0 < dmulR := Nat.cast_pos.mpr hdmul_pos
  have hk0R_pos : 0 < k0R := Nat.cast_pos.mpr hk0_pos
  have hk12R_pos : 0 < k12R := Nat.cast_pos.mpr hk12_pos
  have hktR_pos : 0 < ktR := Nat.cast_pos.mpr hkt_pos
  let w : Fin (4 + (n - 5)) → ℝ := fun k =>
    if k.1 = 0 then k0R / dR
    else if k.1 = 1 then k12R / dR
    else if k.1 ≤ 3 then dmulR / dR
    else ktR / dR
  let z : Fin (4 + (n - 5)) → ℝ := fun k =>
    if k.1 = 0 then dR / k0R
    else if k.1 = 1 then (u ⟨1, by omega⟩ ^ 2 + u ⟨2, by omega⟩ ^ 2) / (k12R / dR)
    else if k.1 = 2 then u ⟨3, by omega⟩ ^ 2 / (dmulR / dR)
    else if k.1 = 3 then u ⟨4, by omega⟩ ^ 2 / (dmulR / dR)
    else u ⟨5 + (k.1 - 4), by omega⟩ ^ 2 / (ktR / dR)
  have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin (4 + (n - 5)))), 0 ≤ w k := fun k _ => by
    dsimp only [w]; split_ifs <;> positivity
  have hz_nn : ∀ k ∈ (Finset.univ : Finset (Fin (4 + (n - 5)))), 0 ≤ z k := fun k _ => by
    dsimp only [z]; split_ifs <;> positivity
  have hw_c0 : w (Fin.castAdd (n - 5) 0) = k0R / dR := by dsimp only [w]; simp
  have hw_c1 : w (Fin.castAdd (n - 5) 1) = k12R / dR := by dsimp only [w]; simp
  have hw_c2 : w (Fin.castAdd (n - 5) 2) = dmulR / dR := by dsimp only [w]; simp
  have hw_c3 : w (Fin.castAdd (n - 5) 3) = dmulR / dR := by dsimp only [w]; simp
  have hz_c0 : z (Fin.castAdd (n - 5) 0) = dR / k0R := by dsimp only [z]; simp
  have hz_c1 : z (Fin.castAdd (n - 5) 1) = (u ⟨1, by omega⟩ ^ 2 + u ⟨2, by omega⟩ ^ 2) / (k12R / dR) := by
    dsimp only [z]; simp
  have hz_c2 : z (Fin.castAdd (n - 5) 2) = u ⟨3, by omega⟩ ^ 2 / (dmulR / dR) := by dsimp only [z]; simp
  have hz_c3 : z (Fin.castAdd (n - 5) 3) = u ⟨4, by omega⟩ ^ 2 / (dmulR / dR) := by dsimp only [z]; simp
  have hw_tail : ∀ j : Fin (n - 5), w (Fin.natAdd 4 j) = ktR / dR := fun j => by
    have h0 : (Fin.natAdd 4 j).1 ≠ 0 := by simp [Fin.val_natAdd]
    have h1 : (Fin.natAdd 4 j).1 ≠ 1 := by simp [Fin.val_natAdd]; omega
    have h3 : ¬ (Fin.natAdd 4 j).1 ≤ 3 := by simp [Fin.val_natAdd]; omega
    dsimp only [w]; simp only [h0, h1, h3, ↓reduceIte]
  have hz_tail : ∀ j : Fin (n - 5),
      z (Fin.natAdd 4 j) = u ⟨5 + j.1, by omega⟩ ^ 2 / (ktR / dR) := fun j => by
    have h0 : (Fin.natAdd 4 j).1 ≠ 0 := by simp [Fin.val_natAdd]
    have h1 : (Fin.natAdd 4 j).1 ≠ 1 := by simp [Fin.val_natAdd]; omega
    have h2 : (Fin.natAdd 4 j).1 ≠ 2 := by simp [Fin.val_natAdd]; omega
    have h3 : (Fin.natAdd 4 j).1 ≠ 3 := by simp [Fin.val_natAdd]; omega
    dsimp only [z]; simp only [h0, h1, h2, h3, ↓reduceIte]
    have hidx : (⟨5 + ((Fin.natAdd 4 j).1 - 4), by omega⟩ : Fin n) = ⟨5 + j.1, by omega⟩ := by
      ext; simp [Fin.val_natAdd]
    rw [hidx]
  have hw_sum : ∑ k : Fin (4 + (n - 5)), w k = 1 := by
    rw [Fin.sum_univ_add]
    have h4 : ∑ k : Fin 4, w (Fin.castAdd (n - 5) k) = (k0R + k12R + 2 * dmulR) / dR := by
      rw [Fin.sum_univ_four, hw_c0, hw_c1, hw_c2, hw_c3]; ring
    have hm_s : ∑ j : Fin (n - 5), w (Fin.natAdd 4 j) = ((n - 5 : ℕ) : ℝ) * (ktR / dR) := by
      simp_rw [hw_tail, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h4, hm_s]
    have hk_R : k0R + k12R + 2 * dmulR + ((n - 5 : ℕ) : ℝ) * ktR = dR := by
      dsimp only [k0R, k12R, dmulR, ktR, dR]; exact_mod_cast hsum_k
    rw [← mul_div_assoc, ← add_div, hk_R, div_self hdR_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum hz_nn
  have hrhs : ∑ k : Fin (4 + (n - 5)), w k * z k = ∑ i : Fin n, u i ^ 2 := by
    rw [Fin.sum_univ_add]
    have hhead : ∑ k : Fin 4, w (Fin.castAdd (n - 5) k) * z (Fin.castAdd (n - 5) k) =
        ∑ i : Fin 5, u ⟨i.1, by omega⟩ ^ 2 := by
      rw [Fin.sum_univ_four, sum_fin5_zero (by omega) (fun i => u i ^ 2),
        hw_c0, hw_c1, hw_c2, hw_c3, hz_c0, hz_c1, hz_c2, hz_c3]
      have hi0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
      rw [hi0, hu0, one_pow]
      have hc0 : k0R / dR * (dR / k0R) = 1 := by
        dsimp only [k0R, dR]; field_simp [hdR_pos.ne', hk0R_pos.ne']
      have hc12 : k12R / dR * ((u ⟨1, by omega⟩ ^ 2 + u ⟨2, by omega⟩ ^ 2) / (k12R / dR)) =
          u ⟨1, by omega⟩ ^ 2 + u ⟨2, by omega⟩ ^ 2 :=
        mul_div_cancel₀ _ (div_pos hk12R_pos hdR_pos).ne'
      have hc3 : dmulR / dR * (u ⟨3, by omega⟩ ^ 2 / (dmulR / dR)) = u ⟨3, by omega⟩ ^ 2 :=
        mul_div_cancel₀ _ (div_pos hdmulR_pos hdR_pos).ne'
      have hc4 : dmulR / dR * (u ⟨4, by omega⟩ ^ 2 / (dmulR / dR)) = u ⟨4, by omega⟩ ^ 2 :=
        mul_div_cancel₀ _ (div_pos hdmulR_pos hdR_pos).ne'
      rw [hc0, hc12, hc3, hc4]; ring
    have htail : ∑ j : Fin (n - 5), w (Fin.natAdd 4 j) * z (Fin.natAdd 4 j) =
        ∑ j : Fin (n - 5), u ⟨5 + j.1, by omega⟩ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_tail, hz_tail, mul_div_cancel₀ _ (div_pos hktR_pos hdR_pos).ne']
    have hhead' : ∑ i : Fin 5, u ⟨(Fin.castAdd (n - 5) i).1, by omega⟩ ^ 2 = ∑ i : Fin 5, u ⟨i.1, by omega⟩ ^ 2 :=
      Finset.sum_congr rfl fun i _ => congrArg (fun x => u x ^ 2) (Fin.ext (by simp [Fin.val_castAdd]))
    have htail' : ∑ j : Fin (n - 5), u ⟨(Fin.natAdd 5 j).1, by omega⟩ ^ 2 = ∑ j : Fin (n - 5), u ⟨5 + j.1, by omega⟩ ^ 2 :=
      Finset.sum_congr rfl fun j _ => congrArg (fun x => u x ^ 2) (Fin.ext (by simp [Fin.val_natAdd]))
    rw [hhead, htail, ← hhead', ← htail',
      ← Fin.sum_univ_add (f := fun i : Fin (5 + (n - 5)) => u ⟨i.1, by omega⟩ ^ 2)]
    symm
    exact Fintype.sum_equiv (finCongr (show n = 5 + (n - 5) by omega))
      (fun i => u i ^ 2) (fun x => u ⟨x.1, by omega⟩ ^ 2) (fun _ => rfl)
  have hprod_z : (∏ k : Fin (4 + (n - 5)), z k ^ w k) =
      (dR / k0R) ^ (k0R / dR) *
      ((u ⟨1, by omega⟩ ^ 2 + u ⟨2, by omega⟩ ^ 2) / (k12R / dR)) ^ (k12R / dR) *
      (u ⟨3, by omega⟩ ^ 2 / (dmulR / dR)) ^ (dmulR / dR) *
      (u ⟨4, by omega⟩ ^ 2 / (dmulR / dR)) ^ (dmulR / dR) *
      ∏ j : Fin (n - 5), (u ⟨5 + j.1, by omega⟩ ^ 2 / (ktR / dR)) ^ (ktR / dR) := by
    rw [Fin.prod_univ_add]
    have hh : ∏ k : Fin 4, z (Fin.castAdd (n - 5) k) ^ w (Fin.castAdd (n - 5) k) =
        (dR / k0R) ^ (k0R / dR) *
        ((u ⟨1, by omega⟩ ^ 2 + u ⟨2, by omega⟩ ^ 2) / (k12R / dR)) ^ (k12R / dR) *
        (u ⟨3, by omega⟩ ^ 2 / (dmulR / dR)) ^ (dmulR / dR) *
        (u ⟨4, by omega⟩ ^ 2 / (dmulR / dR)) ^ (dmulR / dR) := by
      rw [Fin.prod_univ_four, hw_c0, hw_c1, hw_c2, hw_c3, hz_c0, hz_c1, hz_c2, hz_c3]
    have ht : ∏ j : Fin (n - 5), z (Fin.natAdd 4 j) ^ w (Fin.natAdd 4 j) =
        ∏ j : Fin (n - 5), (u ⟨5 + j.1, by omega⟩ ^ 2 / (ktR / dR)) ^ (ktR / dR) :=
      Finset.prod_congr rfl fun j _ => by rw [hw_tail, hz_tail]
    rw [hh, ht]
  rw [← hprod_z, ← hrhs]
  exact hamgm

theorem schur_H_r4_sum1_of_cert (c : R4Sum1Cert) [NeZero c.n] (hchk : checkR4Sum1Cert c = true) :
    ∀ (u : Fin c.n → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      1 ≤ u ⟨1, by
        simp only [checkR4Sum1Cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        omega⟩ + u ⟨2, by
        simp only [checkR4Sum1Cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        omega⟩ →
      (((c.Hlo_num : ℚ) / c.Hlo_den : ℚ) : ℝ) * (∏ i : Fin c.n, u i) ^ ((2 : ℝ) / (c.n : ℝ)) ≤
        (∑ i : Fin c.n, u i ^ 2) *
          ∏ j : Fin (c.n - 5), shapeQ (u ⟨5 + j.1, by
            simp only [checkR4Sum1Cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
            omega⟩) := by
  intro u hu0 hu hsum12
  simp only [checkR4Sum1Cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  simp only [and_assoc] at hchk
  rcases hchk with ⟨hn6, hHlo_den, hHlo_num, hdmul_pos, hD_even,
    hk12_ge, hkt_pos, hkt_lt, hk0_pos, hsum_k,
    hL_den, hU_den, hB_den, hC1_den, hC2_den,
    hp0_q, hp1_q, hL0_q, hLU_q, hU1_q,
    hpolyL_q, hpolyU_q, hUvert_q, hBhalf_q, hBLU_q, hC1_q, hC2_q, hH_q⟩
  let D : ℕ := c.n * c.dmul
  let D2 : ℕ := D / 2
  let m : ℕ := c.n - 5
  have hD_pos : 0 < D := Nat.mul_pos (by omega) hdmul_pos
  have hD_ne : D ≠ 0 := Nat.ne_of_gt hD_pos
  have hD_eq2 : D = 2 * D2 := by dsimp [D2]; omega
  have h1_lt : 1 < c.n := by omega
  have h2_lt : 2 < c.n := by omega
  have h3_lt : 3 < c.n := by omega
  have h4_lt : 4 < c.n := by omega
  have h5_lt : ∀ j : Fin m, 5 + j.1 < c.n := fun j => by omega
  have h2dk : 2 * c.kt ≤ 2 * c.dmul := by omega
  let Hloq : ℚ := (c.Hlo_num : ℚ) / c.Hlo_den
  let Lq : ℚ := (c.L_num : ℚ) / c.L_den
  let Uq : ℚ := (c.U_num : ℚ) / c.U_den
  let Bq : ℚ := (c.B_num : ℚ) / c.B_den
  let C1q : ℚ := (c.C1_num : ℚ) / c.C1_den
  let C2q : ℚ := (c.C2_num : ℚ) / c.C2_den
  let pq : ℚ := (2 * (c.dmul : ℚ) - 2 * c.kt) / D
  have hnR_pos : (0 : ℝ) < (c.n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdR_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hdmulR_pos : (0 : ℝ) < (c.dmul : ℝ) := Nat.cast_pos.mpr hdmul_pos
  have hk0R_pos : (0 : ℝ) < (c.k0 : ℝ) := Nat.cast_pos.mpr hk0_pos
  have hk12R_pos : (0 : ℝ) < (c.k12 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hktR_pos : (0 : ℝ) < (c.kt : ℝ) := Nat.cast_pos.mpr hkt_pos
  have hdR_eq : (D : ℝ) = (c.n : ℝ) * (c.dmul : ℝ) := by dsimp [D]; push_cast; ring
  have hp_eq : ((2 * c.dmul - 2 * c.kt : ℕ) : ℝ) / (D : ℝ) = (pq : ℝ) := by
    rw [Nat.cast_sub h2dk]; dsimp only [pq, D]; push_cast; ring
  have hp0R : (0 : ℝ) < (pq : ℝ) := Rat.cast_pos.mpr hp0_q
  have hp1R : (pq : ℝ) < 1 := by dsimp [pq, D]; exact_mod_cast hp1_q
  have hL0R : (0 : ℝ) < (Lq : ℝ) := Rat.cast_pos.mpr hL0_q
  have hLUR : (Lq : ℝ) < (Uq : ℝ) := Rat.cast_lt.mpr hLU_q
  have hU1R : (Uq : ℝ) < 1 := by dsimp [Uq]; exact_mod_cast hU1_q
  have hqL_pos : 0 < shapeQ (Lq : ℝ) := by unfold shapeQ; nlinarith
  have hBhalfR : (1 : ℝ) / 2 ≤ (Bq : ℝ) := by simpa [Bq] using (Rat.cast_le (K := ℝ)).mpr hBhalf_q
  have hBR_pos : (0 : ℝ) < (Bq : ℝ) := by linarith
  have hC1qR : (Bq : ℝ) ^ m ≤ (C1q : ℝ) := by dsimp [Bq, C1q, m]; exact_mod_cast hC1_q
  have hC2qR : ((Hloq : ℝ) * (C1q : ℝ)) ^ 2 ≤ (C2q : ℝ) := by dsimp [Hloq, C1q, C2q]; exact_mod_cast hC2_q
  have hHloR_pos : (0 : ℝ) < (Hloq : ℝ) := by
    dsimp only [Hloq]; push_cast
    exact div_pos (Nat.cast_pos.mpr hHlo_num) (Nat.cast_pos.mpr hHlo_den)
  have hBLUR : (Uq : ℝ) ^ (pq : ℝ) / shapeQ (Lq : ℝ) ≤ (Bq : ℝ) := by
    rw [div_le_iff₀ hqL_pos, ← hp_eq]
    have hpow : (Uq : ℝ) ^ (2 * c.dmul - 2 * c.kt) ≤ ((Bq : ℝ) * shapeQ (Lq : ℝ)) ^ D := by
      rw [← rat_cast_shapeQRat Lq]; dsimp [Uq, Bq, Lq, D]; exact_mod_cast hBLU_q
    have hlhs : ((Uq : ℝ) ^ (((2 * c.dmul - 2 * c.kt : ℕ) : ℝ) / (D : ℝ))) ^ D =
        (Uq : ℝ) ^ (2 * c.dmul - 2 * c.kt) :=
      rpow_div_nat_pow_nat (le_of_lt (lt_trans hL0R hLUR)) (2 * c.dmul - 2 * c.kt) D hD_ne
    exact le_of_pow_le_pow_left₀ hD_ne (mul_nonneg hBR_pos.le hqL_pos.le) (hlhs.symm ▸ hpow)
  have hB_bound : ∀ z : ℝ, 0 < z → z ≤ 1 → z ^ (pq : ℝ) / shapeQ z ≤ (Bq : ℝ) :=
    rpow_div_shapeQ_le hp0R hp1R hL0R hLUR hU1R
      (by dsimp [pq, D, Lq]; exact_mod_cast hpolyL_q) (by dsimp [pq, D, Uq]; exact_mod_cast hpolyU_q)
      (by dsimp [pq, D, Uq]; exact_mod_cast hUvert_q) hBhalfR hBLUR
  let dR : ℝ := (D : ℝ)
  let dmulR : ℝ := (c.dmul : ℝ)
  let k0R : ℝ := (c.k0 : ℝ)
  let k12R : ℝ := (c.k12 : ℝ)
  let ktR : ℝ := (c.kt : ℝ)
  have hu_nn : ∀ i : Fin c.n, 0 ≤ u i := fun i => le_of_lt (hu i).1
  have hamgm_base := r4_sum1_amgm c.n D m c.dmul c.k0 c.k12 c.kt
    hn6 rfl hD_pos hdmul_pos hk0_pos (by omega) hkt_pos hsum_k u hu0
  let nR : ℝ := (c.n : ℝ)
  let p2n : ℝ := (2 : ℝ) / nR
  have hdmul2_eq : 2 * (dmulR / dR) = p2n := by
    dsimp only [p2n, dR, nR, dmulR]
    rw [← mul_div_assoc, hdR_eq, mul_div_mul_right _ _ hdmulR_pos.ne']
  have h12_term :
      (dR / (2 * k12R)) ^ (k12R / dR) * (2 : ℝ) ^ ((4 * dmulR) / dR) *
        (u ⟨1, h1_lt⟩ * u ⟨2, h2_lt⟩) ^ p2n ≤
      ((u ⟨1, h1_lt⟩ ^ 2 + u ⟨2, h2_lt⟩ ^ 2) / (k12R / dR)) ^ (k12R / dR) :=
    r4_sum1_pair_bound (u ⟨1, h1_lt⟩) (u ⟨2, h2_lt⟩) dR dmulR k12R nR
      (hu_nn _) (hu_nn _) hsum12 hdR_pos hdmulR_pos hk12R_pos hnR_pos hdR_eq
      (by dsimp only [dmulR, k12R]; exact_mod_cast hk12_ge)
  have hsq_dmul : ∀ x : ℝ, 0 < x →
      (x ^ 2 / (dmulR / dR)) ^ (dmulR / dR) = nR ^ (dmulR / dR) * x ^ p2n := fun x hx => by
    rw [show x ^ 2 / (dmulR / dR) = nR * x ^ (2 : ℝ) by
      rw [Real.rpow_two]; dsimp only [dR, nR, dmulR]; rw [hdR_eq]; field_simp [hnR_pos.ne', hdmulR_pos.ne']]
    rw [Real.mul_rpow hnR_pos.le (by positivity), ← Real.rpow_mul hx.le, hdmul2_eq]
  have hamgm :
      (dR / k0R) ^ (k0R / dR) *
      ((u ⟨1, h1_lt⟩ ^ 2 + u ⟨2, h2_lt⟩ ^ 2) / (k12R / dR)) ^ (k12R / dR) *
      (nR ^ (dmulR / dR) * u ⟨3, h3_lt⟩ ^ p2n) *
      (nR ^ (dmulR / dR) * u ⟨4, h4_lt⟩ ^ p2n) *
      ∏ j : Fin m, (u ⟨5 + j.1, h5_lt j⟩ ^ 2 / (ktR / dR)) ^ (ktR / dR) ≤
      ∑ i : Fin c.n, u i ^ 2 := by
    rwa [hsq_dmul (u ⟨3, h3_lt⟩) (hu _).1, hsq_dmul (u ⟨4, h4_lt⟩) (hu _).1] at hamgm_base
  have htail_term : ∀ j : Fin m,
      ((dR / ktR) ^ (ktR / dR) / (Bq : ℝ)) * u ⟨5 + j.1, h5_lt j⟩ ^ p2n ≤
      (u ⟨5 + j.1, h5_lt j⟩ ^ 2 / (ktR / dR)) ^ (ktR / dR) * shapeQ (u ⟨5 + j.1, h5_lt j⟩) := fun j => by
    set y := u ⟨5 + j.1, h5_lt j⟩
    have hy_pos : 0 < y := (hu ⟨5 + j.1, h5_lt j⟩).1
    have hqy_pos : 0 < shapeQ y := by unfold shapeQ; nlinarith [hy_pos, (hu ⟨5 + j.1, h5_lt j⟩).2]
    have hb := hB_bound y hy_pos (hu ⟨5 + j.1, h5_lt j⟩).2
    rw [div_le_iff₀ hqy_pos] at hb
    have hy_split : y ^ p2n = y ^ ((2 * ktR) / dR) * y ^ (pq : ℝ) := by
      rw [← Real.rpow_add hy_pos]
      congr 1
      rw [← hp_eq, Nat.cast_sub h2dk]
      push_cast; rw [← add_div]
      have : 2 * ktR + (2 * dmulR - 2 * ktR) = 2 * dmulR := by ring
      rw [this, show (2 * dmulR) / dR = 2 * (dmulR / dR) by ring, hdmul2_eq]
    have hrew : (y ^ 2 / (ktR / dR)) ^ (ktR / dR) = (dR / ktR) ^ (ktR / dR) * y ^ ((2 * ktR) / dR) := by
      rw [show y ^ 2 / (ktR / dR) = (dR / ktR) * y ^ (2 : ℝ) by
        rw [Real.rpow_two]; field_simp [hdR_pos.ne', hktR_pos.ne']]
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy_pos.le]
      congr 2; ring
    rw [hy_split, hrew, div_mul_eq_mul_div, div_le_iff₀ hBR_pos]
    calc (dR / ktR) ^ (ktR / dR) * (y ^ ((2 * ktR) / dR) * y ^ (pq : ℝ))
        = ((dR / ktR) ^ (ktR / dR) * y ^ ((2 * ktR) / dR)) * y ^ (pq : ℝ) := by ring
      _ ≤ ((dR / ktR) ^ (ktR / dR) * y ^ ((2 * ktR) / dR)) * ((Bq : ℝ) * shapeQ y) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (dR / ktR) ^ (ktR / dR) * y ^ ((2 * ktR) / dR) * shapeQ y * (Bq : ℝ) := by ring
  have htail_prod :
      ((dR / ktR) ^ (ktR / dR) / (Bq : ℝ)) ^ m * (∏ j : Fin m, u ⟨5 + j.1, h5_lt j⟩ ^ p2n) ≤
      (∏ j : Fin m, (u ⟨5 + j.1, h5_lt j⟩ ^ 2 / (ktR / dR)) ^ (ktR / dR)) *
        (∏ j : Fin m, shapeQ (u ⟨5 + j.1, h5_lt j⟩)) := by
    have hm_c : ((dR / ktR) ^ (ktR / dR) / (Bq : ℝ)) ^ m =
        ∏ _j : Fin m, ((dR / ktR) ^ (ktR / dR) / (Bq : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hm_c, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact prod_le_prod_nonneg Finset.univ
      (fun j _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu_nn _) _))
      (fun j _ => htail_term j)
  have hprod_split : (∏ i : Fin c.n, u i) ^ p2n =
      (u ⟨1, h1_lt⟩ * u ⟨2, h2_lt⟩) ^ p2n * u ⟨3, h3_lt⟩ ^ p2n * u ⟨4, h4_lt⟩ ^ p2n *
        ∏ j : Fin m, u ⟨5 + j.1, h5_lt j⟩ ^ p2n := by
    have h := r4_sum1_prod_split c.n hn6 u hu0 hu_nn
    simpa [p2n, nR] using h
  have hconst : (Hloq : ℝ) ≤
      (dR / k0R) ^ (k0R / dR) *
      ((dR / (2 * k12R)) ^ (k12R / dR) * (2 : ℝ) ^ ((4 * dmulR) / dR)) *
      nR ^ (dmulR / dR) * nR ^ (dmulR / dR) *
      ((dR / ktR) ^ (ktR / dR) / (Bq : ℝ)) ^ m := by
    have hH_R : (C2q : ℝ) ^ D2 * ((c.k0 : ℝ) / (D : ℝ)) ^ c.k0 *
        (2 * (c.k12 : ℝ) / (D : ℝ)) ^ c.k12 * ((c.kt : ℝ) / (D : ℝ)) ^ (m * c.kt) ≤
        (2 : ℝ) ^ (4 * c.dmul) * (c.n : ℝ) ^ (2 * c.dmul) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hH_q
      dsimp only [C2q, D2, D, m] at h' ⊢
      push_cast at h' ⊢
      exact h'
    exact r4_sum1_const_bound c.n D D2 m c.dmul c.k0 c.k12 c.kt
      (Hloq : ℝ) (Bq : ℝ) (C1q : ℝ) (C2q : ℝ)
      hnR_pos hdR_pos hD_ne hD_eq2 hk0R_pos hk12R_pos hktR_pos hHloR_pos hBR_pos
      hC1qR hC2qR hH_R
  have hcomb : (Hloq : ℝ) * (∏ i : Fin c.n, u i) ^ p2n ≤
      ((dR / k0R) ^ (k0R / dR) *
      ((u ⟨1, h1_lt⟩ ^ 2 + u ⟨2, h2_lt⟩ ^ 2) / (k12R / dR)) ^ (k12R / dR) *
      (nR ^ (dmulR / dR) * u ⟨3, h3_lt⟩ ^ p2n) *
      (nR ^ (dmulR / dR) * u ⟨4, h4_lt⟩ ^ p2n) *
      ∏ j : Fin m, (u ⟨5 + j.1, h5_lt j⟩ ^ 2 / (ktR / dR)) ^ (ktR / dR)) *
        ∏ j : Fin m, shapeQ (u ⟨5 + j.1, h5_lt j⟩) := by
    have h0_k0 : 0 ≤ (dR / k0R) ^ (k0R / dR) :=
      Real.rpow_nonneg (div_pos hdR_pos hk0R_pos).le _
    have h0_3 : 0 ≤ nR ^ (dmulR / dR) * u ⟨3, h3_lt⟩ ^ p2n :=
      mul_nonneg (Real.rpow_nonneg hnR_pos.le _) (Real.rpow_nonneg (hu_nn _) _)
    have h0_4 : 0 ≤ nR ^ (dmulR / dR) * u ⟨4, h4_lt⟩ ^ p2n :=
      mul_nonneg (Real.rpow_nonneg hnR_pos.le _) (Real.rpow_nonneg (hu_nn _) _)
    have h0_rhs12 : 0 ≤ ((u ⟨1, h1_lt⟩ ^ 2 + u ⟨2, h2_lt⟩ ^ 2) / (k12R / dR)) ^ (k12R / dR) :=
      Real.rpow_nonneg
        (div_nonneg (add_nonneg (sq_nonneg (u ⟨1, h1_lt⟩)) (sq_nonneg (u ⟨2, h2_lt⟩)))
          (div_pos hk12R_pos hdR_pos).le) _
    have h0_tail : 0 ≤ ((dR / ktR) ^ (ktR / dR) / (Bq : ℝ)) ^ m * ∏ j : Fin m, u ⟨5 + j.1, h5_lt j⟩ ^ p2n :=
      mul_nonneg (pow_nonneg (div_nonneg (Real.rpow_nonneg (div_pos hdR_pos hktR_pos).le _) hBR_pos.le) _)
        (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (hu_nn _) _)
    have hhead :
        (dR / k0R) ^ (k0R / dR) *
          (((dR / (2 * k12R)) ^ (k12R / dR) * (2 : ℝ) ^ ((4 * dmulR) / dR)) *
            (u ⟨1, h1_lt⟩ * u ⟨2, h2_lt⟩) ^ p2n) *
          (nR ^ (dmulR / dR) * u ⟨3, h3_lt⟩ ^ p2n) *
          (nR ^ (dmulR / dR) * u ⟨4, h4_lt⟩ ^ p2n) ≤
        (dR / k0R) ^ (k0R / dR) *
          ((u ⟨1, h1_lt⟩ ^ 2 + u ⟨2, h2_lt⟩ ^ 2) / (k12R / dR)) ^ (k12R / dR) *
          (nR ^ (dmulR / dR) * u ⟨3, h3_lt⟩ ^ p2n) *
          (nR ^ (dmulR / dR) * u ⟨4, h4_lt⟩ ^ p2n) := by
      have h1 := mul_le_mul_of_nonneg_left h12_term h0_k0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h0_3) h0_4
    have h0_head_rhs : 0 ≤ (dR / k0R) ^ (k0R / dR) *
        ((u ⟨1, h1_lt⟩ ^ 2 + u ⟨2, h2_lt⟩ ^ 2) / (k12R / dR)) ^ (k12R / dR) *
        (nR ^ (dmulR / dR) * u ⟨3, h3_lt⟩ ^ p2n) *
        (nR ^ (dmulR / dR) * u ⟨4, h4_lt⟩ ^ p2n) :=
      mul_nonneg (mul_nonneg (mul_nonneg h0_k0 h0_rhs12) h0_3) h0_4
    have htail_prod' :
        ((dR / ktR) ^ (ktR / dR) / (Bq : ℝ)) ^ m * (∏ j : Fin m, u ⟨5 + j.1, h5_lt j⟩ ^ p2n) ≤
        (∏ j : Fin m, (u ⟨5 + j.1, h5_lt j⟩ ^ 2 / (ktR / dR)) ^ (ktR / dR)) *
          (∏ j : Fin m, shapeQ (u ⟨5 + j.1, h5_lt j⟩)) := htail_prod
    calc (Hloq : ℝ) * (∏ i : Fin c.n, u i) ^ p2n
        ≤ ((dR / k0R) ^ (k0R / dR) *
            ((dR / (2 * k12R)) ^ (k12R / dR) * (2 : ℝ) ^ ((4 * dmulR) / dR)) *
            nR ^ (dmulR / dR) * nR ^ (dmulR / dR) *
            ((dR / ktR) ^ (ktR / dR) / (Bq : ℝ)) ^ m) * (∏ i : Fin c.n, u i) ^ p2n :=
          mul_le_mul_of_nonneg_right hconst
            (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => hu_nn _) _)
      _ = (dR / k0R) ^ (k0R / dR) *
            (((dR / (2 * k12R)) ^ (k12R / dR) * (2 : ℝ) ^ ((4 * dmulR) / dR)) *
              (u ⟨1, h1_lt⟩ * u ⟨2, h2_lt⟩) ^ p2n) *
            (nR ^ (dmulR / dR) * u ⟨3, h3_lt⟩ ^ p2n) *
            (nR ^ (dmulR / dR) * u ⟨4, h4_lt⟩ ^ p2n) *
            (((dR / ktR) ^ (ktR / dR) / (Bq : ℝ)) ^ m * ∏ j : Fin m, u ⟨5 + j.1, h5_lt j⟩ ^ p2n) := by
          rw [hprod_split]; ring
      _ ≤ (dR / k0R) ^ (k0R / dR) *
            ((u ⟨1, h1_lt⟩ ^ 2 + u ⟨2, h2_lt⟩ ^ 2) / (k12R / dR)) ^ (k12R / dR) *
            (nR ^ (dmulR / dR) * u ⟨3, h3_lt⟩ ^ p2n) *
            (nR ^ (dmulR / dR) * u ⟨4, h4_lt⟩ ^ p2n) *
            ((∏ j : Fin m, (u ⟨5 + j.1, h5_lt j⟩ ^ 2 / (ktR / dR)) ^ (ktR / dR)) *
              (∏ j : Fin m, shapeQ (u ⟨5 + j.1, h5_lt j⟩))) :=
          mul_le_mul hhead htail_prod' h0_tail h0_head_rhs
      _ = ((dR / k0R) ^ (k0R / dR) *
            ((u ⟨1, h1_lt⟩ ^ 2 + u ⟨2, h2_lt⟩ ^ 2) / (k12R / dR)) ^ (k12R / dR) *
            (nR ^ (dmulR / dR) * u ⟨3, h3_lt⟩ ^ p2n) *
            (nR ^ (dmulR / dR) * u ⟨4, h4_lt⟩ ^ p2n) *
            ∏ j : Fin m, (u ⟨5 + j.1, h5_lt j⟩ ^ 2 / (ktR / dR)) ^ (ktR / dR)) *
            ∏ j : Fin m, shapeQ (u ⟨5 + j.1, h5_lt j⟩) := by ring
  calc (Hloq : ℝ) * (∏ i : Fin c.n, u i) ^ p2n
      ≤ ((dR / k0R) ^ (k0R / dR) *
          ((u ⟨1, h1_lt⟩ ^ 2 + u ⟨2, h2_lt⟩ ^ 2) / (k12R / dR)) ^ (k12R / dR) *
          (nR ^ (dmulR / dR) * u ⟨3, h3_lt⟩ ^ p2n) *
          (nR ^ (dmulR / dR) * u ⟨4, h4_lt⟩ ^ p2n) *
          ∏ j : Fin m, (u ⟨5 + j.1, h5_lt j⟩ ^ 2 / (ktR / dR)) ^ (ktR / dR)) *
          ∏ j : Fin m, shapeQ (u ⟨5 + j.1, h5_lt j⟩) := hcomb
    _ ≤ (∑ i : Fin c.n, u i ^ 2) * ∏ j : Fin m, shapeQ (u ⟨5 + j.1, h5_lt j⟩) :=
        mul_le_mul_of_nonneg_right hamgm
          (Finset.prod_nonneg fun j _ => (shapeQ_pos_of_unit (hu_nn _) (hu _).2).le)

def checkPow4Chain (grid : ℕ) (CA : ℚ) (chain : List ℕ) : Bool :=
  match chain with
  | [] => false
  | [_] => true
  | a :: b :: rest =>
    (a ≤ b) && (b ≤ grid) &&
    decide (shapeQRat ((b : ℚ) / grid) ^ 4 ≤ CA * ((a : ℚ) / grid)) &&
    checkPow4Chain grid CA (b :: rest)

private theorem shapeQ_pow4_le_of_rat_chain : ∀ (grid : ℕ) (CA : ℚ) (l : List ℕ) (a b : ℕ),
    0 < grid → 2 ≤ l.length → l.head? = some a → l.getLast? = some b →
    checkPow4Chain grid CA l = true →
    ∀ z : ℝ, (a : ℝ) / grid ≤ z → z ≤ (b : ℝ) / grid → shapeQ z ^ 4 ≤ (CA : ℝ) * z := by
  intro grid CA l
  induction l with
  | nil => intro _ _ _ hlen; simp at hlen
  | cons x xs ih =>
    cases xs with
    | nil => intro _ _ _ hlen; simp at hlen
    | cons y rest =>
      intro a b hgrid _ ha hb hchk z hza hzb
      simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
      simp only [checkPow4Chain, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hxy, hy_grid⟩, hineq⟩, hrest⟩
      have hgrid_pos : (0 : ℝ) < (grid : ℝ) := Nat.cast_pos.mpr hgrid
      by_cases hzy : z ≤ (y : ℝ) / grid
      · have hy1 : (y : ℝ) / grid ≤ 1 := (div_le_one hgrid_pos).mpr (Nat.cast_le.mpr hy_grid)
        have hz0 : 0 ≤ z := le_trans (by positivity) hza
        have hz1 : z ≤ 1 := le_trans hzy hy1
        have hq_mono : shapeQ z ≤ shapeQ ((y : ℝ) / grid) := by unfold shapeQ; nlinarith
        have hq_nn : 0 ≤ shapeQ z := by unfold shapeQ; nlinarith
        have hineqR : shapeQ ((y : ℝ) / grid) ^ 4 ≤ (CA : ℝ) * ((x : ℝ) / grid) := by
          have h' : ((shapeQRat ((y : ℚ) / grid) ^ 4 : ℚ) : ℝ) ≤ ((CA * ((x : ℚ) / grid) : ℚ) : ℝ) := by
            exact_mod_cast hineq
          have hsq : ((shapeQRat ((y : ℚ) / grid) : ℚ) : ℝ) = shapeQ ((y : ℝ) / grid) := by
            rw [rat_cast_shapeQRat]; push_cast; rfl
          simpa [hsq] using h'
        have hCA_nn : 0 ≤ (CA : ℝ) := by
          have hp0 : 0 ≤ shapeQ ((y : ℝ) / grid) ^ 4 := pow_nonneg (by unfold shapeQ; nlinarith [hy1]) 4
          rcases Nat.eq_zero_or_pos x with rfl | hx_pos
          · simp only [Nat.cast_zero, zero_div, mul_zero] at hineqR
            have hq0 : 0 < shapeQ ((y : ℝ) / grid) := by
              unfold shapeQ; nlinarith [show (0 : ℝ) ≤ (y : ℝ) / grid by positivity, hy1]
            linarith [pow_pos hq0 4]
          · have hxR : (0 : ℝ) < (x : ℝ) / grid := div_pos (Nat.cast_pos.mpr hx_pos) hgrid_pos
            exact nonneg_of_mul_nonneg_left (hp0.trans hineqR) hxR
        exact le_trans (pow_le_pow_left₀ hq_nn hq_mono 4)
          (le_trans hineqR (mul_le_mul_of_nonneg_left hza hCA_nn))
      · push Not at hzy
        cases rest with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hb
          subst hb; linarith
        | cons w ws =>
          have hb' : (y :: w :: ws).getLast? = some b := by simpa using hb
          exact ih y b hgrid (by simp) rfl hb' hrest z (le_of_lt hzy) hzb

structure R4OutCert where
  n : ℕ
  Hlo_num : ℕ
  Hlo_den : ℕ
  grid : ℕ
  zsp_num : ℕ
  CA_num : ℕ
  CA_den : ℕ
  chain : List ℕ
  dmulA : ℕ
  k0A : ℕ
  ktA : ℕ
  LA_num : ℕ
  LA_den : ℕ
  UA_num : ℕ
  UA_den : ℕ
  BA_num : ℕ
  BA_den : ℕ
  C1A_num : ℕ
  C1A_den : ℕ
  dmulB : ℕ
  k0B : ℕ
  k4B : ℕ
  ktB : ℕ
  LB_num : ℕ
  LB_den : ℕ
  UB_num : ℕ
  UB_den : ℕ
  BB_num : ℕ
  BB_den : ℕ
  C1B_num : ℕ
  C1B_den : ℕ
  deriving DecidableEq, Repr

def checkR4OutCert (c : R4OutCert) : Bool :=
  let m := c.n - 5
  let Hlo : ℚ := c.Hlo_num / c.Hlo_den
  let CA : ℚ := c.CA_num / c.CA_den
  let zsp : ℚ := c.zsp_num / c.grid
  let DA := 7 * c.n * c.dmulA
  let khA := 8 * c.dmulA
  let pA : ℚ := (2 * 7 * c.dmulA - 2 * c.ktA : ℚ) / (DA - c.ktA)
  let LA : ℚ := c.LA_num / c.LA_den
  let UA : ℚ := c.UA_num / c.UA_den
  let BA : ℚ := c.BA_num / c.BA_den
  let C1A : ℚ := c.C1A_num / c.C1A_den
  let qLA := shapeQRat LA
  let DB := c.n * c.dmulB
  let pB : ℚ := (2 * c.dmulB - 2 * c.ktB : ℚ) / (DB - c.ktB)
  let LB : ℚ := c.LB_num / c.LB_den
  let UB : ℚ := c.UB_num / c.UB_den
  let BB : ℚ := c.BB_num / c.BB_den
  let C1B : ℚ := c.C1B_num / c.C1B_den
  let qLB := shapeQRat LB
  let q4hi := shapeQRat zsp
  (6 ≤ c.n) && (0 < c.Hlo_den) && (0 < c.Hlo_num) &&
  (100 ≤ c.grid) && (0 < c.zsp_num) && (c.zsp_num < c.grid) &&
  (0 < c.CA_den) && (0 < c.CA_num) &&
  (2 ≤ c.chain.length) && (c.chain.head? == some c.zsp_num) && (c.chain.getLast? == some c.grid) &&
  checkPow4Chain c.grid CA c.chain &&
  (1 ≤ c.dmulA) && (1 ≤ c.ktA) && (c.ktA < 7 * c.dmulA) && (0 < c.k0A) &&
  (c.k0A + 4 * khA + m * c.ktA == DA) &&
  (0 < c.LA_den) && (0 < c.UA_den) && (0 < c.BA_den) && (0 < c.C1A_den) &&
  decide (0 < pA) && decide (pA < 1) && decide (0 < LA) && decide (LA < UA) && decide (UA < 1) &&
  decide (0 < (2 - pA) * LA ^ 2 - 2 * (1 - pA) * LA + pA) &&
  decide ((2 - pA) * UA ^ 2 - 2 * (1 - pA) * UA + pA < 0) &&
  decide ((2 - pA) * UA ≤ 1 - pA) &&
  decide ((1 : ℚ) / 2 ≤ BA) &&
  decide (UA ^ (2 * 7 * c.dmulA - 2 * c.ktA) ≤ (BA * qLA) ^ (DA - c.ktA)) &&
  decide (BA ^ m ≤ C1A) &&
  decide (Hlo ^ DA * C1A ^ (DA - c.ktA) * ((c.k0A : ℚ) / DA) ^ c.k0A *
    ((khA : ℚ) / (2 * DA)) ^ (4 * khA) * ((c.ktA : ℚ) / (2 * DA)) ^ (m * c.ktA) *
    CA ^ (8 * c.dmulA) ≤ 1) &&
  (1 ≤ c.dmulB) && (1 ≤ c.k4B) && (c.k4B < c.dmulB) && (1 ≤ c.ktB) && (c.ktB < c.dmulB) &&
  (0 < c.k0B) && (c.k0B + 3 * c.dmulB + c.k4B + m * c.ktB == DB) &&
  (0 < c.LB_den) && (0 < c.UB_den) && (0 < c.BB_den) && (0 < c.C1B_den) &&
  decide (0 < pB) && decide (pB < 1) && decide (0 < LB) && decide (LB < UB) && decide (UB < 1) &&
  decide (0 < (2 - pB) * LB ^ 2 - 2 * (1 - pB) * LB + pB) &&
  decide ((2 - pB) * UB ^ 2 - 2 * (1 - pB) * UB + pB < 0) &&
  decide ((2 - pB) * UB ≤ 1 - pB) &&
  decide ((1 : ℚ) / 2 ≤ BB) &&
  decide (UB ^ (2 * c.dmulB - 2 * c.ktB) ≤ (BB * qLB) ^ (DB - c.ktB)) &&
  decide (BB ^ m ≤ C1B) &&
  decide (Hlo ^ DB * C1B ^ (DB - c.ktB) * ((c.k0B : ℚ) / DB) ^ c.k0B *
    ((c.k4B : ℚ) * q4hi / (2 * DB)) ^ c.k4B * zsp ^ (2 * c.dmulB - 2 * c.k4B) *
    ((c.ktB : ℚ) / (2 * DB)) ^ (m * c.ktB) ≤ (c.n : ℚ) ^ (3 * c.dmulB))

private lemma r4_out_prod_sum_split (n : ℕ) [NeZero n] (hn6 : 6 ≤ n) (u : Fin n → ℝ)
    (hu0 : u 0 = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1) :
    (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ k : Fin 4, u ⟨k.1 + 1, by omega⟩ ^ ((2 : ℝ) / (n : ℝ))) *
        ∏ j : Fin (n - 5), u ⟨5 + j.1, by omega⟩ ^ ((2 : ℝ) / (n : ℝ)) ∧
    2 * (∑ i : Fin n, u i ^ 2 / shapeQ (u i)) =
      1 + (∑ k : Fin 4, 2 * u ⟨k.1 + 1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1 + 1, by omega⟩)) +
          ∑ j : Fin (n - 5), (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩)) := by
  let m : ℕ := n - 5
  have hu_nn : ∀ i : Fin n, 0 ≤ u i := fun i => le_of_lt (hu i).1
  refine ⟨?_, ?_⟩
  · have hsp : ∏ i : Fin n, u i =
        (∏ k : Fin 4, u ⟨k.1 + 1, by omega⟩) * ∏ j : Fin m, u ⟨5 + j.1, by omega⟩ := by
      have heq := Fintype.prod_equiv (finCongr (show n = 5 + m by omega))
        u (fun x => u ⟨x.1, by omega⟩) (fun _ => rfl)
      rw [heq, Fin.prod_univ_add]
      have hh : ∏ i : Fin 5, u ⟨i.1, by omega⟩ = ∏ k : Fin 4, u ⟨k.1 + 1, by omega⟩ := by
        rw [prod_fin5_zero (by omega) u, prod_fin4_step (by omega) u]
        have hi0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
        rw [hi0, hu0, one_mul]
      have hh' : ∏ i : Fin 5, u ⟨(Fin.castAdd m i).1, by omega⟩ = ∏ i : Fin 5, u ⟨i.1, by omega⟩ :=
        Finset.prod_congr rfl fun i _ => congrArg u (Fin.ext (by simp [Fin.val_castAdd]))
      have ht' : ∏ j : Fin m, u ⟨(Fin.natAdd 5 j).1, by omega⟩ = ∏ j : Fin m, u ⟨5 + j.1, by omega⟩ :=
        Finset.prod_congr rfl fun j _ => congrArg u (Fin.ext (by simp [Fin.val_natAdd]))
      rw [hh', ht', hh]
    rw [hsp, Real.mul_rpow (Finset.prod_nonneg fun _ _ => hu_nn _) (Finset.prod_nonneg fun _ _ => hu_nn _),
      finset_prod_rpow_nn _ _ _ (fun _ _ => hu_nn _), finset_prod_rpow_nn _ _ _ (fun _ _ => hu_nn _)]
  · rw [Finset.mul_sum]
    have heq := Fintype.sum_equiv (finCongr (show n = 5 + m by omega))
      (fun i => 2 * (u i ^ 2 / shapeQ (u i))) (fun x => 2 * (u ⟨x.1, by omega⟩ ^ 2 / shapeQ (u ⟨x.1, by omega⟩)))
      (fun _ => rfl)
    rw [heq, Fin.sum_univ_add]
    have hh : ∑ i : Fin 5, 2 * (u ⟨i.1, by omega⟩ ^ 2 / shapeQ (u ⟨i.1, by omega⟩)) =
        1 + ∑ k : Fin 4, 2 * u ⟨k.1 + 1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1 + 1, by omega⟩) := by
      rw [sum_fin5_zero (by omega) (fun i => 2 * (u i ^ 2 / shapeQ (u i))),
        sum_fin4_step (by omega) (fun i => 2 * u i ^ 2 / shapeQ (u i))]
      have hi0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
      have hq1 : shapeQ 1 = 2 := by unfold shapeQ; norm_num
      rw [hi0, hu0, hq1]; ring
    have hh' : ∑ i : Fin 5, 2 * (u ⟨(Fin.castAdd m i).1, by omega⟩ ^ 2 / shapeQ (u ⟨(Fin.castAdd m i).1, by omega⟩)) =
        ∑ i : Fin 5, 2 * (u ⟨i.1, by omega⟩ ^ 2 / shapeQ (u ⟨i.1, by omega⟩)) :=
      Finset.sum_congr rfl fun i _ => by
        have hidx : (⟨(Fin.castAdd m i).1, by omega⟩ : Fin n) = ⟨i.1, by omega⟩ :=
          Fin.ext (by simp [Fin.val_castAdd])
        rw [hidx]
    have ht' : ∑ j : Fin m, 2 * (u ⟨(Fin.natAdd 5 j).1, by omega⟩ ^ 2 / shapeQ (u ⟨(Fin.natAdd 5 j).1, by omega⟩)) =
        ∑ j : Fin m, (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩)) :=
      Finset.sum_congr rfl fun j _ => by
        have hidx : (⟨(Fin.natAdd 5 j).1, by omega⟩ : Fin n) = ⟨5 + j.1, by omega⟩ :=
          Fin.ext (by simp [Fin.val_natAdd])
        rw [hidx]; ring
    rw [hh', hh, ht']

private lemma schur_H_r4_out_caseA (c : R4OutCert)
    (hn6 : 6 ≤ c.n) (hHlo_den : 0 < c.Hlo_den) (hHlo_num : 0 < c.Hlo_num)
    (hgrid : 100 ≤ c.grid) (_hzsp_pos : 0 < c.zsp_num) (_hzsp_lt : c.zsp_num < c.grid)
    (hCA_den : 0 < c.CA_den) (hCA_num : 0 < c.CA_num)
    (hch_len : 2 ≤ c.chain.length) (hch_head : c.chain.head? = some c.zsp_num)
    (hch_last : c.chain.getLast? = some c.grid)
    (hch_chk : checkPow4Chain c.grid ((c.CA_num : ℚ) / c.CA_den) c.chain = true)
    (hdmulA_pos : 1 ≤ c.dmulA) (hktA_pos : 1 ≤ c.ktA) (hktA_lt : c.ktA < 7 * c.dmulA)
    (hk0A_pos : 0 < c.k0A) (hsum_A : c.k0A + 4 * (8 * c.dmulA) + (c.n - 5) * c.ktA = 7 * c.n * c.dmulA)
    (hpA0_q : 0 < (2 * 7 * (c.dmulA : ℚ) - 2 * c.ktA) / (↑(7 * c.n * c.dmulA) - c.ktA))
    (hpA1_q : (2 * 7 * (c.dmulA : ℚ) - 2 * c.ktA) / (↑(7 * c.n * c.dmulA) - c.ktA) < 1)
    (hLA0_q : 0 < (c.LA_num : ℚ) / c.LA_den)
    (hLAUA_q : (c.LA_num : ℚ) / c.LA_den < (c.UA_num : ℚ) / c.UA_den)
    (hUA1_q : (c.UA_num : ℚ) / c.UA_den < 1)
    (hpolyLA_q : 0 < (2 - (2 * 7 * (c.dmulA : ℚ) - 2 * c.ktA) / (↑(7 * c.n * c.dmulA) - c.ktA)) *
        ((c.LA_num : ℚ) / c.LA_den) ^ 2 -
      2 * (1 - (2 * 7 * (c.dmulA : ℚ) - 2 * c.ktA) / (↑(7 * c.n * c.dmulA) - c.ktA)) *
        ((c.LA_num : ℚ) / c.LA_den) +
      (2 * 7 * (c.dmulA : ℚ) - 2 * c.ktA) / (↑(7 * c.n * c.dmulA) - c.ktA))
    (hpolyUA_q : (2 - (2 * 7 * (c.dmulA : ℚ) - 2 * c.ktA) / (↑(7 * c.n * c.dmulA) - c.ktA)) *
        ((c.UA_num : ℚ) / c.UA_den) ^ 2 -
      2 * (1 - (2 * 7 * (c.dmulA : ℚ) - 2 * c.ktA) / (↑(7 * c.n * c.dmulA) - c.ktA)) *
        ((c.UA_num : ℚ) / c.UA_den) +
      (2 * 7 * (c.dmulA : ℚ) - 2 * c.ktA) / (↑(7 * c.n * c.dmulA) - c.ktA) < 0)
    (hUAvert_q : (2 - (2 * 7 * (c.dmulA : ℚ) - 2 * c.ktA) / (↑(7 * c.n * c.dmulA) - c.ktA)) *
        ((c.UA_num : ℚ) / c.UA_den) ≤
      1 - (2 * 7 * (c.dmulA : ℚ) - 2 * c.ktA) / (↑(7 * c.n * c.dmulA) - c.ktA))
    (hBAhalf_q : (1 : ℚ) / 2 ≤ (c.BA_num : ℚ) / c.BA_den)
    (hBALU_q : ((c.UA_num : ℚ) / c.UA_den) ^ (2 * 7 * c.dmulA - 2 * c.ktA) ≤
      (((c.BA_num : ℚ) / c.BA_den) * shapeQRat ((c.LA_num : ℚ) / c.LA_den)) ^ (7 * c.n * c.dmulA - c.ktA))
    (hC1A_q : ((c.BA_num : ℚ) / c.BA_den) ^ (c.n - 5) ≤ (c.C1A_num : ℚ) / c.C1A_den)
    (hHA_q : ((c.Hlo_num : ℚ) / c.Hlo_den) ^ (7 * c.n * c.dmulA) *
        ((c.C1A_num : ℚ) / c.C1A_den) ^ (7 * c.n * c.dmulA - c.ktA) *
        ((c.k0A : ℚ) / ↑(7 * c.n * c.dmulA)) ^ c.k0A *
        (↑(8 * c.dmulA) / (2 * ↑(7 * c.n * c.dmulA))) ^ (4 * (8 * c.dmulA)) *
        ((c.ktA : ℚ) / (2 * ↑(7 * c.n * c.dmulA))) ^ ((c.n - 5) * c.ktA) *
        ((c.CA_num : ℚ) / c.CA_den) ^ (8 * c.dmulA) ≤ 1)
    (u : Fin c.n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hmono : ∀ i j : Fin c.n, i ≤ j → u j ≤ u i)
    (hu4 : (c.zsp_num : ℝ) / c.grid ≤ u ⟨4, by omega⟩)
    (hprod_split : (∏ i : Fin c.n, u i) ^ ((2 : ℝ) / (c.n : ℝ)) =
      (∏ k : Fin 4, u ⟨k.1 + 1, by omega⟩ ^ ((2 : ℝ) / (c.n : ℝ))) *
        ∏ j : Fin (c.n - 5), u ⟨5 + j.1, by omega⟩ ^ ((2 : ℝ) / (c.n : ℝ)))
    (h2sum : 2 * (∑ i : Fin c.n, u i ^ 2 / shapeQ (u i)) =
      1 + (∑ k : Fin 4, 2 * u ⟨k.1 + 1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1 + 1, by omega⟩)) +
          ∑ j : Fin (c.n - 5), (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩))) :
    (((c.Hlo_num : ℚ) / c.Hlo_den : ℚ) : ℝ) * (∏ i : Fin c.n, u i) ^ ((2 : ℝ) / (c.n : ℝ)) ≤
      2 * (∑ i : Fin c.n, u i ^ 2 / shapeQ (u i)) *
        ∏ j : Fin (c.n - 5), shapeQ (u ⟨5 + j.1, by omega⟩) := by
  let m : ℕ := c.n - 5
  let DA : ℕ := 7 * c.n * c.dmulA
  let khA : ℕ := 8 * c.dmulA
  have hDA_pos : 0 < DA := by positivity
  have hDA_ne : DA ≠ 0 := hDA_pos.ne'
  have hDA_kt : 0 < DA - c.ktA := by omega
  have h2dkA : 2 * c.ktA ≤ 2 * 7 * c.dmulA := by omega
  let Hloq : ℚ := (c.Hlo_num : ℚ) / c.Hlo_den
  let CAq : ℚ := (c.CA_num : ℚ) / c.CA_den
  let LAq : ℚ := (c.LA_num : ℚ) / c.LA_den
  let UAq : ℚ := (c.UA_num : ℚ) / c.UA_den
  let BAq : ℚ := (c.BA_num : ℚ) / c.BA_den
  let C1Aq : ℚ := (c.C1A_num : ℚ) / c.C1A_den
  let pAq : ℚ := (2 * 7 * (c.dmulA : ℚ) - 2 * c.ktA) / (DA - c.ktA)
  let nR : ℝ := (c.n : ℝ)
  let DAR : ℝ := (DA : ℝ)
  let khAR : ℝ := (khA : ℝ)
  let ktAR : ℝ := (c.ktA : ℝ)
  let k0AR : ℝ := (c.k0A : ℝ)
  let dmulAR : ℝ := (c.dmulA : ℝ)
  let p2n : ℝ := (2 : ℝ) / nR
  let zspR : ℝ := (c.zsp_num : ℝ) / (c.grid : ℝ)
  have hu_nn : ∀ i : Fin c.n, 0 ≤ u i := fun i => le_of_lt (hu i).1
  have hq_pos : ∀ i : Fin c.n, 0 < shapeQ (u i) := fun i => by unfold shapeQ; nlinarith [(hu i).1, (hu i).2]
  have hnR_pos : 0 < nR := Nat.cast_pos.mpr (by omega)
  have hDAR_pos : 0 < DAR := Nat.cast_pos.mpr hDA_pos
  have hkhAR_pos : 0 < khAR := Nat.cast_pos.mpr (by omega)
  have hktAR_pos : 0 < ktAR := Nat.cast_pos.mpr hktA_pos
  have hk0AR_pos : 0 < k0AR := Nat.cast_pos.mpr hk0A_pos
  have hdmulAR_pos : 0 < dmulAR := Nat.cast_pos.mpr hdmulA_pos
  have hDAR_eq : DAR = 7 * nR * dmulAR := by dsimp [DAR, nR, dmulAR, DA]; push_cast; ring
  have hkhAR_eq : khAR = 8 * dmulAR := by dsimp [khAR, dmulAR, khA]; push_cast; ring
  have hCAR_pos : (0 : ℝ) < (CAq : ℝ) := by
    dsimp [CAq]; push_cast; exact div_pos (Nat.cast_pos.mpr hCA_num) (Nat.cast_pos.mpr hCA_den)
  have hgrid_pos : (0 : ℝ) < (c.grid : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq4_le : ∀ z : ℝ, zspR ≤ z → z ≤ 1 → shapeQ z ^ 4 ≤ (CAq : ℝ) * z := fun z hz1 hz2 => by
    have hb : (c.grid : ℝ) / (c.grid : ℝ) = 1 := div_self hgrid_pos.ne'
    exact shapeQ_pow4_le_of_rat_chain c.grid CAq c.chain c.zsp_num c.grid (by omega)
      hch_len hch_head hch_last hch_chk z hz1 (by rwa [hb])
  have hLA0R : (0 : ℝ) < (LAq : ℝ) := Rat.cast_pos.mpr hLA0_q
  have hLAUAR' : (LAq : ℝ) < (UAq : ℝ) := Rat.cast_lt.mpr hLAUA_q
  have hUA1R : (UAq : ℝ) < 1 := by dsimp [UAq]; exact_mod_cast hUA1_q
  have hqLA_pos : 0 < shapeQ (LAq : ℝ) := by unfold shapeQ; nlinarith
  have hBAhalfR : (1 : ℝ) / 2 ≤ (BAq : ℝ) := by simpa [BAq] using (Rat.cast_le (K := ℝ)).mpr hBAhalf_q
  have hBAR_pos : (0 : ℝ) < (BAq : ℝ) := by linarith
  have hC1AqR : (BAq : ℝ) ^ m ≤ (C1Aq : ℝ) := by dsimp [BAq, C1Aq, m]; exact_mod_cast hC1A_q
  have hpA_num_eq : ((2 * 7 * c.dmulA - 2 * c.ktA : ℕ) : ℝ) = 2 * 7 * dmulAR - 2 * ktAR := by
    rw [Nat.cast_sub h2dkA]; dsimp [dmulAR, ktAR]; push_cast; ring
  have hpA_den_eq : ((DA - c.ktA : ℕ) : ℝ) = DAR - ktAR := by
    rw [Nat.cast_sub (by omega : c.ktA ≤ DA)]
  have hpA_eq : ((2 * 7 * c.dmulA - 2 * c.ktA : ℕ) : ℝ) / ((DA - c.ktA : ℕ) : ℝ) = (pAq : ℝ) := by
    rw [hpA_num_eq, hpA_den_eq]; dsimp [pAq, dmulAR, ktAR, DAR, DA]; push_cast; ring
  have hpA0R : (0 : ℝ) < (pAq : ℝ) := Rat.cast_pos.mpr hpA0_q
  have hpA1R : (pAq : ℝ) < 1 := by dsimp [pAq, DA]; exact_mod_cast hpA1_q
  have hBALUR : (UAq : ℝ) ^ (pAq : ℝ) / shapeQ (LAq : ℝ) ≤ (BAq : ℝ) := by
    rw [div_le_iff₀ hqLA_pos, ← hpA_eq]
    have hpow : (UAq : ℝ) ^ (2 * 7 * c.dmulA - 2 * c.ktA) ≤ ((BAq : ℝ) * shapeQ (LAq : ℝ)) ^ (DA - c.ktA) := by
      rw [← rat_cast_shapeQRat LAq]; dsimp [UAq, BAq, LAq, DA]; exact_mod_cast hBALU_q
    have hlhs : ((UAq : ℝ) ^ (((2 * 7 * c.dmulA - 2 * c.ktA : ℕ) : ℝ) / ((DA - c.ktA : ℕ) : ℝ))) ^ (DA - c.ktA) =
        (UAq : ℝ) ^ (2 * 7 * c.dmulA - 2 * c.ktA) :=
      rpow_div_nat_pow_nat (le_of_lt (lt_trans hLA0R hLAUAR')) _ (DA - c.ktA) hDA_kt.ne'
    exact le_of_pow_le_pow_left₀ hDA_kt.ne' (mul_nonneg hBAR_pos.le hqLA_pos.le) (hlhs.symm ▸ hpow)
  have hBA : ∀ z : ℝ, 0 < z → z ≤ 1 → z ^ (pAq : ℝ) / shapeQ z ≤ (BAq : ℝ) :=
    rpow_div_shapeQ_le hpA0R hpA1R hLA0R hLAUAR' hUA1R
      (by dsimp [pAq, DA, LAq]; exact_mod_cast hpolyLA_q) (by dsimp [pAq, DA, UAq]; exact_mod_cast hpolyUA_q)
      (by dsimp [pAq, DA, UAq]; exact_mod_cast hUAvert_q) hBAhalfR hBALUR
  let w : Fin (5 + m) → ℝ := fun k =>
    if k.1 = 0 then k0AR / DAR
    else if k.1 ≤ 4 then khAR / DAR
    else ktAR / DAR
  let z : Fin (5 + m) → ℝ := fun k =>
    if k.1 = 0 then DAR / k0AR
    else if k.1 ≤ 4 then (2 * u ⟨k.1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1, by omega⟩)) / (khAR / DAR)
    else (2 * u ⟨k.1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1, by omega⟩)) / (ktAR / DAR)
  have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin (5 + m))), 0 ≤ w k := fun k _ => by
    dsimp only [w]; split_ifs <;> positivity
  have hz_nn : ∀ k ∈ (Finset.univ : Finset (Fin (5 + m))), 0 ≤ z k := fun k _ => by
    dsimp only [z]; split_ifs
    · positivity
    · exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hq_pos _).le) (by positivity)
    · exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hq_pos _).le) (by positivity)
  have hw_c0 : w (Fin.castAdd m 0) = k0AR / DAR := by dsimp only [w]; simp
  have hw_c1 : w (Fin.castAdd m 1) = khAR / DAR := by dsimp only [w]; simp
  have hw_c2 : w (Fin.castAdd m 2) = khAR / DAR := by dsimp only [w]; simp
  have hw_c3 : w (Fin.castAdd m 3) = khAR / DAR := by dsimp only [w]; simp
  have hw_c4 : w (Fin.castAdd m 4) = khAR / DAR := by dsimp only [w]; simp
  have hw_tail : ∀ j : Fin m, w (Fin.natAdd 5 j) = ktAR / DAR := fun j => by
    have h0 : (Fin.natAdd 5 j).1 ≠ 0 := by simp [Fin.val_natAdd]
    have h4 : ¬ (Fin.natAdd 5 j).1 ≤ 4 := by simp [Fin.val_natAdd]; omega
    dsimp only [w]; simp only [h0, h4, ↓reduceIte]
  have hz_c0 : z (Fin.castAdd m 0) = DAR / k0AR := by dsimp only [z]; simp
  have hz_c1 : z (Fin.castAdd m 1) = (2 * u ⟨1, by omega⟩ ^ 2 / shapeQ (u ⟨1, by omega⟩)) / (khAR / DAR) := by
    dsimp only [z]; simp
  have hz_c2 : z (Fin.castAdd m 2) = (2 * u ⟨2, by omega⟩ ^ 2 / shapeQ (u ⟨2, by omega⟩)) / (khAR / DAR) := by
    dsimp only [z]; simp
  have hz_c3 : z (Fin.castAdd m 3) = (2 * u ⟨3, by omega⟩ ^ 2 / shapeQ (u ⟨3, by omega⟩)) / (khAR / DAR) := by
    dsimp only [z]; simp
  have hz_c4 : z (Fin.castAdd m 4) = (2 * u ⟨4, by omega⟩ ^ 2 / shapeQ (u ⟨4, by omega⟩)) / (khAR / DAR) := by
    dsimp only [z]; simp
  have hz_tail : ∀ j : Fin m,
      z (Fin.natAdd 5 j) =
        (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩)) / (ktAR / DAR) := fun j => by
    have h0 : (Fin.natAdd 5 j).1 ≠ 0 := by simp [Fin.val_natAdd]
    have h4 : ¬ (Fin.natAdd 5 j).1 ≤ 4 := by simp [Fin.val_natAdd]; omega
    dsimp only [z]; simp only [h0, h4, ↓reduceIte]
    have hidx : (⟨(Fin.natAdd 5 j).1, by omega⟩ : Fin c.n) = ⟨5 + j.1, by omega⟩ := by
      ext; simp [Fin.val_natAdd]
    rw [hidx]
  have hw_sum : ∑ k : Fin (5 + m), w k = 1 := by
    rw [Fin.sum_univ_add]
    have h5 : ∑ k : Fin 5, w (Fin.castAdd m k) = (k0AR + 4 * khAR) / DAR := by
      rw [Fin.sum_univ_five, hw_c0, hw_c1, hw_c2, hw_c3, hw_c4]; ring
    have hm_s : ∑ j : Fin m, w (Fin.natAdd 5 j) = (m : ℝ) * (ktAR / DAR) := by
      simp_rw [hw_tail, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h5, hm_s]
    have hkR : k0AR + 4 * khAR + (m : ℝ) * ktAR = DAR := by
      dsimp only [k0AR, khAR, ktAR, DAR]; exact_mod_cast hsum_A
    rw [← mul_div_assoc, ← add_div, hkR, div_self hDAR_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum hz_nn
  have hrhs : ∑ k : Fin (5 + m), w k * z k = 2 * (∑ i : Fin c.n, u i ^ 2 / shapeQ (u i)) := by
    rw [h2sum, Fin.sum_univ_add]
    have h5 : ∑ k : Fin 5, w (Fin.castAdd m k) * z (Fin.castAdd m k) =
        1 + ∑ k : Fin 4, 2 * u ⟨k.1 + 1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1 + 1, by omega⟩) := by
      rw [Fin.sum_univ_five, sum_fin4_step (by omega) (fun i => 2 * u i ^ 2 / shapeQ (u i)),
        hw_c0, hw_c1, hw_c2, hw_c3, hw_c4, hz_c0, hz_c1, hz_c2, hz_c3, hz_c4]
      have hc0 : k0AR / DAR * (DAR / k0AR) = 1 := by field_simp [hk0AR_pos.ne', hDAR_pos.ne']
      have hcmul : ∀ x : ℝ, (khAR / DAR) * (x / (khAR / DAR)) = x := fun x =>
        mul_div_cancel₀ x (div_pos hkhAR_pos hDAR_pos).ne'
      rw [hc0, hcmul, hcmul, hcmul, hcmul]; ring
    have hm_s : ∑ j : Fin m, w (Fin.natAdd 5 j) * z (Fin.natAdd 5 j) =
        ∑ j : Fin m, (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_tail, hz_tail, mul_div_cancel₀ _ (div_pos hktAR_pos hDAR_pos).ne']
    rw [h5, hm_s]
  rw [hrhs] at hamgm
  have hhead_term : ∀ k : Fin 4,
      ((2 * DAR / khAR) ^ (khAR / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) * u ⟨k.1 + 1, by omega⟩ ^ p2n ≤
      (2 * u ⟨k.1 + 1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1 + 1, by omega⟩) / (khAR / DAR)) ^ (khAR / DAR) := fun k => by
    set x := u ⟨k.1 + 1, by omega⟩
    have hx_pos : 0 < x := (hu _).1
    have hx_le1 : x ≤ 1 := (hu _).2
    have hx_ge : zspR ≤ x := le_trans hu4 (hmono ⟨k.1 + 1, by omega⟩ ⟨4, by omega⟩ (by
      change k.1 + 1 ≤ 4; omega))
    have hqx_pos : 0 < shapeQ x := hq_pos _
    have hq4 := hq4_le x hx_ge hx_le1
    have hq8 : shapeQ x ^ 8 ≤ (CAq : ℝ) ^ 2 * x ^ 2 := by
      calc shapeQ x ^ 8 = (shapeQ x ^ 4) ^ 2 := by ring
        _ ≤ ((CAq : ℝ) * x) ^ 2 := pow_le_pow_left₀ (pow_nonneg hqx_pos.le 4) hq4 2
        _ = (CAq : ℝ) ^ 2 * x ^ 2 := by ring
    have hrew : (2 * x ^ 2 / shapeQ x / (khAR / DAR)) ^ (khAR / DAR) =
        (2 * DAR / khAR) ^ (khAR / DAR) * (x ^ 16 / shapeQ x ^ 8) ^ (dmulAR / DAR) := by
      rw [show 2 * x ^ 2 / shapeQ x / (khAR / DAR) = (2 * DAR / khAR) * (x ^ 2 / shapeQ x) by
        field_simp [hkhAR_pos.ne', hDAR_pos.ne']]
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [show khAR / DAR = (8 : ℕ) * (dmulAR / DAR) by rw [hkhAR_eq]; push_cast; ring,
        Real.rpow_mul (by positivity), Real.rpow_natCast, div_pow, ← pow_mul]
    have hpow_le : (CAq : ℝ) ^ (-2 : ℝ) * x ^ 14 ≤ x ^ 16 / shapeQ x ^ 8 := by
      have hx14 : (CAq : ℝ) ^ (-2 : ℝ) * x ^ 14 = x ^ 14 / (CAq : ℝ) ^ 2 := by
        rw [Real.rpow_neg hCAR_pos.le, Real.rpow_two]; ring
      rw [hx14, div_le_div_iff₀ (pow_pos hCAR_pos 2) (pow_pos hqx_pos 8)]
      calc x ^ 14 * shapeQ x ^ 8 ≤ x ^ 14 * ((CAq : ℝ) ^ 2 * x ^ 2) :=
            mul_le_mul_of_nonneg_left hq8 (by positivity)
        _ = x ^ 16 * (CAq : ℝ) ^ 2 := by ring
    have hp2nA : p2n = 14 * (dmulAR / DAR) := by
      dsimp [p2n]; rw [hDAR_eq]; field_simp [hnR_pos.ne', hdmulAR_pos.ne']; ring
    rw [hrew, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (CAq : ℝ) ^ (-((2 * dmulAR) / DAR)) * x ^ p2n
        = ((CAq : ℝ) ^ (-2 : ℝ)) ^ (dmulAR / DAR) * (x ^ (14 : ℕ)) ^ (dmulAR / DAR) := by
          rw [← Real.rpow_mul hCAR_pos.le, ← Real.rpow_natCast x 14, ← Real.rpow_mul hx_pos.le, hp2nA]
          congr 2; ring
      _ = ((CAq : ℝ) ^ (-2 : ℝ) * x ^ 14) ^ (dmulAR / DAR) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (x ^ 16 / shapeQ x ^ 8) ^ (dmulAR / DAR) :=
          Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
  have htail_term : ∀ j : Fin m,
      ((2 * DAR / ktAR) ^ (ktAR / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) * u ⟨5 + j.1, by omega⟩ ^ p2n ≤
      (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩) / (ktAR / DAR)) ^ (ktAR / DAR) *
        shapeQ (u ⟨5 + j.1, by omega⟩) := fun j => by
    set y := u ⟨5 + j.1, by omega⟩
    have hy_pos : 0 < y := (hu _).1
    have hqy_pos : 0 < shapeQ y := hq_pos _
    have hb := hBA y hy_pos (hu _).2
    rw [div_le_iff₀ hqy_pos] at hb
    have hrew : (2 * y ^ 2 / shapeQ y / (ktAR / DAR)) ^ (ktAR / DAR) * shapeQ y =
        (2 * DAR / ktAR) ^ (ktAR / DAR) * y ^ ((2 * ktAR) / DAR) * shapeQ y ^ ((DAR - ktAR) / DAR) := by
      rw [show 2 * y ^ 2 / shapeQ y / (ktAR / DAR) = (2 * DAR / ktAR) * (y ^ 2 / shapeQ y) by
        field_simp [hktAR_pos.ne', hDAR_pos.ne']]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow (sq_nonneg y) hqy_pos.le,
        ← Real.rpow_natCast y 2, ← Real.rpow_mul hy_pos.le]
      have hq_exp : shapeQ y / shapeQ y ^ (ktAR / DAR) = shapeQ y ^ ((DAR - ktAR) / DAR) := by
        rw [show shapeQ y / shapeQ y ^ (ktAR / DAR) = shapeQ y ^ (1 : ℝ) / shapeQ y ^ (ktAR / DAR) by
          rw [Real.rpow_one], ← Real.rpow_sub hqy_pos]
        congr 1; field_simp [hDAR_pos.ne']
      rw [show ((2 : ℕ) : ℝ) * (ktAR / DAR) = (2 * ktAR) / DAR by push_cast; ring,
        show (2 * DAR / ktAR) ^ (ktAR / DAR) * (y ^ ((2 * ktAR) / DAR) / shapeQ y ^ (ktAR / DAR)) * shapeQ y =
          (2 * DAR / ktAR) ^ (ktAR / DAR) * y ^ ((2 * ktAR) / DAR) * (shapeQ y / shapeQ y ^ (ktAR / DAR)) by ring,
        hq_exp]
    rw [hrew, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hy_split : y ^ p2n = y ^ ((2 * ktAR) / DAR) * (y ^ (pAq : ℝ)) ^ ((DAR - ktAR) / DAR) := by
      rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]
      congr 1
      rw [← hpA_eq, hpA_num_eq, hpA_den_eq]
      have hsub_pos : DAR - ktAR ≠ 0 := by
        have hlt : (c.ktA : ℝ) < (DA : ℝ) := Nat.cast_lt.mpr (by omega)
        dsimp [ktAR, DAR]; linarith
      have hmul : (2 * 7 * dmulAR - 2 * ktAR) / (DAR - ktAR) * ((DAR - ktAR) / DAR) =
          (2 * 7 * dmulAR - 2 * ktAR) / DAR := by field_simp [hsub_pos, hDAR_pos.ne']
      rw [hmul, ← add_div]
      dsimp [p2n]; rw [hDAR_eq]; field_simp [hnR_pos.ne', hdmulAR_pos.ne']; ring
    rw [hy_split, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy_pos.le _)
    have hsub_nn : 0 ≤ (DAR - ktAR) / DAR := by
      have hle : (c.ktA : ℝ) ≤ (DA : ℝ) := Nat.cast_le.mpr (by omega)
      exact div_nonneg (sub_nonneg.mpr hle) hDAR_pos.le
    have h1 : (y ^ (pAq : ℝ)) ^ ((DAR - ktAR) / DAR) ≤ ((BAq : ℝ) * shapeQ y) ^ ((DAR - ktAR) / DAR) :=
      Real.rpow_le_rpow (by positivity) hb hsub_nn
    rw [Real.mul_rpow hBAR_pos.le hqy_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hBAR_pos.le (-((DAR - ktAR) / DAR)))
    rwa [← mul_assoc, ← Real.rpow_add hBAR_pos, neg_add_cancel, Real.rpow_zero, one_mul] at h2
  have hprod_z : ∏ k : Fin (5 + m), z k ^ w k =
      (DAR / k0AR) ^ (k0AR / DAR) *
      (∏ k : Fin 4, (2 * u ⟨k.1 + 1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1 + 1, by omega⟩) / (khAR / DAR)) ^ (khAR / DAR)) *
      ∏ j : Fin m, (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩) / (ktAR / DAR)) ^ (ktAR / DAR) := by
    rw [Fin.prod_univ_add]
    have hh : ∏ k : Fin 5, z (Fin.castAdd m k) ^ w (Fin.castAdd m k) =
        (DAR / k0AR) ^ (k0AR / DAR) *
        ∏ k : Fin 4, (2 * u ⟨k.1 + 1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1 + 1, by omega⟩) / (khAR / DAR)) ^ (khAR / DAR) := by
      rw [Fin.prod_univ_five, prod_fin4_step (by omega) (fun i => (2 * u i ^ 2 / shapeQ (u i) / (khAR / DAR)) ^ (khAR / DAR)),
        hw_c0, hw_c1, hw_c2, hw_c3, hw_c4, hz_c0, hz_c1, hz_c2, hz_c3, hz_c4]; ring
    have ht : ∏ j : Fin m, z (Fin.natAdd 5 j) ^ w (Fin.natAdd 5 j) =
        ∏ j : Fin m, (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩) / (ktAR / DAR)) ^ (ktAR / DAR) :=
      Finset.prod_congr rfl fun j _ => by rw [hw_tail, hz_tail]
    rw [hh, ht]
  have hconstA : (Hloq : ℝ) ≤
      (DAR / k0AR) ^ (k0AR / DAR) *
      ((2 * DAR / khAR) ^ (khAR / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) ^ 4 *
      ((2 * DAR / ktAR) ^ (ktAR / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) ^ m := by
    have hpos : 0 < (k0AR / DAR) ^ (k0AR / DAR) *
        ((khAR / (2 * DAR)) ^ (khAR / DAR) * (CAq : ℝ) ^ ((2 * dmulAR) / DAR)) ^ 4 *
        ((ktAR / (2 * DAR)) ^ (ktAR / DAR) * (BAq : ℝ) ^ ((DAR - ktAR) / DAR)) ^ m := by positivity
    rw [← mul_le_mul_iff_right₀ hpos]
    have hRHS_one :
        ((k0AR / DAR) ^ (k0AR / DAR) *
          ((khAR / (2 * DAR)) ^ (khAR / DAR) * (CAq : ℝ) ^ ((2 * dmulAR) / DAR)) ^ 4 *
          ((ktAR / (2 * DAR)) ^ (ktAR / DAR) * (BAq : ℝ) ^ ((DAR - ktAR) / DAR)) ^ m) *
        ((DAR / k0AR) ^ (k0AR / DAR) *
          ((2 * DAR / khAR) ^ (khAR / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) ^ 4 *
          ((2 * DAR / ktAR) ^ (ktAR / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) ^ m) = 1 := by
      have ha : (k0AR / DAR) ^ (k0AR / DAR) * (DAR / k0AR) ^ (k0AR / DAR) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show (k0AR / DAR) * (DAR / k0AR) = 1 by field_simp [hk0AR_pos.ne', hDAR_pos.ne'], Real.one_rpow]
      have hb : ((khAR / (2 * DAR)) ^ (khAR / DAR) * (CAq : ℝ) ^ ((2 * dmulAR) / DAR)) ^ 4 *
          ((2 * DAR / khAR) ^ (khAR / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) ^ 4 = 1 := by
        rw [← mul_pow]
        have hc : ((khAR / (2 * DAR)) ^ (khAR / DAR) * (CAq : ℝ) ^ ((2 * dmulAR) / DAR)) *
            ((2 * DAR / khAR) ^ (khAR / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) = 1 := by
          calc _ = ((khAR / (2 * DAR)) ^ (khAR / DAR) * (2 * DAR / khAR) ^ (khAR / DAR)) *
                ((CAq : ℝ) ^ ((2 * dmulAR) / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) := by ring
            _ = 1 * 1 := by
                rw [← Real.mul_rpow (by positivity) (by positivity),
                  show (khAR / (2 * DAR)) * (2 * DAR / khAR) = 1 by field_simp [hkhAR_pos.ne', hDAR_pos.ne'],
                  Real.one_rpow, ← Real.rpow_add hCAR_pos, add_neg_cancel, Real.rpow_zero]
            _ = 1 := by ring
        rw [hc, one_pow]
      have hc : ((ktAR / (2 * DAR)) ^ (ktAR / DAR) * (BAq : ℝ) ^ ((DAR - ktAR) / DAR)) ^ m *
          ((2 * DAR / ktAR) ^ (ktAR / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) ^ m = 1 := by
        rw [← mul_pow]
        have hd : ((ktAR / (2 * DAR)) ^ (ktAR / DAR) * (BAq : ℝ) ^ ((DAR - ktAR) / DAR)) *
            ((2 * DAR / ktAR) ^ (ktAR / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) = 1 := by
          calc _ = ((ktAR / (2 * DAR)) ^ (ktAR / DAR) * (2 * DAR / ktAR) ^ (ktAR / DAR)) *
                ((BAq : ℝ) ^ ((DAR - ktAR) / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) := by ring
            _ = 1 * 1 := by
                rw [← Real.mul_rpow (by positivity) (by positivity),
                  show (ktAR / (2 * DAR)) * (2 * DAR / ktAR) = 1 by field_simp [hktAR_pos.ne', hDAR_pos.ne'],
                  Real.one_rpow, ← Real.rpow_add hBAR_pos, add_neg_cancel, Real.rpow_zero]
            _ = 1 := by ring
        rw [hd, one_pow]
      calc _ = ((k0AR / DAR) ^ (k0AR / DAR) * (DAR / k0AR) ^ (k0AR / DAR)) *
            (((khAR / (2 * DAR)) ^ (khAR / DAR) * (CAq : ℝ) ^ ((2 * dmulAR) / DAR)) ^ 4 *
              ((2 * DAR / khAR) ^ (khAR / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) ^ 4) *
            (((ktAR / (2 * DAR)) ^ (ktAR / DAR) * (BAq : ℝ) ^ ((DAR - ktAR) / DAR)) ^ m *
              ((2 * DAR / ktAR) ^ (ktAR / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) ^ m) := by ring
        _ = 1 := by rw [ha, hb, hc]; ring
    rw [hRHS_one]
    refine le_of_pow_le_pow_left₀ hDA_ne (by norm_num) ?_
    simp only [one_pow, mul_pow, ← pow_mul]
    rw [rpow_div_nat_pow_nat (by positivity) c.k0A DA hDA_ne,
      ← Real.rpow_natCast ((khAR / (2 * DAR)) ^ (khAR / DAR)) (4 * DA),
      ← Real.rpow_mul (by positivity),
      show (khAR / DAR) * ((4 * DA : ℕ) : ℝ) = ((4 * khA : ℕ) : ℝ) by
        rw [show (khAR / DAR) * ((4 * DA : ℕ) : ℝ) = khAR * (4 : ℝ) * (DAR / DAR) by
          dsimp [DAR]; push_cast; ring, div_self hDAR_pos.ne', mul_one]
        dsimp [khAR]; push_cast; ring,
      Real.rpow_natCast,
      ← Real.rpow_natCast ((CAq : ℝ) ^ ((2 * dmulAR) / DAR)) (4 * DA),
      ← Real.rpow_mul hCAR_pos.le,
      show ((2 * dmulAR) / DAR) * ((4 * DA : ℕ) : ℝ) = ((8 * c.dmulA : ℕ) : ℝ) by
        rw [show ((2 * dmulAR) / DAR) * ((4 * DA : ℕ) : ℝ) = 8 * dmulAR * (DAR / DAR) by
          dsimp [DAR]; push_cast; ring, div_self hDAR_pos.ne', mul_one]
        dsimp [dmulAR]; push_cast; ring,
      Real.rpow_natCast,
      ← Real.rpow_natCast ((ktAR / (2 * DAR)) ^ (ktAR / DAR)) (m * DA),
      ← Real.rpow_mul (by positivity),
      show (ktAR / DAR) * ((m * DA : ℕ) : ℝ) = ((m * c.ktA : ℕ) : ℝ) by
        rw [show (ktAR / DAR) * ((m * DA : ℕ) : ℝ) = (m : ℝ) * ktAR * (DAR / DAR) by
          dsimp [DAR]; push_cast; ring, div_self hDAR_pos.ne', mul_one]
        dsimp [ktAR]; push_cast; ring,
      Real.rpow_natCast,
      ← Real.rpow_natCast ((BAq : ℝ) ^ ((DAR - ktAR) / DAR)) (m * DA),
      ← Real.rpow_mul hBAR_pos.le,
      show ((DAR - ktAR) / DAR) * ((m * DA : ℕ) : ℝ) = ((m * (DA - c.ktA) : ℕ) : ℝ) by
        rw [← hpA_den_eq, show (((DA - c.ktA : ℕ) : ℝ) / DAR) * ((m * DA : ℕ) : ℝ) =
          (m : ℝ) * ((DA - c.ktA : ℕ) : ℝ) * (DAR / DAR) by dsimp [DAR]; push_cast; ring,
          div_self hDAR_pos.ne', mul_one]
        push_cast; ring,
      Real.rpow_natCast]
    have hB_C1A : (BAq : ℝ) ^ (m * (DA - c.ktA)) ≤ (C1Aq : ℝ) ^ (DA - c.ktA) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hC1AqR (DA - c.ktA)
    have hHA_R : (Hloq : ℝ) ^ DA * (C1Aq : ℝ) ^ (DA - c.ktA) * (k0AR / DAR) ^ c.k0A *
        (khAR / (2 * DAR)) ^ (4 * khA) * (ktAR / (2 * DAR)) ^ (m * c.ktA) * (CAq : ℝ) ^ (8 * c.dmulA) ≤ 1 := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hHA_q
      dsimp [Hloq, C1Aq, k0AR, DAR, khAR, khA, ktAR, CAq, DA, m] at h' ⊢
      push_cast at h' ⊢
      exact h'
    calc (k0AR / DAR) ^ c.k0A * ((khAR / (2 * DAR)) ^ (4 * khA) * (CAq : ℝ) ^ (8 * c.dmulA)) *
          ((ktAR / (2 * DAR)) ^ (m * c.ktA) * (BAq : ℝ) ^ (m * (DA - c.ktA))) * (Hloq : ℝ) ^ DA
        = (Hloq : ℝ) ^ DA * (BAq : ℝ) ^ (m * (DA - c.ktA)) * (k0AR / DAR) ^ c.k0A *
            (khAR / (2 * DAR)) ^ (4 * khA) * (ktAR / (2 * DAR)) ^ (m * c.ktA) * (CAq : ℝ) ^ (8 * c.dmulA) := by ring
      _ ≤ (Hloq : ℝ) ^ DA * (C1Aq : ℝ) ^ (DA - c.ktA) * (k0AR / DAR) ^ c.k0A *
            (khAR / (2 * DAR)) ^ (4 * khA) * (ktAR / (2 * DAR)) ^ (m * c.ktA) * (CAq : ℝ) ^ (8 * c.dmulA) := by gcongr
      _ ≤ 1 := hHA_R
  have hhead_prod :
      ((2 * DAR / khAR) ^ (khAR / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) ^ 4 *
        (∏ k : Fin 4, u ⟨k.1 + 1, by omega⟩ ^ p2n) ≤
      ∏ k : Fin 4, (2 * u ⟨k.1 + 1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1 + 1, by omega⟩) / (khAR / DAR)) ^ (khAR / DAR) := by
    have h4c : ((2 * DAR / khAR) ^ (khAR / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) ^ 4 =
        ∏ _k : Fin 4, ((2 * DAR / khAR) ^ (khAR / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h4c, ← Finset.prod_mul_distrib]
    exact prod_le_prod_nonneg Finset.univ
      (fun k _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hCAR_pos.le _)) (Real.rpow_nonneg (hu_nn _) _))
      (fun k _ => hhead_term k)
  have htail_prod :
      ((2 * DAR / ktAR) ^ (ktAR / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) ^ m *
        (∏ j : Fin m, u ⟨5 + j.1, by omega⟩ ^ p2n) ≤
      (∏ j : Fin m, (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩) / (ktAR / DAR)) ^ (ktAR / DAR)) *
        (∏ j : Fin m, shapeQ (u ⟨5 + j.1, by omega⟩)) := by
    have hmc : ((2 * DAR / ktAR) ^ (ktAR / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) ^ m =
        ∏ _j : Fin m, ((2 * DAR / ktAR) ^ (ktAR / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hmc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact prod_le_prod_nonneg Finset.univ
      (fun j _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hBAR_pos.le _)) (Real.rpow_nonneg (hu_nn _) _))
      (fun j _ => htail_term j)
  calc (Hloq : ℝ) * (∏ i : Fin c.n, u i) ^ p2n
      ≤ ((DAR / k0AR) ^ (k0AR / DAR) *
          ((2 * DAR / khAR) ^ (khAR / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) ^ 4 *
          ((2 * DAR / ktAR) ^ (ktAR / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) ^ m) *
          ((∏ k : Fin 4, u ⟨k.1 + 1, by omega⟩ ^ p2n) * ∏ j : Fin m, u ⟨5 + j.1, by omega⟩ ^ p2n) := by
        rw [hprod_split]
        exact mul_le_mul_of_nonneg_right hconstA
          (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (hu_nn _) _)
            (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (hu_nn _) _))
    _ = (DAR / k0AR) ^ (k0AR / DAR) *
          (((2 * DAR / khAR) ^ (khAR / DAR) * (CAq : ℝ) ^ (-((2 * dmulAR) / DAR))) ^ 4 *
            (∏ k : Fin 4, u ⟨k.1 + 1, by omega⟩ ^ p2n)) *
          (((2 * DAR / ktAR) ^ (ktAR / DAR) * (BAq : ℝ) ^ (-((DAR - ktAR) / DAR))) ^ m *
            (∏ j : Fin m, u ⟨5 + j.1, by omega⟩ ^ p2n)) := by ring
    _ ≤ (DAR / k0AR) ^ (k0AR / DAR) *
          (∏ k : Fin 4, (2 * u ⟨k.1 + 1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1 + 1, by omega⟩) / (khAR / DAR)) ^ (khAR / DAR)) *
          ((∏ j : Fin m, (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩) / (ktAR / DAR)) ^ (ktAR / DAR)) *
            (∏ j : Fin m, shapeQ (u ⟨5 + j.1, by omega⟩))) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left hhead_prod (Real.rpow_nonneg (by positivity) _))
          htail_prod
          (mul_nonneg (pow_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hBAR_pos.le _)) _)
            (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (hu_nn _) _))
          (mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg
              (div_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hq_pos _).le) (by positivity)) _))
    _ = (∏ k : Fin (5 + m), z k ^ w k) * ∏ j : Fin m, shapeQ (u ⟨5 + j.1, by omega⟩) := by
        rw [hprod_z]; ring
    _ ≤ 2 * (∑ i : Fin c.n, u i ^ 2 / shapeQ (u i)) * ∏ j : Fin m, shapeQ (u ⟨5 + j.1, by omega⟩) :=
        mul_le_mul_of_nonneg_right hamgm (Finset.prod_nonneg fun j _ => (hq_pos _).le)

private lemma schur_H_r4_out_caseB (c : R4OutCert)
    (hn6 : 6 ≤ c.n) (hHlo_den : 0 < c.Hlo_den) (hHlo_num : 0 < c.Hlo_num)
    (hgrid : 100 ≤ c.grid) (hzsp_pos : 0 < c.zsp_num) (hzsp_lt : c.zsp_num < c.grid)
    (hdmulB_pos : 1 ≤ c.dmulB) (hk4B_pos : 1 ≤ c.k4B) (hk4B_lt : c.k4B < c.dmulB)
    (hktB_pos : 1 ≤ c.ktB) (hktB_lt : c.ktB < c.dmulB) (hk0B_pos : 0 < c.k0B)
    (hsum_B : c.k0B + 3 * c.dmulB + c.k4B + (c.n - 5) * c.ktB = c.n * c.dmulB)
    (hpB0_q : 0 < (2 * (c.dmulB : ℚ) - 2 * c.ktB) / (↑(c.n * c.dmulB) - c.ktB))
    (hpB1_q : (2 * (c.dmulB : ℚ) - 2 * c.ktB) / (↑(c.n * c.dmulB) - c.ktB) < 1)
    (hLB0_q : 0 < (c.LB_num : ℚ) / c.LB_den)
    (hLBUB_q : (c.LB_num : ℚ) / c.LB_den < (c.UB_num : ℚ) / c.UB_den)
    (hUB1_q : (c.UB_num : ℚ) / c.UB_den < 1)
    (hpolyLB_q : 0 < (2 - (2 * (c.dmulB : ℚ) - 2 * c.ktB) / (↑(c.n * c.dmulB) - c.ktB)) *
        ((c.LB_num : ℚ) / c.LB_den) ^ 2 -
      2 * (1 - (2 * (c.dmulB : ℚ) - 2 * c.ktB) / (↑(c.n * c.dmulB) - c.ktB)) *
        ((c.LB_num : ℚ) / c.LB_den) +
      (2 * (c.dmulB : ℚ) - 2 * c.ktB) / (↑(c.n * c.dmulB) - c.ktB))
    (hpolyUB_q : (2 - (2 * (c.dmulB : ℚ) - 2 * c.ktB) / (↑(c.n * c.dmulB) - c.ktB)) *
        ((c.UB_num : ℚ) / c.UB_den) ^ 2 -
      2 * (1 - (2 * (c.dmulB : ℚ) - 2 * c.ktB) / (↑(c.n * c.dmulB) - c.ktB)) *
        ((c.UB_num : ℚ) / c.UB_den) +
      (2 * (c.dmulB : ℚ) - 2 * c.ktB) / (↑(c.n * c.dmulB) - c.ktB) < 0)
    (hUBvert_q : (2 - (2 * (c.dmulB : ℚ) - 2 * c.ktB) / (↑(c.n * c.dmulB) - c.ktB)) *
        ((c.UB_num : ℚ) / c.UB_den) ≤
      1 - (2 * (c.dmulB : ℚ) - 2 * c.ktB) / (↑(c.n * c.dmulB) - c.ktB))
    (hBBhalf_q : (1 : ℚ) / 2 ≤ (c.BB_num : ℚ) / c.BB_den)
    (hBBLU_q : ((c.UB_num : ℚ) / c.UB_den) ^ (2 * c.dmulB - 2 * c.ktB) ≤
      (((c.BB_num : ℚ) / c.BB_den) * shapeQRat ((c.LB_num : ℚ) / c.LB_den)) ^ (c.n * c.dmulB - c.ktB))
    (hC1B_q : ((c.BB_num : ℚ) / c.BB_den) ^ (c.n - 5) ≤ (c.C1B_num : ℚ) / c.C1B_den)
    (hHB_q : ((c.Hlo_num : ℚ) / c.Hlo_den) ^ (c.n * c.dmulB) *
        ((c.C1B_num : ℚ) / c.C1B_den) ^ (c.n * c.dmulB - c.ktB) *
        ((c.k0B : ℚ) / ↑(c.n * c.dmulB)) ^ c.k0B *
        ((c.k4B : ℚ) * shapeQRat ((c.zsp_num : ℚ) / c.grid) / (2 * ↑(c.n * c.dmulB))) ^ c.k4B *
        ((c.zsp_num : ℚ) / c.grid) ^ (2 * c.dmulB - 2 * c.k4B) *
        ((c.ktB : ℚ) / (2 * ↑(c.n * c.dmulB))) ^ ((c.n - 5) * c.ktB) ≤ (c.n : ℚ) ^ (3 * c.dmulB))
    (u : Fin c.n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hu4 : u ⟨4, by omega⟩ < (c.zsp_num : ℝ) / c.grid)
    (hprod_split : (∏ i : Fin c.n, u i) ^ ((2 : ℝ) / (c.n : ℝ)) =
      (∏ k : Fin 4, u ⟨k.1 + 1, by omega⟩ ^ ((2 : ℝ) / (c.n : ℝ))) *
        ∏ j : Fin (c.n - 5), u ⟨5 + j.1, by omega⟩ ^ ((2 : ℝ) / (c.n : ℝ)))
    (h2sum : 2 * (∑ i : Fin c.n, u i ^ 2 / shapeQ (u i)) =
      1 + (∑ k : Fin 4, 2 * u ⟨k.1 + 1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1 + 1, by omega⟩)) +
          ∑ j : Fin (c.n - 5), (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩))) :
    (((c.Hlo_num : ℚ) / c.Hlo_den : ℚ) : ℝ) * (∏ i : Fin c.n, u i) ^ ((2 : ℝ) / (c.n : ℝ)) ≤
      2 * (∑ i : Fin c.n, u i ^ 2 / shapeQ (u i)) *
        ∏ j : Fin (c.n - 5), shapeQ (u ⟨5 + j.1, by omega⟩) := by
  let m : ℕ := c.n - 5
  let DB : ℕ := c.n * c.dmulB
  have hDB_pos : 0 < DB := by positivity
  have hDB_ne : DB ≠ 0 := hDB_pos.ne'
  have hDB_kt : 0 < DB - c.ktB := by omega
  have h2dkB : 2 * c.ktB ≤ 2 * c.dmulB := by omega
  let Hloq : ℚ := (c.Hlo_num : ℚ) / c.Hlo_den
  let LBq : ℚ := (c.LB_num : ℚ) / c.LB_den
  let UBq : ℚ := (c.UB_num : ℚ) / c.UB_den
  let BBq : ℚ := (c.BB_num : ℚ) / c.BB_den
  let C1Bq : ℚ := (c.C1B_num : ℚ) / c.C1B_den
  let zspq : ℚ := (c.zsp_num : ℚ) / c.grid
  let pBq : ℚ := (2 * (c.dmulB : ℚ) - 2 * c.ktB) / (DB - c.ktB)
  let nR : ℝ := (c.n : ℝ)
  let DBR : ℝ := (DB : ℝ)
  let dmulBR : ℝ := (c.dmulB : ℝ)
  let k0BR : ℝ := (c.k0B : ℝ)
  let k4BR : ℝ := (c.k4B : ℝ)
  let ktBR : ℝ := (c.ktB : ℝ)
  let p2n : ℝ := (2 : ℝ) / nR
  have hu_nn : ∀ i : Fin c.n, 0 ≤ u i := fun i => le_of_lt (hu i).1
  have hq_pos : ∀ i : Fin c.n, 0 < shapeQ (u i) := fun i => by unfold shapeQ; nlinarith [(hu i).1, (hu i).2]
  have hnR_pos : 0 < nR := Nat.cast_pos.mpr (by omega)
  have hDBR_pos : 0 < DBR := Nat.cast_pos.mpr hDB_pos
  have hdmulBR_pos : 0 < dmulBR := Nat.cast_pos.mpr hdmulB_pos
  have hk0BR_pos : 0 < k0BR := Nat.cast_pos.mpr hk0B_pos
  have hk4BR_pos : 0 < k4BR := Nat.cast_pos.mpr hk4B_pos
  have hktBR_pos : 0 < ktBR := Nat.cast_pos.mpr hktB_pos
  have hDBR_eq : DBR = nR * dmulBR := by dsimp [DBR, nR, dmulBR, DB]; push_cast; ring
  have hgrid_pos : (0 : ℝ) < (c.grid : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzsp_posR : (0 : ℝ) < (zspq : ℝ) := by
    dsimp [zspq]; push_cast; exact div_pos (Nat.cast_pos.mpr hzsp_pos) hgrid_pos
  have hzsp_le1 : (zspq : ℝ) ≤ 1 := by
    dsimp [zspq]; push_cast; exact (div_le_one hgrid_pos).mpr (Nat.cast_le.mpr (le_of_lt hzsp_lt))
  have hLB0R : (0 : ℝ) < (LBq : ℝ) := Rat.cast_pos.mpr hLB0_q
  have hLBUBR : (LBq : ℝ) < (UBq : ℝ) := Rat.cast_lt.mpr hLBUB_q
  have hUB1R : (UBq : ℝ) < 1 := by dsimp [UBq]; exact_mod_cast hUB1_q
  have hqLB_pos : 0 < shapeQ (LBq : ℝ) := by unfold shapeQ; nlinarith
  have hBBhalfR : (1 : ℝ) / 2 ≤ (BBq : ℝ) := by simpa [BBq] using (Rat.cast_le (K := ℝ)).mpr hBBhalf_q
  have hBBR_pos : (0 : ℝ) < (BBq : ℝ) := by linarith
  have hC1BqR : (BBq : ℝ) ^ m ≤ (C1Bq : ℝ) := by dsimp [BBq, C1Bq, m]; exact_mod_cast hC1B_q
  have hpB_num_eq : ((2 * c.dmulB - 2 * c.ktB : ℕ) : ℝ) = 2 * dmulBR - 2 * ktBR := by
    rw [Nat.cast_sub h2dkB]; dsimp [dmulBR, ktBR]; push_cast; ring
  have hpB_den_eq : ((DB - c.ktB : ℕ) : ℝ) = DBR - ktBR := by
    rw [Nat.cast_sub (by omega : c.ktB ≤ DB)]
  have hpB_eq : ((2 * c.dmulB - 2 * c.ktB : ℕ) : ℝ) / ((DB - c.ktB : ℕ) : ℝ) = (pBq : ℝ) := by
    rw [hpB_num_eq, hpB_den_eq]; dsimp [pBq, dmulBR, ktBR, DBR, DB]; push_cast; ring
  have hpB0R : (0 : ℝ) < (pBq : ℝ) := Rat.cast_pos.mpr hpB0_q
  have hpB1R : (pBq : ℝ) < 1 := by dsimp [pBq, DB]; exact_mod_cast hpB1_q
  have hBBLUR : (UBq : ℝ) ^ (pBq : ℝ) / shapeQ (LBq : ℝ) ≤ (BBq : ℝ) := by
    rw [div_le_iff₀ hqLB_pos, ← hpB_eq]
    have hpow : (UBq : ℝ) ^ (2 * c.dmulB - 2 * c.ktB) ≤ ((BBq : ℝ) * shapeQ (LBq : ℝ)) ^ (DB - c.ktB) := by
      rw [← rat_cast_shapeQRat LBq]; dsimp [UBq, BBq, LBq, DB]; exact_mod_cast hBBLU_q
    have hlhs : ((UBq : ℝ) ^ (((2 * c.dmulB - 2 * c.ktB : ℕ) : ℝ) / ((DB - c.ktB : ℕ) : ℝ))) ^ (DB - c.ktB) =
        (UBq : ℝ) ^ (2 * c.dmulB - 2 * c.ktB) :=
      rpow_div_nat_pow_nat (le_of_lt (lt_trans hLB0R hLBUBR)) _ (DB - c.ktB) hDB_kt.ne'
    exact le_of_pow_le_pow_left₀ hDB_kt.ne' (mul_nonneg hBBR_pos.le hqLB_pos.le) (hlhs.symm ▸ hpow)
  have hBB : ∀ z : ℝ, 0 < z → z ≤ 1 → z ^ (pBq : ℝ) / shapeQ z ≤ (BBq : ℝ) :=
    rpow_div_shapeQ_le hpB0R hpB1R hLB0R hLBUBR hUB1R
      (by dsimp [pBq, DB, LBq]; exact_mod_cast hpolyLB_q) (by dsimp [pBq, DB, UBq]; exact_mod_cast hpolyUB_q)
      (by dsimp [pBq, DB, UBq]; exact_mod_cast hUBvert_q) hBBhalfR hBBLUR
  let w : Fin (5 + m) → ℝ := fun k =>
    if k.1 = 0 then k0BR / DBR
    else if k.1 ≤ 3 then dmulBR / DBR
    else if k.1 = 4 then k4BR / DBR
    else ktBR / DBR
  let z : Fin (5 + m) → ℝ := fun k =>
    if k.1 = 0 then DBR / k0BR
    else if k.1 ≤ 3 then (2 * u ⟨k.1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1, by omega⟩)) / (dmulBR / DBR)
    else if k.1 = 4 then (2 * u ⟨4, by omega⟩ ^ 2 / shapeQ (u ⟨4, by omega⟩)) / (k4BR / DBR)
    else (2 * u ⟨k.1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1, by omega⟩)) / (ktBR / DBR)
  have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin (5 + m))), 0 ≤ w k := fun k _ => by
    dsimp only [w]; split_ifs <;> positivity
  have hz_nn : ∀ k ∈ (Finset.univ : Finset (Fin (5 + m))), 0 ≤ z k := fun k _ => by
    dsimp only [z]; split_ifs
    · positivity
    · exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hq_pos _).le) (by positivity)
    · exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hq_pos _).le) (by positivity)
    · exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hq_pos _).le) (by positivity)
  have hw_c0 : w (Fin.castAdd m 0) = k0BR / DBR := by dsimp only [w]; simp
  have hw_c1 : w (Fin.castAdd m 1) = dmulBR / DBR := by dsimp only [w]; simp
  have hw_c2 : w (Fin.castAdd m 2) = dmulBR / DBR := by dsimp only [w]; simp
  have hw_c3 : w (Fin.castAdd m 3) = dmulBR / DBR := by dsimp only [w]; simp
  have hw_c4 : w (Fin.castAdd m 4) = k4BR / DBR := by dsimp only [w]; simp
  have hz_c0 : z (Fin.castAdd m 0) = DBR / k0BR := by dsimp only [z]; simp
  have hz_c1 : z (Fin.castAdd m 1) = (2 * u ⟨1, by omega⟩ ^ 2 / shapeQ (u ⟨1, by omega⟩)) / (dmulBR / DBR) := by
    dsimp only [z]; simp
  have hz_c2 : z (Fin.castAdd m 2) = (2 * u ⟨2, by omega⟩ ^ 2 / shapeQ (u ⟨2, by omega⟩)) / (dmulBR / DBR) := by
    dsimp only [z]; simp
  have hz_c3 : z (Fin.castAdd m 3) = (2 * u ⟨3, by omega⟩ ^ 2 / shapeQ (u ⟨3, by omega⟩)) / (dmulBR / DBR) := by
    dsimp only [z]; simp
  have hz_c4 : z (Fin.castAdd m 4) = (2 * u ⟨4, by omega⟩ ^ 2 / shapeQ (u ⟨4, by omega⟩)) / (k4BR / DBR) := by
    dsimp only [z]; simp
  have hw_tail : ∀ j : Fin m, w (Fin.natAdd 5 j) = ktBR / DBR := fun j => by
    have h0 : (Fin.natAdd 5 j).1 ≠ 0 := by simp [Fin.val_natAdd]
    have h3 : ¬ (Fin.natAdd 5 j).1 ≤ 3 := by simp [Fin.val_natAdd]; omega
    have h4 : (Fin.natAdd 5 j).1 ≠ 4 := by simp [Fin.val_natAdd]; omega
    dsimp only [w]; simp only [h0, h3, h4, ↓reduceIte]
  have hz_tail : ∀ j : Fin m,
      z (Fin.natAdd 5 j) =
        (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩)) / (ktBR / DBR) := fun j => by
    have h0 : (Fin.natAdd 5 j).1 ≠ 0 := by simp [Fin.val_natAdd]
    have h3 : ¬ (Fin.natAdd 5 j).1 ≤ 3 := by simp [Fin.val_natAdd]; omega
    have h4 : (Fin.natAdd 5 j).1 ≠ 4 := by simp [Fin.val_natAdd]; omega
    dsimp only [z]; simp only [h0, h3, h4, ↓reduceIte]
    have hidx : (⟨(Fin.natAdd 5 j).1, by omega⟩ : Fin c.n) = ⟨5 + j.1, by omega⟩ := by
      ext; simp [Fin.val_natAdd]
    rw [hidx]
  have hw_sum : ∑ k : Fin (5 + m), w k = 1 := by
    rw [Fin.sum_univ_add]
    have h5 : ∑ k : Fin 5, w (Fin.castAdd m k) = (k0BR + 3 * dmulBR + k4BR) / DBR := by
      rw [Fin.sum_univ_five, hw_c0, hw_c1, hw_c2, hw_c3, hw_c4]; ring
    have hm_s : ∑ j : Fin m, w (Fin.natAdd 5 j) = (m : ℝ) * (ktBR / DBR) := by
      simp_rw [hw_tail, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h5, hm_s]
    have hkR : k0BR + 3 * dmulBR + k4BR + (m : ℝ) * ktBR = DBR := by
      dsimp only [k0BR, dmulBR, k4BR, ktBR, DBR]; exact_mod_cast hsum_B
    rw [← mul_div_assoc, ← add_div, hkR, div_self hDBR_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum hz_nn
  have hrhs : ∑ k : Fin (5 + m), w k * z k = 2 * (∑ i : Fin c.n, u i ^ 2 / shapeQ (u i)) := by
    rw [h2sum, Fin.sum_univ_add]
    have h5 : ∑ k : Fin 5, w (Fin.castAdd m k) * z (Fin.castAdd m k) =
        1 + ∑ k : Fin 4, 2 * u ⟨k.1 + 1, by omega⟩ ^ 2 / shapeQ (u ⟨k.1 + 1, by omega⟩) := by
      rw [Fin.sum_univ_five, sum_fin4_step (by omega) (fun i => 2 * u i ^ 2 / shapeQ (u i)),
        hw_c0, hw_c1, hw_c2, hw_c3, hw_c4, hz_c0, hz_c1, hz_c2, hz_c3, hz_c4]
      have hc0 : k0BR / DBR * (DBR / k0BR) = 1 := by field_simp [hk0BR_pos.ne', hDBR_pos.ne']
      have hcm1 : ∀ x : ℝ, (dmulBR / DBR) * (x / (dmulBR / DBR)) = x := fun x =>
        mul_div_cancel₀ x (div_pos hdmulBR_pos hDBR_pos).ne'
      have hcm4 : ∀ x : ℝ, (k4BR / DBR) * (x / (k4BR / DBR)) = x := fun x =>
        mul_div_cancel₀ x (div_pos hk4BR_pos hDBR_pos).ne'
      rw [hc0, hcm1, hcm1, hcm1, hcm4]; ring
    have hm_s : ∑ j : Fin m, w (Fin.natAdd 5 j) * z (Fin.natAdd 5 j) =
        ∑ j : Fin m, (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_tail, hz_tail, mul_div_cancel₀ _ (div_pos hktBR_pos hDBR_pos).ne']
    rw [h5, hm_s]
  rw [hrhs] at hamgm
  have hdmul2_B : 2 * (dmulBR / DBR) = p2n := by
    rw [← mul_div_assoc]
    dsimp only [p2n, dmulBR, DBR, nR] at *
    rw [hDBR_eq, mul_div_mul_right _ _ hdmulBR_pos.ne']
  have hq4_hi_pos : 0 < shapeQ (zspq : ℝ) := shapeQ_pos_of_unit hzsp_posR.le hzsp_le1
  have hu4_lt : u ⟨4, by omega⟩ < (zspq : ℝ) := by dsimp [zspq]; push_cast; exact hu4
  have hq4_le_hi : shapeQ (u ⟨4, by omega⟩) ≤ shapeQ (zspq : ℝ) :=
    shapeQ_mono_of_unit (hu_nn _) hu4_lt.le hzsp_le1
  have h123_term : ∀ i : Fin c.n, nR ^ (dmulBR / DBR) * u i ^ p2n ≤
      (2 * u i ^ 2 / shapeQ (u i) / (dmulBR / DBR)) ^ (dmulBR / DBR) := fun i => by
    have hq2 : shapeQ (u i) ≤ 2 := shapeQ_le_two
    have hle : nR * u i ^ 2 ≤ 2 * u i ^ 2 / shapeQ (u i) / (dmulBR / DBR) := by
      rw [show 2 * u i ^ 2 / shapeQ (u i) / (dmulBR / DBR) = 2 * nR * u i ^ 2 / shapeQ (u i) by
        dsimp only [DBR, nR, dmulBR] at *
        rw [hDBR_eq]; field_simp [hnR_pos.ne', hdmulBR_pos.ne']]
      rw [le_div_iff₀ (hq_pos i)]
      calc nR * u i ^ 2 * shapeQ (u i) ≤ nR * u i ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left hq2 (mul_nonneg hnR_pos.le (sq_nonneg _))
        _ = 2 * nR * u i ^ 2 := by ring
    have heq : nR ^ (dmulBR / DBR) * u i ^ p2n = (nR * u i ^ 2) ^ (dmulBR / DBR) := by
      rw [Real.mul_rpow hnR_pos.le (sq_nonneg _), ← Real.rpow_natCast (u i) 2,
        ← Real.rpow_mul (hu_nn i), show ((2 : ℕ) : ℝ) * (dmulBR / DBR) = p2n by
          rw [← hdmul2_B]; push_cast; ring]
    rw [heq]
    exact Real.rpow_le_rpow (by positivity) hle (by positivity)
  have h4_term :
      (2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) *
        (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR)) * u ⟨4, by omega⟩ ^ p2n ≤
      (2 * u ⟨4, by omega⟩ ^ 2 / shapeQ (u ⟨4, by omega⟩) / (k4BR / DBR)) ^ (k4BR / DBR) := by
    set x := u ⟨4, by omega⟩
    have hx_pos : 0 < x := (hu ⟨4, by omega⟩).1
    have hle : 2 * DBR / (k4BR * shapeQ (zspq : ℝ)) * x ^ 2 ≤ 2 * x ^ 2 / shapeQ x / (k4BR / DBR) := by
      rw [show 2 * x ^ 2 / shapeQ x / (k4BR / DBR) = 2 * DBR / (k4BR * shapeQ x) * x ^ 2 by
        dsimp only [DBR, k4BR]; field_simp [hDBR_pos.ne', hk4BR_pos.ne', (hq_pos ⟨4, by omega⟩).ne']]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hDBR_pos.le)
          (mul_pos hk4BR_pos (hq_pos ⟨4, by omega⟩))
          (mul_le_mul_of_nonneg_left hq4_le_hi hk4BR_pos.le))
        (sq_nonneg x)
    have hxp : (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR)) * x ^ p2n ≤ x ^ ((2 * k4BR) / DBR) := by
      have hpos_exp : 0 ≤ (2 * dmulBR - 2 * k4BR) / DBR := by
        have hle : (c.k4B : ℝ) ≤ (c.dmulB : ℝ) := Nat.cast_le.mpr hk4B_lt.le
        exact div_nonneg (by dsimp [k4BR, dmulBR]; linarith) hDBR_pos.le
      have hx1 : x ^ ((2 * dmulBR - 2 * k4BR) / DBR) ≤ (zspq : ℝ) ^ ((2 * dmulBR - 2 * k4BR) / DBR) :=
        Real.rpow_le_rpow hx_pos.le hu4_lt.le hpos_exp
      have hx2 : x ^ p2n = x ^ ((2 * k4BR) / DBR) * x ^ ((2 * dmulBR - 2 * k4BR) / DBR) := by
        rw [← Real.rpow_add hx_pos]; congr 1; rw [← hdmul2_B]; ring
      rw [hx2, mul_left_comm]
      calc x ^ ((2 * k4BR) / DBR) * ((zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR)) * x ^ ((2 * dmulBR - 2 * k4BR) / DBR))
          ≤ x ^ ((2 * k4BR) / DBR) * ((zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR)) *
              (zspq : ℝ) ^ ((2 * dmulBR - 2 * k4BR) / DBR)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx1 (by positivity)) (by positivity)
        _ = x ^ ((2 * k4BR) / DBR) := by
            rw [← Real.rpow_add hzsp_posR, neg_add_cancel, Real.rpow_zero, mul_one]
    calc (2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) *
          (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR)) * x ^ p2n
        ≤ (2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) * x ^ ((2 * k4BR) / DBR) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hxp (by positivity)
      _ = (2 * DBR / (k4BR * shapeQ (zspq : ℝ)) * x ^ 2) ^ (k4BR / DBR) := by
          rw [Real.mul_rpow (by positivity) (sq_nonneg x), ← Real.rpow_natCast x 2,
            ← Real.rpow_mul hx_pos.le]
          congr 2; push_cast; ring
      _ ≤ (2 * x ^ 2 / shapeQ x / (k4BR / DBR)) ^ (k4BR / DBR) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
  have htail_term : ∀ j : Fin m,
      ((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) * u ⟨5 + j.1, by omega⟩ ^ p2n ≤
      (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩) / (ktBR / DBR)) ^ (ktBR / DBR) *
        shapeQ (u ⟨5 + j.1, by omega⟩) := fun j => by
    set y := u ⟨5 + j.1, by omega⟩
    have hy_pos : 0 < y := (hu _).1
    have hqy_pos : 0 < shapeQ y := hq_pos _
    have hb := hBB y hy_pos (hu _).2
    rw [div_le_iff₀ hqy_pos] at hb
    have hrew : (2 * y ^ 2 / shapeQ y / (ktBR / DBR)) ^ (ktBR / DBR) * shapeQ y =
        (2 * DBR / ktBR) ^ (ktBR / DBR) * y ^ ((2 * ktBR) / DBR) * shapeQ y ^ ((DBR - ktBR) / DBR) := by
      rw [show 2 * y ^ 2 / shapeQ y / (ktBR / DBR) = (2 * DBR / ktBR) * (y ^ 2 / shapeQ y) by
        field_simp [hktBR_pos.ne', hDBR_pos.ne']]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow (sq_nonneg y) hqy_pos.le,
        ← Real.rpow_natCast y 2, ← Real.rpow_mul hy_pos.le]
      have hq_exp : shapeQ y / shapeQ y ^ (ktBR / DBR) = shapeQ y ^ ((DBR - ktBR) / DBR) := by
        rw [show shapeQ y / shapeQ y ^ (ktBR / DBR) = shapeQ y ^ (1 : ℝ) / shapeQ y ^ (ktBR / DBR) by
          rw [Real.rpow_one], ← Real.rpow_sub hqy_pos]
        congr 1; field_simp [hDBR_pos.ne']
      rw [show ((2 : ℕ) : ℝ) * (ktBR / DBR) = (2 * ktBR) / DBR by push_cast; ring,
        show (2 * DBR / ktBR) ^ (ktBR / DBR) * (y ^ ((2 * ktBR) / DBR) / shapeQ y ^ (ktBR / DBR)) * shapeQ y =
          (2 * DBR / ktBR) ^ (ktBR / DBR) * y ^ ((2 * ktBR) / DBR) * (shapeQ y / shapeQ y ^ (ktBR / DBR)) by ring,
        hq_exp]
    rw [hrew, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hy_split : y ^ p2n = y ^ ((2 * ktBR) / DBR) * (y ^ (pBq : ℝ)) ^ ((DBR - ktBR) / DBR) := by
      rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]
      congr 1
      rw [← hpB_eq, hpB_num_eq, hpB_den_eq]
      have hsub_pos : DBR - ktBR ≠ 0 := by
        have hlt : (c.ktB : ℝ) < (DB : ℝ) := Nat.cast_lt.mpr (by omega)
        dsimp [ktBR, DBR]; linarith
      have hmul : (2 * dmulBR - 2 * ktBR) / (DBR - ktBR) * ((DBR - ktBR) / DBR) =
          (2 * dmulBR - 2 * ktBR) / DBR := by field_simp [hsub_pos, hDBR_pos.ne']
      rw [hmul, ← add_div, ← hdmul2_B]; ring
    rw [hy_split, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy_pos.le _)
    have hsub_nn : 0 ≤ (DBR - ktBR) / DBR := by
      have hle : (c.ktB : ℝ) ≤ (DB : ℝ) := Nat.cast_le.mpr (by omega)
      exact div_nonneg (sub_nonneg.mpr hle) hDBR_pos.le
    have h1 : (y ^ (pBq : ℝ)) ^ ((DBR - ktBR) / DBR) ≤ ((BBq : ℝ) * shapeQ y) ^ ((DBR - ktBR) / DBR) :=
      Real.rpow_le_rpow (by positivity) hb hsub_nn
    rw [Real.mul_rpow hBBR_pos.le hqy_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hBBR_pos.le (-((DBR - ktBR) / DBR)))
    rwa [← mul_assoc, ← Real.rpow_add hBBR_pos, neg_add_cancel, Real.rpow_zero, one_mul] at h2
  have hprod_z : ∏ k : Fin (5 + m), z k ^ w k =
      (DBR / k0BR) ^ (k0BR / DBR) *
      (2 * u ⟨1, by omega⟩ ^ 2 / shapeQ (u ⟨1, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
      (2 * u ⟨2, by omega⟩ ^ 2 / shapeQ (u ⟨2, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
      (2 * u ⟨3, by omega⟩ ^ 2 / shapeQ (u ⟨3, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
      (2 * u ⟨4, by omega⟩ ^ 2 / shapeQ (u ⟨4, by omega⟩) / (k4BR / DBR)) ^ (k4BR / DBR) *
      ∏ j : Fin m, (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩) / (ktBR / DBR)) ^ (ktBR / DBR) := by
    rw [Fin.prod_univ_add]
    have hh : ∏ k : Fin 5, z (Fin.castAdd m k) ^ w (Fin.castAdd m k) =
        (DBR / k0BR) ^ (k0BR / DBR) *
        (2 * u ⟨1, by omega⟩ ^ 2 / shapeQ (u ⟨1, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
        (2 * u ⟨2, by omega⟩ ^ 2 / shapeQ (u ⟨2, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
        (2 * u ⟨3, by omega⟩ ^ 2 / shapeQ (u ⟨3, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
        (2 * u ⟨4, by omega⟩ ^ 2 / shapeQ (u ⟨4, by omega⟩) / (k4BR / DBR)) ^ (k4BR / DBR) := by
      rw [Fin.prod_univ_five, hw_c0, hw_c1, hw_c2, hw_c3, hw_c4,
        hz_c0, hz_c1, hz_c2, hz_c3, hz_c4]
    have ht : ∏ j : Fin m, z (Fin.natAdd 5 j) ^ w (Fin.natAdd 5 j) =
        ∏ j : Fin m, (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩) / (ktBR / DBR)) ^ (ktBR / DBR) :=
      Finset.prod_congr rfl fun j _ => by rw [hw_tail, hz_tail]
    rw [hh, ht]
  have hconstB : (Hloq : ℝ) ≤
      (DBR / k0BR) ^ (k0BR / DBR) *
      (nR ^ (dmulBR / DBR)) ^ 3 *
      ((2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) *
        (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR))) *
      ((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) ^ m := by
    have hpos : 0 < (k0BR / DBR) ^ (k0BR / DBR) *
        ((k4BR * shapeQ (zspq : ℝ) / (2 * DBR)) ^ (k4BR / DBR) *
          (zspq : ℝ) ^ ((2 * dmulBR - 2 * k4BR) / DBR)) *
        ((ktBR / (2 * DBR)) ^ (ktBR / DBR) * (BBq : ℝ) ^ ((DBR - ktBR) / DBR)) ^ m := by positivity
    rw [← mul_le_mul_iff_right₀ hpos]
    have hRHS_eq :
        ((k0BR / DBR) ^ (k0BR / DBR) *
          ((k4BR * shapeQ (zspq : ℝ) / (2 * DBR)) ^ (k4BR / DBR) *
            (zspq : ℝ) ^ ((2 * dmulBR - 2 * k4BR) / DBR)) *
          ((ktBR / (2 * DBR)) ^ (ktBR / DBR) * (BBq : ℝ) ^ ((DBR - ktBR) / DBR)) ^ m) *
        ((DBR / k0BR) ^ (k0BR / DBR) * (nR ^ (dmulBR / DBR)) ^ 3 *
          ((2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) *
            (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR))) *
          ((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) ^ m) =
        (nR ^ (dmulBR / DBR)) ^ 3 := by
      have ha : (k0BR / DBR) ^ (k0BR / DBR) * (DBR / k0BR) ^ (k0BR / DBR) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show (k0BR / DBR) * (DBR / k0BR) = 1 by field_simp [hk0BR_pos.ne', hDBR_pos.ne'], Real.one_rpow]
      have hb : ((k4BR * shapeQ (zspq : ℝ) / (2 * DBR)) ^ (k4BR / DBR) *
            (zspq : ℝ) ^ ((2 * dmulBR - 2 * k4BR) / DBR)) *
          ((2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) *
            (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR))) = 1 := by
        calc _ = ((k4BR * shapeQ (zspq : ℝ) / (2 * DBR)) ^ (k4BR / DBR) *
              (2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR)) *
              ((zspq : ℝ) ^ ((2 * dmulBR - 2 * k4BR) / DBR) *
                (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR))) := by ring
          _ = 1 * 1 := by
              rw [← Real.mul_rpow (by positivity) (by positivity),
                show (k4BR * shapeQ (zspq : ℝ) / (2 * DBR)) * (2 * DBR / (k4BR * shapeQ (zspq : ℝ))) = 1 by
                  field_simp [hk4BR_pos.ne', hq4_hi_pos.ne', hDBR_pos.ne'],
                Real.one_rpow, ← Real.rpow_add hzsp_posR, add_neg_cancel, Real.rpow_zero]
          _ = 1 := by ring
      have hc : ((ktBR / (2 * DBR)) ^ (ktBR / DBR) * (BBq : ℝ) ^ ((DBR - ktBR) / DBR)) ^ m *
          ((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) ^ m = 1 := by
        rw [← mul_pow]
        have hd : ((ktBR / (2 * DBR)) ^ (ktBR / DBR) * (BBq : ℝ) ^ ((DBR - ktBR) / DBR)) *
            ((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) = 1 := by
          calc _ = ((ktBR / (2 * DBR)) ^ (ktBR / DBR) * (2 * DBR / ktBR) ^ (ktBR / DBR)) *
                ((BBq : ℝ) ^ ((DBR - ktBR) / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) := by ring
            _ = 1 * 1 := by
                rw [← Real.mul_rpow (by positivity) (by positivity),
                  show (ktBR / (2 * DBR)) * (2 * DBR / ktBR) = 1 by field_simp [hktBR_pos.ne', hDBR_pos.ne'],
                  Real.one_rpow, ← Real.rpow_add hBBR_pos, add_neg_cancel, Real.rpow_zero]
            _ = 1 := by ring
        rw [hd, one_pow]
      calc _ = ((k0BR / DBR) ^ (k0BR / DBR) * (DBR / k0BR) ^ (k0BR / DBR)) *
            (((k4BR * shapeQ (zspq : ℝ) / (2 * DBR)) ^ (k4BR / DBR) *
                (zspq : ℝ) ^ ((2 * dmulBR - 2 * k4BR) / DBR)) *
              ((2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) *
                (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR)))) *
            (((ktBR / (2 * DBR)) ^ (ktBR / DBR) * (BBq : ℝ) ^ ((DBR - ktBR) / DBR)) ^ m *
              ((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) ^ m) *
            (nR ^ (dmulBR / DBR)) ^ 3 := by ring
        _ = (nR ^ (dmulBR / DBR)) ^ 3 := by rw [ha, hb, hc]; ring
    rw [hRHS_eq]
    refine le_of_pow_le_pow_left₀ hDB_ne (by positivity) ?_
    rw [← Real.rpow_natCast ((nR ^ (dmulBR / DBR)) ^ 3) DB,
      ← Real.rpow_natCast (nR ^ (dmulBR / DBR)) 3,
      ← Real.rpow_mul hnR_pos.le, ← Real.rpow_mul hnR_pos.le,
      show (dmulBR / DBR) * (3 : ℕ) * (DB : ℝ) = (((3 * c.dmulB : ℕ) : ℝ)) by
        dsimp [dmulBR, DBR]; push_cast; field_simp [hDBR_pos.ne'],
      Real.rpow_natCast]
    simp only [mul_pow, ← pow_mul]
    rw [rpow_div_nat_pow_nat (by positivity) c.k0B DB hDB_ne,
      rpow_div_nat_pow_nat (by positivity) c.k4B DB hDB_ne,
      show (2 * dmulBR - 2 * k4BR) / DBR = (((2 * c.dmulB - 2 * c.k4B : ℕ) : ℝ) / DBR) by
        rw [Nat.cast_sub (by omega : 2 * c.k4B ≤ 2 * c.dmulB)]; dsimp [dmulBR, k4BR]; push_cast; ring,
      rpow_div_nat_pow_nat hzsp_posR.le (2 * c.dmulB - 2 * c.k4B) DB hDB_ne,
      ← Real.rpow_natCast ((ktBR / (2 * DBR)) ^ (ktBR / DBR)) (m * DB),
      ← Real.rpow_mul (by positivity),
      show (ktBR / DBR) * ((m * DB : ℕ) : ℝ) = ((m * c.ktB : ℕ) : ℝ) by
        rw [show (ktBR / DBR) * ((m * DB : ℕ) : ℝ) = (m : ℝ) * ktBR * (DBR / DBR) by
          dsimp [DBR]; push_cast; ring, div_self hDBR_pos.ne', mul_one]
        dsimp [ktBR]; push_cast; ring,
      Real.rpow_natCast,
      ← Real.rpow_natCast ((BBq : ℝ) ^ ((DBR - ktBR) / DBR)) (m * DB),
      ← Real.rpow_mul hBBR_pos.le,
      show ((DBR - ktBR) / DBR) * ((m * DB : ℕ) : ℝ) = ((m * (DB - c.ktB) : ℕ) : ℝ) by
        rw [← hpB_den_eq, show (((DB - c.ktB : ℕ) : ℝ) / DBR) * ((m * DB : ℕ) : ℝ) =
          (m : ℝ) * ((DB - c.ktB : ℕ) : ℝ) * (DBR / DBR) by dsimp [DBR]; push_cast; ring,
          div_self hDBR_pos.ne', mul_one]
        push_cast; ring,
      Real.rpow_natCast]
    have hB_C1B : (BBq : ℝ) ^ (m * (DB - c.ktB)) ≤ (C1Bq : ℝ) ^ (DB - c.ktB) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hC1BqR (DB - c.ktB)
    have hHB_R : (Hloq : ℝ) ^ DB * (C1Bq : ℝ) ^ (DB - c.ktB) * (k0BR / DBR) ^ c.k0B *
        (k4BR * shapeQ (zspq : ℝ) / (2 * DBR)) ^ c.k4B * (zspq : ℝ) ^ (2 * c.dmulB - 2 * c.k4B) *
        (ktBR / (2 * DBR)) ^ (m * c.ktB) ≤ nR ^ (3 * c.dmulB) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hHB_q
      rw [← rat_cast_shapeQRat zspq]
      dsimp [Hloq, C1Bq, k0BR, DBR, k4BR, zspq, ktBR, nR, DB, m] at h' ⊢
      push_cast at h' ⊢
      exact h'
    calc (k0BR / DBR) ^ c.k0B *
          ((k4BR * shapeQ (zspq : ℝ) / (2 * DBR)) ^ c.k4B * (zspq : ℝ) ^ (2 * c.dmulB - 2 * c.k4B)) *
          ((ktBR / (2 * DBR)) ^ (m * c.ktB) * (BBq : ℝ) ^ (m * (DB - c.ktB))) * (Hloq : ℝ) ^ DB
        = (Hloq : ℝ) ^ DB * (BBq : ℝ) ^ (m * (DB - c.ktB)) * (k0BR / DBR) ^ c.k0B *
            (k4BR * shapeQ (zspq : ℝ) / (2 * DBR)) ^ c.k4B * (zspq : ℝ) ^ (2 * c.dmulB - 2 * c.k4B) *
            (ktBR / (2 * DBR)) ^ (m * c.ktB) := by ring
      _ ≤ (Hloq : ℝ) ^ DB * (C1Bq : ℝ) ^ (DB - c.ktB) * (k0BR / DBR) ^ c.k0B *
            (k4BR * shapeQ (zspq : ℝ) / (2 * DBR)) ^ c.k4B * (zspq : ℝ) ^ (2 * c.dmulB - 2 * c.k4B) *
            (ktBR / (2 * DBR)) ^ (m * c.ktB) := by gcongr
      _ ≤ nR ^ (3 * c.dmulB) := hHB_R
  have htail_prod :
      ((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) ^ m *
        (∏ j : Fin m, u ⟨5 + j.1, by omega⟩ ^ p2n) ≤
      (∏ j : Fin m, (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩) / (ktBR / DBR)) ^ (ktBR / DBR)) *
        (∏ j : Fin m, shapeQ (u ⟨5 + j.1, by omega⟩)) := by
    have hmc : ((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) ^ m =
        ∏ _j : Fin m, ((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hmc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact prod_le_prod_nonneg Finset.univ
      (fun j _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hBBR_pos.le _)) (Real.rpow_nonneg (hu_nn _) _))
      (fun j _ => htail_term j)
  have h0_123 : ∀ i : Fin c.n, 0 ≤ nR ^ (dmulBR / DBR) * u i ^ p2n := fun i =>
    mul_nonneg (Real.rpow_nonneg hnR_pos.le _) (Real.rpow_nonneg (hu_nn i) _)
  have h0_rhs : ∀ i : Fin c.n, 0 ≤ (2 * u i ^ 2 / shapeQ (u i) / (dmulBR / DBR)) ^ (dmulBR / DBR) := fun i =>
    Real.rpow_nonneg (div_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hq_pos i).le)
      (div_pos hdmulBR_pos hDBR_pos).le) _
  have h0_k4 : 0 ≤ (2 * u ⟨4, by omega⟩ ^ 2 / shapeQ (u ⟨4, by omega⟩) / (k4BR / DBR)) ^ (k4BR / DBR) :=
    Real.rpow_nonneg (div_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hq_pos _).le)
      (div_pos hk4BR_pos hDBR_pos).le) _
  have h0_k0 : 0 ≤ (DBR / k0BR) ^ (k0BR / DBR) :=
    Real.rpow_nonneg (div_pos hDBR_pos hk0BR_pos).le _
  have h123_all :
      (nR ^ (dmulBR / DBR)) ^ 3 *
        (u ⟨1, by omega⟩ ^ p2n * u ⟨2, by omega⟩ ^ p2n * u ⟨3, by omega⟩ ^ p2n) ≤
      (2 * u ⟨1, by omega⟩ ^ 2 / shapeQ (u ⟨1, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
      (2 * u ⟨2, by omega⟩ ^ 2 / shapeQ (u ⟨2, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
      (2 * u ⟨3, by omega⟩ ^ 2 / shapeQ (u ⟨3, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) := by
    have hh : (nR ^ (dmulBR / DBR)) ^ 3 *
        (u ⟨1, by omega⟩ ^ p2n * u ⟨2, by omega⟩ ^ p2n * u ⟨3, by omega⟩ ^ p2n) =
        (nR ^ (dmulBR / DBR) * u ⟨1, by omega⟩ ^ p2n) *
        (nR ^ (dmulBR / DBR) * u ⟨2, by omega⟩ ^ p2n) *
        (nR ^ (dmulBR / DBR) * u ⟨3, by omega⟩ ^ p2n) := by ring
    rw [hh]
    have h1 := h123_term ⟨1, by omega⟩
    have h2 := h123_term ⟨2, by omega⟩
    have h3 := h123_term ⟨3, by omega⟩
    exact mul_le_mul (mul_le_mul h1 h2 (h0_123 _) (h0_rhs _)) h3 (h0_123 _)
      (mul_nonneg (h0_rhs _) (h0_rhs _))
  have h4prod : ∏ k : Fin 4, u ⟨k.1 + 1, by omega⟩ ^ p2n =
      u ⟨1, by omega⟩ ^ p2n * u ⟨2, by omega⟩ ^ p2n * u ⟨3, by omega⟩ ^ p2n * u ⟨4, by omega⟩ ^ p2n := by
    rw [Fin.prod_univ_four]; rfl
  calc (Hloq : ℝ) * (∏ i : Fin c.n, u i) ^ p2n
      ≤ ((DBR / k0BR) ^ (k0BR / DBR) *
          (nR ^ (dmulBR / DBR)) ^ 3 *
          ((2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) *
            (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR))) *
          ((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) ^ m) *
          ((∏ k : Fin 4, u ⟨k.1 + 1, by omega⟩ ^ p2n) * ∏ j : Fin m, u ⟨5 + j.1, by omega⟩ ^ p2n) := by
        rw [hprod_split]
        exact mul_le_mul_of_nonneg_right hconstB
          (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (hu_nn _) _)
            (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (hu_nn _) _))
    _ = (DBR / k0BR) ^ (k0BR / DBR) *
          ((nR ^ (dmulBR / DBR)) ^ 3 * (u ⟨1, by omega⟩ ^ p2n * u ⟨2, by omega⟩ ^ p2n * u ⟨3, by omega⟩ ^ p2n)) *
          ((2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) *
            (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR)) * u ⟨4, by omega⟩ ^ p2n) *
          (((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) ^ m *
            ∏ j : Fin m, u ⟨5 + j.1, by omega⟩ ^ p2n) := by rw [h4prod]; ring
    _ ≤ (DBR / k0BR) ^ (k0BR / DBR) *
          ((2 * u ⟨1, by omega⟩ ^ 2 / shapeQ (u ⟨1, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
           (2 * u ⟨2, by omega⟩ ^ 2 / shapeQ (u ⟨2, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
           (2 * u ⟨3, by omega⟩ ^ 2 / shapeQ (u ⟨3, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR)) *
          (2 * u ⟨4, by omega⟩ ^ 2 / shapeQ (u ⟨4, by omega⟩) / (k4BR / DBR)) ^ (k4BR / DBR) *
          ((∏ j : Fin m, (2 * u ⟨5 + j.1, by omega⟩ ^ 2 / shapeQ (u ⟨5 + j.1, by omega⟩) / (ktBR / DBR)) ^ (ktBR / DBR)) *
            (∏ j : Fin m, shapeQ (u ⟨5 + j.1, by omega⟩))) := by
        have h0_4lhs : 0 ≤ (2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) *
            (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR)) * u ⟨4, by omega⟩ ^ p2n :=
          mul_nonneg (mul_nonneg
            (Real.rpow_nonneg (div_pos (mul_pos (by norm_num) hDBR_pos) (mul_pos hk4BR_pos hq4_hi_pos)).le _)
            (Real.rpow_nonneg hzsp_posR.le _))
            (Real.rpow_nonneg (hu_nn _) _)
        have h0_tail : 0 ≤ ((2 * DBR / ktBR) ^ (ktBR / DBR) * (BBq : ℝ) ^ (-((DBR - ktBR) / DBR))) ^ m *
            ∏ j : Fin m, u ⟨5 + j.1, by omega⟩ ^ p2n :=
          mul_nonneg
            (pow_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos (mul_pos (by norm_num) hDBR_pos) hktBR_pos).le _)
              (Real.rpow_nonneg hBBR_pos.le _)) _)
            (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (hu_nn _) _)
        have h1234 :
            ((nR ^ (dmulBR / DBR)) ^ 3 * (u ⟨1, by omega⟩ ^ p2n * u ⟨2, by omega⟩ ^ p2n * u ⟨3, by omega⟩ ^ p2n)) *
            ((2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) *
              (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR)) * u ⟨4, by omega⟩ ^ p2n) ≤
            ((2 * u ⟨1, by omega⟩ ^ 2 / shapeQ (u ⟨1, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
             (2 * u ⟨2, by omega⟩ ^ 2 / shapeQ (u ⟨2, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
             (2 * u ⟨3, by omega⟩ ^ 2 / shapeQ (u ⟨3, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR)) *
            (2 * u ⟨4, by omega⟩ ^ 2 / shapeQ (u ⟨4, by omega⟩) / (k4BR / DBR)) ^ (k4BR / DBR) :=
          mul_le_mul h123_all h4_term h0_4lhs (mul_nonneg (mul_nonneg (h0_rhs _) (h0_rhs _)) (h0_rhs _))
        have h1234' :
            (DBR / k0BR) ^ (k0BR / DBR) *
              ((nR ^ (dmulBR / DBR)) ^ 3 * (u ⟨1, by omega⟩ ^ p2n * u ⟨2, by omega⟩ ^ p2n * u ⟨3, by omega⟩ ^ p2n)) *
              ((2 * DBR / (k4BR * shapeQ (zspq : ℝ))) ^ (k4BR / DBR) *
                (zspq : ℝ) ^ (-((2 * dmulBR - 2 * k4BR) / DBR)) * u ⟨4, by omega⟩ ^ p2n) ≤
            (DBR / k0BR) ^ (k0BR / DBR) *
              ((2 * u ⟨1, by omega⟩ ^ 2 / shapeQ (u ⟨1, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
               (2 * u ⟨2, by omega⟩ ^ 2 / shapeQ (u ⟨2, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR) *
               (2 * u ⟨3, by omega⟩ ^ 2 / shapeQ (u ⟨3, by omega⟩) / (dmulBR / DBR)) ^ (dmulBR / DBR)) *
              (2 * u ⟨4, by omega⟩ ^ 2 / shapeQ (u ⟨4, by omega⟩) / (k4BR / DBR)) ^ (k4BR / DBR) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1234 h0_k0
        refine mul_le_mul h1234' htail_prod h0_tail
          (mul_nonneg (mul_nonneg h0_k0 (mul_nonneg (mul_nonneg (h0_rhs _) (h0_rhs _)) (h0_rhs _))) h0_k4)
    _ = (∏ k : Fin (5 + m), z k ^ w k) * ∏ j : Fin m, shapeQ (u ⟨5 + j.1, by omega⟩) := by
        rw [hprod_z]; ring
    _ ≤ 2 * (∑ i : Fin c.n, u i ^ 2 / shapeQ (u i)) * ∏ j : Fin m, shapeQ (u ⟨5 + j.1, by omega⟩) :=
        mul_le_mul_of_nonneg_right hamgm (Finset.prod_nonneg fun j _ => (hq_pos _).le)

theorem schur_H_r4_out_of_cert (c : R4OutCert) [NeZero c.n] (hchk : checkR4OutCert c = true) :
    ∀ (u : Fin c.n → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (∀ i j : Fin c.n, i ≤ j → u j ≤ u i) →
      (((c.Hlo_num : ℚ) / c.Hlo_den : ℚ) : ℝ) * (∏ i : Fin c.n, u i) ^ ((2 : ℝ) / (c.n : ℝ)) ≤
        2 * (∑ i : Fin c.n, u i ^ 2 / shapeQ (u i)) *
          ∏ j : Fin (c.n - 5), shapeQ (u ⟨5 + j.1, by
            simp only [checkR4OutCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
            omega⟩) := by
  intro u hu0 hu hmono
  simp only [checkR4OutCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  simp only [and_assoc] at hchk
  rcases hchk with ⟨hn6, hHlo_den, hHlo_num, hgrid, hzsp_pos, hzsp_lt,
    hCA_den, hCA_num, hch_len, hch_head, hch_last, hch_chk,
    hdmulA_pos, hktA_pos, hktA_lt, hk0A_pos, hsum_A,
    hLA_den, hUA_den, hBA_den, hC1A_den,
    hpA0_q, hpA1_q, hLA0_q, hLAUA_q, hUA1_q,
    hpolyLA_q, hpolyUA_q, hUAvert_q, hBAhalf_q, hBALU_q, hC1A_q, hHA_q,
    hdmulB_pos, hk4B_pos, hk4B_lt, hktB_pos, hktB_lt, hk0B_pos, hsum_B,
    hLB_den, hUB_den, hBB_den, hC1B_den,
    hpB0_q, hpB1_q, hLB0_q, hLBUB_q, hUB1_q,
    hpolyLB_q, hpolyUB_q, hUBvert_q, hBBhalf_q, hBBLU_q, hC1B_q, hHB_q⟩
  obtain ⟨hprod_split, h2sum⟩ := r4_out_prod_sum_split c.n hn6 u hu0 hu
  by_cases hu4 : (c.zsp_num : ℝ) / c.grid ≤ u ⟨4, by omega⟩
  · exact schur_H_r4_out_caseA c hn6 hHlo_den hHlo_num hgrid hzsp_pos hzsp_lt
      hCA_den hCA_num hch_len hch_head hch_last hch_chk
      hdmulA_pos hktA_pos hktA_lt hk0A_pos hsum_A
      hpA0_q hpA1_q hLA0_q hLAUA_q hUA1_q hpolyLA_q hpolyUA_q hUAvert_q
      hBAhalf_q hBALU_q hC1A_q hHA_q u hu hmono hu4 hprod_split h2sum
  · push Not at hu4
    exact schur_H_r4_out_caseB c hn6 hHlo_den hHlo_num hgrid hzsp_pos hzsp_lt
      hdmulB_pos hk4B_pos hk4B_lt hktB_pos hktB_lt hk0B_pos hsum_B
      hpB0_q hpB1_q hLB0_q hLBUB_q hUB1_q hpolyLB_q hpolyUB_q hUBvert_q
      hBBhalf_q hBBLU_q hC1B_q hHB_q u hu hu4 hprod_split h2sum
""".lstrip("\n"))

    r4_certs = meta.get("r4_126_certs", {})
    for n in cases_to_emit:
        entry = r4_certs.get(str(n))
        if not entry:
            continue
        s1 = entry["sum1"]
        so = entry["out"]
        nw = NLOWER[n]
        chain_s = "[" + ", ".join(str(x) for x in so["chain"]) + "]"
        out.append(textwrap.dedent(f"""\
        /-- `r = 4` Case 1 (`u₁ + u₂ ≥ 1`) certificate for `n = {n}` (`Hlo = {s1['Hlo_num']}/{s1['Hlo_den']}`). -/
        def certR4Sum1_{n} : R4Sum1Cert :=
          ⟨{s1['n']}, {s1['Hlo_num']}, {s1['Hlo_den']}, {s1['dmul']}, {s1['k0']}, {s1['k12']}, {s1['kt']},
           {s1['L_num']}, {s1['L_den']}, {s1['U_num']}, {s1['U_den']}, {s1['B_num']}, {s1['B_den']},
           {s1['C1_num']}, {s1['C1_den']}, {s1['C2_num']}, {s1['C2_den']}⟩

        theorem certR4Sum1_{n}_ok : checkR4Sum1Cert certR4Sum1_{n} = true := by decide +kernel

        theorem schur_H_{nw}_r4_sum1 :
            ∀ (u : Fin {n} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
              1 ≤ u ⟨1, by omega⟩ + u ⟨2, by omega⟩ →
              (((({s1['Hlo_num']} : ℚ) / {s1['Hlo_den']} : ℚ) : ℝ)) * (∏ i : Fin {n}, u i) ^ ((2 : ℝ) / ({n} : ℝ)) ≤
                (∑ i : Fin {n}, u i ^ 2) * ∏ j : Fin ({n} - 5), shapeQ (u ⟨5 + j.1, by omega⟩) :=
          @schur_H_r4_sum1_of_cert certR4Sum1_{n} ⟨by decide⟩ certR4Sum1_{n}_ok

        /-- `r = 4` Case 2 (`∑ u_i² / shapeQ(u_i)`) certificate for `n = {n}` (`Hlo = {so['Hlo_num']}/{so['Hlo_den']}`). -/
        def certR4Out_{n} : R4OutCert :=
          ⟨{so['n']}, {so['Hlo_num']}, {so['Hlo_den']}, {so['grid']}, {so['zsp_num']}, {so['CA_num']}, {so['CA_den']},
           __CHAIN__,
           {so['dmulA']}, {so['k0A']}, {so['ktA']},
           {so['LA_num']}, {so['LA_den']}, {so['UA_num']}, {so['UA_den']}, {so['BA_num']}, {so['BA_den']}, {so['C1A_num']}, {so['C1A_den']},
           {so['dmulB']}, {so['k0B']}, {so['k4B']}, {so['ktB']},
           {so['LB_num']}, {so['LB_den']}, {so['UB_num']}, {so['UB_den']}, {so['BB_num']}, {so['BB_den']}, {so['C1B_num']}, {so['C1B_den']}⟩

        theorem certR4Out_{n}_ok : checkR4OutCert certR4Out_{n} = true := by decide +kernel

        theorem schur_H_{nw}_r4_out :
            ∀ (u : Fin {n} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
              (∀ i j : Fin {n}, i ≤ j → u j ≤ u i) →
              (((({so['Hlo_num']} : ℚ) / {so['Hlo_den']} : ℚ) : ℝ)) * (∏ i : Fin {n}, u i) ^ ((2 : ℝ) / ({n} : ℝ)) ≤
                2 * (∑ i : Fin {n}, u i ^ 2 / shapeQ (u i)) *
                  ∏ j : Fin ({n} - 5), shapeQ (u ⟨5 + j.1, by omega⟩) :=
          @schur_H_r4_out_of_cert certR4Out_{n} ⟨by decide⟩ certR4Out_{n}_ok
        """).replace("__CHAIN__", chain_s))

    out.append(textwrap.dedent("""\

    end ExtendedSchurAMGM

    end LonelyRunner

    namespace LonelyRunner.StagedCells

    open scoped BigOperators Matrix
    open LonelyRunner.Staged
    open LonelyRunner.TorusRpp

    section TierBLogBridges

    theorem log_speedProd_lt_of_tierB_cert {n : ℕ} (v : Fin n → ℕ) (hv_pos : ∀ i, 0 < v i)
        (effPow B : ℚ) (cert : RatLogCert)
        (hc_pos : decide (0 < effPow) = true)
        (htb : ((speedProd v : ℚ) ^ 2) * effPow < 1)
        (hcert : checkRatLogCert 1 (1 / effPow) B cert = true) :
        Real.log (speedProd v : ℝ) < (B : ℝ) := by
      have hc_q : (0 : ℚ) < effPow := decide_eq_true_eq.mp hc_pos
      have hsq_lt : ((speedProd v : ℚ) ^ 2) < 1 / effPow := (lt_div_iff₀ hc_q).mpr htb
      have hsqR : ((speedProd v : ℝ) ^ 2) < ((1 / effPow : ℚ) : ℝ) := by exact_mod_cast hsq_lt
      have hsp_pos : (0 : ℝ) < (speedProd v : ℝ) := by
        rw [speedProd_eq_prod]
        exact_mod_cast Finset.prod_pos fun i _ => hv_pos i
      have h2log : 2 * Real.log (speedProd v : ℝ) = Real.log ((speedProd v : ℝ) ^ 2) := by
        rw [Real.log_pow]
        norm_num
      have hlog_lt : 2 * Real.log (speedProd v : ℝ) < Real.log ((1 / effPow : ℚ) : ℝ) := by
        rw [h2log]
        exact Real.log_lt_log (pow_pos hsp_pos 2) hsqR
      have hcr := Staged.half_mul_log_lt_of_checkRatLogCert hcert
      linarith
    """))

    for n in [15, 16, 17, 18]:
        if n not in cases_to_emit:
            continue
        nw, Bq, m_u, t_u, r_u = TIERB_BRIDGES[n]
        out.append(textwrap.dedent(f"""\
        theorem tierB_rat_cert_{n} :
            checkRatLogCert 1 (1 / TierBAssembly.effPowTB_{n}) ({Bq}) ⟨{m_u}, {t_u}, {r_u}⟩ = true := by
          decide +kernel

        /-- Unconditional `RelationRankTierB` logarithmic upper bound `log (speedProd v) < {Bq}` for `n = {n}`. -/
        theorem log_speedProd_lt_tierB_{n}
            (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
            {{v : Fin {n} → ℕ}} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
            Real.log (speedProd v : ℝ) < (({Bq} : ℚ) : ℝ) :=
          log_speedProd_lt_of_tierB_cert v hv_pos TierBAssembly.effPowTB_{n} ({Bq}) ⟨{m_u}, {t_u}, {r_u}⟩
            (by decide +kernel) (relation_rank_tierB_bound_{nw} hprev hv_pos hprim hce) tierB_rat_cert_{n}
        """))

    out.append("end TierBLogBridges\n")
    return "\n".join(out)


def emit_allok_list_check(thm_name: str, list_name: str, n: int, B_expr: str, num_cells: int, doc: str) -> str:
    if num_cells <= 40:
        return textwrap.dedent(f"""\
        /-- {doc} -/
        theorem {thm_name} : {list_name}.all (checkCellRow {n} ({B_expr})) = true := by
          decide +kernel
        """)
    mid = num_cells // 2
    return textwrap.dedent(f"""\
    theorem {thm_name}_part1 : ({list_name}.take {mid}).all (checkCellRow {n} ({B_expr})) = true := by
      decide +kernel

    theorem {thm_name}_part2 : ({list_name}.drop {mid}).all (checkCellRow {n} ({B_expr})) = true := by
      decide +kernel

    /-- {doc} -/
    theorem {thm_name} : {list_name}.all (checkCellRow {n} ({B_expr})) = true :=
      list_all_of_split {mid} {list_name} (checkCellRow {n} ({B_expr})) {thm_name}_part1 {thm_name}_part2
    """)


def emit_pred_list_check(
    thm_name: str, list_name: str, pred_expr: str, num_items: int, doc: str = "", chunk: int = 20
) -> str:
    doc_comment = f"/-- {doc} -/\n" if doc else ""
    if num_items <= chunk:
        return textwrap.dedent(f"""\
        {doc_comment}theorem {thm_name} :
            {list_name}.all ({pred_expr}) = true := by
          decide +kernel
        """)

    def split_rec(name: str, expr: str, count: int) -> str:
        if count <= chunk:
            return textwrap.dedent(f"""\
            theorem {name} :
                {expr}.all ({pred_expr}) = true := by
              decide +kernel
            """)
        mid = count // 2
        p1 = split_rec(f"{name}_p1", f"({expr}.take {mid})", mid)
        p2 = split_rec(f"{name}_p2", f"({expr}.drop {mid})", count - mid)
        return p1 + "\n" + p2 + "\n" + textwrap.dedent(f"""\
            theorem {name} :
                {expr}.all ({pred_expr}) = true :=
              list_all_of_split {mid} {expr} ({pred_expr}) {name}_p1 {name}_p2
            """)

    return split_rec(thm_name, list_name, num_items)


def emit_dmax_stage_block(
    n: int,
    st_prefix: str,
    b_tgt_ref: str,
    ws: Sequence[Dict[str, Any]],
    cells_ref: str,
    cells_ok_ref: str,
    lam_list_ref: str,
    lam_ok_ref: str,
) -> str:
    """Emit DmaxWitness list, decide +kernel check, and heavy_class_closed_Dmax_of_cell_row lemma."""
    ws_name = f"{st_prefix}_dmaxWitnesses"
    if not ws:
        return f"def {ws_name} : List GcdShiftGen.DmaxWitness := []\n"
    ws_s = ",\n".join(fmt_dmax_witness(w, indent="  ") for w in ws)
    pred_expr = f"checkDmaxWitnessCellRow {n} (GcdShiftGen.dmaxTable {n}) sharpM_{n} {b_tgt_ref} {lam_list_ref}"
    ok_block = emit_pred_list_check(f"{ws_name}_ok", ws_name, pred_expr, len(ws), chunk=20)
    return textwrap.dedent(f"""\
    /-- Stage prime-free `Dmax` closure witnesses (`{len(ws)}` classes) against `{b_tgt_ref}`. -/
    def {ws_name} : List GcdShiftGen.DmaxWitness := [
    __WS__
    ]

    """).replace("__WS__", ws_s) + ok_block + textwrap.dedent(f"""\

    theorem {st_prefix}_dmaxStage_closed
        (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
        (v : Fin {n} → ℕ) (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
        (k₀ : Fin {n}) (hmax : ∀ i, v i ≤ v k₀)
        (z : Fin ({n} - 1) → (Fin {n} → ℤ)) (bStar : Fin ({n} - 1) → (Fin {n} → ℝ))
        {{row : CellRow}} (hmr : row.m + row.r = {n} - 1) (hrow : row ∈ {cells_ref})
        (h : Fin row.r → (Fin {n} → ℤ))
        (hcell : HasValidCellFlag hmr v k₀ z bStar (listToFin row.m row.Fs) h row.Dcell)
        (hprior : ({b_tgt_ref} : ℝ) ≤ Real.log (speedProd v : ℝ)) :
        ∀ w ∈ {ws_name},
          ∀ (C : Finset (Fin {n})), C.card = w.k →
          ∀ (d : ℕ), 1 ≤ d → (∀ i ∈ C, d ∣ v i) →
          ∀ (t_sub : Fin w.j → ℝ), (∀ i, 0 ≤ t_sub i) →
          (∑ i : Fin w.j, t_sub i ≤ (flagFdelta {n} w.j w.a : ℝ)) →
          ((2 : ℝ) ^ (-(w.j : ℤ)) *
              Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d : ℝ) ^ 2 ≤
            ∏ i : Fin w.j, t_sub i) →
          False := by
      intro w hw C hk_eq d hd hdiv t_sub ht_sub hsum_sub hprod_sub
      have hwk : checkDmaxWitnessCellRow {n} (GcdShiftGen.dmaxTable {n}) sharpM_{n} {b_tgt_ref} {lam_list_ref} w = true :=
        (List.all_eq_true.mp {ws_name}_ok) w hw
      have hpool : Staged.checkPool (listToFin row.m row.Fs) (listToFin row.m row.ds) = true :=
        checkPool_of_checkCellRow_all {cells_ok_ref} hrow
      exact heavy_class_closed_Dmax_of_cell_row (by omega) (by omega) hprev v hv hprim hce k₀ hmax z bStar
        hmr hpool h hcell hrow {lam_ok_ref} sharpM_{n}_bound hwk
        C hk_eq d hd hdiv hprior t_sub ht_sub hsum_sub hprod_sub
    """)


def emit_stage1_cells(cases: Dict[str, Any], cases_to_emit: Sequence[int]) -> str:
    out: List[str] = []
    out.append("/-! ## §5  Stage-1 Prime-Free Cell Tables (`unshiftedCells`, `strictDmaxCells` & `allokCells`) -/\n")
    out.append("section Stage1Cells\n")

    for n in cases_to_emit:
        sm = cases[str(n)]["sharp_M"]
        ulo_s = fmt_rat(*sm["u_lo"])
        uhi_s = fmt_rat(*sm["u_hi"])
        mn_s = fmt_rat(*sm["M_n"])
        out.append(textwrap.dedent(f"""\
        def sharpUlo_{n} : ℚ := {ulo_s}
        def sharpUhi_{n} : ℚ := {uhi_s}
        def sharpM_{n} : ℚ := {mn_s}

        theorem sharpM_{n}_pos : (0 : ℝ) < (sharpM_{n} : ℝ) := by
          exact_mod_cast (by decide +kernel : (0 : ℚ) < sharpM_{n})

        theorem sharpM_{n}_bound (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
            u ^ 2 / (WeightedRounding.speedWeight u) ^ {n} ≤ (sharpM_{n} : ℝ) :=
          FlagGeometry.speedSq_div_speedWeight_pow_le_of_bracket {n} (by omega)
            sharpUlo_{n} sharpUhi_{n} sharpM_{n}
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) hu0 hu1
        """))

        s1 = cases[str(n)]["stage1_PB"]

        # Unshifted DP
        unsh_cells = s1["unshifted_DP_cells"]
        b_unsh = max(Fraction(*c["B_prime"]) for c in unsh_cells)
        b_unsh_expr = fmt_rat(b_unsh.numerator, b_unsh.denominator)
        out.append(f"def B_unshifted_{n} : ℚ := {b_unsh_expr}\n")
        rows_s = ",\n".join(fmt_cell_row(c, indent="  ") for c in unsh_cells)
        out.append(textwrap.dedent(f"""\
        /-- Stage-1 unshifted DP prime-free cell table (`n = {n}`, `k = {n + 1}`, `{len(unsh_cells)}` cells,
        bound `{float(b_unsh):.4f}`). -/
        def unshiftedCells_{n} : List CellRow := [
        __ROWS__
        ]
        """).replace("__ROWS__", rows_s))
        out.append(emit_allok_list_check(
            f"unshiftedCells_ok_{n}",
            f"unshiftedCells_{n}",
            n,
            f"B_unshifted_{n}",
            len(unsh_cells),
            f"Kernel `checkCellFinal` verification for `unshiftedCells_{n}` (`B ≤ {float(b_unsh):.4f}`).",
        ))
        out.append(textwrap.dedent(f"""\
        theorem unshiftedCells_checkCellFinal_{n} :
            ∀ c ∈ unshiftedCells_{n},
              Staged.checkCellFinal {n} c.r c.m c.X
                (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' B_unshifted_{n} c.cert = true :=
          forall_checkCellFinal_of_all unshiftedCells_ok_{n}
        """))

        # Strict Prime-Free Dmax Stage 1
        sd_cells = s1["strict_dmax_cells"]
        b_sd = Fraction(*s1["B_PB_strict"])
        b_sd_expr = fmt_rat(b_sd.numerator, b_sd.denominator)
        out.append(f"def B_strictDmax_{n} : ℚ := {b_sd_expr}\n")
        rows_sd = ",\n".join(fmt_cell_row(c, indent="  ") for c in sd_cells)
        out.append(textwrap.dedent(f"""\
        /-- Stage-1 prime-free `Dmax` unconditional cell table (`n = {n}`, `k = {n + 1}`, `{len(sd_cells)}` cells,
        bound `{float(b_sd):.4f}`). -/
        def strictDmaxCells_{n} : List CellRow := [
        __ROWS__
        ]
        """).replace("__ROWS__", rows_sd))
        out.append(emit_allok_list_check(
            f"strictDmaxCells_ok_{n}",
            f"strictDmaxCells_{n}",
            n,
            f"B_strictDmax_{n}",
            len(sd_cells),
            f"Kernel `checkCellFinal` verification for `strictDmaxCells_{n}` (`B ≤ {float(b_sd):.4f}`).",
        ))
        out.append(textwrap.dedent(f"""\
        theorem strictDmaxCells_checkCellFinal_{n} :
            ∀ c ∈ strictDmaxCells_{n},
              Staged.checkCellFinal {n} c.r c.m c.X
                (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' B_strictDmax_{n} c.cert = true :=
          forall_checkCellFinal_of_all strictDmaxCells_ok_{n}
        """))
        for st in s1["strict_dmax_trace"]:
            st_idx = st["stage"]
            st_prefix = f"strictDmax_{n}_s{st_idx}"
            fs_s = ", ".join(fmt_rat_pair(x) for x in st["Fs_prev"])
            ds_s = ", ".join(fmt_rat_pair(x) for x in st["ds_prev"])
            inv_s = fmt_rat_pair(st["inv_gamma_kn_pow_n"])
            out.append(textwrap.dedent(f"""\
            def {st_prefix}_Fs : Fin ({n} - 1) → ℚ := listToFin ({n} - 1) [{fs_s}]
            def {st_prefix}_ds : Fin ({n} - 1) → ℚ := listToFin ({n} - 1) [{ds_s}]
            theorem {st_prefix}_pool_ok : Staged.checkPool {st_prefix}_Fs {st_prefix}_ds = true := by decide +kernel
            def {st_prefix}_invGKn : ℚ := {inv_s}
            theorem {st_prefix}_invGKn_eq :
                {st_prefix}_invGKn = (1 / (Staged.gammaFromPool {n} ({n} - 1) {st_prefix}_ds * Staged.flagK {n})) ^ {n} := by
              decide +kernel
            """))
            if "stage_cells" in st:
                cur_cells = st["stage_cells"]
                b_st = max(Fraction(*c["B_prime"]) for c in cur_cells)
                b_st_expr = fmt_rat(b_st.numerator, b_st.denominator)
                sc_rows = ",\n".join(fmt_cell_row(c, indent="  ") for c in cur_cells)
                cells_ref = f"{st_prefix}_cells"
                cells_ok_ref = f"{st_prefix}_cells_ok"
                out.append(f"def {st_prefix}_B_stage : ℚ := {b_st_expr}\n")
                out.append(textwrap.dedent(f"""\
                /-- Stage-1 intermediate `strict_dmax` cell table (`n = {n}`, Stage {st_idx}, `{len(cur_cells)}` cells,
                bound `{float(b_st):.4f}`). -/
                def {cells_ref} : List CellRow := [
                __ROWS__
                ]
                """).replace("__ROWS__", sc_rows))
                out.append(emit_allok_list_check(
                    cells_ok_ref,
                    cells_ref,
                    n,
                    f"{st_prefix}_B_stage",
                    len(cur_cells),
                    f"Kernel `checkCellFinal` verification for `{cells_ref}` (`B ≤ {float(b_st):.4f}`).",
                ))
                out.append(textwrap.dedent(f"""\
                theorem {st_prefix}_cells_checkCellFinal :
                    ∀ c ∈ {cells_ref},
                      Staged.checkCellFinal {n} c.r c.m c.X
                        (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' {st_prefix}_B_stage c.cert = true :=
                  forall_checkCellFinal_of_all {cells_ok_ref}
                """))
            else:
                cur_cells = unsh_cells
                cells_ref = f"unshiftedCells_{n}"
                cells_ok_ref = f"unshiftedCells_ok_{n}"
            lam_s = fmt_lam_list(st["lam_list"])
            out.append(f"def {st_prefix}_lamList : List (ℕ × ℚ) := {lam_s}\n")
            out.append(emit_pred_list_check(
                f"{st_prefix}_lam_ok",
                cells_ref,
                f"checkCellLambdaRow {st_prefix}_lamList",
                len(cur_cells),
                chunk=20,
            ))
            out.append(emit_dmax_stage_block(
                n,
                st_prefix,
                f"B_strictDmax_{n}",
                st["dmax_witnesses"],
                cells_ref,
                cells_ok_ref,
                f"{st_prefix}_lamList",
                f"{st_prefix}_lam_ok",
            ))

        # AllOK PB
        allok_cells = s1["allok_cells"]
        b_allok = Fraction(*s1["allok_B_PB"])
        b_allok_expr = fmt_rat(b_allok.numerator, b_allok.denominator)
        out.append(f"def B_allok_{n} : ℚ := {b_allok_expr}\n")
        rows_a = ",\n".join(fmt_cell_row(c, indent="  ") for c in allok_cells)
        out.append(textwrap.dedent(f"""\
        /-- Stage-1 `Budget.AllOK` prime-free cell table (`n = {n}`, `k = {n + 1}`, `{len(allok_cells)}` cells,
        bound `{float(b_allok):.4f}`). -/
        def allokCells_{n} : List CellRow := [
        __ROWS__
        ]
        """).replace("__ROWS__", rows_a))
        out.append(emit_allok_list_check(
            f"allokCells_ok_{n}",
            f"allokCells_{n}",
            n,
            f"B_allok_{n}",
            len(allok_cells),
            f"Kernel `checkCellFinal` verification for `allokCells_{n}` (`B ≤ {float(b_allok):.4f}`).",
        ))
        out.append(textwrap.dedent(f"""\
        theorem allokCells_checkCellFinal_{n} :
            ∀ c ∈ allokCells_{n},
              Staged.checkCellFinal {n} c.r c.m c.X
                (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' B_allok_{n} c.cert = true :=
          forall_checkCellFinal_of_all allokCells_ok_{n}
        """))

    out.append("end Stage1Cells\n")
    return "\n".join(out)


def emit_stage_trace_defs(
    n: int,
    prefix: str,
    div_suf: str,
    trace: Sequence[Dict[str, Any]],
    tgt_ref: str,
    init_cells: Sequence[Dict[str, Any]],
    init_cells_ref: str,
    init_cells_ok_ref: str,
    other_trace: Optional[Sequence[Dict[str, Any]]] = None,
) -> str:
    out: List[str] = []
    other_by_stage = {st["stage"]: st for st in other_trace} if other_trace else {}
    for st in trace:
        st_idx = st["stage"]
        st_prefix = f"{prefix}_{n}{div_suf}_s{st_idx}"
        fs_s = ", ".join(fmt_rat_pair(x) for x in st["Fs_prev"])
        ds_s = ", ".join(fmt_rat_pair(x) for x in st["ds_prev"])
        inv_s = fmt_rat_pair(st["inv_gamma_kn_pow_n"])
        b_prior_s = fmt_rat_pair(st["B_prior"])
        out.append(textwrap.dedent(f"""\
        def {st_prefix}_Fs : Fin ({n} - 1) → ℚ := listToFin ({n} - 1) [{fs_s}]
        def {st_prefix}_ds : Fin ({n} - 1) → ℚ := listToFin ({n} - 1) [{ds_s}]
        theorem {st_prefix}_pool_ok : Staged.checkPool {st_prefix}_Fs {st_prefix}_ds = true := by decide +kernel
        def {st_prefix}_invGKn : ℚ := {inv_s}
        theorem {st_prefix}_invGKn_eq :
            {st_prefix}_invGKn = (1 / (Staged.gammaFromPool {n} ({n} - 1) {st_prefix}_ds * Staged.flagK {n})) ^ {n} := by
          decide +kernel
        def {st_prefix}_B_prior : ℚ := {b_prior_s}
        """))
        other_st = other_by_stage.get(st_idx)
        same_stage_cells = (
            other_st is not None
            and "stage_cells" in st
            and "stage_cells" in other_st
            and other_st["stage_cells"] == st["stage_cells"]
            and other_st["B_prior"] == st["B_prior"]
        )
        same_init_cells = (
            other_st is not None
            and "stage_cells" not in st
            and "stage_cells" not in other_st
        )
        if "stage_cells" in st:
            cur_cells = st["stage_cells"]
            cells_ref = f"{st_prefix}_cells"
            cells_ok_ref = f"{st_prefix}_cells_ok"
            if same_stage_cells:
                base_st_prefix = f"{prefix}_{n}_s{st_idx}"
                out.append(textwrap.dedent(f"""\
                abbrev {st_prefix}_cells : List CellRow := {base_st_prefix}_cells
                abbrev {st_prefix}_cells_ok := {base_st_prefix}_cells_ok
                abbrev {st_prefix}_cells_checkCellFinal := {base_st_prefix}_cells_checkCellFinal
                """))
            else:
                sc_rows = ",\n".join(fmt_cell_row(c, indent="  ") for c in cur_cells)
                out.append(textwrap.dedent(f"""\
                /-- Intermediate Stage-{st_idx} tightened cell table (`B_prior = {st['B_prior_float']:.4f}`). -/
                def {cells_ref} : List CellRow := [
                __ROWS__
                ]
                """).replace("__ROWS__", sc_rows))
                out.append(emit_allok_list_check(
                    cells_ok_ref,
                    cells_ref,
                    n,
                    f"{st_prefix}_B_prior",
                    len(cur_cells),
                    f"Kernel `checkCellFinal` for `{cells_ref}` (`B_prior ≤ {st['B_prior_float']:.4f}`).",
                ))
                out.append(textwrap.dedent(f"""\
                theorem {st_prefix}_cells_checkCellFinal :
                    ∀ c ∈ {cells_ref},
                      Staged.checkCellFinal {n} c.r c.m c.X
                        (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' {st_prefix}_B_prior c.cert = true :=
                  forall_checkCellFinal_of_all {cells_ok_ref}
                """))
        else:
            cur_cells = init_cells
            cells_ref = init_cells_ref
            cells_ok_ref = init_cells_ok_ref
        if (
            other_st is not None
            and other_st["lam_list"] == st["lam_list"]
            and (same_stage_cells or same_init_cells)
        ):
            base_st_prefix = f"{prefix}_{n}_s{st_idx}"
            out.append(textwrap.dedent(f"""\
            abbrev {st_prefix}_lamList : List (ℕ × ℚ) := {base_st_prefix}_lamList
            abbrev {st_prefix}_lam_ok := {base_st_prefix}_lam_ok
            """))
        else:
            lam_s = fmt_lam_list(st["lam_list"])
            out.append(f"def {st_prefix}_lamList : List (ℕ × ℚ) := {lam_s}\n")
            out.append(emit_pred_list_check(
                f"{st_prefix}_lam_ok",
                cells_ref,
                f"checkCellLambdaRow {st_prefix}_lamList",
                len(cur_cells),
                chunk=20,
            ))
        if st.get("dmax_witnesses"):
            out.append(emit_dmax_stage_block(
                n,
                st_prefix,
                tgt_ref,
                st["dmax_witnesses"],
                cells_ref,
                cells_ok_ref,
                f"{st_prefix}_lamList",
                f"{st_prefix}_lam_ok",
            ))
    return "\n".join(out)


def emit_stage2_cells(cases: Dict[str, Any], cases_to_emit: Sequence[int]) -> str:
    out: List[str] = []
    out.append("/-! ## §6  Stage-2 `PB → PD` Cell Tables (`strictPdCells_{15..20}` & `allokPdCells_{15..20}`) -/\n")
    out.append("section Stage2Cells\n")

    for n in cases_to_emit:
        s1 = cases[str(n)]["stage1_PB"]
        s2 = cases[str(n)]["stage2_PB_PD"]
        for track_key, prefix in [("strict_PB_to_PD", "strictPd"), ("allok_PB_to_PD", "allokPd")]:
            init_prefix = "strictDmax" if prefix == "strictPd" else "allok"
            init_key = "strict_dmax_cells" if prefix == "strictPd" else "allok_cells"
            init_cells = s1[init_key]
            init_cells_ref = f"{init_prefix}Cells_{n}"
            init_cells_ok_ref = f"{init_prefix}Cells_ok_{n}"
            trd = s2[track_key]
            base_d = trd["baseLcm"]
            cells_b = base_d["cells"]
            b_scen = Fraction(*base_d["B_scen"])
            b_tgt = Fraction(*base_d["B_target"])

            out.append(f"def {prefix}BScen_{n} : ℚ := {fmt_rat(b_scen.numerator, b_scen.denominator)}")
            out.append(f"def {prefix}BTarget_{n} : ℚ := {fmt_rat(b_tgt.numerator, b_tgt.denominator)}\n")

            rows_s = ",\n".join(fmt_cell_row(c, indent="  ") for c in cells_b)
            out.append(textwrap.dedent(f"""\
            /-- Stage-2 `{track_key}` cell table (`n = {n}`, `baseLcm = {base_d['divisor_D']}`,
            `{len(cells_b)}` cells, `B_scen = {float(b_scen):.4f}`, `B_target = {float(b_tgt):.4f}`). -/
            def {prefix}Cells_{n} : List CellRow := [
            __ROWS__
            ]
            """).replace("__ROWS__", rows_s))
            out.append(emit_allok_list_check(
                f"{prefix}Cells_ok_{n}",
                f"{prefix}Cells_{n}",
                n,
                f"{prefix}BScen_{n}",
                len(cells_b),
                f"Kernel `checkCellFinal` verification for `{prefix}Cells_{n}` (`B_scen ≤ {float(b_scen):.4f}`).",
            ))
            out.append(textwrap.dedent(f"""\
            theorem {prefix}Cells_checkCellFinal_{n} :
                ∀ c ∈ {prefix}Cells_{n},
                  Staged.checkCellFinal {n} c.r c.m c.X
                    (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' {prefix}BScen_{n} c.cert = true :=
              forall_checkCellFinal_of_all {prefix}Cells_ok_{n}
            """))
            out.append(emit_stage_trace_defs(
                n,
                prefix,
                "",
                base_d["stage_trace"],
                f"{prefix}BTarget_{n}",
                init_cells,
                init_cells_ref,
                init_cells_ok_ref,
            ))

            if "D_forced" in trd:
                fd = trd["D_forced"]
                b_tgt_f = Fraction(*fd["B_target"])
                out.append(f"def {prefix}BTarget_{n}_forced : ℚ := {fmt_rat(b_tgt_f.numerator, b_tgt_f.denominator)}")
                if fd["cells"] == base_d["cells"] and fd["B_scen"] == base_d["B_scen"]:
                    out.append(textwrap.dedent(f"""\
                    abbrev {prefix}BScen_{n}_forced : ℚ := {prefix}BScen_{n}
                    abbrev {prefix}Cells_{n}_forced : List CellRow := {prefix}Cells_{n}
                    abbrev {prefix}Cells_ok_{n}_forced := {prefix}Cells_ok_{n}
                    abbrev {prefix}Cells_checkCellFinal_{n}_forced := {prefix}Cells_checkCellFinal_{n}
                    """))
                else:
                    cells_f = fd["cells"]
                    b_scen_f = Fraction(*fd["B_scen"])
                    out.append(f"def {prefix}BScen_{n}_forced : ℚ := {fmt_rat(b_scen_f.numerator, b_scen_f.denominator)}\n")
                    rows_f = ",\n".join(fmt_cell_row(c, indent="  ") for c in cells_f)
                    out.append(textwrap.dedent(f"""\
                    /-- Stage-2 `{track_key}` cell table (`n = {n}`, `D_forced = {fd['divisor_D']}`,
                    `{len(cells_f)}` cells, `B_scen = {float(b_scen_f):.4f}`, `B_target = {float(b_tgt_f):.4f}`). -/
                    def {prefix}Cells_{n}_forced : List CellRow := [
                    __ROWS__
                    ]
                    """).replace("__ROWS__", rows_f))
                    out.append(emit_allok_list_check(
                        f"{prefix}Cells_ok_{n}_forced",
                        f"{prefix}Cells_{n}_forced",
                        n,
                        f"{prefix}BScen_{n}_forced",
                        len(cells_f),
                        f"Kernel `checkCellFinal` verification for `{prefix}Cells_{n}_forced` (`D_forced = {fd['divisor_D']}`).",
                    ))
                    out.append(textwrap.dedent(f"""\
                    theorem {prefix}Cells_checkCellFinal_{n}_forced :
                        ∀ c ∈ {prefix}Cells_{n}_forced,
                          Staged.checkCellFinal {n} c.r c.m c.X
                            (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' {prefix}BScen_{n}_forced c.cert = true :=
                      forall_checkCellFinal_of_all {prefix}Cells_ok_{n}_forced
                    """))
                out.append(emit_stage_trace_defs(
                    n,
                    prefix,
                    "_forced",
                    fd["stage_trace"],
                    f"{prefix}BTarget_{n}_forced",
                    init_cells,
                    init_cells_ref,
                    init_cells_ok_ref,
                    other_trace=base_d["stage_trace"],
                ))

    out.append("end Stage2Cells\n")
    return "\n".join(out)


def prime_ident(n: int, track_short: str, is_forced_or_only: bool, div_has_forced: bool, p0: int) -> str:
    nw = NWORD[n]
    suffix = "" if (is_forced_or_only or not div_has_forced) else "_base"
    return f"primes{nw}{track_short}PD{suffix}_B{p0}"


def emit_pd_list_check(
    thm_name: str, list_expr: str, pred_expr: str, num_ws: int, chunk: int = 20
) -> str:
    if num_ws <= chunk:
        return textwrap.dedent(f"""\
        theorem {thm_name} :
            {list_expr}.all ({pred_expr}) = true := by
          decide +kernel
        """)
    mid = num_ws // 2
    p1 = emit_pd_list_check(f"{thm_name}_p1", f"({list_expr}.take {mid})", pred_expr, mid, chunk)
    p2 = emit_pd_list_check(f"{thm_name}_p2", f"({list_expr}.drop {mid})", pred_expr, num_ws - mid, chunk)
    return p1 + "\n" + p2 + "\n" + textwrap.dedent(f"""\
        theorem {thm_name} :
            {list_expr}.all ({pred_expr}) = true :=
          list_all_of_split {mid} {list_expr} ({pred_expr}) {thm_name}_p1 {thm_name}_p2
        """)


def emit_prime_lists_and_pd(cases: Dict[str, Any], cases_to_emit: Sequence[int]) -> str:
    out: List[str] = []
    out.append("/-! ## §7  Tightened Prime Lists, `log_bound_of_cert_sub` Thresholds & `PDWitness` Verification -/\n")
    out.append("section PrimeListsAndPD\n")

    for n in cases_to_emit:
        bp = BASE_PRIMES[n]
        nsqf = 1
        for x in bp:
            nsqf *= x
        out.append(f"def basePrimes_{n} : List ℕ := {bp}")
        out.append(f"def baseNsqf_{n} : ℕ := {nsqf}\n")

        s2 = cases[str(n)]["stage2_PB_PD"]
        for track_key, track_short, prefix in [
            ("strict_PB_to_PD", "Strict", "strictPd"),
            ("allok_PB_to_PD", "Allok", "allokPd"),
        ]:
            trd = s2[track_key]
            has_forced = "D_forced" in trd
            for div_label, dd in trd.items():
                is_forced = (div_label == "D_forced")
                is_forced_or_only = is_forced or (not has_forced)
                div_suf = "_forced" if (has_forced and is_forced) else ""

                D_val = int(dd["divisor_D"])
                b0_rat = Fraction(*dd["B0_PB"])
                b_scen = Fraction(*dd["B_scen"])
                b_tgt = Fraction(*dd["B_target"])
                assert b_scen <= b_tgt, f"B_scen > B_target at n={n} {track_key} {div_label}"
                b0_expr = fmt_rat(b0_rat.numerator, b0_rat.denominator)
                tgt_ref = f"{prefix}BTarget_{n}{div_suf}"
                scen_ref = f"{prefix}BScen_{n}{div_suf}"

                for pl_name, pv in dd["prime_lists"].items():
                    primes = pv["primes"]
                    m_c, k_c, c_c, d_c, N_c = pv["cert_sub"]
                    pname = prime_ident(n, track_short, is_forced_or_only, has_forced, primes[0])
                    nsqf_full = nsqf
                    for q in primes:
                        nsqf_full *= q

                    p_wrapped = fmt_list_wrapped(primes, per_line=16, indent="  ")
                    N_name = f"modulus_{pname}"
                    out.append(textwrap.dedent(f"""\
                    /-- Tightened Stage-2 `{track_key}` (`{div_label}`, `D = {D_val}`, `n = {n}`, `{len(primes)}` primes
                    `[{primes[0]}..{primes[-1]}]`, threshold `{float(b_tgt):.4f}`). -/
                    def {pname} : List ℕ := __PRIMES__

                    def {N_name} : ℕ :=
                      {N_c}

                    theorem {pname}_primeCert_ok :
                        checkPrimeCert {D_val} {tgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} = true := by
                      decide +kernel

                    theorem {pname}_primes_nodup : {pname}.Nodup :=
                      (checkPrimeCert_sound {D_val} {tgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).1

                    theorem {pname}_primes_prime_coprime :
                        ∀ q ∈ {pname}.toFinset, Nat.Prime q ∧ ¬ q ∣ {D_val} :=
                      (checkPrimeCert_sound {D_val} {tgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).2.1

                    theorem {pname}_prod_eq :
                        {D_val} * ∏ q ∈ {pname}.toFinset, q = {N_name} :=
                      (checkPrimeCert_sound {D_val} {tgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).2.2.1

                    /-- Pure-kernel `log_bound_of_cert_sub` threshold for `{pname}` (`{float(b_tgt):.4f}`). -/
                    theorem log_mul_prod_gt_{pname} :
                        ({tgt_ref} : ℝ) < Real.log (({D_val} * ∏ q ∈ {pname}.toFinset, q : ℕ) : ℝ) :=
                      (checkPrimeCert_sound {D_val} {tgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).2.2.2

                    theorem max_lt_{pname} :
                        max ({scen_ref} : ℝ) ({tgt_ref} : ℝ) <
                          Real.log (({D_val} * ∏ q ∈ {pname}.toFinset, q : ℕ) : ℝ) := by
                      have hs : ({scen_ref} : ℝ) ≤ ({tgt_ref} : ℝ) := by
                        exact_mod_cast (by decide +kernel : {scen_ref} ≤ {tgt_ref})
                      rw [max_eq_right hs]
                      exact log_mul_prod_gt_{pname}
                    """).replace("__PRIMES__", p_wrapped))

                    wname = f"pdWitnesses_{pname}"
                    out.append(textwrap.dedent(f"""\
                    def {wname}_Nsqf : ℕ := {nsqf_full}

                    theorem {pname}_basePDPrimes_ok :
                        checkBasePDPrimes {D_val} basePrimes_{n} {pname} {wname}_Nsqf = true := by
                      decide +kernel
                    """))
                    trace_by_stage = {st["stage"]: st for st in dd["stage_trace"]}
                    init_prefix = "strictDmax" if prefix == "strictPd" else "allok"
                    for st_pd in pv["pd_stages"]:
                        st_idx = st_pd["stage"]
                        ws = st_pd["witnesses"]
                        st_prefix = f"{prefix}_{n}{div_suf}_s{st_idx}"
                        st_tr = trace_by_stage[st_idx]
                        if "stage_cells" in st_tr:
                            cells_ref = f"{st_prefix}_cells"
                            cells_ok_ref = f"{st_prefix}_cells_ok"
                        else:
                            cells_ref = f"{init_prefix}Cells_{n}"
                            cells_ok_ref = f"{init_prefix}Cells_ok_{n}"
                        lam_list_ref = f"{st_prefix}_lamList"
                        lam_ok_ref = f"{st_prefix}_lam_ok"
                        ws_s = ",\n".join(fmt_pd_witness(w, indent="  ") for w in ws) if ws else ""
                        swname = f"{wname}_s{st_idx}"
                        pred_expr = f"checkPDWitnessCellSharp {n} {st_prefix}_B_prior sharpM_{n} {lam_list_ref} {wname}_Nsqf"
                        if ws:
                            ok_block = emit_pd_list_check(f"{swname}_ok", swname, pred_expr, len(ws), chunk=20)
                            out.append(textwrap.dedent(f"""\
                            /-- Stage-{st_idx} `{len(ws)}` failing `(j, k)` cell-coupled sharp/AM-GM `PD` witnesses
                            for `{pname}` against `{cells_ref}` and `{st_prefix}_B_prior`. -/
                            def {swname} : List PDWitness := [
                            __WS__
                            ]

                            """).replace("__WS__", ws_s) + ok_block + textwrap.dedent(f"""\

                            theorem {pname}_pdStage_{st_idx}_closed
                                (v : Fin {n} → ℕ) (hv : ∀ i, 0 < v i)
                                (k₀ : Fin {n}) (hmax : ∀ i, v i ≤ v k₀)
                                (z : Fin ({n} - 1) → (Fin {n} → ℤ)) (bStar : Fin ({n} - 1) → (Fin {n} → ℝ))
                                {{row : CellRow}} (hmr : row.m + row.r = {n} - 1) (hrow : row ∈ {cells_ref})
                                (h : Fin row.r → (Fin {n} → ℤ))
                                (hcell : HasValidCellFlag hmr v k₀ z bStar (listToFin row.m row.Fs) h row.Dcell)
                                (hD : {D_val} ∣ speedProd v)
                                (htail : ∀ q ∈ {pname}.toFinset, q ∣ speedProd v)
                                (hprior : Real.log (speedProd v : ℝ) < ({st_prefix}_B_prior : ℝ)) :
                                ∀ w ∈ {swname},
                                  ∀ (C : Finset (Fin {n})), C.card = w.k →
                                  ∀ (d : ℕ), 1 ≤ d → (∀ i ∈ C, d ∣ v i) →
                                  ∀ (t_sub : Fin w.j → ℝ), (∀ i, 0 ≤ t_sub i) →
                                  (∑ i : Fin w.j, t_sub i ≤ (flagFdelta {n} w.j w.a : ℝ)) →
                                  ((2 : ℝ) ^ (-(w.j : ℤ)) *
                                      Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d : ℝ) ^ 2 ≤
                                    ∏ i : Fin w.j, t_sub i) →
                                  False := by
                              intro w hw C hk_eq d hd hdiv t_sub ht_sub hsum_sub hprod_sub
                              have hwk : checkPDWitnessCellSharp {n} {st_prefix}_B_prior sharpM_{n} {lam_list_ref} {wname}_Nsqf w = true :=
                                (List.all_eq_true.mp {swname}_ok) w hw
                              have hpool : Staged.checkPool (listToFin row.m row.Fs) (listToFin row.m row.ds) = true :=
                                checkPool_of_checkCellRow_all {cells_ok_ref} hrow
                              exact heavy_class_closed_PD_of_cell_table v hv k₀ hmax z bStar
                                hmr hpool h hcell {pname}_primeCert_ok {pname}_basePDPrimes_ok
                                hrow {lam_ok_ref} sharpM_{n}_bound hwk
                                hD htail C hk_eq d hd hdiv hprior t_sub ht_sub hsum_sub hprod_sub
                            """))
                        else:
                            out.append(f"def {swname} : List PDWitness := []\n")

    out.append("end PrimeListsAndPD\n")
    return "\n".join(out)


def emit_endpoints(cases: Dict[str, Any], cases_to_emit: Sequence[int]) -> str:
    out: List[str] = []
    out.append("/-! ## §8  Concrete Two-Stage `PB → PD` Endpoints (`pb_pd_closure_*` & `lonelyRunnerPosInt_*`) -/\n")
    out.append("section Endpoints\n")

    forced_helper = {
        16: ("D16_dvd_of_two_three", "(h2 : ∀ v : Fin 16 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 7 ∣ speedProd v)\n    (h3 : ∀ v : Fin 16 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 4 ∣ speedProd v)", "D16_dvd_of_two_three hv.2 (h2 v hv hprim) (h3 v hv hprim)"),
        17: ("D17_dvd_of_two_three", "(h2 : ∀ v : Fin 17 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 8 ∣ speedProd v)\n    (h3 : ∀ v : Fin 17 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 4 ∣ speedProd v)", "D17_dvd_of_two_three hv.2 (h2 v hv hprim) (h3 v hv hprim)"),
        18: ("D18_dvd_of_two_three", "(h2 : ∀ v : Fin 18 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 8 ∣ speedProd v)\n    (h3 : ∀ v : Fin 18 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 4 ∣ speedProd v)", "D18_dvd_of_two_three hv.2 (h2 v hv hprim) (h3 v hv hprim)"),
        19: ("D19_dvd_of_two_three_five", "(h2 : ∀ v : Fin 19 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 9 ∣ speedProd v)\n    (h3 : ∀ v : Fin 19 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 5 ∣ speedProd v)\n    (h5 : ∀ v : Fin 19 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 5 ^ 2 ∣ speedProd v)", "D19_dvd_of_two_three_five hv.2 (h2 v hv hprim) (h3 v hv hprim) (h5 v hv hprim)"),
        20: ("D20_dvd_of_two_three_five", "(h2 : ∀ v : Fin 20 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 9 ∣ speedProd v)\n    (h3 : ∀ v : Fin 20 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 5 ∣ speedProd v)\n    (h5 : ∀ v : Fin 20 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 5 ^ 2 ∣ speedProd v)", "D20_dvd_of_two_three_five hv.2 (h2 v hv hprim) (h3 v hv hprim) (h5 v hv hprim)"),
    }

    for n in cases_to_emit:
        s2 = cases[str(n)]["stage2_PB_PD"]
        # Track B (AllOK -> PD): unconditional Stage 1 + Stage 2 for all n = 15..20
        trd_b = s2["allok_PB_to_PD"]
        has_forced_b = "D_forced" in trd_b
        for div_label, dd in trd_b.items():
            is_forced = (div_label == "D_forced")
            is_forced_or_only = is_forced or (not has_forced_b)
            div_suf = "_forced" if (has_forced_b and is_forced) else ""
            D_val = int(dd["divisor_D"])
            cells2_ref = f"allokPdCells_{n}{div_suf}"
            cells2_ok_ref = f"allokPdCells_ok_{n}{div_suf}"
            bscen_ref = f"allokPdBScen_{n}{div_suf}"
            btgt_ref = f"allokPdBTarget_{n}{div_suf}"

            for pl_name, pv in dd["prime_lists"].items():
                p0 = pv["primes"][0]
                m_c, k_c, c_c, d_c, _N_c = pv["cert_sub"]
                pname = prime_ident(n, "Allok", is_forced_or_only, has_forced_b, p0)
                N_name = f"modulus_{pname}"
                ep_suf = f"{n}_{div_label}_B{p0}"
                out.append(textwrap.dedent(f"""\
                theorem pb_pd_closure_allok_{ep_suf} {{S₁ S₂ : ℕ}}
                    (v : Fin {n} → ℕ) (hv : ∀ i, 0 < v i)
                    (hdvd : ({D_val} * ∏ q ∈ {pname}.toFinset, q) ∣ ∏ i : Fin {n}, v i)
                    (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ allokCells_{n} }}, Fin c.1.m → ℚ)
                    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
                    (B_prior : ℝ) (hprior : Real.log (∏ i : Fin {n}, (v i : ℝ)) < B_prior)
                    (hcell₁ : Real.log (∏ i : Fin {n}, (v i : ℝ)) < B_prior →
                      ∃ (c : {{ c : CellRow // c ∈ allokCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
                        (∀ s < S₁, (B_allok_{n} : ℝ) ≤ Real.log (∏ i : Fin {n}, (v i : ℝ)) →
                          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
                          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
                    (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ {cells2_ref} }}, Fin c.1.m → ℚ)
                    (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                    (hcell₂ : Real.log (∏ i : Fin {n}, (v i : ℝ)) < (B_allok_{n} : ℝ) →
                      (∀ q ∈ {pname}.toFinset, q ∣ ∏ i : Fin {n}, v i) →
                      ∃ (c : {{ c : CellRow // c ∈ {cells2_ref} }}) (tSum : Fin c.1.m → ℝ),
                        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                        (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                        (∀ s < S₂, ({btgt_ref} : ℝ) ≤ Real.log (∏ i : Fin {n}, (v i : ℝ)) →
                          (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                          (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                    Real.log (∏ i : Fin {n}, (v i : ℝ)) < (B_allok_{n} : ℝ) ∧
                      Real.log (∏ i : Fin {n}, (v i : ℝ)) < max ({bscen_ref} : ℝ) ({btgt_ref} : ℝ) :=
                  pb_pd_closure_of_tables allokCells_{n} {cells2_ref} B_allok_{n} {btgt_ref} {bscen_ref}
                    {D_val} {pname}.toFinset allokCells_ok_{n} {cells2_ok_ref}
                    log_mul_prod_gt_{pname}.le v hv hdvd F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂

                theorem lonelyRunnerPosInt_allok_{ep_suf} {{S₁ S₂ : ℕ}}
                    (hD : ∀ v : Fin {n} → ℕ,
                      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → {D_val} ∣ speedProd v)
                    (hq : ∀ v : Fin {n} → ℕ,
                      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                        ∀ q ∈ {pname}.toFinset, q ∣ speedProd v)
                    (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ allokCells_{n} }}, Fin c.1.m → ℚ)
                    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
                    (B_prior : ℝ)
                    (hprior : ∀ v : Fin {n} → ℕ,
                      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                        Real.log (speedProd v : ℝ) < B_prior)
                    (hcell₁ : ∀ v : Fin {n} → ℕ,
                      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                      Real.log (speedProd v : ℝ) < B_prior →
                      ∃ (c : {{ c : CellRow // c ∈ allokCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
                        (∀ s < S₁, (B_allok_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
                          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
                    (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ {cells2_ref} }}, Fin c.1.m → ℚ)
                    (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                    (hcell₂ : ∀ v : Fin {n} → ℕ,
                      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                      Real.log (speedProd v : ℝ) < (B_allok_{n} : ℝ) →
                      (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
                      ∃ (c : {{ c : CellRow // c ∈ {cells2_ref} }}) (tSum : Fin c.1.m → ℝ),
                        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                        (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                        (∀ s < S₂, ({btgt_ref} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                          (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                          (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
                  lonelyRunnerPosInt_of_tables allokCells_{n} {cells2_ref} B_allok_{n} {btgt_ref} {bscen_ref}
                    {D_val} {btgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name}
                    {pname}_primeCert_ok le_rfl (by decide +kernel)
                    allokCells_ok_{n} {cells2_ok_ref} hD hq F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂
                """))
                if is_forced and n in forced_helper:
                    _, fh_params, fh_call = forced_helper[n]
                    out.append(textwrap.dedent(f"""\
                    theorem lonelyRunnerPosInt_allok_{ep_suf}_of_forced {{S₁ S₂ : ℕ}}
                        __FH_PARAMS__
                        (hq : ∀ v : Fin {n} → ℕ,
                          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                            ∀ q ∈ {pname}.toFinset, q ∣ speedProd v)
                        (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ allokCells_{n} }}, Fin c.1.m → ℚ)
                        (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
                        (B_prior : ℝ)
                        (hprior : ∀ v : Fin {n} → ℕ,
                          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                            Real.log (speedProd v : ℝ) < B_prior)
                        (hcell₁ : ∀ v : Fin {n} → ℕ,
                          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                          Real.log (speedProd v : ℝ) < B_prior →
                          ∃ (c : {{ c : CellRow // c ∈ allokCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                            (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
                            (∀ s < S₁, (B_allok_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                              (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
                              (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
                        (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ {cells2_ref} }}, Fin c.1.m → ℚ)
                        (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                        (hcell₂ : ∀ v : Fin {n} → ℕ,
                          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                          Real.log (speedProd v : ℝ) < (B_allok_{n} : ℝ) →
                          (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
                          ∃ (c : {{ c : CellRow // c ∈ {cells2_ref} }}) (tSum : Fin c.1.m → ℝ),
                            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                            (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                            (∀ s < S₂, ({btgt_ref} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                              (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                              (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                        LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
                      lonelyRunnerPosInt_allok_{ep_suf}
                        (fun v hv hprim => {fh_call})
                        hq F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂
                    """).replace("__FH_PARAMS__", fh_params))

        # Track A (Strict -> PD): uses unconditional prime-free Stage 1 strictDmaxCells_{n} across n = 15..20
        trd_s = s2["strict_PB_to_PD"]
        has_forced_s = "D_forced" in trd_s
        for div_label, dd in trd_s.items():
            is_forced = (div_label == "D_forced")
            is_forced_or_only = is_forced or (not has_forced_s)
            div_suf = "_forced" if (has_forced_s and is_forced) else ""
            D_val = int(dd["divisor_D"])
            cells2_ref = f"strictPdCells_{n}{div_suf}"
            cells2_ok_ref = f"strictPdCells_ok_{n}{div_suf}"
            bscen_ref = f"strictPdBScen_{n}{div_suf}"
            btgt_ref = f"strictPdBTarget_{n}{div_suf}"

            for pl_name, pv in dd["prime_lists"].items():
                p0 = pv["primes"][0]
                m_c, k_c, c_c, d_c, _N_c = pv["cert_sub"]
                pname = prime_ident(n, "Strict", is_forced_or_only, has_forced_s, p0)
                N_name = f"modulus_{pname}"
                ep_suf = f"{n}_{div_label}_B{p0}"
                out.append(textwrap.dedent(f"""\
                theorem pb_pd_closure_strict_{ep_suf} {{S₁ S₂ : ℕ}}
                    (v : Fin {n} → ℕ) (hv : ∀ i, 0 < v i)
                    (hdvd : ({D_val} * ∏ q ∈ {pname}.toFinset, q) ∣ ∏ i : Fin {n}, v i)
                    (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}, Fin c.1.m → ℚ)
                    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
                    (B_prior : ℝ) (hprior : Real.log (∏ i : Fin {n}, (v i : ℝ)) < B_prior)
                    (hcell₁ : Real.log (∏ i : Fin {n}, (v i : ℝ)) < B_prior →
                      ∃ (c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
                        (∀ s < S₁, (B_strictDmax_{n} : ℝ) ≤ Real.log (∏ i : Fin {n}, (v i : ℝ)) →
                          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
                          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
                    (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ {cells2_ref} }}, Fin c.1.m → ℚ)
                    (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                    (hcell₂ : Real.log (∏ i : Fin {n}, (v i : ℝ)) < (B_strictDmax_{n} : ℝ) →
                      (∀ q ∈ {pname}.toFinset, q ∣ ∏ i : Fin {n}, v i) →
                      ∃ (c : {{ c : CellRow // c ∈ {cells2_ref} }}) (tSum : Fin c.1.m → ℝ),
                        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                        (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                        (∀ s < S₂, ({btgt_ref} : ℝ) ≤ Real.log (∏ i : Fin {n}, (v i : ℝ)) →
                          (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                          (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                    Real.log (∏ i : Fin {n}, (v i : ℝ)) < (B_strictDmax_{n} : ℝ) ∧
                      Real.log (∏ i : Fin {n}, (v i : ℝ)) < max ({bscen_ref} : ℝ) ({btgt_ref} : ℝ) :=
                  pb_pd_closure_of_tables strictDmaxCells_{n} {cells2_ref} B_strictDmax_{n} {btgt_ref} {bscen_ref}
                    {D_val} {pname}.toFinset strictDmaxCells_ok_{n} {cells2_ok_ref}
                    log_mul_prod_gt_{pname}.le v hv hdvd F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂

                theorem lonelyRunnerPosInt_strict_{ep_suf} {{S₁ S₂ : ℕ}}
                    (hD : ∀ v : Fin {n} → ℕ,
                      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → {D_val} ∣ speedProd v)
                    (hq : ∀ v : Fin {n} → ℕ,
                      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                        ∀ q ∈ {pname}.toFinset, q ∣ speedProd v)
                    (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}, Fin c.1.m → ℚ)
                    (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
                    (B_prior : ℝ)
                    (hprior : ∀ v : Fin {n} → ℕ,
                      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                        Real.log (speedProd v : ℝ) < B_prior)
                    (hcell₁ : ∀ v : Fin {n} → ℕ,
                      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                      Real.log (speedProd v : ℝ) < B_prior →
                      ∃ (c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                        (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
                        (∀ s < S₁, (B_strictDmax_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                          (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
                          (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
                    (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ {cells2_ref} }}, Fin c.1.m → ℚ)
                    (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                    (hcell₂ : ∀ v : Fin {n} → ℕ,
                      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                      Real.log (speedProd v : ℝ) < (B_strictDmax_{n} : ℝ) →
                      (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
                      ∃ (c : {{ c : CellRow // c ∈ {cells2_ref} }}) (tSum : Fin c.1.m → ℝ),
                        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                        (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                        (∀ s < S₂, ({btgt_ref} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                          (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                          (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
                  lonelyRunnerPosInt_of_tables strictDmaxCells_{n} {cells2_ref} B_strictDmax_{n} {btgt_ref} {bscen_ref}
                    {D_val} {btgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name}
                    {pname}_primeCert_ok le_rfl (by decide +kernel)
                    strictDmaxCells_ok_{n} {cells2_ok_ref} hD hq F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂
                """))
                if is_forced and n in forced_helper:
                    _, fh_params, fh_call = forced_helper[n]
                    out.append(textwrap.dedent(f"""\
                    theorem lonelyRunnerPosInt_strict_{ep_suf}_of_forced {{S₁ S₂ : ℕ}}
                        __FH_PARAMS__
                        (hq : ∀ v : Fin {n} → ℕ,
                          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                            ∀ q ∈ {pname}.toFinset, q ∣ speedProd v)
                        (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}, Fin c.1.m → ℚ)
                        (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
                        (B_prior : ℝ)
                        (hprior : ∀ v : Fin {n} → ℕ,
                          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                            Real.log (speedProd v : ℝ) < B_prior)
                        (hcell₁ : ∀ v : Fin {n} → ℕ,
                          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                          Real.log (speedProd v : ℝ) < B_prior →
                          ∃ (c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                            (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
                            (∀ s < S₁, (B_strictDmax_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                              (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
                              (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
                        (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ {cells2_ref} }}, Fin c.1.m → ℚ)
                        (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                        (hcell₂ : ∀ v : Fin {n} → ℕ,
                          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                          Real.log (speedProd v : ℝ) < (B_strictDmax_{n} : ℝ) →
                          (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
                          ∃ (c : {{ c : CellRow // c ∈ {cells2_ref} }}) (tSum : Fin c.1.m → ℝ),
                            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                            (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                            (∀ s < S₂, ({btgt_ref} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                              (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                              (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                        LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
                      lonelyRunnerPosInt_strict_{ep_suf}
                        (fun v hv hprim => {fh_call})
                        hq F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂
                    """).replace("__FH_PARAMS__", "\n    ".join(fh_params.splitlines())))

    out.append("end Endpoints\n\nend LonelyRunner.StagedCells\n")

    out.append("namespace LonelyRunner\n")
    out.append("abbrev log_bound_of_cert_sub := @StagedCells.log_bound_of_cert_sub")
    out.append("abbrev log_rat_gt_of_cert_sub := @StagedCells.log_rat_gt_of_cert_sub")
    out.append("abbrev speedProd_contradiction_of_cert_sub := @StagedCells.speedProd_contradiction_of_cert_sub")
    for n in cases_to_emit:
        out.append(f"abbrev unshiftedCells_{n} := StagedCells.unshiftedCells_{n}")
        out.append(f"abbrev unshiftedCells_ok_{n} := StagedCells.unshiftedCells_ok_{n}")
        out.append(f"abbrev strictDmaxCells_{n} := StagedCells.strictDmaxCells_{n}")
        out.append(f"abbrev strictDmaxCells_ok_{n} := StagedCells.strictDmaxCells_ok_{n}")
        out.append(f"abbrev allokCells_{n} := StagedCells.allokCells_{n}")
        out.append(f"abbrev allokCells_ok_{n} := StagedCells.allokCells_ok_{n}")
        out.append(f"abbrev strictPdCells_{n} := StagedCells.strictPdCells_{n}")
        out.append(f"abbrev strictPdCells_ok_{n} := StagedCells.strictPdCells_ok_{n}")
        out.append(f"abbrev allokPdCells_{n} := StagedCells.allokPdCells_{n}")
        out.append(f"abbrev allokPdCells_ok_{n} := StagedCells.allokPdCells_ok_{n}")
        if n >= 16:
            out.append(f"abbrev strictPdCells_{n}_forced := StagedCells.strictPdCells_{n}_forced")
            out.append(f"abbrev strictPdCells_ok_{n}_forced := StagedCells.strictPdCells_ok_{n}_forced")
    if 18 in cases_to_emit:
        out.append("abbrev primesEighteenStrictPD_B331 := StagedCells.primesEighteenStrictPD_B331")
        out.append("abbrev primesEighteenAllokPD_B331 := StagedCells.primesEighteenAllokPD_B331")
        out.append("abbrev log_mul_prod_gt_primesEighteenStrictPD_B331 := StagedCells.log_mul_prod_gt_primesEighteenStrictPD_B331")
        out.append("abbrev log_mul_prod_gt_primesEighteenAllokPD_B331 := StagedCells.log_mul_prod_gt_primesEighteenAllokPD_B331")
        out.append("abbrev pb_pd_closure_allok_18_D_forced_B331 := @StagedCells.pb_pd_closure_allok_18_D_forced_B331")
        out.append("abbrev lonelyRunnerPosInt_allok_18_D_forced_B331_of_forced := @StagedCells.lonelyRunnerPosInt_allok_18_D_forced_B331_of_forced")
    out.append("\nend LonelyRunner\n")
    return "\n".join(out)


def main() -> None:
    parser = argparse.ArgumentParser(description="Emit LonelyRunner/Sieve/StagedCells.lean from staged_cells_data.json.")
    parser.add_argument("--json", default=DEFAULT_JSON)
    parser.add_argument("--out", default=DEFAULT_LEAN)
    parser.add_argument("--cases", default="15,16,17,18,19,20", help="Comma-separated n values to emit")
    args = parser.parse_args()

    with open(args.json) as f:
        data = json.load(f)

    cases_to_emit = [int(x.strip()) for x in args.cases.split(",") if x.strip()]
    parts = [
        emit_preamble(),
        emit_section4_schur_riesz(data["metadata"], cases_to_emit),
        emit_stage1_cells(data["cases"], cases_to_emit),
        emit_stage2_cells(data["cases"], cases_to_emit),
        emit_prime_lists_and_pd(data["cases"], cases_to_emit),
        emit_endpoints(data["cases"], cases_to_emit),
    ]
    text = "\n".join(parts)
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w") as f:
        f.write(text)
    print(f"Wrote {args.out} ({len(text.splitlines())} lines, cases={cases_to_emit})")


if __name__ == "__main__":
    main()
