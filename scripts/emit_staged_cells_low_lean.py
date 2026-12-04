#!/usr/bin/env python3
"""
Emit /Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/StagedCellsLow.lean
from /Users/negative/workspace/lonely-runner/scripts/staged_cells_low_data.json.

Produces clean, readable, purely kernel-checked (`decide +kernel`, 0 `sorry`,
0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`) Lean 4
definitions and theorems for `k = 7..15` (`n = 6..14`), combining:
  * `GcdShiftGen` (`dmaxTable`, `checkDmaxWitnessH0FreeSharp`, `heavy_class_closed_Dmax_of_table`)
    and Prime-Free Stage 1 (`strict_PB_Dmax`),
  * Iterative `B_s` updating with compact intermediate `stage_cells` (>= 0.25 nat drops),
  * Multi-rank `RelationRank` (`n = 11, 12` `r = 2..7/8` on Track B; `n = 13, 14` `r = 3..8/9`
    across all tracks) with certified `rieszDelta_{11,12}_ge` and `schur_H_*` bounds,
  * Sharp `C^c` `H₀`-free `W`-cancelled `PDWitness` closures and `log_bound_of_cert_sub` thresholds.

Attribution:
    Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
    (Zenodo: 10.5281/zenodo.24662550).
"""

from __future__ import annotations

import argparse
import json
import os
import textwrap
from fractions import Fraction
from typing import Any, Dict, List, Sequence

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_JSON = os.path.join(ROOT, "scripts", "staged_cells_low_data.json")
DEFAULT_LEAN = os.path.join(ROOT, "LonelyRunner", "Sieve", "StagedCellsLow.lean")

NWORD = {
    6: "Six",
    7: "Seven",
    8: "Eight",
    9: "Nine",
    10: "Ten",
    11: "Eleven",
    12: "Twelve",
    13: "Thirteen",
    14: "Fourteen",
}

NLOWER = {
    6: "six",
    7: "seven",
    8: "eight",
    9: "nine",
    10: "ten",
    11: "eleven",
    12: "twelve",
    13: "thirteen",
    14: "fourteen",
}

BASE_PRIMES_IDENT = {
    6: "basePrimes_6_9",
    7: "basePrimes_6_9",
    8: "basePrimes_6_9",
    9: "basePrimes_6_9",
    10: "basePrimes_10_11",
    11: "basePrimes_10_11",
    12: "basePrimes_12_14",
    13: "basePrimes_12_14",
    14: "basePrimes_12_14",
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
    return (
        f"{indent}⟨{c['r']}, {c['m']}, {c['Dcell' if 'Dcell' in c else 'D_cell']}, {x_s},\n"
        f"{indent}  [{fs_s}],\n"
        f"{indent}  [{ds_s}],\n"
        f"{indent}  {bp_s}, {cert_s}⟩"
    )


def fmt_lam_list(lam_json: Sequence[Any]) -> str:
    return "[" + ", ".join(f"({int(r)}, {fmt_rat_pair(q)})" for r, q in lam_json) + "]"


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


def fmt_list_wrapped(items: Sequence[int], per_line: int = 16, indent: str = "  ") -> str:
    if not items:
        return "[]"
    lines = []
    for i in range(0, len(items), per_line):
        chunk = ", ".join(str(x) for x in items[i : i + per_line])
        lines.append(indent + chunk)
    return "[\n" + ",\n".join(lines) + "]"


def emit_cell_list_check(
    thm_name: str, list_name: str, n: int, B_expr: str, num_cells: int, doc: str = ""
) -> str:
    doc_line = f"/-- {doc} -/\n" if doc else ""
    if num_cells <= 25:
        return doc_line + textwrap.dedent(f"""\
        theorem {thm_name} : {list_name}.all (checkCellRow {n} ({B_expr})) = true := by
          decide +kernel
        """)
    mid = num_cells // 2
    p1 = emit_cell_list_check(f"{thm_name}_p1", f"({list_name}.take {mid})", n, B_expr, mid)
    p2 = emit_cell_list_check(f"{thm_name}_p2", f"({list_name}.drop {mid})", n, B_expr, num_cells - mid)
    return p1 + "\n" + p2 + "\n" + doc_line + textwrap.dedent(f"""\
        theorem {thm_name} : {list_name}.all (checkCellRow {n} ({B_expr})) = true :=
          list_all_of_split {mid} {list_name} (checkCellRow {n} ({B_expr})) {thm_name}_p1 {thm_name}_p2
        """)


def emit_list_all_split(
    thm_name: str, list_expr: str, pred_expr: str, num_ws: int, chunk: int = 20
) -> str:
    if num_ws <= chunk:
        return textwrap.dedent(f"""\
        theorem {thm_name} :
            {list_expr}.all ({pred_expr}) = true := by
          decide +kernel
        """)
    mid = num_ws // 2
    p1 = emit_list_all_split(f"{thm_name}_p1", f"({list_expr}.take {mid})", pred_expr, mid, chunk)
    p2 = emit_list_all_split(f"{thm_name}_p2", f"({list_expr}.drop {mid})", pred_expr, num_ws - mid, chunk)
    return p1 + "\n" + p2 + "\n" + textwrap.dedent(f"""\
        theorem {thm_name} :
            {list_expr}.all ({pred_expr}) = true :=
          list_all_of_split {mid} {list_expr} ({pred_expr}) {thm_name}_p1 {thm_name}_p2
        """)


def emit_preamble_and_baselines(cases: Dict[str, Any]) -> str:
    out: List[str] = [textwrap.dedent("""\
    module

    public import Mathlib
    public import LonelyRunner.Sieve.BudgetTablesLow
    public import LonelyRunner.Sieve.StagedCells
    public import LonelyRunner.Sieve.FlagGeometry
    public import LonelyRunner.Sieve.ZonotopeAssembly
    public import LonelyRunner.Sieve.RelationRankSchur
    public import LonelyRunner.Sieve.ProductBoundExt
    public import LonelyRunner.Sieve.ProductBoundExtHigh
    public import LonelyRunner.Sieve.GcdShiftGen

    @[expose] public section

    /-!
    # Lower-`k` Staged Cell-Table Certificates, `Dmax`, Multi-Rank, & `H₀`-Free `PD` Closure (`k = 7..15`)

    Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
    (Zenodo `10.5281/zenodo.24662550`), specifically `ProductionNumerics.lean`, `StagedBounds.lean`,
    `RppBound.lean`, and `Master.lean`, extended across `n = 6..14` (`k = 7..15`) using:
    * `GcdShiftGen.dmaxTable` & `checkDmaxWitnessH0FreeSharp` (prime-free `Dmax` Stage 1 + Stage 2),
    * Multi-rank `RelationRank` DP + certified `schur_H_*` bounds (`n = 11, 12` `r = 2..7/8` on
      Track B; `n = 13, 14` `r = 3..8/9` across all tracks) and `r = 0` (`n = 6..10`),
    * Iterative `B_s` updating with compact intermediate `stage_cells`,
    * Sharp `Cᶜ` `H₀`-free `W`-cancelled AM-GM `PDWitness` closures (`FlagGeometry`),
    * `BudgetTablesLow` (`M = 128`, `s = 0` shifts) and unconditional `ZonotopeAssembly` /
      `RelationRankSchur` baselines,
    verified strictly by pure-kernel `decide +kernel`, zero `sorry`, zero `native_decide`, on
    standard axioms `[propext, Classical.choice, Quot.sound]`.

    Generated deterministically from `scripts/staged_cells_low_data.json` by
    `scripts/emit_staged_cells_low_lean.py`.
    -/

    namespace LonelyRunner.StagedCellsLow

    open scoped BigOperators Matrix
    open LonelyRunner.Staged
    open LonelyRunner.TorusRpp
    open LonelyRunner.StagedCells
      (checkPrimeCert checkPrimeCert_sound checkBasePDPrimes checkBasePDPrimes_sound
       list_all_of_split listToFin PDWitness log_rat_gt_of_cert_sub_rat
       log_speedProd_lt_of_tierB_cert)
    open LonelyRunner.BudgetTablesExt
    open LonelyRunner.BudgetTablesLow

    set_option exponentiation.threshold 2048

    /-! ## §1  Unconditional Baseline `log_speedProd_lt` Bridges & `baseLcm` Evaluations (`n = 6..14`) -/

    section BaselinesAndBaseLcm

    private theorem lcm_Icc_two_seven : (Finset.Icc 2 7).lcm id = 420 := by
      have hset : Finset.Icc 2 7 = {2, 3, 4, 5, 6, 7} := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hset]; decide +kernel

    private theorem lcm_Icc_two_eight : (Finset.Icc 2 8).lcm id = 840 := by
      have hset : Finset.Icc 2 8 = {2, 3, 4, 5, 6, 7, 8} := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hset]; decide +kernel

    theorem baseLcm_6_eq : baseLcm 6 = 420 := by unfold baseLcm; exact lcm_Icc_two_seven
    theorem baseLcm_7_eq : baseLcm 7 = 840 := by unfold baseLcm; exact lcm_Icc_two_eight
    theorem baseLcm_8_eq : baseLcm 8 = 2520 := baseLcm_eight
    theorem baseLcm_9_eq : baseLcm 9 = 2520 := baseLcm_nine
    theorem baseLcm_10_eq : baseLcm 10 = 27720 := baseLcm_ten
    theorem baseLcm_11_eq : baseLcm 11 = 27720 := baseLcm_eleven
    theorem baseLcm_12_eq : baseLcm 12 = 360360 := baseLcm_twelve
    theorem baseLcm_13_eq : baseLcm 13 = 360360 := baseLcm_thirteen
    theorem baseLcm_14_eq : baseLcm 14 = 360360 := baseLcm_fourteen
    """)]

    for n in range(6, 15):
        D = cases[str(n)]["baseLcm"]
        out.append(textwrap.dedent(f"""\
        theorem baseLcm_dvd_{n} {{v : Fin {n} → ℕ}} (hce : ¬ HasLR v) : {D} ∣ speedProd v := by
          rw [← baseLcm_{n}_eq]; exact baseLcm_dvd_speedProd_of_not_hasLR hce
        """))

    for n in range(6, 14):
        c = cases[str(n)]
        H0 = int(c["H0"])
        bp = c["baseline_PB"]
        eff_expr = fmt_rat(bp["effPow"][0], bp["effPow"][1])
        b0_expr = fmt_rat(bp["cert_B0"][0], bp["cert_B0"][1])
        cm, ct, cr = bp["cert"]
        cert_s = f"⟨{cm}, {ct}, {fmt_rat_pair(cr)}⟩"
        word = NLOWER[n]
        out.append(textwrap.dedent(f"""\
        def baseEffPow_{n} : ℚ := {eff_expr}

        theorem baseEffPow_{n}_eq : (({H0} : ℚ) * flagKDual {n}) ^ {n} = baseEffPow_{n} := by
          decide +kernel

        theorem baseRatCert_{n}_ok :
            checkRatLogCert 1 (1 / baseEffPow_{n}) ({b0_expr}) {cert_s} = true := by
          decide +kernel

        /-- Unconditional `DualCap + 2D HKZ Voronoi` logarithmic upper bound (`n = {n}`, `k = {n + 1}`, `{bp['cert_B0_float']:.6g}`). -/
        theorem log_speedProd_lt_base_{n}
            (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
            {{v : Fin {n} → ℕ}} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
            Real.log (speedProd v : ℝ) < (({b0_expr} : ℚ) : ℝ) := by
          have hlt : ((speedProd v : ℚ) ^ 2) * baseEffPow_{n} < 1 := by
            rw [← baseEffPow_{n}_eq]
            exact ellipsoid_speed_product_bound_dual_v2_{word} hprev hv_pos hprim hce
          exact log_speedProd_lt_of_tierB_cert v hv_pos baseEffPow_{n} ({b0_expr}) {cert_s}
            (by decide +kernel) hlt baseRatCert_{n}_ok
        """))

    bp14 = cases["14"]["baseline_PB"]
    b0_14 = fmt_rat(bp14["cert_B0"][0], bp14["cert_B0"][1])
    cm14, ct14, cr14 = bp14["cert"]
    cert14_s = f"⟨{cm14}, {ct14}, {fmt_rat_pair(cr14)}⟩"
    out.append(textwrap.dedent(f"""\
    theorem baseRatCert_14_ok :
        checkRatLogCert 1 (1 / effPowRR2_14) ({b0_14}) {cert14_s} = true := by
      decide +kernel

    /-- Unconditional `RelationRankSchur` (`cRR2_14`) logarithmic upper bound (`n = 14`, `k = 15`, `{bp14['cert_B0_float']:.6g}`). -/
    theorem log_speedProd_lt_base_14
        (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
        {{v : Fin 14 → ℕ}} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
        Real.log (speedProd v : ℝ) < (({b0_14} : ℚ) : ℝ) :=
      log_speedProd_lt_of_tierB_cert v hv_pos effPowRR2_14 ({b0_14}) {cert14_s}
        (by decide +kernel) (relation_rank_schur_bound_fourteen hprev hv_pos hprim hce) baseRatCert_14_ok

    end BaselinesAndBaseLcm

    end LonelyRunner.StagedCellsLow
    """))
    return "\n".join(out)


def emit_schur_and_riesz(meta: Dict[str, Any]) -> str:
    out: List[str] = [textwrap.dedent("""\
    /-! ## §2  Extended Schur AM-GM `H(n, r)` Certificates & `rieszDelta` Bounds (`n = 11..14`) -/

    namespace LonelyRunner

    section LowSchurAMGM

    set_option exponentiation.threshold 2048

    /-- Rational lower bound `rieszDelta 11 ≥ 1464 / 1000` (`k = 12`). -/
    theorem rieszDelta_eleven_ge : (((1464 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 11 := by
      refine rieszDelta_ge_of_hi (n := 11) (x_hi := 6283186 / 12000000) (d_lo := 1464 / 1000) (by omega)
        (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
      have hpi := Real.pi_lt_d6
      push_cast; linarith

    /-- Rational lower bound `rieszDelta 12 ≥ 2230 / 1000` (`k = 13`). -/
    theorem rieszDelta_twelve_ge : (((2230 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 12 := by
      refine rieszDelta_ge_of_hi (n := 12) (x_hi := 6283186 / 13000000) (d_lo := 2230 / 1000) (by omega)
        (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
      have hpi := Real.pi_lt_d6
      push_cast; linarith
    """)]

    for _, p in meta["schur_amgm_certs"].items():
        n, r = int(p["n"]), int(p["r"])
        # `RelationRankSchur.lean` already declares `LonelyRunner.schur_H_fourteen_r3..r8`.
        if n == 14 and r <= 8:
            continue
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
    end LowSchurAMGM

    end LonelyRunner

    namespace LonelyRunner.StagedCellsLow

    open scoped BigOperators Matrix
    open LonelyRunner.Staged
    open LonelyRunner.TorusRpp
    open LonelyRunner.StagedCells
      (checkPrimeCert checkPrimeCert_sound checkBasePDPrimes checkBasePDPrimes_sound
       list_all_of_split listToFin PDWitness log_rat_gt_of_cert_sub_rat
       log_speedProd_lt_of_tierB_cert)
    open LonelyRunner.BudgetTablesExt
    open LonelyRunner.BudgetTablesLow
    """))
    return "\n".join(out)


def emit_dmax_and_pb_infra() -> str:
    return textwrap.dedent("""\
    /-! ## §3  Cell-Coupled `Dmax`/`PD` Witness Checkers & `staged_pb_closure_of_table` Helpers -/

    section DmaxAndPbInfra

    /-- Compact staged cell row with exact Gram determinant bound `Dcell` matching `Staged.checkCellFinal`. -/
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
          c.Fs.length = c.m ∧ c.ds.length = c.m ∧
          Staged.checkCellFinal n c.r c.m c.X
            (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' B c.cert = true := by
      rw [List.all_eq_true] at h
      intro c hc
      exact (checkCellRow_iff n B c).mp (h c hc)

    /-- Recursive product of a `List ℚ`. -/
    def listProd : List ℚ → ℚ
      | [] => 1
      | x :: xs => x * listProd xs

    theorem listProd_eq_fin_prod :
        ∀ (xs : List ℚ), listProd xs = ∏ i : Fin xs.length, listToFin xs.length xs i := by
      intro xs
      induction xs with
      | nil => simp [listProd]
      | cons x rest ih =>
        simp only [List.length_cons, listProd, Fin.prod_univ_succ]
        rw [ih]
        rfl

    theorem listProd_eq_fin_prod_of_len {m : ℕ} {xs : List ℚ} (h : xs.length = m) :
        listProd xs = ∏ i : Fin m, listToFin m xs i := by
      subst h
      exact listProd_eq_fin_prod xs

    /-- Row checker verifying `0 < Dcell`, `(r = 0 → Dcell = 1)`, `ds.length = m`, and
    `Dcell / ∏ ds ≤ λ_r` for some `(r, λ_r) ∈ lamList`. -/
    def checkCellLambdaRow (lamList : List (ℕ × ℚ)) (row : CellRow) : Bool :=
      decide (0 < row.Dcell ∧ (row.r = 0 → row.Dcell = 1) ∧ row.ds.length = row.m) &&
      match lamList.find? (fun p => p.1 == row.r) with
      | some (_, lam) => decide (0 < lam ∧ (row.Dcell : ℚ) / listProd row.ds ≤ lam)
      | none => false

    /-- Table-wide `λ_r` bound checker (`checkCellLambda lamList cells = true`). -/
    def checkCellLambda (lamList : List (ℕ × ℚ)) (cells : List CellRow) : Bool :=
      cells.all (checkCellLambdaRow lamList)

    theorem mem_lamList_of_checkCellLambda {lamList : List (ℕ × ℚ)} {cells : List CellRow}
        (hlam : checkCellLambda lamList cells = true) {c : CellRow} (hc : c ∈ cells) :
        0 < c.Dcell ∧ (c.r = 0 → c.Dcell = 1) ∧ c.ds.length = c.m ∧
        ∃ lam : ℚ, (c.r, lam) ∈ lamList ∧ 0 < lam ∧
          (c.Dcell : ℚ) / (∏ i : Fin c.m, listToFin c.m c.ds i) ≤ lam := by
      have hrow := List.all_eq_true.mp hlam c hc
      unfold checkCellLambdaRow at hrow
      rw [Bool.and_eq_true] at hrow
      rcases hrow with ⟨hhead, hmatch⟩
      simp only [decide_eq_true_eq] at hhead
      rcases hhead with ⟨hDpos, hDzero, hds_len⟩
      refine ⟨hDpos, hDzero, hds_len, ?_⟩
      cases hfind : lamList.find? (fun p => p.1 == c.r) with
      | none =>
        rw [hfind] at hmatch
        simp at hmatch
      | some p =>
        rw [hfind] at hmatch
        simp only [decide_eq_true_eq] at hmatch
        have hmem : p ∈ lamList := List.mem_of_find?_eq_some hfind
        have hp_eq : (p.1 == c.r) = true := List.find?_some (p := fun (q : ℕ × ℚ) => q.1 == c.r) hfind
        have hr_eq : p.1 = c.r := beq_iff_eq.mp hp_eq
        refine ⟨p.2, ?_, hmatch.1, ?_⟩
        · rcases p with ⟨r', lam⟩
          simp only at hr_eq ⊢
          subst hr_eq
          exact hmem
        · rw [← listProd_eq_fin_prod_of_len hds_len]
          exact hmatch.2

    /-- Bundled KZ-reduced dual-basis and active rank-`r` relation-matrix hypothesis
    linking a counterexample `(v, k₀, z, bStar)` to a cell `c ∈ cells`. -/
    def HasValidCellFlag {n : ℕ} (v : Fin n → ℕ) (k₀ : Fin n)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        (cells : List CellRow) : Prop :=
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
      ∃ c ∈ cells,
        ∃ _hmr : c.m + c.r = n - 1,
        (∀ (i : Fin c.m) (h : i.val + 1 < c.m),
          3 * WeightedRounding.wNormSq
              (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
              (bStar ⟨i.1, by omega⟩) ≤
            4 * WeightedRounding.wNormSq
              (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
              (bStar ⟨i.1 + 1, by omega⟩)) ∧
        (∀ i : Fin c.m,
          (listToFin c.m c.Fs i : ℝ) ≤ ∑ s ∈ Finset.Iic i,
            WeightedRounding.wNormSq
              (fun s => WeightedRounding.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
              (bStar ⟨s.1, by omega⟩)) ∧
        ∃ h : Fin c.r → (Fin n → ℤ),
          LinearIndependent ℝ (fun a : Fin c.r => fun s : Fin n => (h a s : ℝ)) ∧
          (∀ a : Fin c.r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0) ∧
          (∀ (a : Fin c.r) (l : Fin c.m), ∑ s : Fin n, h a s * z ⟨l.1, by omega⟩ s = 0) ∧
          ((Matrix.of fun a s => (h a s : ℝ)) *
            (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (c.Dcell : ℝ)

    /-- Row checker for cell-coupled `GcdShiftGen.DmaxWitness`. -/
    def checkDmaxWitnessCellRow (n : ℕ) (tab : List ℕ) (Mn B_tgt : ℚ)
        (lamList : List (ℕ × ℚ)) (w : GcdShiftGen.DmaxWitness) : Bool :=
      decide (n - w.k < tab.length ∧ w.Dmax = tab.getD (n - w.k) 1 ∧
        w.F = flagFdelta n w.j w.a ∧ w.etaSq = 1) &&
      GcdShiftGen.checkDmaxWitnessCellSharp n w.j w.k w.Dmax Mn w.F w.etaSq B_tgt lamList w.uCert

    /-- Cell-coupled prime-free `Dmax` closure from `checkDmaxWitnessCellRow` and `HasValidCellFlag`. -/
    theorem heavy_class_closed_Dmax_of_cell_row {n : ℕ} (hn6 : 6 ≤ n) (hn20 : n ≤ 20)
        (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
        (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        {cells : List CellRow} {B_cells Mn B_tgt : ℚ} {lamList : List (ℕ × ℚ)}
        (hcells : cells.all (checkCellRow n B_cells) = true)
        (hlam : checkCellLambda lamList cells = true)
        (hflag : HasValidCellFlag v k₀ z bStar cells)
        {w : GcdShiftGen.DmaxWitness}
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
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
      rcases hflag with ⟨hdet, horth, hgs, c, hc_mem, hmr, ht_kz, hsat, h, hh_li, hh_v, hh_z, hD_le⟩
      have hcell_fin := (forall_checkCellFinal_of_all hcells c hc_mem).2.2
      unfold Staged.checkCellFinal at hcell_fin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_fin
      have hpool : Staged.checkPool (listToFin c.m c.Fs) (listToFin c.m c.ds) = true := hcell_fin.1.1
      rcases mem_lamList_of_checkCellLambda hlam hc_mem with
        ⟨hD_pos, hD_zero, _, lam, hlam_mem, _, hlam_le⟩
      unfold checkDmaxWitnessCellRow at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      rcases hw with ⟨⟨he, hDmax, hF, heta⟩, hw'⟩
      rw [hDmax, hF, heta] at hw'
      exact GcdShiftGen.heavy_class_closed_Dmax_of_cell_table hprev v hv hprim hce k₀ hmax z hdet
        bStar horth hgs hmr ht_kz (listToFin c.m c.Fs) (listToFin c.m c.ds) hpool hsat
        h hh_li hh_v hh_z hD_pos hD_zero hD_le
        (GcdShiftGen.checkDmaxTable_of_mem_Icc hn6 hn20) he hlam_mem hlam_le
        hMn_bound hw' C hk_eq d_div hd hdiv hprior t_sub ht_sub hsum_sub (by simpa using hprod_sub)

    /-- Cell-coupled sharp + AM-GM fallback verifier for `PDWitness` using
    `GcdShiftGen.maxCellPrefPowN n w.k Mn isSharp lamList`. -/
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
        0 < prefPowN ∧ gp2th2 < 1 ∧ 0 < inner ∧ 0 < Nsqf ∧ 0 < w.dPd ∧
        B0 + ((w.kPd * w.cPd : ℕ) : ℚ) / (w.dPd : ℚ) ≤ (w.mPd : ℚ) ∧
        (13591409143 : ℚ) ^ w.mPd * (w.dPd : ℚ) ^ w.kPd <
          (Nsqf : ℚ) * w.Gp ^ (w.k - 1) * (5000000000 : ℚ) ^ w.mPd *
            ((w.cPd + w.dPd : ℕ) : ℚ) ^ w.kPd) &&
      checkRatLogCert 1 Xu B0 w.uCert

    private theorem inner_strictMono_cell {n k : ℕ} (hk : 0 < k) (hkn : k < n)
        {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx12 : x₁ < x₂) (hx₂_lt : x₂ < 1) :
        ((n - k : ℕ) : ℝ) * x₁ / ((k : ℝ) * (1 - x₁)) <
          ((n - k : ℕ) : ℝ) * x₂ / ((k : ℝ) * (1 - x₂)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1x₁ : 0 < 1 - x₁ := by linarith
      have h1x₂ : 0 < 1 - x₂ := sub_pos.mpr hx₂_lt
      have hfrac : x₁ / (1 - x₁) < x₂ / (1 - x₂) := by
        rw [div_lt_div_iff₀ h1x₁ h1x₂]
        nlinarith
      have hnk_k_pos : 0 < ((n - k : ℕ) : ℝ) / (k : ℝ) := div_pos hnk_pos hk_pos
      have h1 : ((n - k : ℕ) : ℝ) * x₁ / ((k : ℝ) * (1 - x₁)) =
          (((n - k : ℕ) : ℝ) / (k : ℝ)) * (x₁ / (1 - x₁)) := by
        field_simp [hk_pos.ne', h1x₁.ne']
      have h2 : ((n - k : ℕ) : ℝ) * x₂ / ((k : ℝ) * (1 - x₂)) =
          (((n - k : ℕ) : ℝ) / (k : ℝ)) * (x₂ / (1 - x₂)) := by
        field_simp [hk_pos.ne', h1x₂.ne']
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left hfrac hnk_k_pos

    /-- Cell-coupled `PDWitness` closure theorem connecting `checkCellRow`, `checkCellLambda`,
    `HasValidCellFlag`, `checkPDWitnessCellSharp`, `FlagGeometry.log_prod_le_cell_sharp`, and
    `FlagGeometry.log_prod_le_cell_amgm`. -/
    theorem heavy_class_closed_PD_of_cell_table {n : ℕ}
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
        (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        {cells : List CellRow} {B_cells : ℚ} {lamList : List (ℕ × ℚ)}
        (hcells : cells.all (checkCellRow n B_cells) = true)
        (hlam : checkCellLambda lamList cells = true)
        (hflag : HasValidCellFlag v k₀ z bStar cells)
        {D Nsqf : ℕ} {B_cert : ℚ} {basePrimes tailPrimes : List ℕ} {m k c d N : ℕ}
        {B0 Mn : ℚ} {w : PDWitness}
        (hp : checkPrimeCert D B_cert tailPrimes m k c d N = true)
        (hb : checkBasePDPrimes D basePrimes tailPrimes Nsqf = true)
        (hMn_pos : 0 < (Mn : ℝ))
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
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
      rcases hflag with ⟨hdet, horth, hgs, c_row, hc_mem, hmr, ht_kz, hsat, h, hh_li, hh_v, hh_z, hD_le⟩
      have hcell_fin := (forall_checkCellFinal_of_all hcells c_row hc_mem).2.2
      unfold Staged.checkCellFinal at hcell_fin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell_fin
      have hpool : Staged.checkPool (listToFin c_row.m c_row.Fs) (listToFin c_row.m c_row.ds) = true := hcell_fin.1.1
      rcases mem_lamList_of_checkCellLambda hlam hc_mem with
        ⟨hD_pos, hD_zero, _, lam, hlam_mem, _, hlam_le⟩
      unfold checkPDWitnessCellSharp at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      rcases hw with ⟨⟨hGpQ, hMnQ, hMn2Q, hFjQ, hj1, hk2, hkn, hprefMax_posQ, hgp2Q, hinnerGpQ, hNsqf, hdPd, hBpd, hpow⟩, hu⟩
      have hn_pos : 0 < n := by omega
      have hk1 : 0 < w.k := by omega
      have hGp_pos : (0 : ℝ) < (w.Gp : ℝ) := by exact_mod_cast hGpQ
      have hMn_2le : 2 * (Mn : ℝ) ≤ 1 := by exact_mod_cast hMn2Q
      have hFR : (0 : ℝ) < (flagFdelta n w.j w.a : ℝ) := by exact_mod_cast hFjQ
      set FjQ : ℚ := flagFdelta n w.j w.a
      set th2Q : ℚ := (2 : ℚ) ^ w.j * (FjQ / (w.j : ℚ)) ^ w.j
      set gp2th2Q : ℚ := w.Gp ^ 2 * th2Q
      set isSharp : Bool := decide (gp2th2Q < 1 / (n : ℚ))
      set innerGpQ : ℚ := ((n - w.k : ℕ) : ℚ) * gp2th2Q / ((w.k : ℚ) * (1 - gp2th2Q))
      set prefMaxQ : ℚ := GcdShiftGen.maxCellPrefPowN n w.k Mn isSharp lamList
      set XuGpQ : ℚ := prefMaxQ * innerGpQ ^ w.k
      set th2R : ℝ := (2 : ℝ) ^ w.j * ((FjQ : ℝ) / (w.j : ℝ)) ^ w.j
      have hth2_eq : (th2Q : ℝ) = th2R := by simp only [th2Q, th2R]; push_cast; rfl
      have hth2_pos : 0 < th2R := by positivity
      have hgp2_eq : (gp2th2Q : ℝ) = (w.Gp : ℝ) ^ 2 * th2R := by
        simp only [gp2th2Q]; push_cast [hth2_eq]; rfl
      have hgp2_lt : (w.Gp : ℝ) ^ 2 * th2R < 1 := by
        rw [← hgp2_eq]; exact_mod_cast hgp2Q
      have hNq_pos : (0 : ℚ) < (Nsqf : ℚ) * w.Gp ^ (w.k - 1) := by positivity
      have hlog_pd := log_rat_gt_of_cert_sub_rat w.mPd w.kPd w.cPd w.dPd B0
        ((Nsqf : ℚ) * w.Gp ^ (w.k - 1)) hdPd hNq_pos hBpd hpow
      have hlog_pd_eq :
          Real.log (((Nsqf : ℚ) * w.Gp ^ (w.k - 1) : ℚ) : ℝ) =
            Real.log (Nsqf : ℝ) + ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ) := by
        have hNsqfR : (0 : ℝ) < (Nsqf : ℝ) := Nat.cast_pos.mpr hNsqf
        push_cast
        rw [Real.log_mul hNsqfR.ne' (pow_pos hGp_pos _).ne', Real.log_pow]
        have hk1' : ((w.k - 1 : ℕ) : ℝ) = (w.k : ℝ) - 1 := by
          simpa using Nat.cast_sub (Nat.one_le_of_lt hk2)
        rw [hk1']
      have hPD_Gp : (B0 : ℝ) < Real.log (Nsqf : ℝ) + ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ) := by
        rw [← hlog_pd_eq]; exact hlog_pd
      have hP_prod : ∀ q ∈ (basePrimes ++ tailPrimes).toFinset, q.Prime ∧ q ∣ ∏ i : Fin n, v i :=
        fun q hq => by simpa [Staged.speedProd_eq_prod] using hP q hq
      have hm1 : 1 ≤ C.card := by omega
      have hwaste := Staged.waste_log v hv (basePrimes ++ tailPrimes).toFinset hP_prod
        d_div hd C hdiv hm1
      have hP_eq : ((∏ q ∈ (basePrimes ++ tailPrimes).toFinset, q : ℕ) : ℝ) = (Nsqf : ℝ) := by
        exact_mod_cast hNsqf_eq
      rw [hk_eq, hP_eq, ← Staged.speedProd_eq_prod] at hwaste
      have hd_pos : (0 : ℝ) < (d_div : ℝ) := Nat.cast_pos.mpr hd
      by_cases hcmp : (w.Gp : ℝ) ≤ (d_div : ℝ)
      · have hlog_le : Real.log (w.Gp : ℝ) ≤ Real.log (d_div : ℝ) := Real.log_le_log hGp_pos hcmp
        have hk1_nn : (0 : ℝ) ≤ (w.k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (w.k : ℝ) := Nat.ofNat_le_cast.mpr hk2
          linarith
        have hmul_le : ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ) ≤ ((w.k : ℝ) - 1) * Real.log (d_div : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le hk1_nn
        linarith
      · push Not at hcmp
        have hd_sq_lt : (d_div : ℝ) ^ 2 < (w.Gp : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hcmp hd_pos.le (by decide)
        have hd_pos2 : 0 < (d_div : ℝ) ^ 2 * th2R := mul_pos (sq_pos_of_pos hd_pos) hth2_pos
        have hd_lt_gp : (d_div : ℝ) ^ 2 * th2R < (w.Gp : ℝ) ^ 2 * th2R :=
          mul_lt_mul_of_pos_right hd_sq_lt hth2_pos
        have hd_lt1 : (d_div : ℝ) ^ 2 * th2R < 1 := hd_lt_gp.trans hgp2_lt
        have hlam_geR : (c_row.Dcell : ℝ) / (∏ i : Fin c_row.m, (listToFin c_row.m c_row.ds i : ℝ)) ≤ (lam : ℝ) := by
          have h1 : (((c_row.Dcell : ℚ) / (∏ i : Fin c_row.m, listToFin c_row.m c_row.ds i) : ℚ) : ℝ) ≤ (lam : ℝ) := by
            exact_mod_cast hlam_le
          simpa using h1
        rcases (Staged.checkPool_iff (listToFin c_row.m c_row.Fs) (listToFin c_row.m c_row.ds)).mp hpool with
          ⟨hds_pos, _, _⟩
        have hds_prod_pos : (0 : ℝ) < ∏ i : Fin c_row.m, (listToFin c_row.m c_row.ds i : ℝ) :=
          Finset.prod_pos fun i _ => hds_pos i
        have hlam_pos : (0 : ℝ) < (lam : ℝ) :=
          lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hD_pos) hds_prod_pos) hlam_geR
        have hlamQ_pos : (0 : ℚ) < lam := by exact_mod_cast hlam_pos
        let innerD : ℝ := ((n - w.k : ℕ) : ℝ) * ((d_div : ℝ) ^ 2 * th2R) / ((w.k : ℝ) * (1 - (d_div : ℝ) ^ 2 * th2R))
        let innerGp : ℝ := ((n - w.k : ℕ) : ℝ) * ((w.Gp : ℝ) ^ 2 * th2R) / ((w.k : ℝ) * (1 - (w.Gp : ℝ) ^ 2 * th2R))
        have hinnerD_pos : 0 < innerD := by
          have : 0 < 1 - (d_div : ℝ) ^ 2 * th2R := sub_pos.mpr hd_lt1
          have : (0 : ℝ) < ((n - w.k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have : (0 : ℝ) < (w.k : ℝ) := Nat.cast_pos.mpr hk1
          positivity
        have hinner_lt : innerD < innerGp :=
          inner_strictMono_cell hk1 hkn hd_pos2 hd_lt_gp hgp2_lt
        let prefQ : ℚ := GcdShiftGen.rankPrefPowN n w.k Mn isSharp c_row.r lam
        have hpref_posQ : 0 < prefQ := by
          dsimp [prefQ, GcdShiftGen.rankPrefPowN]
          have he_posQ : (0 : ℚ) < ((n - w.k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
          have hk_posQ : (0 : ℚ) < (w.k : ℚ) := Nat.cast_pos.mpr hk1
          split_ifs <;> positivity
        have hpref_leQ : prefQ ≤ prefMaxQ :=
          GcdShiftGen.rankPrefPowN_le_maxCellPrefPowN hlam_mem
        have hXu_log := Staged.half_mul_log_lt_of_checkRatLogCert hu
        have hinnerGp_eq : (innerGpQ : ℝ) = innerGp := by
          simp only [innerGpQ, innerGp]; push_cast [hgp2_eq]; rfl
        have hlog_speed : Real.log (speedProd v : ℝ) ≤ ((1 : ℝ) / 2) * Real.log ((prefQ : ℝ) * innerD ^ w.k) := by
          by_cases hsh : gp2th2Q < 1 / (n : ℚ)
          · have hsh_true : isSharp = true := decide_eq_true hsh
            have hgp2_lt_inv_n : (w.Gp : ℝ) ^ 2 * th2R < 1 / (n : ℝ) := by
              have h1 : ((1 / (n : ℚ) : ℚ) : ℝ) = 1 / (n : ℝ) := by push_cast; rfl
              rw [← hgp2_eq, ← h1]
              exact_mod_cast hsh
            have hd_lt_inv_n : (d_div : ℝ) ^ 2 * th2R < 1 / (n : ℝ) := hd_lt_gp.trans hgp2_lt_inv_n
            have hbound_sh := FlagGeometry.log_prod_le_cell_sharp hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
              hdet bStar horth hgs ht_kz (listToFin c_row.m c_row.Fs) (listToFin c_row.m c_row.ds) hpool hsat
              h hh_li hh_v hh_z hD_pos hD_zero hD_le hlam_geR C hk_eq t_sub ht_sub hMn_pos hMn_2le hMn_bound
              hFR zero_lt_one hd_pos (by simp [th2R]) hd_lt_inv_n hsum_sub (by simpa using hprod_sub)
            have hbound_am := FlagGeometry.log_prod_le_cell_amgm hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
              hdet bStar horth hgs ht_kz (listToFin c_row.m c_row.Fs) (listToFin c_row.m c_row.ds) hpool hsat
              h hh_li hh_v hh_z hD_pos hD_zero hD_le hlam_geR C hk_eq t_sub ht_sub
              hFR zero_lt_one hd_pos (by simp [th2R]) hd_lt1 hsum_sub (by simpa using hprod_sub)
            by_cases hr0 : c_row.r = 0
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
            · set shR : ℝ := (lam : ℝ) ^ n * (2 : ℝ) ^ ((n - w.k) + c_row.r - min c_row.r (n - w.k)) *
                  (Mn : ℝ) ^ ((n - w.k) - min c_row.r (n - w.k)) / ((n - w.k : ℕ) : ℝ) ^ w.k
              set amR : ℝ := (lam : ℝ) ^ n * (2 : ℝ) ^ c_row.r / ((n - w.k : ℕ) : ℝ) ^ n
              have hpref_min : (prefQ : ℝ) = min shR amR := by
                dsimp only [prefQ, GcdShiftGen.rankPrefPowN]
                simp only [hr0, ↓reduceIte, hsh_true, Rat.cast_min]
                push_cast [shR, amR]; rfl
              rw [hpref_min]
              rcases min_choice shR amR with hmin | hmin
              · rw [hmin]; simpa [shR, hr0] using hbound_sh
              · rw [hmin]; simpa [amR, hr0] using hbound_am
          · have hsh_false : isSharp = false := decide_eq_false hsh
            have hbound := FlagGeometry.log_prod_le_cell_amgm hn_pos hmr hk1 hkn hj1 v hv k₀ hmax z
              hdet bStar horth hgs ht_kz (listToFin c_row.m c_row.Fs) (listToFin c_row.m c_row.ds) hpool hsat
              h hh_li hh_v hh_z hD_pos hD_zero hD_le hlam_geR C hk_eq t_sub ht_sub
              hFR zero_lt_one hd_pos (by simp [th2R]) hd_lt1 hsum_sub (by simpa using hprod_sub)
            have hpref_eqR : (prefQ : ℝ) =
                if c_row.r = 0 then (lam : ℝ) ^ n / ((2 : ℝ) ^ (n - 1) * ((n - w.k : ℕ) : ℝ) ^ n)
                else (lam : ℝ) ^ n * (2 : ℝ) ^ c_row.r / ((n - w.k : ℕ) : ℝ) ^ n := by
              dsimp only [prefQ, GcdShiftGen.rankPrefPowN]
              by_cases hr0 : c_row.r = 0
              · simp [hr0, hsh_false]
              · simp [hr0, hsh_false]
            rw [hpref_eqR]
            exact hbound
        have hpref_leR : (prefQ : ℝ) ≤ (prefMaxQ : ℝ) := by exact_mod_cast hpref_leQ
        have hpref_posR : (0 : ℝ) < (prefQ : ℝ) := by exact_mod_cast hpref_posQ
        have hprefMax_posR : (0 : ℝ) < (prefMaxQ : ℝ) := by exact_mod_cast hprefMax_posQ
        have harg_le : (prefQ : ℝ) * innerD ^ w.k ≤ (prefMaxQ : ℝ) * innerD ^ w.k :=
          mul_le_mul_of_nonneg_right hpref_leR (pow_nonneg hinnerD_pos.le w.k)
        have hlog_pref_le : Real.log ((prefQ : ℝ) * innerD ^ w.k) ≤
            Real.log ((prefMaxQ : ℝ) * innerD ^ w.k) :=
          Real.log_le_log (mul_pos hpref_posR (pow_pos hinnerD_pos w.k)) harg_le
        have hlog_splitD : Real.log ((prefMaxQ : ℝ) * innerD ^ w.k) =
            Real.log (prefMaxQ : ℝ) + (w.k : ℝ) * (Real.log (((n - w.k : ℕ) : ℝ) * th2R / (w.k : ℝ)) +
              2 * Real.log (d_div : ℝ) - Real.log (1 - (d_div : ℝ) ^ 2 * th2R)) := by
          have hc_pos : 0 < ((n - w.k : ℕ) : ℝ) * th2R / (w.k : ℝ) := by
            have : (0 : ℝ) < ((n - w.k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have : (0 : ℝ) < (w.k : ℝ) := Nat.cast_pos.mpr hk1
            positivity
          have h1d_pos : 0 < 1 - (d_div : ℝ) ^ 2 * th2R := sub_pos.mpr hd_lt1
          have hnum_pos : 0 < (((n - w.k : ℕ) : ℝ) * th2R / (w.k : ℝ)) * (d_div : ℝ) ^ 2 :=
            mul_pos hc_pos (sq_pos_of_pos hd_pos)
          have h1 : (prefMaxQ : ℝ) * innerD ^ w.k =
              (prefMaxQ : ℝ) * ((((n - w.k : ℕ) : ℝ) * th2R / (w.k : ℝ)) * (d_div : ℝ) ^ 2 /
                (1 - (d_div : ℝ) ^ 2 * th2R)) ^ w.k := by
            dsimp only [innerD]; congr 1
            have hkR_ne : (w.k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk1).ne'
            field_simp [hkR_ne, h1d_pos.ne']
          rw [h1, Real.log_mul hprefMax_posR.ne' (pow_pos (div_pos hnum_pos h1d_pos) _).ne',
            Real.log_pow, Real.log_div hnum_pos.ne' h1d_pos.ne',
            Real.log_mul hc_pos.ne' (sq_pos_of_pos hd_pos).ne', Real.log_pow]
          push_cast; ring
        have hlog_splitGp : Real.log (XuGpQ : ℝ) =
            Real.log (prefMaxQ : ℝ) + (w.k : ℝ) * (Real.log (((n - w.k : ℕ) : ℝ) * th2R / (w.k : ℝ)) +
              2 * Real.log (w.Gp : ℝ) - Real.log (1 - (w.Gp : ℝ) ^ 2 * th2R)) := by
          have hc_pos : 0 < ((n - w.k : ℕ) : ℝ) * th2R / (w.k : ℝ) := by
            have : (0 : ℝ) < ((n - w.k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have : (0 : ℝ) < (w.k : ℝ) := Nat.cast_pos.mpr hk1
            positivity
          have h1g_pos : 0 < 1 - (w.Gp : ℝ) ^ 2 * th2R := sub_pos.mpr hgp2_lt
          have hnum_pos : 0 < (((n - w.k : ℕ) : ℝ) * th2R / (w.k : ℝ)) * (w.Gp : ℝ) ^ 2 :=
            mul_pos hc_pos (sq_pos_of_pos hGp_pos)
          have h1 : (XuGpQ : ℝ) =
              (prefMaxQ : ℝ) * ((((n - w.k : ℕ) : ℝ) * th2R / (w.k : ℝ)) * (w.Gp : ℝ) ^ 2 /
                (1 - (w.Gp : ℝ) ^ 2 * th2R)) ^ w.k := by
            have hx : (XuGpQ : ℝ) = (prefMaxQ : ℝ) * (innerGpQ : ℝ) ^ w.k := by
              simp only [XuGpQ]; push_cast; rfl
            rw [hx, hinnerGp_eq]; dsimp only [innerGp]; congr 1
            have hkR_ne : (w.k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk1).ne'
            field_simp [hkR_ne, h1g_pos.ne']
          rw [h1, Real.log_mul hprefMax_posR.ne' (pow_pos (div_pos hnum_pos h1g_pos) _).ne',
            Real.log_pow, Real.log_div hnum_pos.ne' h1g_pos.ne',
            Real.log_mul hc_pos.ne' (sq_pos_of_pos hGp_pos).ne', Real.log_pow]
          push_cast; ring
        have hlog_d_lt_gp : Real.log (d_div : ℝ) < Real.log (w.Gp : ℝ) :=
          Real.log_lt_log hd_pos hcmp
        have hlog_one_sub : Real.log (1 - (w.Gp : ℝ) ^ 2 * th2R) < Real.log (1 - (d_div : ℝ) ^ 2 * th2R) :=
          Real.log_lt_log (sub_pos.mpr hgp2_lt) (by linarith [hd_lt_gp])
        have hk_posR : (0 : ℝ) < (w.k : ℝ) := Nat.cast_pos.mpr hk1
        have hU_diff :
            ((1 : ℝ) / 2) * Real.log ((prefMaxQ : ℝ) * innerD ^ w.k) -
              (Real.log (Nsqf : ℝ) + ((w.k : ℝ) - 1) * Real.log (d_div : ℝ)) <
            ((1 : ℝ) / 2) * Real.log (XuGpQ : ℝ) -
              (Real.log (Nsqf : ℝ) + ((w.k : ℝ) - 1) * Real.log (w.Gp : ℝ)) := by
          rw [hlog_splitD, hlog_splitGp]
          nlinarith
        linarith

    /-- Reusable stage-closure goal for cell-coupled `DmaxWitness` tables. -/
    @[reducible] def DmaxStageGoal (n : ℕ) (cells : List CellRow)
        (_Mn B_tgt : ℚ) (_lamList : List (ℕ × ℚ)) (ws : List GcdShiftGen.DmaxWitness) : Prop :=
      ∀ (_hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
        (v : Fin n → ℕ) (_hv : ∀ i, 0 < v i) (_hprim : speedGcd v = 1) (_hce : ¬ HasLR v)
        (k₀ : Fin n) (_hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        (_hflag : HasValidCellFlag v k₀ z bStar cells)
        (_hprior : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ)),
        ∀ w ∈ ws,
          ∀ (C : Finset (Fin n)), C.card = w.k →
          ∀ (d : ℕ), 1 ≤ d → (∀ i ∈ C, d ∣ v i) →
          ∀ (t_sub : Fin w.j → ℝ), (∀ i, 0 ≤ t_sub i) →
          (∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ)) →
          ((2 : ℝ) ^ (-(w.j : ℤ)) *
              Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d : ℝ) ^ 2 ≤
            ∏ i : Fin w.j, t_sub i) →
          False

    theorem dmaxStage_closed_of_cell_table {n : ℕ} (hn6 : 6 ≤ n) (hn20 : n ≤ 20)
        {cells : List CellRow} {B_cells Mn B_tgt : ℚ} {lamList : List (ℕ × ℚ)}
        {ws : List GcdShiftGen.DmaxWitness}
        (hcells : cells.all (checkCellRow n B_cells) = true)
        (hlam : checkCellLambda lamList cells = true)
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
        (hall : ws.all (checkDmaxWitnessCellRow n (GcdShiftGen.dmaxTable n) Mn B_tgt lamList) = true) :
        DmaxStageGoal n cells Mn B_tgt lamList ws := by
      intro hprev v hv hprim hce k₀ hmax z bStar hflag hprior
        w hw C hk_eq d hd hdiv t_sub ht_sub hsum_sub hprod_sub
      have hwk : checkDmaxWitnessCellRow n (GcdShiftGen.dmaxTable n) Mn B_tgt lamList w = true :=
        (List.all_eq_true.mp hall) w hw
      exact heavy_class_closed_Dmax_of_cell_row hn6 hn20 hprev v hv hprim hce k₀ hmax z bStar
        hcells hlam hflag hMn_bound hwk C hk_eq d hd hdiv hprior t_sub ht_sub hsum_sub hprod_sub

    /-- Reusable stage-closure goal for cell-coupled sharp `PDWitness` tables. -/
    @[reducible] def PDStageGoal (n D : ℕ) (cells : List CellRow)
        (B0 : ℚ) (tailPrimes : List ℕ) (ws : List PDWitness) : Prop :=
      ∀ (v : Fin n → ℕ) (_hv : ∀ i, 0 < v i)
        (k₀ : Fin n) (_hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        (_hflag : HasValidCellFlag v k₀ z bStar cells)
        (_hD : D ∣ speedProd v)
        (_htail : ∀ q ∈ tailPrimes.toFinset, q ∣ speedProd v)
        (_hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ)),
        ∀ w ∈ ws,
          ∀ (C : Finset (Fin n)), C.card = w.k →
          ∀ (d : ℕ), 1 ≤ d → (∀ i ∈ C, d ∣ v i) →
          ∀ (t_sub : Fin w.j → ℝ), (∀ i, 0 ≤ t_sub i) →
          (∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ)) →
          ((2 : ℝ) ^ (-(w.j : ℤ)) *
              Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d : ℝ) ^ 2 ≤
            ∏ i : Fin w.j, t_sub i) →
          False

    theorem pdStage_closed_of_cell_table {n D Nsqf m k c d N : ℕ} {B_cert : ℚ}
        {basePrimes tailPrimes : List ℕ} {cells : List CellRow} {B_cells B0 Mn : ℚ}
        {lamList : List (ℕ × ℚ)} {ws : List PDWitness}
        (hcells : cells.all (checkCellRow n B_cells) = true)
        (hlam : checkCellLambda lamList cells = true)
        (hp : checkPrimeCert D B_cert tailPrimes m k c d N = true)
        (hb : checkBasePDPrimes D basePrimes tailPrimes Nsqf = true)
        (hMn_pos : 0 < (Mn : ℝ))
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
        (hall : ws.all (checkPDWitnessCellSharp n B0 Mn lamList Nsqf) = true) :
        PDStageGoal n D cells B0 tailPrimes ws := by
      intro v hv k₀ hmax z bStar hflag hD htail hprior
        w hw C hk_eq d_div hd hdiv t_sub ht_sub hsum_sub hprod_sub
      have hwk : checkPDWitnessCellSharp n B0 Mn lamList Nsqf w = true :=
        (List.all_eq_true.mp hall) w hw
      exact heavy_class_closed_PD_of_cell_table v hv k₀ hmax z bStar hcells hlam hflag
        hp hb hMn_pos hMn_bound hwk hD htail C hk_eq d_div hd hdiv hprior
        t_sub ht_sub hsum_sub hprod_sub

    /-- Prime-free stage-1 closure wrapper from a verified `List CellRow` table. -/
    theorem staged_pb_closure_of_table {n S₂ : ℕ}
        (cells₂ : List CellRow)
        (B_PB B_target B_scen : ℚ)
        (hscen_le : B_scen ≤ B_target)
        (hfinal₂ : cells₂.all (checkCellRow n B_scen) = true)
        (v : Fin n → ℕ)
        (hPB : Real.log (speedProd v : ℝ) < (B_PB : ℝ))
        (F₂_stage : ℕ → ∀ c : { c : CellRow // c ∈ cells₂ }, Fin c.1.m → ℚ)
        (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
        (hcell₂ : Real.log (speedProd v : ℝ) < (B_PB : ℝ) →
          ∃ (c : { c : CellRow // c ∈ cells₂ }) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
        Real.log (speedProd v : ℝ) < (B_target : ℝ) := by
      classical
      have hfin₂ := fun c hc => (forall_checkCellFinal_of_all hfinal₂ c hc).2.2
      rcases hcell₂ hPB with ⟨c, tSum, hsec, h0_uncond, hstep_S⟩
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
      have hB_scen_tgt : (B_scen : ℝ) ≤ (B_target : ℝ) := by exact_mod_cast hscen_le
      have hmax_eq : max (B_target : ℝ) (c.1.B' : ℝ) = (B_target : ℝ) :=
        max_eq_left (hB'B.trans hB_scen_tgt)
      rw [hmax_eq] at hclosure
      exact hclosure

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
      have hfin₁ := fun c hc => (forall_checkCellFinal_of_all hfinal₁ c hc).2.2
      have hfin₂ := fun c hc => (forall_checkCellFinal_of_all hfinal₂ c hc).2.2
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
      have hfin₁ := fun c hc => (forall_checkCellFinal_of_all hfinal₁ c hc).2.2
      have hfin₂ := fun c hc => (forall_checkCellFinal_of_all hfinal₂ c hc).2.2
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
      have hfin₂ := fun c hc => (forall_checkCellFinal_of_all hfinal₂ c hc).2.2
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

    end DmaxAndPbInfra
    """)


def emit_stage1_allok(cases: Dict[str, Any]) -> str:
    out: List[str] = [
        "/-! ## §4  Stage-1 Unshifted & `Budget.AllOK` (`tableB` `s = 0`) Cell Tables (`n = 6..14`) -/\n",
        "section Stage1AllOK\n",
    ]
    for n in range(6, 15):
        c = cases[str(n)]
        u1 = c["unshifted_PB"]
        b_unsh = fmt_rat(*u1["B_PB"])
        u_cells = u1["cells"]
        u_rows_s = ",\n".join(fmt_cell_row(cell, indent="  ") for cell in u_cells)
        u_ok_block = emit_cell_list_check(
            f"unshiftedCells_ok_{n}",
            f"unshiftedCells_{n}",
            n,
            f"B_unshifted_{n}",
            len(u_cells),
        )
        out.append(textwrap.dedent(f"""\
        def B_unshifted_{n} : ℚ := {b_unsh}

        /-- Stage-1 unshifted (`{u1['model']}`, `{len(u_cells)}` cell(s)) table (`n = {n}`, `k = {n + 1}`, `B_unsh = {u1['B_PB_float']:.6f}`). -/
        def unshiftedCells_{n} : List CellRow := [
        __UROWS__
        ]

        """).replace("__UROWS__", u_rows_s) + u_ok_block + textwrap.dedent(f"""\

        theorem unshiftedCells_checkCellFinal_{n} :
            ∀ c ∈ unshiftedCells_{n},
              Staged.checkCellFinal {n} c.r c.m c.X (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' B_unshifted_{n} c.cert = true :=
          fun c hc => (forall_checkCellFinal_of_all unshiftedCells_ok_{n} c hc).2.2
        """))

        s1 = c["stage1_PB"]
        b_allok = fmt_rat(*s1["B_PB"])
        shifts = c["shifts"]["a_allok_s0"][:-1]
        sh_pairs = ", ".join(f"({j}, {a})" for j, a in enumerate(shifts, 1))
        cells = s1["cells"]
        rows_s = ",\n".join(fmt_cell_row(cell, indent="  ") for cell in cells)
        ok_block = emit_cell_list_check(
            f"allokCells_ok_{n}",
            f"allokCells_{n}",
            n,
            f"B_allok_{n}",
            len(cells),
        )
        out.append(textwrap.dedent(f"""\
        def B_allok_{n} : ℚ := {b_allok}

        def allokShifts_{n} : List (ℕ × ℕ) := [{sh_pairs}]

        theorem allokShifts_{n}_ok :
            ∀ p ∈ allokShifts_{n}, WeightedRounding.Budget.AllOK 2 {n} p.1 0 p.2 := by
          intro p hp
          have hmem : ({n}, p.1, 0, p.2) ∈ tableB_{n} := by
            revert p hp; decide +kernel
          exact tableB_{n}_pass ({n}, p.1, 0, p.2) hmem

        /-- Stage-1 `Budget.AllOK` (`{s1['model']}`, `{len(cells)}` cell(s)) table (`n = {n}`, `k = {n + 1}`, `B_PB = {s1['B_PB_float']:.6f}`). -/
        def allokCells_{n} : List CellRow := [
        __ROWS__
        ]

        """).replace("__ROWS__", rows_s) + ok_block + textwrap.dedent(f"""\

        theorem allokCells_checkCellFinal_{n} :
            ∀ c ∈ allokCells_{n},
              Staged.checkCellFinal {n} c.r c.m c.X (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' B_allok_{n} c.cert = true :=
          fun c hc => (forall_checkCellFinal_of_all allokCells_ok_{n} c hc).2.2
        """))
    out.append("end Stage1AllOK\n")
    return "\n".join(out)


def emit_stage_trace_defs(
    n: int,
    prefix: str,
    btgt_ref: str,
    init_cells_ref: str,
    init_cells_ok_ref: str,
    trace: Sequence[Dict[str, Any]],
) -> str:
    out: List[str] = []
    cur_cells_ref = init_cells_ref
    cur_cells_ok_ref = init_cells_ok_ref
    for st in trace:
        st_idx = st["stage"]
        st_prefix = f"{prefix}_{n}_s{st_idx}"
        out.append(f"def {st_prefix}_B_prior : ℚ := {fmt_rat(*st['B_prior'])}\n")
        if "stage_cells" in st:
            scs = st["stage_cells"]
            sc_s = ",\n".join(fmt_cell_row(sc, indent="  ") for sc in scs)
            b_cells_s = fmt_rat(*st["stage_cells_B"])
            sc_ok_block = emit_cell_list_check(
                f"{st_prefix}_cells_ok",
                f"{st_prefix}_cells",
                n,
                f"{st_prefix}_B_cells",
                len(scs),
            )
            out.append(textwrap.dedent(f"""\
            def {st_prefix}_B_cells : ℚ := {b_cells_s}

            def {st_prefix}_cells : List CellRow := [
            __CELLS__
            ]

            """).replace("__CELLS__", sc_s) + sc_ok_block + textwrap.dedent(f"""\

            theorem {st_prefix}_cells_checkCellFinal :
                ∀ c ∈ {st_prefix}_cells,
                  Staged.checkCellFinal {n} c.r c.m c.X (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' {st_prefix}_B_cells c.cert = true :=
              fun c hc => (forall_checkCellFinal_of_all {st_prefix}_cells_ok c hc).2.2
            """))
            cur_cells_ref = f"{st_prefix}_cells"
            cur_cells_ok_ref = f"{st_prefix}_cells_ok"
        else:
            out.append(textwrap.dedent(f"""\
            abbrev {st_prefix}_cells : List CellRow := {cur_cells_ref}
            abbrev {st_prefix}_cells_ok := {cur_cells_ok_ref}
            """))

        lam_s = fmt_lam_list(st["lam_list"])
        out.append(textwrap.dedent(f"""\
        def {st_prefix}_lamList : List (ℕ × ℚ) := {lam_s}

        theorem {st_prefix}_cells_lam_ok :
            checkCellLambda {st_prefix}_lamList {st_prefix}_cells = true := by
          decide +kernel
        """))

        dws = st["dmax_witnesses"]
        if dws:
            dm_name = f"dmaxWitnesses_{st_prefix}"
            dws_s = ",\n".join(fmt_dmax_witness(w, indent="  ") for w in dws)
            dm_pred = f"checkDmaxWitnessCellRow {n} (GcdShiftGen.dmaxTable {n}) sharpM_{n} {btgt_ref} {st_prefix}_lamList"
            dm_ok = emit_list_all_split(f"{dm_name}_ok", dm_name, dm_pred, len(dws), chunk=20)
            out.append(textwrap.dedent(f"""\
            /-- Stage-{st_idx} `{len(dws)}` prime-free cell-coupled `Dmax` closures against `{st_prefix}_cells`. -/
            def {dm_name} : List GcdShiftGen.DmaxWitness := [
            __DWS__
            ]

            """).replace("__DWS__", dws_s) + dm_ok + textwrap.dedent(f"""\

            theorem {st_prefix}_dmaxStage_closed :
                DmaxStageGoal {n} {st_prefix}_cells sharpM_{n} {btgt_ref} {st_prefix}_lamList {dm_name} :=
              dmaxStage_closed_of_cell_table (by omega) (by omega) {st_prefix}_cells_ok {st_prefix}_cells_lam_ok
                sharpM_{n}_bound {dm_name}_ok
            """))
    return "\n".join(out)


def emit_sharpM_and_tracks(cases: Dict[str, Any]) -> str:
    out: List[str] = [
        "/-! ## §5  Sharp `Cᶜ` Brackets, Prime-Free `strict_PB_Dmax`, & Stage-2 `R++` (`M = 128`) Cell Tables (`n = 6..14`) -/\n",
        "section SharpAndStage2Cells\n",
    ]
    for n in range(6, 15):
        c = cases[str(n)]
        sm = c["sharp_M"]
        mn_s = fmt_rat(*sm["M_n"])
        if n == 6:
            out.append(textwrap.dedent(f"""\
            def sharpM_6 : ℚ := {mn_s}

            theorem sharpM_6_pos : (0 : ℝ) < (sharpM_6 : ℝ) := by
              exact_mod_cast (by decide +kernel : (0 : ℚ) < sharpM_6)

            theorem sharpM_6_bound (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
                u ^ 2 / (WeightedRounding.speedWeight u) ^ 6 ≤ (sharpM_6 : ℝ) := by
              have h := FlagGeometry.speedSq_div_speedWeight_pow_le_of_le_six 6 (by omega) hu0 hu1
              exact h.trans_eq (by unfold sharpM_6; norm_num)
            """))
        else:
            ulo_s = fmt_rat(*sm["u_lo"])
            uhi_s = fmt_rat(*sm["u_hi"])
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

        for track_key, prefix, label in [
            ("strict_PB_Dmax", "strictDmax", "Prime-Free `strict_PB_Dmax`"),
            ("trackA_strict_to_pd", "strictPd", "Track A `Strict -> PD`"),
            ("trackB_allok_to_pd", "allokPd", "Track B `AllOK -> PD`"),
        ]:
            tr = c[track_key]
            b0_s = fmt_rat(*tr["B0_PB"])
            bsc_s = fmt_rat(*tr["B_scen"])
            btgt_s = fmt_rat(*tr["B_target"])
            sh_pairs = ", ".join(f"({j}, {a})" for j, a in enumerate(tr["a_stage2"][:-1], 1))
            cells = tr["cells"]
            rows_s = ",\n".join(fmt_cell_row(cell, indent="  ") for cell in cells)
            ok_block = emit_cell_list_check(
                f"{prefix}Cells_ok_{n}",
                f"{prefix}Cells_{n}",
                n,
                f"{prefix}BScen_{n}",
                len(cells),
            )
            out.append(textwrap.dedent(f"""\
            def {prefix}B0_{n} : ℚ := {b0_s}
            def {prefix}BScen_{n} : ℚ := {bsc_s}
            def {prefix}BTarget_{n} : ℚ := {btgt_s}

            def {prefix}Shifts_{n} : List (ℕ × ℕ) := [{sh_pairs}]

            theorem {prefix}Shifts_{n}_ok :
                ∀ p ∈ {prefix}Shifts_{n}, ∃ M, RppAllOK 2 {n} p.1 0 p.2 M := by
              intro p hp
              have hall : {prefix}Shifts_{n}.all
                  (fun q => rppAllOKNat 2 {n} q.1 0 q.2 64 ||
                    decide (({n}, q.1, 0, q.2) ∈ tableRppB_M128_low_upgrades)) = true := by
                decide +kernel
              have hq := Bool.or_eq_true _ _ |>.mp ((List.all_eq_true.mp hall) p hp)
              rcases hq with h64 | hm128
              · exact ⟨64, (rppAllOK_iff_rppAllOKNat 2 {n} p.1 0 p.2 (by norm_num)).mpr h64⟩
              · exact ⟨128, tableRppB_M128_low_upgrades_pass ({n}, p.1, 0, p.2) (of_decide_eq_true hm128)⟩

            /-- {label} (`{tr['model']}`, `M = 128`, `{len(cells)}` cell(s)) table (`n = {n}`, `k = {n + 1}`, `B_scen = {tr['B_scen_float']:.6f}`, `B_target = {tr['B_target_float']:.6f}`). -/
            def {prefix}Cells_{n} : List CellRow := [
            __ROWS__
            ]

            """).replace("__ROWS__", rows_s) + ok_block + textwrap.dedent(f"""\

            theorem {prefix}Cells_checkCellFinal_{n} :
                ∀ c ∈ {prefix}Cells_{n},
                  Staged.checkCellFinal {n} c.r c.m c.X (listToFin c.m c.Fs) (listToFin c.m c.ds) c.B' {prefix}BScen_{n} c.cert = true :=
              fun c hc => (forall_checkCellFinal_of_all {prefix}Cells_ok_{n} c hc).2.2
            """))
            init_ref_map = {
                "strictDmax": (f"unshiftedCells_{n}", f"unshiftedCells_ok_{n}"),
                "strictPd": (f"strictDmaxCells_{n}", f"strictDmaxCells_ok_{n}"),
                "allokPd": (f"allokCells_{n}", f"allokCells_ok_{n}"),
            }
            init_cells_ref, init_cells_ok_ref = init_ref_map[prefix]
            out.append(emit_stage_trace_defs(n, prefix, f"{prefix}BTarget_{n}", init_cells_ref, init_cells_ok_ref, tr["stage_trace"]))

    out.append("end SharpAndStage2Cells\n")
    return "\n".join(out)


def emit_prime_lists_and_pd(cases: Dict[str, Any]) -> str:
    out: List[str] = [
        "/-! ## §6  Tightened Prime Lists, `log_bound_of_cert_sub`, & `H₀`-Free `PDWitness` Closures (`n = 6..14`) -/\n",
        "section PrimeListsAndPD\n",
        "def basePrimes_6_9 : List ℕ := [2, 3, 5, 7]",
        "def basePrimes_10_11 : List ℕ := [2, 3, 5, 7, 11]",
        "def basePrimes_12_14 : List ℕ := [2, 3, 5, 7, 11, 13]\n",
    ]
    for n in range(6, 15):
        c = cases[str(n)]
        bp_ident = BASE_PRIMES_IDENT[n]
        for track_key, track_short, prefix in [
            ("trackA_strict_to_pd", "Strict", "strictPd"),
            ("trackB_allok_to_pd", "Allok", "allokPd"),
        ]:
            tr = c[track_key]
            D_val = int(tr["divisor_D"])
            bsc_ref = f"{prefix}BScen_{n}"
            btgt_ref = f"{prefix}BTarget_{n}"

            for tag, pv in tr["prime_lists"].items():
                primes = pv["primes"]
                m_c, k_c, c_c, d_c, N_c = pv["cert_sub"]
                pname = f"primes{NWORD[n]}{track_short}PD_{tag}"
                p_wrapped = fmt_list_wrapped(primes, per_line=16, indent="  ")
                N_name = f"modulus_{pname}"
                wname = f"pdWitnesses_{pname}"
                out.append(textwrap.dedent(f"""\
                /-- Tightened prime list (`n = {n}`, `k = {n + 1}`, `{pv['role']}`): `{len(primes)}` primes, `p_max = {pv['p_max']}`, `log N = {pv['log_N']:.6f}`. -/
                def {pname} : List ℕ := __PRIMES__

                def {N_name} : ℕ := {N_c}

                theorem {pname}_primeCert_ok :
                    checkPrimeCert {D_val} {btgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} = true := by
                  decide +kernel

                theorem {pname}_primes_nodup : {pname}.Nodup :=
                  (checkPrimeCert_sound {D_val} {btgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).1

                theorem {pname}_primes_prime_coprime :
                    ∀ q ∈ {pname}.toFinset, Nat.Prime q ∧ ¬ q ∣ {D_val} :=
                  (checkPrimeCert_sound {D_val} {btgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).2.1

                theorem {pname}_prod_eq :
                    {D_val} * ∏ q ∈ {pname}.toFinset, q = {N_name} :=
                  (checkPrimeCert_sound {D_val} {btgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).2.2.1

                theorem log_mul_prod_gt_{pname} :
                    ({btgt_ref} : ℝ) < Real.log (({D_val} * ∏ q ∈ {pname}.toFinset, q : ℕ) : ℝ) :=
                  (checkPrimeCert_sound {D_val} {btgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).2.2.2

                theorem max_lt_{pname} :
                    max ({bsc_ref} : ℝ) ({btgt_ref} : ℝ) <
                      Real.log (({D_val} * ∏ q ∈ {pname}.toFinset, q : ℕ) : ℝ) := by
                  have hs : ({bsc_ref} : ℝ) ≤ ({btgt_ref} : ℝ) := by
                    exact_mod_cast (by decide +kernel : {bsc_ref} ≤ {btgt_ref})
                  rw [max_eq_right hs]
                  exact log_mul_prod_gt_{pname}

                def {wname}_Nsqf : ℕ := {pv['N_sqf']}

                theorem {pname}_basePDPrimes_ok :
                    checkBasePDPrimes {D_val} {bp_ident} {pname} {wname}_Nsqf = true := by
                  decide +kernel
                """).replace("__PRIMES__", p_wrapped))

                for st_pd in pv["pd_stages"]:
                    st_idx = st_pd["stage"]
                    ws = st_pd["witnesses"]
                    if not ws:
                        continue
                    st_prefix = f"{prefix}_{n}_s{st_idx}"
                    swname = f"{wname}_s{st_idx}"
                    ws_s = ",\n".join(fmt_pd_witness(w, indent="  ") for w in ws)
                    pred_expr = f"checkPDWitnessCellSharp {n} {st_prefix}_B_prior sharpM_{n} {st_prefix}_lamList {wname}_Nsqf"
                    ok_block = emit_list_all_split(f"{swname}_ok", swname, pred_expr, len(ws), chunk=20)
                    out.append(textwrap.dedent(f"""\
                    /-- Stage-{st_idx} `{len(ws)}` failing `(j, k)` sharp cell-coupled `heavy_class_closed_PD` witnesses
                    for `{pname}` against `{st_prefix}_cells`. -/
                    def {swname} : List PDWitness := [
                    __WS__
                    ]

                    """).replace("__WS__", ws_s) + ok_block + textwrap.dedent(f"""\

                    theorem {pname}_pdStage_{st_idx}_closed :
                        PDStageGoal {n} {D_val} {st_prefix}_cells {st_prefix}_B_prior {pname} {swname} :=
                      pdStage_closed_of_cell_table {st_prefix}_cells_ok {st_prefix}_cells_lam_ok {pname}_primeCert_ok
                        {pname}_basePDPrimes_ok sharpM_{n}_pos sharpM_{n}_bound {swname}_ok
                    """))
    out.append("end PrimeListsAndPD\n")
    return "\n".join(out)


def emit_endpoints(cases: Dict[str, Any]) -> str:
    out: List[str] = [
        "/-! ## §7  Concrete Prime-Free `strict_PB_Dmax`, Two-Stage `PB → PD`, & `Strict → PD` Endpoints (`n = 6..14`) -/\n",
        "section Endpoints\n",
    ]
    for n in range(6, 15):
        c = cases[str(n)]
        D_val = int(c["baseLcm"])

        # Prime-free Stage 1 strict_PB_Dmax endpoint
        out.append(textwrap.dedent(f"""\
        theorem log_speedProd_lt_strictDmax_{n} {{S₂ : ℕ}}
            (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
            {{v : Fin {n} → ℕ}} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
            (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}, Fin c.1.m → ℚ)
            (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
            (hcell₂ : Real.log (speedProd v : ℝ) < (strictDmaxB0_{n} : ℝ) →
              ∃ (c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                (∀ s < S₂, (strictDmaxBTarget_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                  (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                  (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
            Real.log (speedProd v : ℝ) < (strictDmaxBTarget_{n} : ℝ) :=
          staged_pb_closure_of_table strictDmaxCells_{n} strictDmaxB0_{n} strictDmaxBTarget_{n} strictDmaxBScen_{n}
            (by decide +kernel) strictDmaxCells_ok_{n} v
            (log_speedProd_lt_base_{n} hprev hv_pos hprim hce) F₂_stage hF₂_end hcell₂
        """))

        # Track B (AllOK -> PD)
        trB = c["trackB_allok_to_pd"]
        for tag, pv in trB["prime_lists"].items():
            m_c, k_c, c_c, d_c, _ = pv["cert_sub"]
            pname = f"primes{NWORD[n]}AllokPD_{tag}"
            N_name = f"modulus_{pname}"
            out.append(textwrap.dedent(f"""\
            theorem pb_pd_closure_allok_{n}_{tag} {{S₁ S₂ : ℕ}}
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
                (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ allokPdCells_{n} }}, Fin c.1.m → ℚ)
                (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                (hcell₂ : Real.log (∏ i : Fin {n}, (v i : ℝ)) < (B_allok_{n} : ℝ) →
                  (∀ q ∈ {pname}.toFinset, q ∣ ∏ i : Fin {n}, v i) →
                  ∃ (c : {{ c : CellRow // c ∈ allokPdCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                    Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                    (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                    (∀ s < S₂, (allokPdBTarget_{n} : ℝ) ≤ Real.log (∏ i : Fin {n}, (v i : ℝ)) →
                      (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                      (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                Real.log (∏ i : Fin {n}, (v i : ℝ)) < (B_allok_{n} : ℝ) ∧
                  Real.log (∏ i : Fin {n}, (v i : ℝ)) < max (allokPdBScen_{n} : ℝ) (allokPdBTarget_{n} : ℝ) :=
              pb_pd_closure_of_tables allokCells_{n} allokPdCells_{n} B_allok_{n} allokPdBTarget_{n} allokPdBScen_{n}
                {D_val} {pname}.toFinset allokCells_ok_{n} allokPdCells_ok_{n}
                log_mul_prod_gt_{pname}.le v hv hdvd F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂

            theorem lonelyRunnerPosInt_allok_{n}_{tag} {{S₁ S₂ : ℕ}}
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
                (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ allokPdCells_{n} }}, Fin c.1.m → ℚ)
                (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                (hcell₂ : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                  Real.log (speedProd v : ℝ) < (B_allok_{n} : ℝ) →
                  (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
                  ∃ (c : {{ c : CellRow // c ∈ allokPdCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                    Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                    (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                    (∀ s < S₂, (allokPdBTarget_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                      (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                      (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
              lonelyRunnerPosInt_of_tables allokCells_{n} allokPdCells_{n} B_allok_{n} allokPdBTarget_{n} allokPdBScen_{n}
                {D_val} allokPdBTarget_{n} {pname} {m_c} {k_c} {c_c} {d_c} {N_name}
                {pname}_primeCert_ok le_rfl (by decide +kernel)
                allokCells_ok_{n} allokPdCells_ok_{n} (fun _ hv _ => baseLcm_dvd_{n} hv.2) hq
                F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂
            """))

        # Track A (Strict -> PD)
        trA = c["trackA_strict_to_pd"]
        for tag, pv in trA["prime_lists"].items():
            m_c, k_c, c_c, d_c, _ = pv["cert_sub"]
            pname = f"primes{NWORD[n]}StrictPD_{tag}"
            N_name = f"modulus_{pname}"
            out.append(textwrap.dedent(f"""\
            theorem staged_pd_contradiction_strict_{n}_{tag} {{S₂ : ℕ}}
                (v : Fin {n} → ℕ) (hv : ∀ i, 0 < v i)
                (hdvd : ({D_val} * ∏ q ∈ {pname}.toFinset, q) ∣ speedProd v)
                (hPB : Real.log (speedProd v : ℝ) < (strictPdB0_{n} : ℝ))
                (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ strictPdCells_{n} }}, Fin c.1.m → ℚ)
                (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                (hcell₂ : Real.log (speedProd v : ℝ) < (strictPdB0_{n} : ℝ) →
                  (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
                  ∃ (c : {{ c : CellRow // c ∈ strictPdCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                    Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                    (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                    (∀ s < S₂, (strictPdBTarget_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                      (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                      (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                False :=
              staged_pd_closure_of_table strictPdCells_{n} strictPdB0_{n} strictPdBTarget_{n} strictPdBScen_{n}
                {D_val} strictPdBTarget_{n} {pname} {m_c} {k_c} {c_c} {d_c} {N_name}
                {pname}_primeCert_ok le_rfl (by decide +kernel)
                strictPdCells_ok_{n} v hv hdvd hPB F₂_stage hF₂_end hcell₂

            theorem lonelyRunnerPosInt_strict_{n}_{tag} {{S₁ S₂ : ℕ}}
                (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
                (hq : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                    ∀ q ∈ {pname}.toFinset, q ∣ speedProd v)
                (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}, Fin c.1.m → ℚ)
                (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
                (hcell₁ : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                  Real.log (speedProd v : ℝ) < (strictDmaxB0_{n} : ℝ) →
                  ∃ (c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                    Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                    (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
                    (∀ s < S₁, (strictDmaxBTarget_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                      (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
                      (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
                (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ strictPdCells_{n} }}, Fin c.1.m → ℚ)
                (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                (hcell₂ : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                  Real.log (speedProd v : ℝ) < (strictPdB0_{n} : ℝ) →
                  (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
                  ∃ (c : {{ c : CellRow // c ∈ strictPdCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                    Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                    (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                    (∀ s < S₂, (strictPdBTarget_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                      (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                      (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by
              refine lonelyRunnerPosInt_of_lrc (lrc_of_no_primitive_counterexample {n} fun v hv hprim => ?_)
              have hprim' : speedGcd v = 1 :=
                (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
              have hlt1 : Real.log (speedProd v : ℝ) < (strictDmaxBTarget_{n} : ℝ) :=
                log_speedProd_lt_strictDmax_{n} hprev hv.1 hprim' hv.2 F₁_stage hF₁_end (hcell₁ v hv hprim)
              have hlt1' : Real.log (speedProd v : ℝ) < (strictPdB0_{n} : ℝ) := by
                have heq : (strictDmaxBTarget_{n} : ℝ) = (strictPdB0_{n} : ℝ) := by
                  exact_mod_cast (by decide +kernel : strictDmaxBTarget_{n} = strictPdB0_{n})
                rwa [← heq]
              have hcop := {pname}_primes_prime_coprime
              have hdvd : ({D_val} * ∏ q ∈ {pname}.toFinset, q) ∣ speedProd v := by
                rw [Staged.speedProd_eq_prod]
                exact TorusRpp.mul_prod_dvd_of_dvd_coprime hcop
                  (by simpa [Staged.speedProd_eq_prod] using baseLcm_dvd_{n} hv.2)
                  (fun q hqP => by simpa [Staged.speedProd_eq_prod] using hq v hv hprim q hqP)
              exact staged_pd_contradiction_strict_{n}_{tag} v hv.1 hdvd hlt1' F₂_stage hF₂_end (hcell₂ v hv hprim)
            """))

    out.append("end Endpoints\n\nend LonelyRunner.StagedCellsLow\n")
    return "\n".join(out)


def main() -> None:
    parser = argparse.ArgumentParser(description="Emit LonelyRunner/Sieve/StagedCellsLow.lean from JSON.")
    parser.add_argument("--json", default=DEFAULT_JSON)
    parser.add_argument("--out", default=DEFAULT_LEAN)
    args = parser.parse_args()

    with open(args.json) as f:
        data = json.load(f)
    meta = data["metadata"]
    cases = data["cases"]

    text = "\n".join([
        emit_preamble_and_baselines(cases),
        emit_schur_and_riesz(meta),
        emit_dmax_and_pb_infra(),
        emit_stage1_allok(cases),
        emit_sharpM_and_tracks(cases),
        emit_prime_lists_and_pd(cases),
        emit_endpoints(cases),
    ])
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w") as f:
        f.write(text)
    print(f"Wrote {args.out} ({len(text.splitlines())} lines)")


if __name__ == "__main__":
    main()
