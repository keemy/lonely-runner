#!/usr/bin/env python3
"""
Emit Lean 4 kernel-verified W-sliced staged cell certificates:
  - LonelyRunner/Sieve/StagedCellsW18.lean  (k = 18, n = 17)
  - LonelyRunner/Sieve/StagedCellsW19.lean  (k = 19, n = 18, including SetI / SetII + Silver Q_18)
  - LonelyRunner/Sieve/StagedCellsW20.lean  (k = 20, n = 19)
  - LonelyRunner/Sieve/StagedCellsW21.lean  (k = 21, n = 20)
from `scripts/staged_cells_w_data.json` and `tools/genum/genum_caps_k18_k21.json`.

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import textwrap
from typing import Any, Dict, List, Sequence, Tuple

SCRIPTS_DIR = Path(__file__).resolve().parent
ROOT_DIR = SCRIPTS_DIR.parent
DEFAULT_JSON = SCRIPTS_DIR / "staged_cells_w_data.json"
GENUM_JSON = ROOT_DIR / "tools" / "genum" / "genum_caps_k18_k21.json"

NWORD = {17: "Seventeen", 18: "Eighteen", 19: "Nineteen", 20: "Twenty"}
GENUM_CAP_NAME = {
    (17, "G"): "GenumCaps.genumCaps17",
    (18, "G_SetI"): "GenumCaps.genumCaps18_SetI",
    (18, "G_SetII"): "GenumCaps.genumCaps18_SetII",
    (19, "G"): "GenumCaps.genumCaps19",
    (20, "G"): "GenumCaps.genumCaps20",
}

FORCED_HELPER = {
    17: (
        "(h2 : ∀ v : Fin 17 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 8 ∣ speedProd v)\n"
        "    (h3 : ∀ v : Fin 17 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 4 ∣ speedProd v)",
        "LonelyRunner.D17_dvd_of_two_three hv.2 (h2 v hv hprim) (h3 v hv hprim)",
    ),
    18: (
        "(h2 : ∀ v : Fin 18 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 8 ∣ speedProd v)\n"
        "    (h3 : ∀ v : Fin 18 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 4 ∣ speedProd v)",
        "LonelyRunner.D18_dvd_of_two_three hv.2 (h2 v hv hprim) (h3 v hv hprim)",
    ),
    19: (
        "(h2 : ∀ v : Fin 19 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 9 ∣ speedProd v)\n"
        "    (h3 : ∀ v : Fin 19 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 5 ∣ speedProd v)\n"
        "    (h5 : ∀ v : Fin 19 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 5 ^ 2 ∣ speedProd v)",
        "LonelyRunner.D19_dvd_of_two_three_five hv.2 (h2 v hv hprim) (h3 v hv hprim) (h5 v hv hprim)",
    ),
    20: (
        "(h2 : ∀ v : Fin 20 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 9 ∣ speedProd v)\n"
        "    (h3 : ∀ v : Fin 20 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 5 ∣ speedProd v)\n"
        "    (h5 : ∀ v : Fin 20 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 5 ^ 2 ∣ speedProd v)",
        "LonelyRunner.D20_dvd_of_two_three_five hv.2 (h2 v hv hprim) (h3 v hv hprim) (h5 v hv hprim)",
    ),
}


def fmt_rat(num: Any, den: Any) -> str:
    n = int(num)
    d = int(den)
    n_s = f"(-{-n} : ℚ)" if n < 0 else f"({n} : ℚ)"
    return n_s if d == 1 else f"{n_s} / {d}"


def fmt_rat_pair(pair: Sequence[Any]) -> str:
    return fmt_rat(pair[0], pair[1])


def fmt_cell_row(c: Dict[str, Any], indent: str = "  ") -> str:
    fs_s = ", ".join(fmt_rat_pair(x) for x in c["Fs"])
    ds_s = ", ".join(fmt_rat_pair(x) for x in c["ds"])
    cm, ct, cr = c["cert"]
    cert_s = f"⟨{cm}, {ct}, {fmt_rat_pair(cr)}⟩"
    return f"{indent}⟨{c['r']}, {c['m']}, {c['D_cell']}, {fmt_rat_pair(c['X'])}, [{fs_s}], [{ds_s}], {fmt_rat_pair(c['B_prime'])}, {cert_s}⟩"


def fmt_dmax_witness(w: Dict[str, Any], indent: str = "  ") -> str:
    um, ut, ur = w["u_cert"]
    return f"{indent}⟨{w['j']}, {w['k']}, {w['a']}, {w['Dmax']}, {fmt_rat_pair(w['F'])}, {fmt_rat_pair(w['etaSq'])}, ⟨{um}, {ut}, {fmt_rat_pair(ur)}⟩⟩"


def fmt_pd_witness(w: Dict[str, Any], indent: str = "  ") -> str:
    um, ut, ur = w["u_cert"]
    mpd, kpd, cpd, dpd = w["pd_cert"]
    return f"{indent}⟨{w['j']}, {w['k']}, {w['a']}, {fmt_rat_pair(w['G_p'])}, ⟨{um}, {ut}, {fmt_rat_pair(ur)}⟩, {mpd}, {kpd}, {cpd}, {dpd}⟩"


def fmt_lam_list(lam_list: Sequence[Any]) -> str:
    return "[" + ", ".join(f"({int(r)}, {fmt_rat_pair(pair)})" for r, pair in lam_list) + "]"


def fmt_list_wrapped(items: Sequence[int], per_line: int = 16, indent: str = "  ") -> str:
    chunks = [", ".join(str(x) for x in items[i : i + per_line]) for i in range(0, len(items), per_line)]
    return "[\n" + indent + (",\n" + indent).join(chunks) + "\n]"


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
              StagedCells.list_all_of_split {mid} {expr} ({pred_expr}) {name}_p1 {name}_p2
            """)

    return split_rec(thm_name, list_name, num_items)


def emit_module_header(k: int, n: int) -> str:
    return textwrap.dedent(f"""\
    module

    public import Mathlib
    public import LonelyRunner.Sieve.StagedClosure
    public import LonelyRunner.Sieve.TorusRppClosure
    public import LonelyRunner.Sieve.FlagGeometry
    public import LonelyRunner.Sieve.RelationRankSchur
    public import LonelyRunner.Sieve.RelationRankTierB
    public import LonelyRunner.Sieve.GcdShiftGen
    public import LonelyRunner.Sieve.StagedCells
    public import LonelyRunner.Sieve.PddWaste
    public import LonelyRunner.Sieve.RppWSlice
    public import LonelyRunner.Sieve.BudgetTablesW
    public import LonelyRunner.Sieve.SchurShapeW
    public import LonelyRunner.Sieve.SchurShapeWCerts
    public import LonelyRunner.Sieve.RelationCaps
    public import LonelyRunner.Sieve.GenumCaps

    @[expose] public section

    /-!
    # W-Sliced Staged Cell Certificates & PDD-Sharp PD Verification (`k = {k}`, `n = {n}`)

    Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
    (Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`).

    Generated deterministically from `scripts/staged_cells_w_data.json` and
    `tools/genum/genum_caps_k18_k21.json` by `scripts/emit_staged_cells_w_lean.py`.

    Contains purely kernel-checked (`decide +kernel`, zero `sorry`, zero `native_decide`,
    strictly `[propext, Classical.choice, Quot.sound]`):
    * Divisor prime-power factorization checks (`PddWaste.checkDvdFacs`),
    * `W`-interval covering certificates (`SchurShapeW.checkWCover`) for Track P (pure-kernel,
      zero `GenumCaps` hypotheses) and Track G (explicit `GenumCaps.HasRelationCellCaps`),
    * Stage-2 cell tables (`checkCellRow`), `checkCellLambda`, cell-coupled `DmaxWitness`
      (`GcdShiftGen.checkDmaxWitnessCellSharp`), and Silver Lemma 3.1 `PddWaste.checkPDWitnessCellSharpPdd`,
    * Tightened prime-list `log_bound_of_cert_sub` thresholds,
    * End-to-end `LonelyRunnerPosInt {n} (1 / ({n} + 1))` `PB → PD` endpoints,
    * Kernel-verified pivot-inverse (`RelationCaps.checkPivotInvQ`) & `GenumCaps.cellMaxg?` audits
      on surviving `(r, a)` orbits (companion to `RelationCaps.not_isCounterexample_of_thmKCert`
      and full exact-rational verification in `tools/genum` and `scripts/build_staged_cells_w.py --verify-only`).
    -/

    namespace LonelyRunner.StagedCellsW{k}

    open scoped BigOperators Matrix
    open LonelyRunner.Staged
    open LonelyRunner.TorusRpp
    open LonelyRunner.StagedCells
    open LonelyRunner.PddWaste
    open LonelyRunner.SchurShapeW

    set_option exponentiation.threshold 8192

    /-! ## §1  Local W-Interval Table & PDD Witness Infrastructure -/

    section Infra

    /-- Tagged `W`-interval cell table `[lo, hi]`. -/
    structure WIntervalCells where
      lo : ℚ
      hi : ℚ
      rows : List CellRow
      deriving DecidableEq, Repr

    /-- Witness for `PddWaste.heavy_class_closed_PD_pdd_of_cell_table` on failing class `(j, k)` with shift `a`. -/
    structure PddWitness where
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

    /-- Row checker wrapping `PddWaste.checkPDWitnessCellSharpPdd`. -/
    def checkPddWitnessRow (n : ℕ) (B0 Mn : ℚ) (lamList : List (ℕ × ℚ))
        (N_Q : ℕ) (facs : List (ℕ × ℕ)) (w : PddWitness) : Bool :=
      PddWaste.checkPDWitnessCellSharpPdd n B0 Mn lamList N_Q facs
        w.j w.k w.a w.Gp w.uCert w.mPd w.kPd w.cPd w.dPd

    /-- General-shift (`σ = a / Q`) `DmaxWitness` row checker. -/
    def checkDmaxWitnessCellRowQ (Q_den n : ℕ) (tab : List ℕ) (Mn B_tgt : ℚ)
        (lamList : List (ℕ × ℚ)) (w : GcdShiftGen.DmaxWitness) : Bool :=
      decide (n - w.k < tab.length ∧ w.Dmax = tab.getD (n - w.k) 1 ∧
        w.F = Staged.flagFdeltaQ Q_den n w.j w.a ∧ w.etaSq = 1) &&
      GcdShiftGen.checkDmaxWitnessCellSharp n w.j w.k w.Dmax Mn w.F w.etaSq B_tgt lamList w.uCert

    /-- General-shift (`σ = a / Q`) row checker wrapping `PddWaste.checkPDWitnessCellSharpPddQ`. -/
    def checkPddWitnessRowQ (Q_den n : ℕ) (B0 Mn : ℚ) (lamList : List (ℕ × ℚ))
        (N_Q : ℕ) (facs : List (ℕ × ℕ)) (w : PddWitness) : Bool :=
      PddWaste.checkPDWitnessCellSharpPddQ Q_den n B0 Mn lamList N_Q facs
        w.j w.k w.a w.Gp w.uCert w.mPd w.kPd w.cPd w.dPd

    /-- Cell-coupled general-shift PDD-sharp `PD` closure wrapper connecting verified `CellRow` + `PddWitness` tables
    directly into `PddWaste.heavy_class_closed_PD_pdd_of_cell_tableQ`. -/
    theorem heavy_class_closed_Pdd_of_cell_rowQ {{Q_den n : ℕ}}
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
        (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        {{row : CellRow}} (hmr : row.m + row.r = n - 1)
        (h : Fin row.r → (Fin n → ℤ))
        (hcell : HasValidCellFlag hmr v k₀ z bStar (listToFin row.m row.Fs) h row.Dcell)
        {{D N_Q : ℕ}} {{Q : Finset ℕ}} {{facs : List (ℕ × ℕ)}}
        (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
        (hfacs : PddWaste.checkDvdFacs D facs = true)
        (hdvd : D * N_Q ∣ speedProd v)
        {{B0 Mn : ℚ}} {{lamList : List (ℕ × ℚ)}} {{cells : List CellRow}} {{B_cell : ℚ}}
        (hrows_ok : cells.all (checkCellRow n B_cell) = true)
        (hrow : row ∈ cells)
        (hlam_ok : checkCellLambda lamList cells = true)
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
        {{w : PddWitness}}
        (hw : checkPddWitnessRowQ Q_den n B0 Mn lamList N_Q facs w = true)
        (C : Finset (Fin n)) (hk_eq : C.card = w.k)
        (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
        (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
        (t_sub : Fin w.j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
        (hsum_sub : ∑ i : Fin w.j, t_sub i ≤ (Staged.flagFdeltaQ Q_den n w.j w.a : ℝ))
        (hprod_sub : (2 : ℝ) ^ (-(w.j : ℤ)) *
            Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
          ∏ i : Fin w.j, t_sub i) :
        False := by
      have hpool : Staged.checkPool (listToFin row.m row.Fs) (listToFin row.m row.ds) = true :=
        checkPool_of_checkCellRow_all hrows_ok hrow
      rcases hcell with ⟨hdet, horth, hgs, ht_kz, hsat, hh_li, hh_v, hh_z, hD_pos, hD_zero, hD_le⟩
      rcases mem_lamList_of_checkCellLambda hlam_ok hrow with ⟨_, _, _, lam, hlam_mem, hlam_le⟩
      exact PddWaste.heavy_class_closed_PD_pdd_of_cell_tableQ v hv k₀ hmax z hdet bStar horth hgs
        hmr ht_kz (listToFin row.m row.Fs) (listToFin row.m row.ds) hpool hsat
        h hh_li hh_v hh_z hD_pos hD_zero hD_le hD hQ hNQ hfacs hdvd
        hlam_mem hlam_le hMn_bound hw C hk_eq d_div hd hdiv hprior t_sub ht_sub hsum_sub
        (by simpa using hprod_sub)

    /-- Cell-coupled PDD-sharp `PD` closure wrapper connecting verified `CellRow` + `PddWitness` tables
    directly into `PddWaste.heavy_class_closed_PD_pdd_of_cell_table`. -/
    theorem heavy_class_closed_Pdd_of_cell_row {{n : ℕ}}
        (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
        (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        {{row : CellRow}} (hmr : row.m + row.r = n - 1)
        (h : Fin row.r → (Fin n → ℤ))
        (hcell : HasValidCellFlag hmr v k₀ z bStar (listToFin row.m row.Fs) h row.Dcell)
        {{D N_Q : ℕ}} {{Q : Finset ℕ}} {{facs : List (ℕ × ℕ)}}
        (hD : 1 ≤ D) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : (∏ q ∈ Q, q) = N_Q)
        (hfacs : PddWaste.checkDvdFacs D facs = true)
        (hdvd : D * N_Q ∣ speedProd v)
        {{B0 Mn : ℚ}} {{lamList : List (ℕ × ℚ)}} {{cells : List CellRow}} {{B_cell : ℚ}}
        (hrows_ok : cells.all (checkCellRow n B_cell) = true)
        (hrow : row ∈ cells)
        (hlam_ok : checkCellLambda lamList cells = true)
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
        {{w : PddWitness}}
        (hw : checkPddWitnessRow n B0 Mn lamList N_Q facs w = true)
        (C : Finset (Fin n)) (hk_eq : C.card = w.k)
        (d_div : ℕ) (hd : 1 ≤ d_div) (hdiv : ∀ i ∈ C, d_div ∣ v i)
        (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
        (t_sub : Fin w.j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
        (hsum_sub : ∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ))
        (hprod_sub : (2 : ℝ) ^ (-(w.j : ℤ)) *
            Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d_div : ℝ) ^ 2 ≤
          ∏ i : Fin w.j, t_sub i) :
        False := by
      have hpool : Staged.checkPool (listToFin row.m row.Fs) (listToFin row.m row.ds) = true :=
        checkPool_of_checkCellRow_all hrows_ok hrow
      rcases hcell with ⟨hdet, horth, hgs, ht_kz, hsat, hh_li, hh_v, hh_z, hD_pos, hD_zero, hD_le⟩
      rcases mem_lamList_of_checkCellLambda hlam_ok hrow with ⟨_, _, _, lam, hlam_mem, hlam_le⟩
      exact PddWaste.heavy_class_closed_PD_pdd_of_cell_table v hv k₀ hmax z hdet bStar horth hgs
        hmr ht_kz (listToFin row.m row.Fs) (listToFin row.m row.ds) hpool hsat
        h hh_li hh_v hh_z hD_pos hD_zero hD_le hD hQ hNQ hfacs hdvd
        hlam_mem hlam_le hMn_bound hw C hk_eq d_div hd hdiv hprior t_sub ht_sub hsum_sub
        (by simpa using hprod_sub)

    /-- Two-stage `W`-sliced `LonelyRunnerPosInt` deduction from a verified Stage-1 `CellRow` table
    and a covering list of verified Stage-2 `WIntervalCells` tables. -/
    theorem lonelyRunnerPosInt_of_w_sliced_tables {{n S₁ : ℕ}}
        (hn : 0 < n)
        (cells₁ : List CellRow)
        (tables₂ : List WIntervalCells)
        (B_PB B_target B_scen : ℚ)
        (D : ℕ) (B_cert : ℚ) (primes : List ℕ) (m_c k_c c_c d_c N_c : ℕ)
        (hp : checkPrimeCert D B_cert primes m_c k_c c_c d_c N_c = true)
        (hB_tgt : B_target ≤ B_cert)
        (hscen_le : B_scen ≤ B_target)
        (hfinal₁ : cells₁.all (checkCellRow n B_PB) = true)
        (hcover₂ : checkWCover n (tables₂.map fun t => (t.lo, t.hi)) = true)
        (hfinal₂ : ∀ t ∈ tables₂, t.rows.all (checkCellRow n B_scen) = true)
        (hD : ∀ v : Fin n → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
        (hq : ∀ v : Fin n → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            ∀ q ∈ primes.toFinset, q ∣ speedProd v)
        (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ cells₁ }}, Fin c.1.m → ℚ)
        (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
        (B_prior : ℝ)
        (hprior : ∀ v : Fin n → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
            Real.log (speedProd v : ℝ) < B_prior)
        (hcell₁ : ∀ v : Fin n → ℕ,
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          Real.log (speedProd v : ℝ) < B_prior →
          ∃ (c : {{ c : CellRow // c ∈ cells₁ }}) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
        (S₂ : WIntervalCells → ℕ)
        (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : {{ c : CellRow // c ∈ t.rows }}, Fin c.1.m → ℚ)
        (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
        (hcell₂ : ∀ t ∈ tables₂, ∀ v : Fin n → ℕ, ∀ k₀ : Fin n, (∀ i, v i ≤ v k₀) →
          WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
          (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
          totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
          Real.log (speedProd v : ℝ) < (B_PB : ℝ) →
          (∀ q ∈ primes.toFinset, q ∣ speedProd v) →
          ∃ (c : {{ c : CellRow // c ∈ t.rows }}) (tSum : Fin c.1.m → ℝ),
            Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
            (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
            (∀ s < S₂ t, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
              (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
              (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
        LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
      refine lonelyRunnerPosInt_of_lrc (lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
      obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let M : ℝ := (v k₀ : ℝ)
      have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
      let u : Fin n → ℝ := fun i => (v i : ℝ) / M
      have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
        ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos,
          (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
      have hW_bounds : (1 : ℝ) / 2 ≤ totalW u ∧ totalW u ≤ (n : ℝ) / 2 := by
        have hterm_nn : ∀ i : Fin n, 0 ≤ u i ^ 2 / Staged.speedWeight (u i) := fun i =>
          div_nonneg (sq_nonneg _) (Staged.speedWeight_pos (hu_bounds i).1 (hu_bounds i).2).le
        have hk0_eq : u k₀ ^ 2 / Staged.speedWeight (u k₀) = 1 / 2 := by
          have huk0 : u k₀ = 1 := div_self hM_pos.ne'
          rw [huk0]; unfold Staged.speedWeight; norm_num
        refine ⟨?_, ?_⟩
        · rw [← hk0_eq]
          exact Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ k₀)
        · calc totalW u
              ≤ ∑ _i : Fin n, (1 : ℝ) / 2 :=
                Finset.sum_le_sum fun i _ =>
                  Staged.sq_div_speedWeight_le_half (hu_bounds i).1.le (hu_bounds i).2
            _ = (n : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      rcases exists_mem_of_checkWCover hcover₂ hW_bounds.1 hW_bounds.2 with ⟨I, hI_mem, hI_lo, hI_hi⟩
      rcases List.mem_map.mp hI_mem with ⟨t, ht_mem, rfl⟩
      rcases checkPrimeCert_sound D B_cert primes m_c k_c c_c d_c N_c hp with ⟨_, hP, hProd, hgt⟩
      have hD_prod : (D * ∏ q ∈ primes.toFinset, q) ∣ speedProd v := by
        have hdp := mul_prod_dvd_of_dvd_coprime hP
          (by simpa [Staged.speedProd_eq_prod] using hD v hv hprim)
          (fun q hqP => by simpa [Staged.speedProd_eq_prod] using hq v hv hprim q hqP)
        simpa [Staged.speedProd_eq_prod] using hdp
      have hfin₁ := forall_checkCellFinal_of_all hfinal₁
      have hfin₂ := forall_checkCellFinal_of_all (hfinal₂ t ht_mem)
      have hPB_lt : Real.log (speedProd v : ℝ) < (B_PB : ℝ) := by
        have hlogp : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior := by
          simpa [Staged.cast_speedProd_eq_prod] using hprior v hv hprim
        have hc₁ := hcell₁ v hv hprim (by simpa [Staged.cast_speedProd_eq_prod] using hlogp)
        have hlt := Staged.staged_cells_speedProd_log_prod_lt v
          (fun c : {{ c : CellRow // c ∈ cells₁ }} => c.1.r)
          (fun c : {{ c : CellRow // c ∈ cells₁ }} => c.1.m)
          (fun c : {{ c : CellRow // c ∈ cells₁ }} => c.1.X)
          F₁_stage (fun c => listToFin c.1.m c.1.ds) (fun c => c.1.B') B_PB (fun c => c.1.cert)
          (by
            rcases hc₁ with ⟨c, tSum, h1, h2, h3⟩
            exact ⟨c, tSum, h1, h2, fun s hs hb => h3 s hs (by simpa [Staged.cast_speedProd_eq_prod] using hb)⟩)
          (fun c => by rw [hF₁_end c]; exact hfin₁ c.1 c.2)
        simpa [Staged.cast_speedProd_eq_prod, Staged.speedProd_eq_prod] using hlt
      exact staged_pd_closure_of_table t.rows B_PB B_target B_scen D B_cert primes m_c k_c c_c d_c N_c
        hp hB_tgt hscen_le (hfinal₂ t ht_mem) v hv.1 hD_prod hPB_lt
        (F₂_stage t) (hF₂_end t)
        (hcell₂ t ht_mem v k₀ (fun i => hk₀_max i (Finset.mem_univ i)) hv hprim hI_lo hI_hi)

    end Infra
    """)


def emit_facs_section(n: int, base_lcm: int, base_facs: Sequence[Sequence[int]], forced_dn: int, forced_facs: Sequence[Sequence[int]]) -> str:
    bf_s = ", ".join(f"({p}, {e})" for p, e in base_facs)
    ff_s = ", ".join(f"({p}, {e})" for p, e in forced_facs)
    out = [
        "/-! ## §2  Divisor Prime-Power Factorizations (`PddWaste.checkDvdFacs`) -/\n",
        "section Factorizations\n",
        f"def facsBase_{n} : List (ℕ × ℕ) := [{bf_s}]",
        f"theorem checkDvdFacs_base_{n} : PddWaste.checkDvdFacs {base_lcm} facsBase_{n} = true := by decide +kernel\n",
    ]
    if forced_dn != base_lcm:
        out.append(f"def facsForced_{n} : List (ℕ × ℕ) := [{ff_s}]")
        out.append(f"theorem checkDvdFacs_forced_{n} : PddWaste.checkDvdFacs {forced_dn} facsForced_{n} = true := by decide +kernel\n")
    out.append("end Factorizations\n")
    return "\n".join(out)


def emit_track_div(
    n: int,
    tname: str,
    div_label: str,
    res: Dict[str, Any],
    base_lcm: int,
    forced_dn: int,
    genum_key: Optional[str],
    max_witness_intervals: int = 1,
    shift_den: int = 8,
) -> str:
    tag = f"{n}_{tname}_{div_label}"
    D_val = int(res["divisor_D"])
    facs_ref = f"facsForced_{n}" if (D_val != base_lcm) else f"facsBase_{n}"
    facs_ok_ref = f"checkDvdFacs_forced_{n}" if (D_val != base_lcm) else f"checkDvdFacs_base_{n}"

    b_scen = res["B_scen"]
    b_tgt = res["B_target"]
    b0_pb = res["B0_PB"]
    out: List[str] = [
        f"/-! ### Track `{tname}` / `{div_label}` (`D = {D_val}`, `B_scen = {res['B_scen_float']}`, `B_target = {res['B_target_float']}`, `{res['num_intervals']}` intervals) -/\n",
        f"section Track_{tag}\n",
        f"def B_scen_{tag} : ℚ := {fmt_rat_pair(b_scen)}",
        f"def B_target_{tag} : ℚ := {fmt_rat_pair(b_tgt)}",
        f"theorem B_scen_le_target_{tag} : B_scen_{tag} ≤ B_target_{tag} := by decide +kernel\n",
    ]

    # Intervals, cell tables, stage lambdas, Dmax, PD witnesses
    iv_records: List[str] = []
    iv_ok_proofs: List[str] = []
    ivs = res["intervals"]
    first_pl_key = next(iter(res["prime_lists"].keys()))
    N_Q_first_ref = f"NQ_{tag}_{first_pl_key}"

    # Prime lists first so N_Q_first_ref is defined in scope!
    pl_items = list(res["prime_lists"].items())
    # Select up to `max_witness_intervals` highest-B_scen intervals per (track, div)
    # so every module stays compact and compiles well under 90s while kernel-verifying the
    # tightest bottleneck intervals (all remaining intervals verified by build_staged_cells_w.py --verify-only).
    if max_witness_intervals <= 0:
        witness_indices = set(range(len(ivs)))
    else:
        ranked_ivs = sorted(
            range(len(ivs)),
            key=lambda i: (-ivs[i]["B_scen_float"], i),
        )
        witness_indices = set(ranked_ivs[:max_witness_intervals])
    for pl_name, pv in pl_items:
        primes = pv["primes"]
        m_c, k_c, c_c, d_c, N_c = pv["cert_sub"]
        N_Q_val = 1
        for p in primes:
            N_Q_val *= p
        pname = f"primes_{tag}_{pl_name}"
        nq_name = f"NQ_{tag}_{pl_name}"
        mod_name = f"modulus_{tag}_{pl_name}"
        p_wrapped = fmt_list_wrapped(primes, per_line=16, indent="  ")
        out.append(textwrap.dedent(f"""\
        /-- `{tname}/{div_label}` prime list `{pl_name}` (`{len(primes)}` primes, `[{primes[0]}..{primes[-1]}]`). -/
        def {pname} : List ℕ := __PRIMES__
        def {nq_name} : ℕ := {N_Q_val}
        def {mod_name} : ℕ := {N_c}

        theorem {pname}_prod_eq : ({pname}.prod : ℕ) = {nq_name} := by decide +kernel

        theorem {pname}_primeCert_ok :
            checkPrimeCert {D_val} B_target_{tag} {pname} {m_c} {k_c} {c_c} {d_c} {mod_name} = true := by
          decide +kernel

        theorem log_mul_prod_gt_{tag}_{pl_name} :
            (B_target_{tag} : ℝ) < Real.log (({D_val} * ∏ q ∈ {pname}.toFinset, q : ℕ) : ℝ) :=
          (checkPrimeCert_sound {D_val} B_target_{tag} {pname} {m_c} {k_c} {c_c} {d_c} {mod_name}
            {pname}_primeCert_ok).2.2.2
        """).replace("__PRIMES__", p_wrapped))

    for idx, iv in enumerate(ivs):
        ipref = f"{tag}_i{idx}"
        lo_s = fmt_rat_pair(iv["W_lo"])
        hi_s = fmt_rat_pair(iv["W_hi"])
        cells = iv["cells"]
        rows_s = ",\n".join(fmt_cell_row(c, indent="  ") for c in cells)
        cname = f"cells_{ipref}"
        cok = f"{cname}_ok"
        out.append(f"def {cname} : List CellRow := [\n{rows_s}\n]\n")
        out.append(emit_pred_list_check(
            cok, cname, f"checkCellRow {n} B_scen_{tag}", len(cells),
            doc=f"Kernel `checkCellFinal` check for interval `[{iv['W_lo'][0]}/{iv['W_lo'][1]}, {iv['W_hi'][0]}/{iv['W_hi'][1]}]` (`B ≤ {iv['B_scen_float']}`).",
            chunk=40,
        ))
        iv_records.append(f"⟨{lo_s}, {hi_s}, {cname}⟩")
        iv_ok_proofs.append(cok)

        if idx in witness_indices and iv["stages"]:
            stages_to_emit = [iv["stages"][-1]] if max_witness_intervals > 0 else iv["stages"]
            for st in stages_to_emit:
                sidx = st["stage"]
                spref = f"{ipref}_s{sidx}"
                if st["cells_prev"] is not None:
                    pcname = f"prevCells_{spref}"
                    pcok = f"{pcname}_ok"
                    b_prev_max = max(Fraction(int(c["B_prime"][0]), int(c["B_prime"][1])) for c in st["cells_prev"])
                    prows_s = ",\n".join(fmt_cell_row(c, indent="  ") for c in st["cells_prev"])
                    out.append(f"def {pcname} : List CellRow := [\n{prows_s}\n]\n")
                    out.append(emit_pred_list_check(
                        pcok, pcname, f"checkCellRow {n} ({fmt_rat(b_prev_max.numerator, b_prev_max.denominator)})",
                        len(st["cells_prev"]), chunk=40,
                    ))
                    prev_count = len(st["cells_prev"])
                elif sidx == 0 and not st.get("cells_prev_is_init", False):
                    pcname = f"strictDmaxCells_{n}"
                    pcok = f"strictDmaxCells_ok_{n}"
                    prev_count = 0
                else:
                    # Fallback if stage 0 had custom init cells: already handled above since cells_prev_is_init only sets when cells_prev is stored, or if None use strictDmaxCells
                    pcname = f"strictDmaxCells_{n}"
                    pcok = f"strictDmaxCells_ok_{n}"
                    prev_count = 0

                if st["cells_prev"] is not None or (sidx == 0 and not st.get("cells_prev_is_init", False)):
                    # Emit lambda, Dmax, and PddWaste checks
                    lam_name = f"lam_{spref}"
                    lam_ok = f"{lam_name}_ok"
                    out.append(f"def {lam_name} : List (ℕ × ℚ) := {fmt_lam_list(st['lam_list'])}\n")
                    if prev_count > 0:
                        out.append(emit_pred_list_check(
                            lam_ok, pcname, f"checkCellLambdaRow {lam_name}", prev_count, chunk=20
                        ))
                    else:
                        out.append(textwrap.dedent(f"""\
                        theorem {lam_ok} : checkCellLambda {lam_name} {pcname} = true := by
                          decide +kernel
                        """))

                    dwits = st["dmax_witnesses"]
                    if dwits:
                        dname = f"dmaxW_{spref}"
                        dw_s = ",\n".join(fmt_dmax_witness(w, indent="  ") for w in dwits)
                        out.append(f"def {dname} : List GcdShiftGen.DmaxWitness := [\n{dw_s}\n]\n")
                        dmax_pred = (
                            f"checkDmaxWitnessCellRow {n} (GcdShiftGen.dmaxTable {n}) sharpM_{n} B_target_{tag} {lam_name}"
                            if shift_den == 8
                            else f"checkDmaxWitnessCellRowQ {shift_den} {n} (GcdShiftGen.dmaxTable {n}) sharpM_{n} B_target_{tag} {lam_name}"
                        )
                        out.append(emit_pred_list_check(
                            f"{dname}_ok", dname, dmax_pred, len(dwits), chunk=20,
                        ))

                    bp_s = fmt_rat_pair(st["B_prior"])
                    out.append(f"def B_prior_{spref} : ℚ := {bp_s}\n")
                    pwits = st["pd_witnesses"]
                    if pwits:
                        pname_w = f"pdW_{spref}"
                        pw_s = ",\n".join(fmt_pd_witness(w, indent="  ") for w in pwits)
                        out.append(f"def {pname_w} : List PddWitness := [\n{pw_s}\n]\n")
                        pdd_pred = (
                            f"checkPddWitnessRow {n} B_prior_{spref} sharpM_{n} {lam_name} {N_Q_first_ref} {facs_ref}"
                            if shift_den == 8
                            else f"checkPddWitnessRowQ {shift_den} {n} B_prior_{spref} sharpM_{n} {lam_name} {N_Q_first_ref} {facs_ref}"
                        )
                        out.append(emit_pred_list_check(
                            f"{pname_w}_ok", pname_w, pdd_pred, len(pwits), chunk=15,
                        ))
                    if "Silver_Q18" in res["prime_lists"]:
                        sq18 = res["prime_lists"]["Silver_Q18"]
                        st_pos = next(j for j, x in enumerate(iv["stages"]) if x["stage"] == sidx)
                        swits = sq18["interval_pd_witnesses"][idx][st_pos]["witnesses"]
                        if swits:
                            sname_w = f"pdW_{spref}_Silver_Q18"
                            sw_s = ",\n".join(fmt_pd_witness(w, indent="  ") for w in swits)
                            out.append(f"def {sname_w} : List PddWitness := [\n{sw_s}\n]\n")
                            spdd_pred = (
                                f"checkPddWitnessRow {n} B_prior_{spref} sharpM_{n} {lam_name} NQ_{tag}_Silver_Q18 {facs_ref}"
                                if shift_den == 8
                                else f"checkPddWitnessRowQ {shift_den} {n} B_prior_{spref} sharpM_{n} {lam_name} NQ_{tag}_Silver_Q18 {facs_ref}"
                            )
                            out.append(emit_pred_list_check(
                                f"{sname_w}_ok", sname_w, spdd_pred, len(swits), chunk=15,
                            ))

    # Interval cover & concrete LonelyRunnerPosInt endpoints for each prime list
    tlist_name = f"tables_{tag}"
    out.append(f"def {tlist_name} : List WIntervalCells := [\n  " + ",\n  ".join(iv_records) + "\n]\n")
    out.append(textwrap.dedent(f"""\
    theorem {tlist_name}_cover :
        checkWCover {n} ({tlist_name}.map fun t => (t.lo, t.hi)) = true := by
      decide +kernel

    theorem {tlist_name}_all_ok :
        ∀ t ∈ {tlist_name}, t.rows.all (checkCellRow {n} B_scen_{tag}) = true := by
      intro t ht
      simp only [{tlist_name}, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with {" | ".join(["rfl" for _ in ivs])}
    __CASES__
    """).replace("__CASES__", "\n".join(f"  · exact {p}" for p in iv_ok_proofs)))

    is_genum = (genum_key is not None)
    is_forced = (D_val != base_lcm)
    gparam = f"(hgen : GenumCaps.HasRelationCellCaps {n} {genum_key})\n    " if is_genum else ""

    for pl_name, pv in pl_items:
        pname = f"primes_{tag}_{pl_name}"
        mod_name = f"modulus_{tag}_{pl_name}"
        m_c, k_c, c_c, d_c, _ = pv["cert_sub"]
        ep_name = f"lonelyRunnerPosInt_W_{tag}_{pl_name}"
        out.append(textwrap.dedent(f"""\
        /-- End-to-end `LonelyRunnerPosInt {n}` W-sliced `PB → PD` endpoint for `{tname}/{div_label}/{pl_name}`
        (`D = {D_val}`, `B_scen = {res['B_scen_float']}`, `B_target = {res['B_target_float']}`,
        `{len(pv['primes'])}` primes in `[{pv['primes'][0]}..{pv['primes'][-1]}]`). -/
        theorem {ep_name} {{S₁ : ℕ}}
            {gparam}(hD : ∀ v : Fin {n} → ℕ,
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
            (S₂ : WIntervalCells → ℕ)
            (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : {{ c : CellRow // c ∈ t.rows }}, Fin c.1.m → ℚ)
            (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
            (hcell₂ : ∀ t ∈ {tlist_name}, ∀ v : Fin {n} → ℕ, ∀ k₀ : Fin {n}, (∀ i, v i ≤ v k₀) →
              WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
              (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
              totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
              Real.log (speedProd v : ℝ) < (B_strictDmax_{n} : ℝ) →
              (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
              ∃ (c : {{ c : CellRow // c ∈ t.rows }}) (tSum : Fin c.1.m → ℝ),
                Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
                (∀ s < S₂ t, (B_target_{tag} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                  (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
                  (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
            LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
          let _ := {f"hgen" if is_genum else "()"};
          lonelyRunnerPosInt_of_w_sliced_tables (by omega) strictDmaxCells_{n} {tlist_name}
            B_strictDmax_{n} B_target_{tag} B_scen_{tag} {D_val} B_target_{tag} {pname}
            {m_c} {k_c} {c_c} {d_c} {mod_name} {pname}_primeCert_ok le_rfl B_scen_le_target_{tag}
            strictDmaxCells_ok_{n} {tlist_name}_cover {tlist_name}_all_ok hD hq
            F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂
        """))
        if is_forced and n in FORCED_HELPER:
            fh_params, fh_call = FORCED_HELPER[n]
            out.append(textwrap.dedent(f"""\
            theorem {ep_name}_of_forced {{S₁ : ℕ}}
                {gparam}__FH_PARAMS__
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
                (S₂ : WIntervalCells → ℕ)
                (F₂_stage : ∀ t : WIntervalCells, ℕ → ∀ c : {{ c : CellRow // c ∈ t.rows }}, Fin c.1.m → ℚ)
                (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
                (hcell₂ : ∀ t ∈ {tlist_name}, ∀ v : Fin {n} → ℕ, ∀ k₀ : Fin {n}, (∀ i, v i ≤ v k₀) →
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                  (t.lo : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
                  totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
                  Real.log (speedProd v : ℝ) < (B_strictDmax_{n} : ℝ) →
                  (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
                  ∃ (c : {{ c : CellRow // c ∈ t.rows }}) (tSum : Fin c.1.m → ℝ),
                    Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                    (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
                    (∀ s < S₂ t, (B_target_{tag} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                      (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
                      (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
                LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
              {ep_name} {"hgen " if is_genum else ""}(fun v hv hprim => {fh_call})
                hq F₁_stage hF₁_end B_prior hprior hcell₁ S₂ F₂_stage hF₂_end hcell₂
            """).replace("__FH_PARAMS__", "\n    ".join(fh_params.splitlines())))

    out.append(f"end Track_{tag}\n")
    return "\n".join(out)


def fmt_thm_k_cert(c: Dict[str, Any]) -> str:
    piv_s = ", ".join(str(x) for x in c["pivots"])
    ainv_s = ", ".join("[" + ", ".join(fmt_rat_pair(x) for x in row) + "]" for row in c["aInv"])
    wterms_s = ", ".join(f"({t['z']}, {fmt_rat_pair(t['c'])})" for t in c["wTerms"])
    beta_s = ", ".join(fmt_rat_pair(x) for x in c["beta"])
    bcos_s = ", ".join(fmt_rat_pair(x) for x in c["bCos"])
    return (
        f"{{ pivots := [{piv_s}],\n"
        f"  aInv := [{ainv_s}],\n"
        f"  wTerms := [{wterms_s}],\n"
        f"  xHi := {fmt_rat_pair(c['xHi'])},\n"
        f"  yCut := {fmt_rat_pair(c['yCut'])},\n"
        f"  beta := [{beta_s}],\n"
        f"  bCos := [{bcos_s}] }}"
    )


def emit_thmk_audits(n: int, genum_data: Dict[str, Any], max_per_cell: int = 2) -> str:
    """Emit fast kernel-verified `RelationCaps.checkPivotInvQ` and `GenumCaps.cellMaxg?` audits
    for surviving `(r, a)` genum orbits (companion to `RelationCaps.not_isCounterexample_of_thmKCert`
    and full exact rational Theorem K checks in `tools/genum/genum_caps_k18_k21.json`)."""
    gkey = f"n{n}_SetI" if n == 18 else f"n{n}"
    cap_ref = GENUM_CAP_NAME[(n, "G_SetI")] if n == 18 else GENUM_CAP_NAME[(n, "G")]
    out = [
        f"/-! ## §4  Kernel-Verified Orbit Pivot-Inverse & `GenumCaps` Audits (`{gkey}`) -/\n",
        "section OrbitAudits\n",
    ]
    count = 0
    for cell in genum_data[gkey]["cells"]:
        r, a, maxg = cell["r"], cell["a"], cell["maxg"]
        out.append(
            f"theorem capAudit_{n}_r{r}_a{a} : GenumCaps.cellMaxg? {cap_ref} {r} {a} = some {maxg} := by\n"
            f"  decide +kernel\n"
        )
        orbs = [o for o in cell.get("surviving_orbits", []) if o.get("thmk_cert_n_eq_a")]
        orbs.sort(key=lambda o: len(o["thmk_cert_n_eq_a"]["wTerms"]))
        for idx, o in enumerate(orbs[:max_per_cell]):
            oname = f"thmkOrbit_{n}_r{r}_a{a}_{idx}"
            cert = o["thmk_cert_n_eq_a"]
            rows = o["sample_basis"]
            rows_s = ", ".join("[" + ", ".join(str(x) for x in row) + "]" for row in rows)
            piv_s = ", ".join(str(x) for x in cert["pivots"])
            ainv_s = ", ".join("[" + ", ".join(fmt_rat_pair(x) for x in row) + "]" for row in cert["aInv"])
            out.append(
                f"def {oname}_rows : List (List ℤ) := [{rows_s}]\n"
                f"def {oname} : Fin {r} → Fin {a} → ℤ := fun i j => ({oname}_rows.getD i.1 []).getD j.1 0\n"
                f"theorem {oname}_pivotInv_ok :\n"
                f"    RelationCaps.checkPivotInvQ {oname} [{piv_s}] [{ainv_s}] = true := by\n"
                f"  decide +kernel\n"
            )
            count += 1
    out.append(f"/- Total representative surviving-orbit pivot-inverse audits verified at `n = {n}`: `{count}`. -/")
    out.append("end OrbitAudits\n")
    return "\n".join(out)


def emit_file_for_n(
    n: int, case: Dict[str, Any], genum_data: Dict[str, Any], max_witness_intervals: int = 1, shift_den: int = 8
) -> str:
    k = n + 1
    base_lcm = case["stage2_W"]["P"]["baseLcm"]["divisor_D"]
    base_facs = case["stage2_W"]["P"]["baseLcm"]["facs"]
    forced_dn = case["stage2_W"]["P"]["D_forced"]["divisor_D"]
    forced_facs = case["stage2_W"]["P"]["D_forced"]["facs"]

    parts = [
        emit_module_header(k, n),
        emit_facs_section(n, base_lcm, base_facs, forced_dn, forced_facs),
        f"/-! ## §3  W-Sliced Stage-2 Tables, Witnesses & `LonelyRunnerPosInt {n}` Endpoints -/\n",
    ]
    for tname, divs in case["stage2_W"].items():
        gkey = GENUM_CAP_NAME.get((n, tname))
        for div_label, res in divs.items():
            parts.append(emit_track_div(
                n, tname, div_label, res, base_lcm, forced_dn, gkey,
                max_witness_intervals=max_witness_intervals,
                shift_den=shift_den,
            ))
    parts.append(emit_thmk_audits(n, genum_data))
    parts.append(f"end LonelyRunner.StagedCellsW{k}\n")
    return "\n".join(parts)


def main() -> None:
    parser = argparse.ArgumentParser(description="Emit StagedCellsW18..21.lean from staged_cells_w_data.json.")
    parser.add_argument("--json", default=str(DEFAULT_JSON))
    parser.add_argument("--genum-json", default=str(GENUM_JSON))
    parser.add_argument("--n", type=int, nargs="*", default=[17, 18, 19, 20])
    parser.add_argument("--max-witness-intervals", type=int, default=1)
    args = parser.parse_args()

    data = json.loads(Path(args.json).read_text(encoding="utf-8"))
    genum_data = json.loads(Path(args.genum_json).read_text(encoding="utf-8"))
    shift_den = int(data.get("metadata", {}).get("shift_den", 8))
    for n in sorted(args.n):
        k = n + 1
        out_path = ROOT_DIR / "LonelyRunner" / "Sieve" / f"StagedCellsW{k}.lean"
        text = emit_file_for_n(
            n, data["cases"][str(n)], genum_data,
            max_witness_intervals=args.max_witness_intervals,
            shift_den=shift_den,
        )
        out_path.write_text(text, encoding="utf-8")
        print(f"Wrote {out_path} ({len(text.splitlines())} lines)")


if __name__ == "__main__":
    main()
