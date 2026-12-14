#!/usr/bin/env python3
"""Deterministic emitter for the pure-kernel `SpecConeV5` Lean shards (`n = 17, 18, 19, 20`).

Regenerates `LonelyRunner/Sieve/SpecConeV5Shards/HiRank.lean`, which holds the high-rank
(`r = 12, 13`) `scCapHi_{n}` tables proven by `checkCapRowRangeConeUltra` (one `decide +kernel`
line per `(n, r)`).

Cap values come from `gen_sc_scp_caps.find_scp_cap(n, r, a)`, the same source used by
`scripts/probe_n1b_caps_speccone_v5.py` (`run_stacked_l4_evaluation`). The Riesz
`dNum / dDen` lower bounds are the ones used by `SpecConeSound.rieszDelta_{n}_ge`.

Usage:
    python3 scripts/emit_spec_cone_v5.py            # rewrite HiRank.lean in place
    python3 scripts/emit_spec_cone_v5.py --check    # exit 1 if HiRank.lean is out of date
    python3 scripts/emit_spec_cone_v5.py --stdout   # print to stdout only

Pure Python 3.9+, no network, no Lean invocation, no fleet access.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import pickle
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

HIRANK_PATH = REPO_ROOT / "LonelyRunner" / "Sieve" / "SpecConeV5Shards" / "HiRank.lean"

NS = (17, 18, 19, 20)
HI_RANKS = (12, 13)

# `(dNum, dDen)` Riesz lower bounds matching `rieszDelta_{n}_ge` in `SpecConeSound`.
RIESZ_DNUM_DDEN: Dict[int, Tuple[int, int]] = {
    17: (7581, 1000),
    18: (8956, 1000),
    19: (10431, 1000),
    20: (12008, 1000),
}

RIESZ_NAME: Dict[int, str] = {
    17: "rieszDelta_seventeen_ge",
    18: "rieszDelta_eighteen_ge",
    19: "rieszDelta_nineteen_ge",
    20: "rieszDelta_twenty_ge",
}

RIESZ_LE_NAME: Dict[int, str] = {
    17: "rieszDelta_seventeen_le",
    18: "rieszDelta_eighteen_le",
    19: "rieszDelta_nineteen_le",
    20: "rieszDelta_twenty_le",
}


def _ab_tail21(n_odd: int, dn: int, dd: int, mfn: Any) -> int:
    def me(w: int) -> int:
        return int(mfn(w) if w <= n_odd else mfn(n_odd))
    return (
        me(9) * (3 * dn + 25 * dd) * (1 << 10)
        + me(11) * (3 * dn + 31 * dd) * (1 << 8)
        + me(13) * (3 * dn + 37 * dd) * (1 << 6)
        + me(15) * (3 * dn + 43 * dd) * (1 << 4)
        + me(17) * (3 * dn + 49 * dd) * (1 << 2)
        + me(19) * (3 * dn + 55 * dd)
        + me(21) * (dn + 21 * dd)
    )


def _mk_tail21(n_odd: int, mfn: Any) -> int:
    def me(w: int) -> int:
        return int(mfn(w) if w <= n_odd else mfn(n_odd))
    return (
        me(9) * 3 * (1 << 10)
        + me(11) * 3 * (1 << 8)
        + me(13) * 3 * (1 << 6)
        + me(15) * 3 * (1 << 4)
        + me(17) * 3 * (1 << 2)
        + me(19) * 3
        + me(21)
    )


SLOW_G4_PREFIXES = {(3, 5, 5, 5), (3, 3, 5, 7), (3, 3, 7, 7)}


def _solve_r67_cell_worker(args: Tuple[int, int, int, int]) -> Dict[str, Any]:
    import emit_spec_cone_caps as esc
    import emit_spec_cone_v2 as ev2
    import probe_speccone_v2 as p2
    import probe_n1b_caps_speccone_v5 as v5

    n, r, a, T = args
    dn, dd = RIESZ_DNUM_DDEN[n]
    n_odd = a if a % 2 == 1 else a - 1
    rhs = dn * (1 << n_odd)
    ws_odd = list(range(3, n_odd + 1, 2))
    v3_certs: List[Dict[str, Any]] = []
    hints: List[Tuple[List[int], int]] = []
    g5_anchors: List[Tuple[int, ...]] = []
    fails: List[Tuple[List[int], str]] = []

    for p, s in p2.gen_profiles(r, a):
        if p <= T:
            continue
        if a % 2 == 1 and r >= 2 and s[r - 2] == a:
            continue
        cu = p2.cum_k_bounds_core(a, s)
        if p2.abel_sum(n_odd, dn, dd, cu) <= rhs or p2.check_seq_rr(n, a, s, T):
            continue
        if 4 * T < p:
            fails.append((list(s), "4T<p"))
            continue
        ls = [0] + [esc.eig_l_int(j, p, T) for j in range(1, r + 1)]
        md0: List[int] = []
        for idx, w in enumerate(ws_odd):
            jw = sum(1 for x in s if x <= w)
            md0.append(
                0 if jw == 0 else (cu[idx] if ls[jw] == 0 else min(cu[idx], esc.count_odd_spec_cone(s[:jw], ls[jw], w, T, p)))
            )
        cur_sum = p2.abel_sum(n_odd, dn, dd, md0)
        if cur_sum <= rhs:
            continue

        # 1. Try V3 F2-coset spectral cone cert first
        excess = cur_sum - rhs
        cands = []
        for idx, w in enumerate(ws_odd):
            jw = sum(1 for x in s if x <= w)
            if jw == 0 or ls[jw] == 0:
                continue
            v3 = min(cu[idx], p2.count_odd_mode(s[:jw], ls[jw], w, T, p, "V3", cap_limit=cu[idx]))
            if v3 < md0[idx]:
                coeff = ev2.abel_weight_coeff(n_odd, dn, dd, w)
                cands.append((idx, w, jw, v3, (md0[idx] - v3) * coeff))
        cands.sort(key=lambda x: -x[4])
        chosen_w: List[Dict[str, Any]] = []
        rem_excess = excess
        for idx, w, jw, v3_cap, _ in cands:
            coeff = ev2.abel_weight_coeff(n_odd, dn, dd, w)
            need_drop = (rem_excess + coeff - 1) // coeff
            target_cap = max(v3_cap, md0[idx] - need_drop)
            cert = ev2.synthesize_v3_cert(s[:jw], ls[jw], w, T, p, target_cap)
            if cert is None and target_cap > v3_cap:
                cert = ev2.synthesize_v3_cert(s[:jw], ls[jw], w, T, p, v3_cap)
                target_cap = v3_cap
            if cert is None:
                continue
            actual_drop = md0[idx] - target_cap
            chosen_w.append({"w": w, "cap": target_cap, "cert": cert})
            rem_excess -= actual_drop * coeff
            if rem_excess <= 0:
                break
        if rem_excess <= 0:
            v3_certs.append({"s": list(s), "wCerts": chosen_w})
            continue

        # 2. Try fast extraCertV5 tags (1=g3_false, 4=fast g4, 0=cached g5Anchor)
        if v5.check_gram3_v5(n, a, s, T, p):
            hints.append((list(s), 1))
            continue
        if len(s) >= 4 and tuple(s[:4]) not in SLOW_G4_PREFIXES and v5.check_gram4_v5(n, a, s, T, p):
            hints.append((list(s), 4))
            continue
        ok5, _ = v5.check_gram5_sym_v5(n, a, s, T, p)
        if ok5 and len(s) >= 5 and s[4] <= 7 and (len(s) == 5 or s[5] > 7):
            p_tail = 1
            for x in s[5:]:
                p_tail *= x
            det_min = (T + 1) // p_tail
            # Skip stuck Anchor_19_2/3 ((3,3,7,7,7) with detMin < 1826 on n=19)
            if not (n == 19 and tuple(s[:5]) == (3, 3, 7, 7, 7) and det_min < 1826):
                cu_map = {w: cu[i] for i, w in enumerate(ws_odd)}
                mfn = lambda w: cu_map.get(w, cu[-1])
                anc = (
                    s[0], s[1], s[2], s[3], s[4], det_min,
                    mfn(3), mfn(5), mfn(7),
                    _ab_tail21(n_odd, dn, dd, mfn),
                    _mk_tail21(n_odd, mfn),
                )
                g5_anchors.append(anc)
                hints.append((list(s), 0))
                continue
        fails.append((list(s), "UNCOVERED"))

    return {
        "n": n, "r": r, "a": a, "T": T,
        "v3_certs": v3_certs,
        "hints": hints,
        "g5_anchors": g5_anchors,
        "fails": fails,
    }


def _dedup_anchors(anchors: List[Tuple[int, ...]]) -> List[Tuple[int, ...]]:
    """Keep unique G5Anchor tuples (componentwise dominated anchors pruned)."""
    uniq = sorted(set(anchors))
    kept: List[Tuple[int, ...]] = []
    for a in uniq:
        # Check if dominated by an already kept anchor with same d0..d4:
        # A dominates B if A.detMin <= B.detMin and A.b3 >= B.b3, ..., A.mkTail >= B.mkTail
        dom = False
        for k in kept:
            if k[:5] == a[:5] and k[5] <= a[5] and all(k[i] >= a[i] for i in range(6, 11)):
                dom = True
                break
        if not dom:
            kept.append(a)
    return kept


def emit_gfast_r67(results: List[Dict[str, Any]], shards_dir: Path) -> List[Path]:
    """Emit O(1) `g_fast` pre-verified `SpecConeV5` cells + 16-way literal-`s` `G4Shard_00..15.lean`
    + `G3Shards.lean` + updated `Anchors_19.lean`, leaving all cached `Anchor_*.olean` untouched!"""
    import emit_spec_cone_v2 as ev2

    written: List[Path] = []

    def _write_if_changed(p: Path, txt: str) -> None:
        if not p.exists() or p.read_text(encoding="utf-8") != txt:
            p.write_text(txt, encoding="utf-8")

    hdr_common = [
        "@[expose] public section",
        "",
        "namespace LonelyRunner.RelationCapsSpecConeV5",
        "",
        "open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone",
        "open LonelyRunner.RelationCapsSpecConeV2 LonelyRunner.RelationCapsSpecConeV3",
        "open LonelyRunner.SpecConeSound",
        "",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "set_option Elab.async false",
        "",
    ]

    # 1. Update ONLY Anchors_19.lean to import the 3 already-cached Anchor_19_{0,1,4}
    agg19 = [
        "module",
        "",
        "public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_19_0",
        "public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_19_1",
        "public import LonelyRunner.Sieve.SpecConeV5Shards.Anchor_19_4",
        "",
        *hdr_common,
        "def anchorsV5_19 : List G5Anchor := [anchorV5_19_0, anchorV5_19_1, anchorV5_19_4]",
        "theorem anchorsV5_19_ok : ∀ g ∈ anchorsV5_19, g.ok 10431 1000 = true := by",
        "  intro g hg; simp only [anchorsV5_19, List.mem_cons, List.not_mem_nil, or_false] at hg",
        "  rcases hg with rfl | rfl | rfl",
        "  · exact anchorV5_19_0_ok",
        "  · exact anchorV5_19_1_ok",
        "  · exact anchorV5_19_4_ok",
        "",
        "end LonelyRunner.RelationCapsSpecConeV5",
        "",
    ]
    p_a19 = shards_dir / "Anchors_19.lean"
    _write_if_changed(p_a19, "\n".join(agg19))
    written.append(p_a19)

    # 2. Deduplicate all G3 (tag 1) and fast G4 (tag 4) obligations across all cells
    g3_map: Dict[Tuple[int, int, int, Tuple[int, ...]], str] = {}
    g4_map: Dict[Tuple[int, int, int, Tuple[int, ...]], str] = {}
    g3_list: List[Tuple[int, int, int, Tuple[int, ...], str]] = []
    g4_list: List[Tuple[int, int, int, Tuple[int, ...], str]] = []
    for cr in results:
        n, a, T = cr["n"], cr["a"], cr["T"]
        for s, tg in cr["hints"]:
            key = (n, a, T, tuple(s))
            if tg == 1 and key not in g3_map:
                nm = f"g3v5_{len(g3_list)}_ok"
                g3_map[key] = nm
                g3_list.append((n, a, T, tuple(s), nm))
            elif tg == 4 and key not in g4_map:
                nm = f"g4v5_{len(g4_list)}_ok"
                g4_map[key] = nm
                g4_list.append((n, a, T, tuple(s), nm))

    # 3. Emit G3Shards.lean
    g3_lines = ["module", "", "public import LonelyRunner.Sieve.SpecConeV5Shards.Gram4", "", *hdr_common]
    for n, a, T, st, nm in g3_list:
        dn, dd = RIESZ_DNUM_DDEN[n]
        s_str = "[" + ", ".join(str(x) for x in st) + "]"
        g3_lines.append(f"theorem {nm} : exactGram3_v5 {a} {T} {dn} {dd} {s_str} true = true := by decide +kernel")
    g3_lines += ["", "end LonelyRunner.RelationCapsSpecConeV5", ""]
    p_g3 = shards_dir / "G3Shards.lean"
    _write_if_changed(p_g3, "\n".join(g3_lines))
    written.append(p_g3)

    # 4. Emit up to 16 balanced G4Shard_{00..15}.lean files (round-robin by leading 4-tuple for balance)
    g4_sorted = sorted(g4_list, key=lambda x: (x[3][:4], x[0], x[1], x[2], x[3]))
    n_g4_shards = min(16, max(1, len(g4_sorted)))
    g4_buckets: List[List[Tuple[int, int, int, Tuple[int, ...], str]]] = [[] for _ in range(n_g4_shards)]
    for idx, item in enumerate(g4_sorted):
        g4_buckets[idx % n_g4_shards].append(item)
    g4_shard_mods: List[str] = []
    for sidx, bucket in enumerate(g4_buckets):
        mod_name = f"G4Shard_{sidx:02d}"
        g4_shard_mods.append(mod_name)
        lines = ["module", "", "public import LonelyRunner.Sieve.SpecConeV5Shards.Gram4", "", *hdr_common]
        for n, a, T, st, nm in bucket:
            dn, dd = RIESZ_DNUM_DDEN[n]
            s_str = "[" + ", ".join(str(x) for x in st) + "]"
            lines.append(f"theorem {nm} : exactGram4_v5 {a} {T} {dn} {dd} {s_str} = true := by decide +kernel")
        lines += ["", "end LonelyRunner.RelationCapsSpecConeV5", ""]
        p_sh = shards_dir / f"{mod_name}.lean"
        _write_if_changed(p_sh, "\n".join(lines))
        written.append(p_sh)
    # Remove any leftover higher-numbered G4Shard files
    for old_sidx in range(n_g4_shards, 16):
        old_p = shards_dir / f"G4Shard_{old_sidx:02d}.lean"
        if old_p.exists():
            old_p.unlink()

    # 5. Emit thin fast Cells{17,18,19,20}.lean using O(1) g_fast lookup!
    for n in NS:
        dn, dd = RIESZ_DNUM_DDEN[n]
        cell_results = [x for x in results if x["n"] == n]
        # Only import G4Shards actually referenced by this n
        used_g4_names = {
            g4_map[(n, cr["a"], cr["T"], tuple(s))]
            for cr in cell_results
            for s, tg in cr["hints"]
            if tg == 4
        }
        needed_g4_mods = [
            f"G4Shard_{sidx:02d}"
            for sidx, bucket in enumerate(g4_buckets)
            if any(it[4] in used_g4_names for it in bucket)
        ]
        lines: List[str] = [
            "module",
            "",
            f"public import LonelyRunner.Sieve.SpecConeV5Shards.Anchors_{n}",
            "public import LonelyRunner.Sieve.SpecConeV5Shards.G3Shards",
            *[f"public import LonelyRunner.Sieve.SpecConeV5Shards.{m}" for m in needed_g4_mods],
            "",
            *hdr_common,
            f"/-! # Pure-Kernel `SpecConeV5` `r = 6, 7` Cell Certificates (`n = {n}`, `k = {n + 1}`) -/",
            "",
        ]
        for cr in cell_results:
            r, a, T = cr["r"], cr["a"], cr["T"]
            if cr["v3_certs"]:
                v3_entries = []
                for entry in cr["v3_certs"]:
                    s_str = "[" + ", ".join(str(x) for x in entry["s"]) + "]"
                    w_parts = []
                    for wc in entry["wCerts"]:
                        sl_str = "[" + ", ".join(ev2.format_slice_cert(sl) for sl in wc["cert"]["slices"]) + "]"
                        w_parts.append(f"({wc['w']}, {wc['cap']}, {sl_str})")
                    v3_entries.append(f"  ({s_str}, .branchA [" + ", ".join(w_parts) + "])")
                lines.append(f"def certsV5_{n}_{r}_{a} : ProfileV3CertsExt := [")
                lines.append(",\n".join(v3_entries))
                lines.append("]")
            else:
                lines.append(f"def certsV5_{n}_{r}_{a} : ProfileV3CertsExt := []")
            v_entries = ", ".join("[" + ", ".join(str(x) for x in s) + "]" for s, _ in cr["hints"])
            lines.append(f"def verifV5_{n}_{r}_{a} : List (List ℕ) := [{v_entries}]")
            lines.append(
                f"theorem scCapV5_{n}_{r}_{a}_ok : checkProfileSCConeV5Ultra {r} {a} {T} {dn} {dd} "
                f"certsV5_{n}_{r}_{a} (fun s => verifV5_{n}_{r}_{a}.any (· == s)) = true := by decide +kernel"
            )
            lines.append(
                f"private lemma gRefV5_{n}_{r}_{a} : ∀ s : List ℕ, verifV5_{n}_{r}_{a}.any (· == s) = true → "
                f"s.prod ≤ 4 * {T} ∧ ProfileRefuted {a} {T} {dn} {dd} s := by"
            )
            if not cr["hints"]:
                lines.append(f"  intro s hs; simp [verifV5_{n}_{r}_{a}] at hs")
            else:
                lines.append("  intro s hs")
                lines.append(
                    f"  simp only [verifV5_{n}_{r}_{a}, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hs"
                )
                lines.append("  rcases hs with ⟨k, hk, rfl⟩")
                if len(cr["hints"]) == 1:
                    lines.append("  subst hk")
                else:
                    pat = " | ".join(["rfl"] * len(cr["hints"]))
                    lines.append(f"  rcases hk with {pat}")
                for s, tg in cr["hints"]:
                    pfx = "  " if len(cr["hints"]) == 1 else "  · "
                    if tg == 0:
                        lines.append(
                            f"{pfx}exact g5Any_refuted (by omega) anchorsV5_{n}_ok (by decide +kernel)"
                        )
                    elif tg == 1:
                        nm = g3_map[(n, a, T, tuple(s))]
                        lines.append(f"{pfx}exact gram3_refuted (by omega) {nm}")
                    elif tg == 4:
                        nm = g4_map[(n, a, T, tuple(s))]
                        lines.append(f"{pfx}exact gram4_refuted (by omega) {nm}")
                    else:
                        raise ValueError(f"Unsupported tag {tg}")
            lines.append("")

        lines.append(f"def scCapV5_{n}_r67 (r a : ℕ) : ℕ :=")
        lines.append("  match r, a with")
        for cr in cell_results:
            lines.append(f"  | {cr['r']}, {cr['a']} => {cr['T']}")
        lines.append("  | r, a => (a - 1 + a % 2) ^ r")
        lines.append("")

        lines += [
            f"private lemma rankR_det_hadamard_v5_{n} {{a r : ℕ}} (_hra : r + 1 ≤ a)",
            "    {v : Fin a → ℕ} {h : Fin r → Fin a → ℤ}",
            "    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))",
            "    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k))) :",
            "    ∃ (b : Fin r → Fin a → ℤ),",
            "      LinearIndependent ℝ (fun k => vecR (b k)) ∧",
            "      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧",
            "      Submodule.span ℝ (Set.range fun k => vecR (b k)) = Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧",
            "      (gramMat (fun k => vecR (b k))).det ≤ (((a - 1 + a % 2) ^ r : ℕ) : ℝ) := by",
            "  refine ⟨h, linearIndependent_real_of_rat hh_li, fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2, rfl, ?_⟩",
            "  have hle : ∀ k : Fin r, normSq (vecR (h k)) ≤ ((a - 1 + a % 2 : ℕ) : ℝ) := fun k => by",
            "    have hk := hh_O k",
            "    rw [normSq_vecR_eq_intNormSq, intNormSq_eq_l1Weight_of_ternary (mem_ternaryRels.mp (Finset.mem_filter.mp hk).1).1]",
            "    have hcard : l1Weight (h k) ≤ a := by",
            "      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hk).1).1)]",
            "      exact le_trans (Finset.card_le_univ _) (by simp)",
            "    have hodd := (Finset.mem_filter.mp hk).2",
            "    have hle_odd : l1Weight (h k) ≤ a - 1 + a % 2 := by",
            "      obtain ⟨m, hm⟩ := hodd; omega",
            "    exact_mod_cast hle_odd",
            "  have hdet := gramMat_det_le_prod_normSq (fun k => vecR (h k))",
            "  have hprod : ∏ k : Fin r, normSq (vecR (h k)) ≤ ((a - 1 + a % 2 : ℕ) : ℝ) ^ r := by",
            "    calc ∏ k : Fin r, normSq (vecR (h k)) ≤ ∏ _k : Fin r, ((a - 1 + a % 2 : ℕ) : ℝ) :=",
            "          prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hle k)",
            "      _ = ((a - 1 + a % 2 : ℕ) : ℝ) ^ r := by simp",
            "  exact_mod_cast le_trans hdet hprod",
            "",
            f"theorem scCapV5_{n}_r67_sound_range : HasCapSoundRange {n} 6 7 scCapV5_{n}_r67 := by",
            f"  have hδ_lo : ({dn} : ℝ) / ({dd} : ℝ) ≤ rieszDelta {n} := by",
            f"    have h := {RIESZ_NAME[n]}; push_cast at h; exact h",
            f"  have hδ_hi : rieszDelta {n} ≤ (({dn + 2} : ℕ) : ℝ) / ({dd} : ℝ) := by",
            f"    have h := {RIESZ_LE_NAME[n]}; push_cast at h; exact h",
            f"  refine hasCapSoundRange_of_rankR_det (by omega) (by omega) (le_trans (by positivity) hδ_lo) scCapV5_{n}_r67 ?_",
            "  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full",
            "  have hrc : r = 6 ∨ r = 7 := by omega",
            "  rcases hrc with rfl | rfl",
        ]
        for r_val in (6, 7):
            r_cells = [cr for cr in cell_results if cr["r"] == r_val]
            lines.append("  ·")
            for cr in r_cells:
                a_val = cr["a"]
                lines.append(f"    by_cases ha{a_val} : a = {a_val}")
                lines.append(f"    · subst ha{a_val}")
                lines.append(
                    f"      exact rankR_profile_det_le_of_checkConeV5 (by omega) hra (by omega) (by omega) "
                    f"(checkProfileSCConeV5_of_ultra scCapV5_{n}_{r_val}_{a_val}_ok) "
                    f"gRefV5_{n}_{r_val}_{a_val} "
                    f"hδ_lo hδ_hi hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full"
                )
            lines.append(f"    have hfb : scCapV5_{n}_r67 {r_val} a = (a - 1 + a % 2) ^ {r_val} := by")
            if not r_cells:
                lines.append(f"      unfold scCapV5_{n}_r67; split <;> first | rfl | omega")
            else:
                lines.append(f"      unfold scCapV5_{n}_r67; split <;> first | rfl | omega")
            lines.append(f"    rw [hfb]; exact rankR_det_hadamard_v5_{n} hra hh_O hh_li")

        lines += ["", "end LonelyRunner.RelationCapsSpecConeV5", ""]
        p_cells = shards_dir / f"Cells{n}.lean"
        _write_if_changed(p_cells, "\n".join(lines))
        written.append(p_cells)

    print(
        f"[gfast] emitted G3Shards ({len(g3_list)} G3), {n_g4_shards} G4Shards ({len(g4_list)} unique fast G4), "
        f"Anchors_19 (3 cached), and Cells17..20 ({len(results)} cells)",
        flush=True,
    )
    return written


def compute_hi_caps() -> Dict[int, Dict[int, List[Tuple[int, int]]]]:
    """Return `{n: {r: [(a, cap), ...]}}` for `r in {12, 13}`, `a in [r + 1, n]`."""
    import gen_sc_scp_caps as gsc  # noqa: E402  (local import keeps `py_compile` dependency-free)

    out: Dict[int, Dict[int, List[Tuple[int, int]]]] = {}
    for n in NS:
        out[n] = {}
        for r in HI_RANKS:
            row: List[Tuple[int, int]] = []
            for a in range(r + 1, n + 1):
                val = gsc.find_scp_cap(n, r, a)
                cap = val[0] if isinstance(val, tuple) else val
                row.append((a, int(cap)))
            out[n][r] = row
    return out


def _fmt_row(row: List[Tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({a}, {c})" for a, c in row) + "]"


def render_hirank(caps: Dict[int, Dict[int, List[Tuple[int, int]]]]) -> str:
    lines: List[str] = []
    lines += [
        "module",
        "",
        "public import LonelyRunner.Sieve.SpecConeSound",
        "",
        "@[expose] public section",
        "",
        "/-!",
        "# High-Rank (`r = 12, 13`) Pure-Kernel `SC` Gram-Determinant Caps (`n = 17..20`)",
        "",
        "Verifies the `r = 12, 13` pure-kernel `scCap` rows for `n ∈ {17, 18, 19, 20}` using",
        "`RelationCapsSpecCone.checkCapRowRangeConeUltra` (`decide +kernel`) and wraps them into",
        "`SpecConeSound.HasCapSoundRange n 12 13` (`[propext, Classical.choice, Quot.sound]`).",
        "-/",
        "",
        "namespace LonelyRunner.RelationCapsSpecConeV5",
        "",
        "open LonelyRunner LonelyRunner.RelationCaps LonelyRunner.RelationCapsSpecCone LonelyRunner.SpecConeSound",
        "",
    ]
    for n in NS:
        lines += [
            f"/-- High-rank (`r = 12, 13`) pure-kernel `SC` cap table for `n = {n}` (`k = {n + 1}`). -/",
            f"def scCapHi_{n} (r a : ℕ) : ℕ :=",
            "  match r with",
        ]
        for r in HI_RANKS:
            lines.append(f"  | {r} => lookupCap a {_fmt_row(caps[n][r])}")
        lines += ["  | _ => 0", ""]
    for n in NS:
        dn, dd = RIESZ_DNUM_DDEN[n]
        for r in HI_RANKS:
            lines.append(
                f"theorem scCapHi_{n}_r{r}_ok : checkCapRowRangeConeUltra {n} {r} {dn} {dd} scCapHi_{n} = true := by decide +kernel"
            )
        lines.append("")
    lines += [
        "private lemma checkProfileSCCone_of_rowRangeConeUltra {n r dNum dDen a : ℕ} {capFn : ℕ → ℕ → ℕ}",
        "    (hrow : checkCapRowRangeConeUltra n r dNum dDen capFn = true) (hra : r + 1 ≤ a) (han : a ≤ n) :",
        "    checkProfileSCCone r a (capFn r a) dNum dDen = true := by",
        "  unfold checkCapRowRangeConeUltra checkCapARangeConeUltra at hrow",
        "  have ha : a ∈ (List.range (n + 1)).drop (r + 1) := by",
        "    refine List.mem_iff_getElem.mpr ⟨a - (r + 1), by simp; omega, ?_⟩",
        "    simp; omega",
        "  exact checkProfileSCCone_of_ultra (List.all_eq_true.mp hrow a ha)",
        "",
        "private theorem hasCapSoundRange_hi {n dNum dDen : ℕ} (hn : 2 ≤ n) (hdNum : 0 < dNum) (hdDen : 0 < dDen)",
        "    (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n) (cap : ℕ → ℕ → ℕ)",
        "    (hr12 : checkCapRowRangeConeUltra n 12 dNum dDen cap = true)",
        "    (hr13 : checkCapRowRangeConeUltra n 13 dNum dDen cap = true) :",
        "    HasCapSoundRange n 12 13 cap := by",
        "  refine hasCapSoundRange_of_rankR_det hn (by omega) (le_trans (by positivity) hδ) cap ?_",
        "  intro a r hrlo hrhi hra han v hv_pos hv_inj hriesz h hh_O hh_li hh_mono hh_span hh_greedy hh_full",
        "  have hchk : checkProfileSCCone r a (cap r a) dNum dDen = true := by",
        "    have hcases : r = 12 ∨ r = 13 := by omega",
        "    rcases hcases with rfl | rfl",
        "    · exact checkProfileSCCone_of_rowRangeConeUltra hr12 hra han",
        "    · exact checkProfileSCCone_of_rowRangeConeUltra hr13 hra han",
        "  exact rankR_profile_det_le_of_checkCone (by omega) hra hdNum hdDen hchk hδ",
        "    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full",
        "",
    ]
    for n in NS:
        lines += [
            f"theorem scCapHi_{n}_sound_range : HasCapSoundRange {n} 12 13 scCapHi_{n} :=",
            "  hasCapSoundRange_hi (by omega) (by omega) (by omega)",
            f"    (by have h := {RIESZ_NAME[n]}; push_cast at h; exact h)",
            f"    scCapHi_{n} scCapHi_{n}_r12_ok scCapHi_{n}_r13_ok",
            "",
        ]
    lines.append("end LonelyRunner.RelationCapsSpecConeV5")
    return "\n".join(lines) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="exit 1 if HiRank.lean differs from the emitted text")
    ap.add_argument("--stdout", action="store_true", help="print the emitted file instead of writing it")
    ap.add_argument("--r67", action="store_true", help="synthesize & emit SpecConeV5Shards/Cells{17..20}.lean (67 r=6,7 cells)")
    ap.add_argument("--workers", type=int, default=8, help="parallel workers for --r67 (default: 8)")
    args = ap.parse_args()

    if args.r67:
        # Exact fast active r=6,7 cells using ONLY fast G4 ((3,3,3,5),(3,3,3,7),(3,3,5,5)) + cached G5Anchors!
        ACTIVE_R67_TARGETS: List[Tuple[int, int, int, int]] = [
            # n = 17 (k = 18): 2 cells, 0 G5, 0 G4
            (17, 6, 13, 32000), (17, 6, 14, 35000),
            # n = 18 (k = 19): 4 cells (uses cached Anchors_18)
            (18, 6, 13, 24800), (18, 6, 14, 28224), (18, 6, 15, 32567), (18, 6, 16, 37577),
            # n = 19 (k = 20): 6 cells (uses cached Anchor_19_{0,1,4})
            (19, 6, 13, 23737), (19, 6, 14, 23737), (19, 6, 15, 27389),
            (19, 6, 16, 27389), (19, 6, 17, 31042), (19, 7, 16, 595000),
            # n = 20 (k = 21): 8 cells (uses cached Anchors_20; (6,13) already 19768 in V3)
            (20, 6, 14, 21000), (20, 6, 15, 23708),
            (20, 6, 16, 23708), (20, 6, 17, 26869), (20, 6, 18, 26500),
            (20, 7, 16, 545000), (20, 7, 17, 595000), (20, 7, 18, 755000),
        ]
        jobs = list(ACTIVE_R67_TARGETS)
        print(f"[r67] synthesizing fast V3+V5 certs for {len(jobs)} active cells across {args.workers} workers...", flush=True)
        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            results = list(ex.map(_solve_r67_cell_worker, jobs))
        tot_fails = sum(len(x["fails"]) for x in results)
        print(
            f"[r67] DONE {len(results)} cells: v3={sum(len(x['v3_certs']) for x in results)} "
            f"hints={sum(len(x['hints']) for x in results)} g5={sum(len(x['g5_anchors']) for x in results)} fails={tot_fails}",
            flush=True,
        )
        for x in results:
            if x["fails"]:
                print(f"  FAIL ({x['n']},{x['r']},{x['a']}) T={x['T']}: {x['fails'][:3]}", flush=True)
        if tot_fails > 0:
            return 1
        shards_dir = REPO_ROOT / "LonelyRunner" / "Sieve" / "SpecConeV5Shards"
        emit_gfast_r67(results, shards_dir)
        return 0

    text = render_hirank(compute_hi_caps())
    if args.stdout:
        sys.stdout.write(text)
        return 0
    if args.check:
        cur = HIRANK_PATH.read_text(encoding="utf-8") if HIRANK_PATH.exists() else ""
        if cur.replace("\r\n", "\n") != text:
            print(f"OUT OF DATE: {HIRANK_PATH.relative_to(REPO_ROOT)}")
            return 1
        print(f"OK: {HIRANK_PATH.relative_to(REPO_ROOT)} matches emitter output")
        return 0
    HIRANK_PATH.write_text(text, encoding="utf-8")
    print(f"wrote {HIRANK_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
