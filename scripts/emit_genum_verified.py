#!/usr/bin/env python3
"""Emit `LonelyRunner/Sieve/GenumVerifiedLow.lean` and/or `LonelyRunner/Sieve/GenumVerified.lean`
from `scripts/genum_manifests/` shard & SC-survivor manifests.

By default, verifies that all imported `Orbits*` and `Shards*` `.olean` artifacts exist in
`.lake/build/lib/lean/LonelyRunner/Genum/` before writing, preventing accidental breakage of
`GenumVerified.lean` when deferred `N17`/`N19`/`N20` shards have not been compiled yet.
Pass `--allow-unbuilt` to emit ahead of compilation, or `--dry-run` to inspect without writing.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

ROOT_DIR = Path(__file__).resolve().parent.parent
MANIFEST_DIR = ROOT_DIR / 'scripts' / 'genum_manifests'
GENUM_OLEAN_DIR = ROOT_DIR / '.lake' / 'build' / 'lib' / 'lean' / 'LonelyRunner' / 'Genum'

RIESZ_THMS = {
    11: ('LonelyRunner.Sieve.StagedCellsLow', 'LonelyRunner.rieszDelta_eleven_ge', 1464, 1000),
    12: ('LonelyRunner.Sieve.StagedCellsLow', 'LonelyRunner.rieszDelta_twelve_ge', 2230, 1000),
    13: ('LonelyRunner.Sieve.RelationRankLow', 'LonelyRunner.rieszDelta_thirteen_ge', 3097, 1000),
    14: ('LonelyRunner.Sieve.RelationRankLow', 'LonelyRunner.rieszDelta_fourteen_ge', 4066, 1000),
    15: ('LonelyRunner.Sieve.RelationRankLow', 'LonelyRunner.rieszDelta_fifteen_ge', 5137, 1000),
    16: ('LonelyRunner.Sieve.RelationRank', 'LonelyRunner.rieszDelta_sixteen_ge', 6308, 1000),
    17: ('LonelyRunner.Sieve.RelationRank', 'LonelyRunner.rieszDelta_seventeen_ge', 7581, 1000),
    18: ('LonelyRunner.Sieve.RelationRank', 'LonelyRunner.rieszDelta_eighteen_ge', 8956, 1000),
    19: ('LonelyRunner.Sieve.RelationCapsCore', 'LonelyRunner.RelationCaps.rieszDelta_nineteen_ge', 10431, 1000),
    20: ('LonelyRunner.Sieve.RelationCapsCore', 'LonelyRunner.RelationCaps.rieszDelta_twenty_ge', 12008, 1000),
}

TABLE_INFO = {
    'genumCaps11': ('GenumCapsLow.genumCaps11', '11'),
    'genumCaps12': ('GenumCapsLow.genumCaps12', '12'),
    'genumCaps13': ('GenumCapsLow.genumCaps13', '13'),
    'genumCaps14': ('GenumCapsLow.genumCaps14', '14'),
    'genumCaps15': ('GenumCapsLow.genumCaps15', '15'),
    'genumCaps16': ('GenumCapsLow.genumCaps16', '16'),
    'genumCaps17': ('GenumCaps.genumCaps17', '17'),
    'genumCaps18_SetI': ('GenumCaps.genumCaps18_SetI', '18_SetI'),
    'genumCaps18_SetII': ('GenumCaps.genumCaps18_SetII', '18_SetII'),
    'genumCaps19': ('GenumCaps.genumCaps19', '19'),
    'genumCaps20': ('GenumCaps.genumCaps20', '20'),
}

VALID_MODES = (
    'low11_15', 'low',
    'high18', 'high17_18', 'high18_19', 'high17_19', 'high18_20', 'high',
    'both',
)


def balanced_concat(slice_thms):
    if len(slice_thms) == 1:
        return f'SliceRangeProof.single {slice_thms[0]}'
    mid = len(slice_thms) // 2
    L = balanced_concat(slice_thms[:mid])
    R = balanced_concat(slice_thms[mid:])
    return f'SliceRangeProof.concat ({L}) ({R})'


def fmt_list(p):
    return '[' + ', '.join(str(x) for x in p) + ']'


def emit_verified_file(
    out_path,
    ns_name,
    manifest_groups,
    table_list,
    extra_imports,
    *,
    allow_unbuilt=False,
    dry_run=False,
):
    sc = json.loads((MANIFEST_DIR / 'sc_survivors_codim23.json').read_text())
    manifests = [
        json.loads((MANIFEST_DIR / f'shard_manifest_{g}.json').read_text())
        for g in manifest_groups
    ]
    all_cells = {}
    shard_mods = []
    orb_mods = set()
    for m in manifests:
        for mod in m['modules']:
            if mod not in shard_mods:
                shard_mods.append(mod)
        for ck, cinfo in m['cells'].items():
            all_cells[ck] = cinfo
            if cinfo['orbit_mod']:
                orb_mods.add(cinfo['orbit_mod'])

    req_genum_mods = sorted(orb_mods) + shard_mods
    if not allow_unbuilt:
        missing_oleans = [
            mod for mod in req_genum_mods
            if not (GENUM_OLEAN_DIR / f'{mod}.olean').exists()
        ]
        if missing_oleans:
            sample = ', '.join(missing_oleans[:6])
            more = f' (+{len(missing_oleans) - 6} more)' if len(missing_oleans) > 6 else ''
            raise RuntimeError(
                f'Refusing to emit {out_path}: {len(missing_oleans)} required Genum shard/orbit '
                f'.olean file(s) are not built yet ({sample}{more}). '
                f'Build them first (see LonelyRunner/Sieve/HANDOFF.md) or pass --allow-unbuilt.'
            )

    ns_needed = sorted({sc[t]['n'] for t in table_list})
    riesz_imps = sorted({RIESZ_THMS[n][0] for n in ns_needed})

    # Precompute table coverage summary for module docstring
    cov_lines = []
    for tbl in table_list:
        sec = sc[tbl]
        n = sec['n']
        orig_expr, tag = TABLE_INFO[tbl]
        kept_cnt = sum(1 for c in sec['cells'] if f'{n}_{c["r"]}_{c["a"]}_{c["maxg"]}' in all_cells)
        tot_cnt = len(sec['cells'])
        kind = 'full table' if kept_cnt == tot_cnt else 'verified sublist'
        thm_name = f'hasRelationCellCaps_{tag}' if kept_cnt == tot_cnt else f'hasRelationCellCaps_{tag}_verified'
        cov_lines.append(f'- `{thm_name}` (`{orig_expr}`: `{kept_cnt}/{tot_cnt}` cells, {kind})')

    lines = [
        'module', '',
        'public import LonelyRunner.Sieve.FastGenumSound',
        'public meta import LonelyRunner.Sieve.FastGenumSound',
    ]
    for imp in sorted(set(extra_imports + riesz_imps)):
        lines.append(f'public import {imp}')
    for om in sorted(orb_mods):
        lines.append(f'public import LonelyRunner.Genum.{om}')
    for sm in shard_mods:
        lines.append(f'public import LonelyRunner.Genum.{sm}')
    lines += [
        '', '@[expose] public section', '',
        '/-!',
        f'# In-Lean Verified Track G Relation-Cell Caps (`{ns_name}`)',
        '',
        'Generated by `scripts/emit_genum_verified.py` from `scripts/genum_manifests/`.',
        'Soundness proofs (`FastGenum*`) use strictly `[propext, Classical.choice, Quot.sound]`;',
        'computational DFS and exact rational Ternary-SOS orbit discharges rely on Lean 4 `native_decide`.',
        '',
        'Verified tables in this module:',
    ] + cov_lines + [
        '-/', '',
        f'namespace {ns_name}', '',
        'open LonelyRunner LonelyRunner.FastGenum LonelyRunner.FastGenumSound LonelyRunner.GenumCaps LonelyRunner.Genum',
        '',
        'private inductive SliceRangeProof (P : ℕ → ℕ → Prop) : ℕ → ℕ → Prop',
        '  | single {lo hi : ℕ} : P lo hi → SliceRangeProof P lo hi',
        '  | concat {lo mid hi : ℕ} : SliceRangeProof P lo mid → SliceRangeProof P mid hi → SliceRangeProof P lo hi',
        '',
        'private lemma sliceRangeProof_mem {P : ℕ → ℕ → Prop} {lo hi : ℕ}',
        '    (h : SliceRangeProof P lo hi) : ∀ idx, lo ≤ idx → idx < hi → ∃ a b, a ≤ idx ∧ idx < b ∧ P a b := by',
        '  induction h with',
        '  | single hp => intro idx h1 h2; exact ⟨_, _, h1, h2, hp⟩',
        '  | concat _ _ ih1 ih2 =>',
        '    rename_i lo0 mid0 hi0 _ _',
        '    intro idx hlo hhi',
        '    by_cases hmid : idx < mid0',
        '    · exact ih1 idx hlo hmid',
        '    · exact ih2 idx (by omega) hhi',
        '',
        'private inductive ListAllProof {α : Type*} (Q : α → Prop) : List α → Prop',
        '  | nil : ListAllProof Q []',
        '  | cons {x : α} {xs : List α} : Q x → ListAllProof Q xs → ListAllProof Q (x :: xs)',
        '',
        'private lemma listAllProof_mem {α : Type*} {Q : α → Prop} {xs : List α}',
        '    (h : ListAllProof Q xs) : ∀ x ∈ xs, Q x := by',
        '  induction h with',
        '  | nil => intro _ hm; simp at hm',
        '  | cons hq _ ih =>',
        '    intro x hm',
        '    rcases List.mem_cons.mp hm with rfl | hrest',
        '    · exact hq',
        '    · exact ih x hrest',
        '',
        'private theorem empty_certs_ok (n r a : ℕ) : checkEncodedSOSCerts n r a #[] = true := by simp [checkEncodedSOSCerts]',
        '',
        'private theorem checkProfile_sound_empty {n r a maxg dNum dDen : ℕ}',
        '    (hn : 2 ≤ n) (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)',
        '    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)',
        '    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)',
        '    {profile : Array ℕ} (hprof_eq : ∀ i (hi : i < r), profile[i]! = l1Weight (h ⟨i, hi⟩))',
        '    (hchk : checkProfile n r a (maxg + 1) dNum dDen profile #[] = true) :',
        '    CellCapGoal v h maxg :=',
        '  checkProfile_sound hn hδ hv_pos hv_inj hce C hprof_eq (entries := #[]) (empty_certs_ok n r a) (by simpa using hchk)',
        '',
        'private theorem checkProfileTaskRange_sound_empty {n r a maxg dNum dDen splitEll : ℕ}',
        '    (hn : 2 ≤ n) (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)',
        '    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)',
        '    {h : Fin r → Fin n → ℤ} (C : CanonicalDFSBasis (a := a) v h)',
        '    {profile : Array ℕ} (hprof_eq : ∀ i (hi : i < r), profile[i]! = l1Weight (h ⟨i, hi⟩))',
        '    (hvp : validProfileParams r a (maxg + 1) dNum dDen profile = true)',
        '    (hcover : ∀ idx < countProfileTasks n r a (maxg + 1) dNum dDen profile splitEll,',
        '      ∃ lo hi, lo ≤ idx ∧ idx < hi ∧',
        '        checkProfileTaskRange n r a (maxg + 1) dNum dDen profile splitEll lo hi #[] = true)',
        '    (hnonempty : 0 < countProfileTasks n r a (maxg + 1) dNum dDen profile splitEll ∨',
        '      checkProfileTaskRange n r a (maxg + 1) dNum dDen profile splitEll 0 1 #[] = true) :',
        '    CellCapGoal v h maxg :=',
        '  checkProfileTaskRange_sound hn hδ hv_pos hv_inj hce C hprof_eq (entries := #[]) (empty_certs_ok n r a) hvp',
        '    (fun idx hidx => let ⟨lo, hi, h1, h2, hc⟩ := hcover idx hidx; ⟨lo, hi, h1, h2, by simpa using hc⟩)',
        '    (hnonempty.imp id (fun hc => by simpa using hc))',
        '',
    ]

    # Emit rieszDelta nat-div helpers for each n
    for n in ns_needed:
        _, rthm, dN, dD = RIESZ_THMS[n]
        lines += [
            f'private lemma rieszDelta_{n}_nat : (({dN} : ℕ) : ℝ) / (({dD} : ℕ) : ℝ) ≤ rieszDelta {n} := by',
            f'  simpa [Rat.cast_div] using {rthm}',
            '',
        ]

    # Emit each unique cell theorem once
    emitted_cells = set()
    for tbl in table_list:
        sec = sc[tbl]
        n, dN, dD = sec['n'], sec['dNum'], sec['dDen']
        for c in sec['cells']:
            r, a, mg = c['r'], c['a'], c['maxg']
            ck = f'{n}_{r}_{a}_{mg}'
            if ck not in all_cells or ck in emitted_cells:
                continue
            emitted_cells.add(ck)
            cinfo = all_cells[ck]
            profs = cinfo['profiles']
            ent = cinfo['entries']
            allowed_str = '[' + ', '.join(fmt_list(pr['profile']) for pr in profs) + ']'

            lines.append(f'private theorem cell_{ck} :')
            lines.append(f'    ∀ (v : Fin {n} → ℕ), (∀ i, 0 < v i) → Function.Injective v → ¬ HasLR v →')
            lines.append(f'      ∀ (h : Fin {r} → Fin {n} → ℤ), IsGreedyOddBasis v h →')
            lines.append(f'        (suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h k)))).card = {a} →')
            lines.append(f'        CellCapGoal v h {mg} := by')
            lines.append(f'  intro v hv_pos hv_inj hce h hh hsupp')
            lines.append(f'  have hallow : checkAllNonSCInList {r} {a} {mg} {dN} {dD} {allowed_str} = true := by native_decide')
            lines.append(f'  refine cellCapGoal_of_sc_and_profiles (by omega) (by omega) (by omega) (by omega) (by omega)')
            lines.append(f'    (by omega) (by omega) rieszDelta_{n}_nat hallow (listAllProof_mem ?_) hv_pos hv_inj hce hh hsupp')
            for pr in profs:
                lines.append(f'  refine ListAllProof.cons ?_ ?_')
                lines.append(f'  · intro v\' hv_pos\' hv_inj\' hce\' h\' C\' hprof\'')
                if pr['mode'] == 'single':
                    if ent:
                        lines.append(f'    exact checkProfile_sound (by omega) rieszDelta_{n}_nat hv_pos\' hv_inj\' hce\' C\' hprof\' {ent}_ok {pr["thm"]}')
                    else:
                        lines.append(f'    exact checkProfile_sound_empty (by omega) rieszDelta_{n}_nat hv_pos\' hv_inj\' hce\' C\' hprof\' {pr["thm"]}')
                else:
                    pid = pr['pid']
                    tree = balanced_concat([sl['thm'] for sl in pr['slices']])
                    if ent:
                        lines.append(f'    refine checkProfileTaskRange_sound (by omega) rieszDelta_{n}_nat hv_pos\' hv_inj\' hce\' C\' hprof\' {ent}_ok {pid}_vp ?_ (Or.inl (by rw [{pid}_cnt]; omega))')
                    else:
                        lines.append(f'    refine checkProfileTaskRange_sound_empty (by omega) rieszDelta_{n}_nat hv_pos\' hv_inj\' hce\' C\' hprof\' {pid}_vp ?_ (Or.inl (by rw [{pid}_cnt]; omega))')
                    lines.append(f'    intro idx hidx; rw [{pid}_cnt] at hidx')
                    lines.append(f'    exact sliceRangeProof_mem ({tree}) idx (Nat.zero_le idx) hidx')
            lines.append(f'  exact ListAllProof.nil')
            lines.append('')

    # Assemble table theorems
    for tbl in table_list:
        sec = sc[tbl]
        n = sec['n']
        orig_expr, tag = TABLE_INFO[tbl]
        kept_entries = [c for c in sec['cells'] if f'{n}_{c["r"]}_{c["a"]}_{c["maxg"]}' in emitted_cells]
        if len(kept_entries) == len(sec['cells']):
            lines.append(f'/-- **In-Lean Verified Full Table (`{orig_expr}`, {len(kept_entries)}/{len(sec["cells"])} cells):**')
            lines.append(f'Unconditionally discharges `GenumCaps.HasRelationCellCaps {n} {orig_expr}` inside Lean 4. -/')
            lines.append(f'theorem hasRelationCellCaps_{tag} : HasRelationCellCaps {n} {orig_expr} := by')
            lines.append(f'  apply hasRelationCellCaps_of_cells')
            lines.append(f'  unfold {orig_expr}')
            lines.append(f'  refine listAllProof_mem ?_')
            for c in kept_entries:
                ck = f'{n}_{c["r"]}_{c["a"]}_{c["maxg"]}'
                lines.append(f'  refine ListAllProof.cons cell_{ck} ?_')
            lines.append(f'  exact ListAllProof.nil')
            lines.append('')
        else:
            lines.append(f'/-- Verified sublist of `{orig_expr}` ({len(kept_entries)}/{len(sec["cells"])} cells; excludes')
            lines.append(f'cells invalidated by `tools/genum` `thmk_cert_n_eq_a` unsoundness or uncompacted 3D/huge orbit tables). -/')
            lines.append(f'def genumCaps{tag}_verified : List CellCapEntry := [')
            for i, c in enumerate(kept_entries):
                comma = ',' if i + 1 < len(kept_entries) else ''
                lines.append(f'  {{ r := {c["r"]}, a := {c["a"]}, maxg := {c["maxg"]} }}{comma}')
            lines.append(']')
            lines.append('')
            lines.append(f'theorem genumCaps{tag}_verified_subset :')
            lines.append(f'    ∀ e ∈ genumCaps{tag}_verified, e ∈ {orig_expr} := by decide')
            lines.append('')
            lines.append(f'/-- **In-Lean Verified Relation-Cell Caps (`genumCaps{tag}_verified`, {len(kept_entries)}/{len(sec["cells"])} cells).** -/')
            lines.append(f'theorem hasRelationCellCaps_{tag}_verified : HasRelationCellCaps {n} genumCaps{tag}_verified := by')
            lines.append(f'  apply hasRelationCellCaps_of_cells')
            lines.append(f'  unfold genumCaps{tag}_verified')
            lines.append(f'  refine listAllProof_mem ?_')
            for c in kept_entries:
                ck = f'{n}_{c["r"]}_{c["a"]}_{c["maxg"]}'
                lines.append(f'  refine ListAllProof.cons cell_{ck} ?_')
            lines.append(f'  exact ListAllProof.nil')
            lines.append('')

    lines.append(f'end {ns_name}')
    content = '\n'.join(lines) + '\n'
    if dry_run:
        print(f'[dry-run] Would emit {out_path} ({len(emitted_cells)} unique cells across {len(table_list)} tables, {len(lines)} lines)')
    else:
        Path(out_path).write_text(content)
        print(f'Emitted {out_path} ({len(emitted_cells)} unique cells across {len(table_list)} tables)')
    return content


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        'mode',
        choices=VALID_MODES,
        help='Which verified assembly target(s) to emit.',
    )
    parser.add_argument(
        '--allow-unbuilt',
        action='store_true',
        help='Allow emitting imports for shard modules whose .olean files are not built yet.',
    )
    parser.add_argument(
        '--dry-run',
        action='store_true',
        help='Validate manifests and .olean readiness without writing files.',
    )
    args = parser.parse_args()

    mode = args.mode
    low_out = ROOT_DIR / 'LonelyRunner' / 'Sieve' / 'GenumVerifiedLow.lean'
    high_out = ROOT_DIR / 'LonelyRunner' / 'Sieve' / 'GenumVerified.lean'

    try:
        if mode in ('low11_15', 'low', 'both'):
            if mode == 'low11_15':
                emit_verified_file(
                    low_out, 'LonelyRunner.GenumVerifiedLow',
                    ['Low11_14', 'N15'],
                    ['genumCaps11', 'genumCaps12', 'genumCaps13', 'genumCaps14', 'genumCaps15'],
                    ['LonelyRunner.Sieve.GenumCapsLow'],
                    allow_unbuilt=args.allow_unbuilt, dry_run=args.dry_run,
                )
            else:
                emit_verified_file(
                    low_out, 'LonelyRunner.GenumVerifiedLow',
                    ['Low11_14', 'N15', 'N16'],
                    ['genumCaps11', 'genumCaps12', 'genumCaps13', 'genumCaps14', 'genumCaps15', 'genumCaps16'],
                    ['LonelyRunner.Sieve.GenumCapsLow'],
                    allow_unbuilt=args.allow_unbuilt, dry_run=args.dry_run,
                )
        if mode in ('high18', 'high17_18', 'high18_19', 'high17_19', 'high18_20', 'high', 'both'):
            high_specs = {
                'high18': (['N18'], ['genumCaps18_SetI', 'genumCaps18_SetII']),
                'high17_18': (['N17', 'N18'], ['genumCaps17', 'genumCaps18_SetI', 'genumCaps18_SetII']),
                'high18_19': (['N18', 'N19'], ['genumCaps18_SetI', 'genumCaps18_SetII', 'genumCaps19']),
                'high17_19': (['N17', 'N18', 'N19'], ['genumCaps17', 'genumCaps18_SetI', 'genumCaps18_SetII', 'genumCaps19']),
                'high18_20': (['N18', 'N19', 'N20'], ['genumCaps18_SetI', 'genumCaps18_SetII', 'genumCaps19', 'genumCaps20']),
                'high': (['N17', 'N18', 'N19', 'N20'], ['genumCaps17', 'genumCaps18_SetI', 'genumCaps18_SetII', 'genumCaps19', 'genumCaps20']),
                'both': (['N17', 'N18', 'N19', 'N20'], ['genumCaps17', 'genumCaps18_SetI', 'genumCaps18_SetII', 'genumCaps19', 'genumCaps20']),
            }
            groups, tables = high_specs[mode]
            emit_verified_file(
                high_out, 'LonelyRunner.GenumVerified',
                groups, tables, ['LonelyRunner.Sieve.GenumCaps'],
                allow_unbuilt=args.allow_unbuilt, dry_run=args.dry_run,
            )
    except RuntimeError as exc:
        print(f'ERROR: {exc}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
