#!/usr/bin/env python3
"""Pure-kernel Concrete-Q & BadAllS0 Lean 4 Certificate Emitter for k = 18 (K = 17, N = 18 = 2 * 3^2).

Implements Breakthrough #1 (`CompositeTightConcreteQ.lean`) + Concrete-Q Prime-Power
Collapse (`d = 3(Q)` & `d = 3(3Q)` => `d = 9`) for `k = 18`:
  1. Emits `LonelyRunner/Sieve/ConcreteQCertsK18.lean` with:
     - Concrete-Q Prime-Power Collapse (`diagLift_17_9_of_d3_Q_and_3Q`) and unified
       `hypTightH_17_of_d2_d3_3Q`, eliminating all `d = 9` trees/RUP proofs.
     - Exact `(1 + Q * a)` concrete-Q symmetry for `d = 2` (even `Q` zero-0) and `d = 3`
       (`3 | Q` zero-0; `3 ∤ Q` 2-branch Branch A `m₀ 0 = 0` + Branch B `m₀ 0 = 3 - Q % 3`).
     - Deduplicated `Trie8 IndexedBoxEntry` tables for `d = 2` and `d = 3` (`34`-bit and
       `51`-bit unboxed scalar `Nat` hitMasks in Lean 4's kernel).
     - Complete pure-kernel `HypTightH 17 Q` + `HasLR` closures for ALL 130 distinct
       pure-dyadic concrete moduli covering every prime `p ∈ [19, 773]` (including
       global min `Q = 158 = 2 * 79` [10.26x < 1621], lowest prime `L = 1` `Q = 173`
       [9.37x < 1621], all floor primes `p ∈ [19, 331]`, and the entire consecutive
       `L = 1` top block `[337, 773]`).
     - Flagship Theorem 1B (`BadAllS0`) non-coprime `6 | Q` full closure at
       `Q = 1290 = 2 * 3 * 5 * 43 < 1621` (`d = 2` + `d = 3` norm trees + `3Q = 3870 >= 1621`).
  2. Optionally dumps the exact `k = 18` pure-dyadic concrete-Q schedule JSON (`--dump-json`).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
from pathlib import Path
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
import emit_concrete_q_certs as ecq  # noqa: E402
import search_tight_q0 as sq0  # noqa: E402

K = 17
N = 18
BASE = list(range(1, K + 1))

# Exact minimal pure-dyadic L = 2^e schedule for k = 18 across all primes p in [19, 1621]:
# Every prime p >= 337 (190/190 in [337, 1621] + asymptotic p >= 1621) closes at L = 1 (Q = p).
# Twenty floor primes in [173, 317] also close at L = 1 (Q = p).
K18_PURE_DYADIC_L: Dict[int, int] = {
    19: 32, 23: 32,
    29: 16, 31: 16, 37: 16, 41: 16, 43: 16, 47: 16, 53: 16,
    59: 8, 73: 8,
    61: 4, 67: 4, 71: 4, 83: 4, 89: 4, 101: 4, 107: 4, 109: 4, 113: 4, 127: 4,
    79: 2, 97: 2, 103: 2, 131: 2, 137: 2, 139: 2, 149: 2, 151: 2, 157: 2,
    163: 2, 167: 2, 181: 2, 191: 2, 193: 2, 199: 2, 211: 2, 223: 2, 271: 2, 331: 2,
}


def k18_concrete_q_for_prime(p: int) -> Tuple[int, int]:
    """Return (L, Q = L * p) for prime p >= 19."""
    L = K18_PURE_DYADIC_L.get(p, 1)
    return L, L * p


def compute_hit_mask(d: int, a_num: int, a_den: int, s: int) -> int:
    """Exact mirror of `IndexedBoxEntry.hitMask` for K = 17, stdBase 17."""
    M = N // d
    hm = 0
    for i in range(K):
        Ai = (N * BASE[i] * a_num) // a_den
        for r in range(d):
            rem = (Ai + s * M * r) % N
            if rem == 0 or rem == K:
                hm |= 1 << (i * d + r)
    return hm


def collect_boxes_from_tree(
    tr: ecq.MaskNode, out: Dict[Tuple[int, int, int, int, int], int]
) -> None:
    if isinstance(tr, ecq.WitnessLeaf):
        key = (tr.a_num, tr.a_den, tr.b_num, tr.b_den, tr.s)
        if key not in out:
            out[key] = len(out)
    elif isinstance(tr, ecq.SplitMaskBranch):
        collect_boxes_from_tree(tr.in_mask, out)
        collect_boxes_from_tree(tr.out_mask, out)


def format_indexed_box_trie(node: Optional[dict]) -> str:
    if node is None:
        return ".empty"
    val = node.get("val")
    if val is None:
        vstr = "none"
    else:
        an, ad, bn, bd, s, hm = val
        vstr = f"(some ⟨{an},{ad},{bn},{bd},{s},{hm}⟩)"
    ch = [format_indexed_box_trie(node.get(k)) for k in range(8)]
    return f"(.node {vstr} " + " ".join(ch) + ")"


def emit_indexed_box_trie_defs(
    prefix: str, d: int, entries: Sequence[Tuple[int, int, int, int, int]]
) -> Tuple[List[str], str]:
    root: dict = {}
    for idx, (an, ad, bn, bd, s) in enumerate(entries):
        hm = compute_hit_mask(d, an, ad, s)
        cur = root
        n = idx
        while n > 0:
            rem = n % 8
            n //= 8
            if rem not in cur:
                cur[rem] = {}
            cur = cur[rem]
        cur["val"] = (an, ad, bn, bd, s, hm)

    lines: List[str] = []
    root_val = root.get("val")
    if root_val is None:
        rv = "none"
    else:
        an, ad, bn, bd, s, hm = root_val
        rv = f"(some ⟨{an},{ad},{bn},{bd},{s},{hm}⟩)"

    child_names: List[str] = []
    valid_names: List[str] = []
    for k in range(8):
        cname = f"{prefix}_t{k}"
        vname = f"{prefix}_t{k}_valid"
        ch = root.get(k)
        expr = format_indexed_box_trie(ch)
        if expr.startswith("(") and expr.endswith(")"):
            expr = expr[1:-1]
        lines.append(f"private noncomputable def {cname} : Trie8 IndexedBoxEntry := {expr}")
        lines.append(
            f"private theorem {vname} : checkIndexedBoxTrie 17 (stdBase 17) {d} {cname} = true := by decide +kernel"
        )
        child_names.append(cname)
        valid_names.append(vname)

    lines.append(
        f"private noncomputable def {prefix} : Trie8 IndexedBoxEntry :=\n"
        f"  .node {rv} " + " ".join(child_names)
    )
    if root_val is None:
        rcheck = "by decide"
    else:
        rcheck = "by decide +kernel"
    lines.append(
        f"private theorem {prefix}_valid : checkIndexedBoxTrie 17 (stdBase 17) {d} {prefix} = true := by\n"
        f"  unfold {prefix} checkIndexedBoxTrie\n"
        f"  simp only [Bool.and_eq_true]\n"
        f"  refine ⟨⟨⟨⟨⟨⟨⟨⟨{rcheck}, {valid_names[0]}⟩, {valid_names[1]}⟩, {valid_names[2]}⟩, "
        f"{valid_names[3]}⟩, {valid_names[4]}⟩, {valid_names[5]}⟩, {valid_names[6]}⟩, {valid_names[7]}⟩"
    )
    return lines, prefix


def build_cert_for_q(
    Q: int, ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]]
) -> Dict[str, object]:
    # d = 2
    r2 = ecq.make_concrete_rules(K, BASE, 2, Q, ivs, alls0=False)
    init2 = [1] + [3] * (K - 1) if Q % 2 == 0 else [3] * K
    t2, _ = ecq.build_mask_tree_from_rules(K, BASE, 2, r2, init2, node_limit=6000)
    assert t2 is not None, f"d=2 tree failed for Q={Q}"
    assert ecq.verify_mask_tree_exact(t2, K, BASE, 2, Q, init2, alls0=False), f"d=2 verify failed for Q={Q}"

    # d = 3 at Q
    r3 = ecq.make_concrete_rules(K, BASE, 3, Q, ivs, alls0=False)
    init3a = [1] + [7] * (K - 1)
    t3a, _ = ecq.build_mask_tree_from_rules(K, BASE, 3, r3, init3a, node_limit=10000)
    assert t3a is not None, f"d=3 Branch A failed for Q={Q}"
    assert ecq.verify_mask_tree_exact(t3a, K, BASE, 3, Q, init3a, alls0=False), f"d=3A verify failed for Q={Q}"

    t3b: Optional[ecq.MaskNode] = None
    if Q % 3 != 0:
        r0 = 3 - (Q % 3)
        assert (Q * r0 + 1) % 3 == 0
        init3b = [1 << r0] + [7] * (K - 1)
        t3b, _ = ecq.build_mask_tree_from_rules(K, BASE, 3, r3, init3b, node_limit=10000)
        assert t3b is not None, f"d=3 Branch B failed for Q={Q}"
        assert ecq.verify_mask_tree_exact(t3b, K, BASE, 3, Q, init3b, alls0=False), f"d=3B verify failed for Q={Q}"

    # d = 3 at 3*Q (zero-0 since 3 | 3*Q) if 3*Q < 1621
    t3_3q: Optional[ecq.MaskNode] = None
    if 3 * Q < 1621:
        r3_3q = ecq.make_concrete_rules(K, BASE, 3, 3 * Q, ivs, alls0=False)
        t3_3q, _ = ecq.build_mask_tree_from_rules(K, BASE, 3, r3_3q, init3a, node_limit=10000)
        assert t3_3q is not None, f"d=3(3Q) failed for Q={Q} (3Q={3*Q})"
        assert ecq.verify_mask_tree_exact(t3_3q, K, BASE, 3, 3 * Q, init3a, alls0=False), (
            f"d=3(3Q) verify failed for Q={Q}"
        )

    return {
        "Q": Q,
        "t2": t2,
        "t3a": t3a,
        "t3b": t3b,
        "t3_3q": t3_3q,
    }


def build_badalls0_flagship(
    Q: int, ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]]
) -> Tuple[List[ecq.MaskNode], List[ecq.MaskNode]]:
    r2 = ecq.make_concrete_rules(K, BASE, 2, Q, ivs, alls0=True)
    ts2: List[ecq.MaskNode] = []
    for r in range(1, K):
        init = [1] * r + [2] + [3] * (K - 1 - r)
        tr, _ = ecq.build_mask_tree_from_rules(K, BASE, 2, r2, init, node_limit=2000)
        assert tr is not None, f"BadAllS0 d=2 r={r} failed at Q={Q}"
        assert ecq.verify_mask_tree_exact(tr, K, BASE, 2, Q, init, alls0=True)
        ts2.append(tr)

    r3 = ecq.make_concrete_rules(K, BASE, 3, Q, ivs, alls0=True)
    ts3: List[ecq.MaskNode] = []
    for r in range(1, K):
        init = [1] * r + [2] + [7] * (K - 1 - r)
        tr, _ = ecq.build_mask_tree_from_rules(K, BASE, 3, r3, init, node_limit=4000)
        assert tr is not None, f"BadAllS0 d=3 r={r} failed at Q={Q}"
        assert ecq.verify_mask_tree_exact(tr, K, BASE, 3, Q, init, alls0=True)
        ts3.append(tr)
    return ts2, ts3


LEAN_HEADER = r"""module

public import LonelyRunner.Sieve.CompositeTightConcreteQ
public import LonelyRunner.Sieve.CompositeTightK18

@[expose] public section

/-!
# Concrete-`Q` & `BadAllS₀` Pure-Kernel `k = 18` Tight-Orbit Certificates (`ConcreteQCertsK18`)

Applies Breakthrough #1 (`CompositeTightConcreteQ`: Theorem 1A Concrete-`Q` + Theorem 1B `BadAllS₀`)
together with **Concrete-`Q` Prime-Power Collapse (`3 → 9`)** to **`k = 18` (`K = 17, N = 18 = 2 · 3²`)**,
dropping tight-orbit closure from asymptotic `Q₀ = 1621` (`CompositeTightK18`) down to:
* Global minimum concrete modulus **`Q = 158 = 2 · 79`** (**`10.26×`** below `1621`),
* Lowest `L = 1` prime **`Q = 173`** (**`9.37×`** below `1621`),
* Complete pure-dyadic coverage of **all 130 primes `p ∈ [19, 773]`** (`100%` full `HypTightH 17 Q` +
  `HasLR` closing BOTH `d = 2` and `d = 9 = 3²`; all primes `p ≥ 337` close at `L = 1`),
* Flagship Theorem 1B (`BadAllS₀`) non-coprime `6 ∣ Q` full `HypTightH 17 1290` + `HasLR` closure
  at **`Q = 1290 = 2 · 3 · 5 · 43 < 1621`**.

All certificates are verified purely inside Lean 4's kernel (`by decide +kernel`, zero `sorry`,
zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace LonelyRunner.CompositeTight

/-! ### §1  Concrete-`Q` Prime-Power Collapse (`d = 3 → 9` for `k = 18`) -/

private theorem factor_18_k18 {p : ℕ} (hp : p.Prime) (hp18 : p ∣ 18) :
    (p = 2 ∧ (18 : ℕ).factorization p = 1) ∨ (p = 3 ∧ (18 : ℕ).factorization p = 2) := by
  have h18 : 2 ^ 1 * 3 ^ 2 = 18 := by decide
  have hp_mul : p ∣ 2 ^ 1 * 3 ^ 2 := h18.symm ▸ hp18
  rcases hp.dvd_mul.mp hp_mul with h1 | h2
  · have hEq : p = 2 := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h1) |>.symm
    subst hEq
    left
    refine ⟨rfl, ?_⟩
    have h0 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h18, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self, h0]
  · have hEq : p = 3 := (Nat.prime_three.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h2) |>.symm
    subst hEq
    right
    refine ⟨rfl, ?_⟩
    have h0 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [← h18, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.prime_three.factorization_self, h0]

/-- Monotonicity `d = 9 → d = 3` on `WitnessFreeLift` (unconditional for any `Q > 0`). -/
theorem witnessFreeLift_17_3_of_9 {Q : ℕ} (hQ : 0 < Q) {m : Fin 17 → ℤ}
    (hm : WitnessFreeLift 17 Q 9 m) : WitnessFreeLift 17 Q 3 m := by
  intro T
  obtain ⟨i, hi⟩ := hm (3 * T)
  refine ⟨i, ?_⟩
  unfold BadAt at hi ⊢
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have heq : (((3 * T) * liftVec Q m i : ℤ) : ℝ) / ((9 * Q : ℕ) : ℝ) =
      ((T * liftVec Q m i : ℤ) : ℝ) / ((3 * Q : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rwa [heq] at hi

/-- Scaling collapse `m = 3 · k` turns `WitnessFreeLift 17 Q 9 (3 · k)` directly into
`WitnessFreeLift 17 (3 * Q) 3 k`. -/
theorem witnessFreeLift_17_3_3Q_of_9_mul3 {Q : ℕ} {k : Fin 17 → ℤ}
    (hm : WitnessFreeLift 17 Q 9 (fun i => 3 * k i)) :
    WitnessFreeLift 17 (3 * Q) 3 k := by
  intro T
  obtain ⟨i, hi⟩ := hm T
  refine ⟨i, ?_⟩
  unfold BadAt liftVec at hi ⊢
  have h1 : 9 * Q = 3 * (3 * Q) := by ring
  have h2 : (((i : ℕ) : ℤ) + 1) + (Q : ℤ) * (3 * k i) =
      (((i : ℕ) : ℤ) + 1) + ((3 * Q : ℕ) : ℤ) * k i := by push_cast; ring
  rwa [h1, h2] at hi

private theorem inv_mod_9_of_not_dvd_3 {x : ℤ} (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ c' : ℤ, x * c' ≡ 1 [ZMOD (9 : ℤ)] := by
  have hm : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by
    have h0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
    have h9 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
    have h3 : x % 3 ≠ 0 := fun h => hx (Int.dvd_of_emod_eq_zero h)
    omega
  rcases hm with h | h | h | h | h | h
  · exact ⟨1, by show (x * 1) % 9 = 1 % 9; rw [Int.mul_emod, h]; decide⟩
  · exact ⟨5, by show (x * 5) % 9 = 1 % 9; rw [Int.mul_emod, h]; decide⟩
  · exact ⟨7, by show (x * 7) % 9 = 1 % 9; rw [Int.mul_emod, h]; decide⟩
  · exact ⟨2, by show (x * 2) % 9 = 1 % 9; rw [Int.mul_emod, h]; decide⟩
  · exact ⟨4, by show (x * 4) % 9 = 1 % 9; rw [Int.mul_emod, h]; decide⟩
  · exact ⟨8, by show (x * 8) % 9 = 1 % 9; rw [Int.mul_emod, h]; decide⟩

private theorem diagLift_of_concrete_affine_unit_std {K Q d : ℕ} {m : Fin K → ℤ} {a c' : ℤ}
    (hunit : (1 + (Q : ℤ) * a) * c' ≡ 1 [ZMOD (d : ℤ)])
    (hdiag : DiagLift K d (fun i => (1 + (Q : ℤ) * a) * m i + a * (((i : ℕ) : ℤ) + 1))) :
    DiagLift K d m := by
  obtain ⟨j', hj'⟩ := hdiag
  refine ⟨c' * (j' - a), fun i => ?_⟩
  have h1 : (1 + (Q : ℤ) * a) * m i ≡ (j' - a) * (((i : ℕ) : ℤ) + 1) [ZMOD (d : ℤ)] := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hj' i)
    exact Int.modEq_iff_dvd.mpr ⟨q, by linear_combination hq⟩
  have h2 : c' * ((1 + (Q : ℤ) * a) * m i) ≡
      c' * ((j' - a) * (((i : ℕ) : ℤ) + 1)) [ZMOD (d : ℤ)] := h1.mul_left c'
  have h3 : c' * ((1 + (Q : ℤ) * a) * m i) ≡ m i [ZMOD (d : ℤ)] := by
    have hm := hunit.mul_right (m i)
    rw [one_mul] at hm
    have heq : c' * ((1 + (Q : ℤ) * a) * m i) = (1 + (Q : ℤ) * a) * c' * m i := by ring
    rwa [heq]
  have h4 : c' * ((j' - a) * (((i : ℕ) : ℤ) + 1)) = (c' * (j' - a)) * (((i : ℕ) : ℤ) + 1) := by ring
  exact h3.symm.trans (h4 ▸ h2)

/-- **Concrete-`Q` Prime-Power Collapse (`d = 3 → 9`) for `k = 18`:**
For ANY `Q > 0` (coprime to `3` or not!), closing `d = 3` at `Q` AND `d = 3` at `3 * Q`
unconditionally closes `d = 9` at `Q`, eliminating every `d = 9` tree and RUP proof! -/
theorem diagLift_17_9_of_d3_Q_and_3Q {Q : ℕ} (hQ : 0 < Q)
    (hQ3 : ∀ m : Fin 17 → ℤ, WitnessFreeLift 17 Q 3 m → DiagLift 17 3 m)
    (h3Q3 : ∀ k : Fin 17 → ℤ, WitnessFreeLift 17 (3 * Q) 3 k → DiagLift 17 3 k)
    {m : Fin 17 → ℤ} (hm : WitnessFreeLift 17 Q 9 m) :
    DiagLift 17 9 m := by
  have hm3 : WitnessFreeLift 17 Q 3 m := witnessFreeLift_17_3_of_9 hQ hm
  obtain ⟨j, hj⟩ := hQ3 m hm3
  by_cases hdiv : (3 : ℤ) ∣ (1 + (Q : ℤ) * j)
  · -- Subcase B: `3 ∣ 1 + Q * j` (necessarily `3 ∤ Q`).
    obtain ⟨c, hc⟩ := hdiv
    have hQndvd : ¬ (3 : ℤ) ∣ (Q : ℤ) := by
      intro ⟨qQ, hqQ⟩
      have : (3 : ℤ) ∣ (1 : ℤ) := ⟨c - qQ * j, by linear_combination hc - hqQ * j⟩
      omega
    let t : ℤ := if (3 : ℤ) ∣ c then 1 else 0
    let j' : ℤ := j + 3 * t
    let c' : ℤ := c + (Q : ℤ) * t
    have hc'eq : 1 + (Q : ℤ) * j' = 3 * c' := by
      dsimp only [j', c']; linear_combination hc
    have hc'ndvd3 : ¬ (3 : ℤ) ∣ c' := by
      by_cases hcd : (3 : ℤ) ∣ c
      · simp only [c', t, hcd, ↓reduceIte, mul_one]
        intro hsum
        obtain ⟨q1, hq1⟩ := hcd
        obtain ⟨q2, hq2⟩ := hsum
        exact hQndvd ⟨q2 - q1, by linear_combination hq2 - hq1⟩
      · intro h
        simp [c', t, hcd] at h
    have hcopQ : IsCoprime c' (Q : ℤ) := ⟨3, -j', by linear_combination -hc'eq⟩
    have hcop3 : IsCoprime c' (3 : ℤ) := by
      have hm3c : c' % 3 = 1 ∨ c' % 3 = 2 := by
        have h0 : 0 ≤ c' % 3 := Int.emod_nonneg c' (by decide)
        have h3 : c' % 3 < 3 := Int.emod_lt_of_pos c' (by decide)
        have hne : c' % 3 ≠ 0 := fun h => hc'ndvd3 (Int.dvd_of_emod_eq_zero h)
        omega
      rcases hm3c with h1 | h2
      · refine ⟨1, -(c' / 3), ?_⟩
        have := Int.mul_ediv_add_emod c' 3
        linarith
      · refine ⟨2, -(2 * (c' / 3) + 1), ?_⟩
        have := Int.mul_ediv_add_emod c' 3
        linarith
    obtain ⟨u, v, huv⟩ := hcop3.mul_right hcopQ
    -- `u * c' + v * (3 * Q) = 1`
    have hk_ex : ∀ i : Fin 17, ∃ ki : ℤ, m i = j' * (((i : ℕ) : ℤ) + 1) + 3 * ki := by
      intro i
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hj i)
      refine ⟨-q - t * (((i : ℕ) : ℤ) + 1), ?_⟩
      dsimp only [j']; linear_combination -hq
    choose k' hk' using hk_ex
    have hwf_c' : WitnessFree 17 (3 * Q) (fun i => c' * (((i : ℕ) : ℤ) + 1) + (Q : ℤ) * k' i) := by
      intro T
      obtain ⟨i, hi⟩ := hm T
      refine ⟨i, ?_⟩
      unfold BadAt at hi ⊢
      unfold liftVec at hi
      have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
      have hmul : (((i : ℕ) : ℤ) + 1) + (Q : ℤ) * m i =
          3 * (c' * (((i : ℕ) : ℤ) + 1) + (Q : ℤ) * k' i) := by
        rw [hk' i]; linear_combination hc'eq * (((i : ℕ) : ℤ) + 1)
      have heq : ((T * ((((i : ℕ) : ℤ) + 1) + (Q : ℤ) * m i) : ℤ) : ℝ) / ((9 * Q : ℕ) : ℝ) =
          ((T * (c' * (((i : ℕ) : ℤ) + 1) + (Q : ℤ) * k' i) : ℤ) : ℝ) / ((3 * Q : ℕ) : ℝ) := by
        rw [hmul]; push_cast; field_simp; ring
      rwa [heq] at hi
    have hwf_u : WitnessFree 17 (3 * Q)
        (fun i => u * (c' * (((i : ℕ) : ℤ) + 1) + (Q : ℤ) * k' i)) := by
      intro T
      obtain ⟨i, hi⟩ := hwf_c' (T * u)
      refine ⟨i, ?_⟩
      unfold BadAt at hi ⊢
      have heq : T * (u * (c' * (((i : ℕ) : ℤ) + 1) + (Q : ℤ) * k' i)) =
          T * u * (c' * (((i : ℕ) : ℤ) + 1) + (Q : ℤ) * k' i) := by ring
      rwa [heq]
    have hwf_uk : WitnessFreeLift 17 Q 3 (fun i => u * k' i) := by
      refine (witnessFree_congr (Nat.mul_pos (by decide) hQ) (fun i => ?_)).mp hwf_u
      unfold liftVec
      refine Int.modEq_iff_dvd.mpr ⟨v * (((i : ℕ) : ℤ) + 1), ?_⟩
      push_cast
      linear_combination -(huv) * (((i : ℕ) : ℤ) + 1)
    obtain ⟨j₁, hj₁⟩ := hQ3 (fun i => u * k' i) hwf_uk
    have hcu : c' * u ≡ 1 [ZMOD (3 : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨v * (Q : ℤ), by linear_combination -huv⟩
    refine ⟨j' + 3 * (c' * j₁), fun i => ?_⟩
    have hk_mod : k' i ≡ (c' * j₁) * (((i : ℕ) : ℤ) + 1) [ZMOD (3 : ℤ)] := by
      have h1 := (hj₁ i).mul_left c'
      have h2 := hcu.mul_right (k' i)
      rw [one_mul] at h2
      have heq1 : c' * (u * k' i) = c' * u * k' i := by ring
      have heq2 : c' * (j₁ * (((i : ℕ) : ℤ) + 1)) = (c' * j₁) * (((i : ℕ) : ℤ) + 1) := by ring
      rw [heq1, heq2] at h1
      exact h2.symm.trans h1
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hk_mod
    refine Int.modEq_iff_dvd.mpr ⟨q, ?_⟩
    rw [hk' i]
    linear_combination 3 * hq
  · -- Subcase A: `¬ 3 ∣ 1 + Q * j`, so exact `(1 + Q * a)` affine shift kills `m₁ mod 3`.
    let r : ℤ := (1 + (Q : ℤ) * j) % 3
    have hr_sq : r * (1 + (Q : ℤ) * j) ≡ 1 [ZMOD (3 : ℤ)] := by
      have hr12 : r = 1 ∨ r = 2 := by
        have h0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
        have h3 : r < 3 := Int.emod_lt_of_pos _ (by decide)
        have hne : r ≠ 0 := fun h => hdiv (Int.dvd_of_emod_eq_zero h)
        omega
      rcases hr12 with h1 | h2
      · show (r * (1 + (Q : ℤ) * j)) % 3 = 1 % 3
        rw [Int.mul_emod]
        dsimp only [r] at h1 ⊢
        rw [h1]; decide
      · show (r * (1 + (Q : ℤ) * j)) % 3 = 1 % 3
        rw [Int.mul_emod]
        dsimp only [r] at h2 ⊢
        rw [h2]; decide
    let a : ℤ := -j * r
    have hcoeff : (3 : ℤ) ∣ (j + a * (1 + (Q : ℤ) * j)) := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hr_sq
      exact ⟨j * q, by dsimp only [a]; linear_combination j * hq⟩
    have hunit3 : ¬ (3 : ℤ) ∣ (1 + (Q : ℤ) * a) := by
      intro ⟨q1, hq1⟩
      obtain ⟨q2, hq2⟩ := hcoeff
      have : (3 : ℤ) ∣ (1 : ℤ) := ⟨q1 * (1 + (Q : ℤ) * j) - (Q : ℤ) * q2, by
        linear_combination hq1 * (1 + (Q : ℤ) * j) - (Q : ℤ) * hq2⟩
      omega
    obtain ⟨c', hc'⟩ := inv_mod_9_of_not_dvd_3 hunit3
    let m₁ : Fin 17 → ℤ := fun i => (1 + (Q : ℤ) * a) * m i + a * (((i : ℕ) : ℤ) + 1)
    have hm₁_wf : WitnessFreeLift 17 Q 9 m₁ := by
      have h1 := witnessFreeLiftBase_concrete_affine (witnessFreeLiftBase_std_of_witnessFreeLift hm) a
      intro T
      obtain ⟨i, hi⟩ := h1 T
      refine ⟨i, ?_⟩
      unfold BadAt at hi ⊢
      unfold liftVec
      unfold liftVecBase stdBase at hi
      simpa [m₁] using hi
    have hm₁_div3 : ∀ i : Fin 17, ∃ k₁ : ℤ, m₁ i = 3 * k₁ := by
      intro i
      obtain ⟨q1, hq1⟩ := Int.modEq_iff_dvd.mp (hj i)
      obtain ⟨q2, hq2⟩ := hcoeff
      refine ⟨-(1 + (Q : ℤ) * a) * q1 + q2 * (((i : ℕ) : ℤ) + 1), ?_⟩
      dsimp only [m₁]
      linear_combination -(1 + (Q : ℤ) * a) * hq1 + hq2 * (((i : ℕ) : ℤ) + 1)
    choose k₁ hk₁ using hm₁_div3
    have hm₁_eq : m₁ = fun i => 3 * k₁ i := funext hk₁
    rw [hm₁_eq] at hm₁_wf
    have hk₁_wf : WitnessFreeLift 17 (3 * Q) 3 k₁ := witnessFreeLift_17_3_3Q_of_9_mul3 hm₁_wf
    obtain ⟨j₁, hj₁⟩ := h3Q3 k₁ hk₁_wf
    have hm₁_diag : DiagLift 17 9 m₁ := by
      refine ⟨3 * j₁, fun i => ?_⟩
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hj₁ i)
      refine Int.modEq_iff_dvd.mpr ⟨q, ?_⟩
      rw [hk₁ i]
      linear_combination 3 * hq
    exact diagLift_of_concrete_affine_unit_std hc' hm₁_diag

/-- Combine `d = 2`, `d = 3` at `Q`, and `d = 3` at `3 * Q` into full `HypTightH 17 Q`. -/
theorem hypTightH_17_of_d2_d3_3Q {Q : ℕ} (hQ : 0 < Q)
    (hd2 : ∀ m : Fin 17 → ℤ, WitnessFreeLift 17 Q 2 m → DiagLift 17 2 m)
    (hd3Q : ∀ m : Fin 17 → ℤ, WitnessFreeLift 17 Q 3 m → DiagLift 17 3 m)
    (hd3_3Q : ∀ k : Fin 17 → ℤ, WitnessFreeLift 17 (3 * Q) 3 k → DiagLift 17 3 k) :
    HypTightH 17 Q := by
  intro p hp hp18 m hm
  rcases factor_18_k18 hp hp18 with ⟨rfl, h2⟩ | ⟨rfl, h3⟩
  · rw [h2] at hm ⊢; exact hd2 m hm
  · rw [h3] at hm ⊢; exact diagLift_17_9_of_d3_Q_and_3Q hQ hd3Q hd3_3Q hm

/-! ### §2  Exact `(1 + Q * a)` Indexed Mask-Tree Soundness (`d = 2` & `d = 3`) -/

private theorem checkIndexedBoxTrie_get_k18 {K d : ℕ} {base : Fin K → ℕ} :
    ∀ (tbl : Trie8 IndexedBoxEntry) (idx : ℕ) (e : IndexedBoxEntry),
      checkIndexedBoxTrie K base d tbl = true →
      tbl.get idx = some e →
      checkIndexedBoxEntry K base d e = true
  | .empty, _, _, _, hget => by simp [Trie8.get] at hget
  | .node val c0 c1 c2 c3 c4 c5 c6 c7, idx, e, hchk, hget => by
    unfold checkIndexedBoxTrie at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hv, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    unfold Trie8.get at hget
    cases hbeq : Nat.beq idx 0 with
    | true =>
      rw [hbeq] at hget; dsimp only at hget; rw [hget] at hv; exact hv
    | false =>
      rw [hbeq] at hget; dsimp only at hget
      cases hmod : Nat.mod idx 8 with
      | zero => rw [hmod] at hget; exact checkIndexedBoxTrie_get_k18 c0 _ e h0 hget
      | succ n =>
        rw [hmod] at hget
        cases n with
        | zero => exact checkIndexedBoxTrie_get_k18 c1 _ e h1 hget
        | succ n => cases n with
          | zero => exact checkIndexedBoxTrie_get_k18 c2 _ e h2 hget
          | succ n => cases n with
            | zero => exact checkIndexedBoxTrie_get_k18 c3 _ e h3 hget
            | succ n => cases n with
              | zero => exact checkIndexedBoxTrie_get_k18 c4 _ e h4 hget
              | succ n => cases n with
                | zero => exact checkIndexedBoxTrie_get_k18 c5 _ e h5 hget
                | succ n => cases n with
                  | zero => exact checkIndexedBoxTrie_get_k18 c6 _ e h6 hget
                  | succ _ => exact checkIndexedBoxTrie_get_k18 c7 _ e h7 hget

private theorem bitIndex_inj_k18 {d i₁ r₁ i₂ r₂ : ℕ} (hr₁ : r₁ < d) (hr₂ : r₂ < d)
    (heq : i₁ * d + r₁ = i₂ * d + r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le r₁) hr₁
  have hdiv : (i₁ * d + r₁) / d = (i₂ * d + r₂) / d := congrArg (· / d) heq
  have hmod : (i₁ * d + r₁) % d = (i₂ * d + r₂) % d := congrArg (· % d) heq
  rw [Nat.mul_comm i₁ d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr₁, Nat.add_zero,
      Nat.mul_comm i₂ d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr₂, Nat.add_zero] at hdiv
  rw [Nat.mul_comm i₁ d, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁,
      Nat.mul_comm i₂ d, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hmod
  exact ⟨hdiv, hmod⟩

private theorem diagMaskAux_testBit_k18 {K d j : ℕ} {base : Fin K → ℕ} (hd : 0 < d) :
    ∀ (n : ℕ) (i : Fin K) (r : Fin d),
      (diagMaskAux K base d j n).testBit (i.1 * d + r.1) = true →
      r.1 = (j * base i) % d
  | 0, _, _, h => by simp [diagMaskAux] at h
  | n + 1, i, r, h => by
    unfold diagMaskAux at h
    split at h
    · rename_i hn
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hprev | hbit
      · exact diagMaskAux_testBit_k18 hd n i r hprev
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hbit
        obtain ⟨hi, hr⟩ := bitIndex_inj_k18 (Nat.mod_lt _ hd) r.2 hbit
        have hfin : (⟨n, hn⟩ : Fin K) = i := Fin.ext hi
        rw [← hfin, hr]
    · exact diagMaskAux_testBit_k18 hd n i r h

private theorem testBit_and_xor_k18 (a c b : ℕ) :
    (a &&& (a ^^^ c)).testBit b = (a.testBit b && !(c.testBit b)) := by
  rw [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit b <;> cases c.testBit b <;> rfl

private theorem shifted_dmask_testBit_k18 {d coord i r x : ℕ} (hr : r < d)
    (hx : ∀ k, d ≤ k → x.testBit k = false) :
    (x <<< (coord * d)).testBit (i * d + r) = (decide (i = coord) && x.testBit r) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hEq : i = coord
  · subst hEq
    have hle : i * d ≤ i * d + r := Nat.le_add_right _ _
    have hsub : i * d + r - i * d = r := Nat.add_sub_cancel_left _ _
    simp [hle, hsub]
  · simp only [decide_eq_false hEq, Bool.false_and]
    by_cases hlt : i < coord
    · have hnotle : ¬ (coord * d ≤ i * d + r) := by
        have h1 : (i + 1) * d ≤ coord * d := Nat.mul_le_mul_right d hlt
        rw [Nat.add_mul, one_mul] at h1; omega
      simp [hnotle]
    · have hgt : coord < i := by omega
      have hge : d ≤ i * d + r - coord * d := by
        have h1 : (coord + 1) * d ≤ i * d := Nat.mul_le_mul_right d hgt
        rw [Nat.add_mul, one_mul] at h1; omega
      rw [hx _ hge, Bool.and_false]

private theorem diagLiftBase_of_checkIndexedMaskTreeAux_k18 {K d Q : ℕ} {base : Fin K → ℕ}
    (hd : d ∣ K + 1) (hQ : 0 < Q) {tbl : Trie8 IndexedBoxEntry}
    (htbl : checkIndexedBoxTrie K base d tbl = true) {m₀ : Fin K → Fin d}
    (hm₀_wf : WitnessFreeLiftBase K Q d base (fun i => ((m₀ i).1 : ℤ))) :
    ∀ (t : IndexedMaskTree) (allowed : ℕ),
      (∀ i : Fin K, allowed.testBit (i.1 * d + (m₀ i).1) = true) →
      checkIndexedMaskTreeAux K base d Q tbl allowed t = true →
      ∃ j : Fin d, ∀ i : Fin K, (m₀ i).1 = (j.1 * base i) % d
  | .diag j, allowed, hm, ht => by
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
    unfold checkIndexedMaskTreeAux at ht
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at ht
    refine ⟨⟨j, ht.1⟩, fun i => ?_⟩
    have hbit := hm i
    have hzero := congrArg (fun x => x.testBit (i.1 * d + (m₀ i).1)) ht.2
    rw [testBit_and_xor_k18, hbit, Bool.true_and, Nat.zero_testBit, Bool.not_eq_false'] at hzero
    exact diagMaskAux_testBit_k18 hdpos K i (m₀ i) hzero
  | .witness idx k, allowed, hm, ht => by
    exfalso
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
    unfold checkIndexedMaskTreeAux at ht
    cases hget : tbl.get idx with
    | none => rw [hget] at ht; cases ht
    | some e =>
      rw [hget] at ht
      simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at ht
      obtain ⟨⟨hlo, hhi⟩, hdisj⟩ := ht
      have hentry := checkIndexedBoxTrie_get_k18 tbl idx e htbl hget
      unfold checkIndexedBoxEntry at hentry
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, allFin_eq_true] at hentry
      obtain ⟨⟨haDen, hbDen⟩, hall⟩ := hentry
      have hbox : checkConcreteBoxQBase K base Q d ⟨e.aNum, e.aDen, e.bNum, e.bDen, e.s, k⟩ = true := by
        unfold checkConcreteBoxQBase
        simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true]
        exact ⟨⟨⟨⟨⟨⟨hQ, hdpos⟩, haDen⟩, hbDen⟩, hlo⟩, hhi⟩,
          fun i => ⟨(hall i).1.1, (hall i).1.2⟩⟩
      obtain ⟨i, hi⟩ := concreteBoxQBase_hit hd hm₀_wf hbox
      dsimp only at hi
      have hrem : ((((K + 1) * base i * e.aNum / e.aDen : ℕ) : ℤ) +
          (e.s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * ((m₀ i).1 : ℤ)) % ((K + 1 : ℕ) : ℤ) =
          ((((K + 1) * base i * e.aNum / e.aDen + e.s * ((K + 1) / d) * (m₀ i).1) % (K + 1) : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hrem] at hi
      have hhit_i := (hall i).2 (m₀ i)
      have hcond : ((((K + 1) * base i * e.aNum / e.aDen + e.s * ((K + 1) / d) * (m₀ i).1) %
          (K + 1) == 0) ||
          (((K + 1) * base i * e.aNum / e.aDen + e.s * ((K + 1) / d) * (m₀ i).1) %
          (K + 1) == K)) = true := by
        rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
        rcases hi with h0 | hK
        · left; exact_mod_cast h0
        · right; exact_mod_cast hK
      simp only [hcond, ↓reduceIte] at hhit_i
      have hzero := congrArg (fun x => x.testBit (i.1 * d + (m₀ i).1)) hdisj
      rw [Nat.testBit_and, hm i, hhit_i, Nat.zero_testBit] at hzero
      cases hzero
  | .splitMask coord mask inMask outMask, allowed, hm, ht => by
    unfold checkIndexedMaskTreeAux at ht
    rw [Bool.and_eq_true] at ht
    have hm_hi : ∀ k, d ≤ k → (mask &&& (2 ^ d - 1)).testBit k = false := by
      intro k hk
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]; simp [Nat.not_lt.mpr hk]
    have hcomp_hi : ∀ k, d ≤ k → ((2 ^ d - 1) ^^^ (mask &&& (2 ^ d - 1))).testBit k = false := by
      intro k hk
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hm_hi k hk]; simp [Nat.not_lt.mpr hk]
    by_cases hcoord : coord < K
    · by_cases hmask : mask.testBit (m₀ ⟨coord, hcoord⟩).1 = true
      · refine diagLiftBase_of_checkIndexedMaskTreeAux_k18 hd hQ htbl hm₀_wf inMask _ ?_ ht.1
        intro i
        rw [testBit_and_xor_k18, hm i, Bool.true_and, shifted_dmask_testBit_k18 (m₀ i).2 hcomp_hi]
        by_cases hic : i.1 = coord
        · have hfin : i = ⟨coord, hcoord⟩ := Fin.ext hic
          subst hfin
          simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, (m₀ ⟨coord, hcoord⟩).2, hmask]
        · simp [hic]
      · have hfalse : mask.testBit (m₀ ⟨coord, hcoord⟩).1 = false := by
          cases h : mask.testBit (m₀ ⟨coord, hcoord⟩).1 <;> simp_all
        refine diagLiftBase_of_checkIndexedMaskTreeAux_k18 hd hQ htbl hm₀_wf outMask _ ?_ ht.2
        intro i
        rw [testBit_and_xor_k18, hm i, Bool.true_and, shifted_dmask_testBit_k18 (m₀ i).2 hm_hi]
        by_cases hic : i.1 = coord
        · have hfin : i = ⟨coord, hcoord⟩ := Fin.ext hic
          subst hfin
          simp [hfalse]
        · simp [hic]
    · refine diagLiftBase_of_checkIndexedMaskTreeAux_k18 hd hQ htbl hm₀_wf inMask _ ?_ ht.1
      intro i
      have hne : i.1 ≠ coord := by omega
      rw [testBit_and_xor_k18, hm i, Bool.true_and, shifted_dmask_testBit_k18 (m₀ i).2 hcomp_hi]
      simp [hne]

private theorem testBit_init_fixed0 {K d r0 : ℕ} (hK : 0 < K) (hr0 : r0 < d)
    {m₀ : Fin K → Fin d} (hm₀_0 : (m₀ ⟨0, hK⟩).1 = r0) (i : Fin K) :
    ((2 ^ (K * d) - 1) ^^^ ((2 ^ d - 1) ^^^ (1 <<< r0))).testBit (i.1 * d + (m₀ i).1) = true := by
  have hlt : i.1 * d + (m₀ i).1 < K * d := by
    have h1 : (i.1 + 1) * d ≤ K * d := Nat.mul_le_mul_right d i.2
    rw [Nat.add_mul, one_mul] at h1
    have := (m₀ i).2; omega
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hlt]
  by_cases h0 : i.1 = 0
  · have hi0 : i = ⟨0, hK⟩ := Fin.ext h0
    subst hi0
    simp only [Nat.zero_mul, Nat.zero_add, hm₀_0]
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hr0,
      Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true rfl]
    rfl
  · have hged : d ≤ i.1 * d + (m₀ i).1 := by
      have h1 : 1 * d ≤ i.1 * d := Nat.mul_le_mul_right d (Nat.pos_of_ne_zero h0)
      omega
    have h1 : (2 ^ d - 1).testBit (i.1 * d + (m₀ i).1) = false := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
    have h2 : (1 <<< r0).testBit (i.1 * d + (m₀ i).1) = false := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    rw [Nat.testBit_xor, h1, h2]
    rfl

private theorem diagLift_of_mod_diag_k18 {K d : ℕ} {m : Fin K → ℤ} {m₀ : Fin K → Fin d}
    (hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m i [ZMOD (d : ℤ)])
    (j : ℕ) (hj : ∀ i : Fin K, (m₀ i).1 = (j * stdBase K i) % d) :
    DiagLift K d m := by
  refine ⟨(j : ℤ), fun i => ?_⟩
  have h1 : ((m₀ i).1 : ℤ) = (((j * (i.1 + 1)) % d : ℕ) : ℤ) := by
    exact_mod_cast hj i
  have h2 : (((j * (i.1 + 1)) % d : ℕ) : ℤ) ≡ (j : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (d : ℤ)] := by
    show (((j * (i.1 + 1)) % d : ℕ) : ℤ) % (d : ℤ) = ((j : ℤ) * (((i : ℕ) : ℤ) + 1)) % (d : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl
  exact (hm₀_mod i).symm.trans (h1 ▸ h2)

/-- Soundness of `×2` zero-0 `checkZero0IndexedMaskTree` for `k = 18, d = 2` and even `Q`. -/
theorem diagLift_17_2_of_zero0_even {Q : ℕ} (hQ : 0 < Q) (hQeven : 2 ∣ Q)
    {tbl : Trie8 IndexedBoxEntry}
    (htbl : checkIndexedBoxTrie 17 (stdBase 17) 2 tbl = true)
    {t : IndexedMaskTree} (ht : checkZero0IndexedMaskTree 17 2 Q tbl t = true)
    {m : Fin 17 → ℤ} (hm : WitnessFreeLift 17 Q 2 m) :
    DiagLift 17 2 m := by
  obtain ⟨Q', rfl⟩ := hQeven
  let a : ℤ := -m ⟨0, by decide⟩
  let m₁ : Fin 17 → ℤ := fun i => (1 + ((2 * Q' : ℕ) : ℤ) * a) * m i + a * (((i : ℕ) : ℤ) + 1)
  have hunit : (1 + ((2 * Q' : ℕ) : ℤ) * a) * 1 ≡ 1 [ZMOD (2 : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-(Q' : ℤ) * a, by push_cast; ring⟩
  have hm₁_wf : WitnessFreeLiftBase 17 (2 * Q') 2 (stdBase 17) m₁ := by
    have h := witnessFreeLiftBase_concrete_affine (witnessFreeLiftBase_std_of_witnessFreeLift hm) a
    convert h using 1; funext i; simp [m₁, stdBase]
  let m₀ : Fin 17 → Fin 2 := fun i =>
    ⟨(m₁ i % 2).toNat, by
      have h0 : 0 ≤ m₁ i % 2 := Int.emod_nonneg _ (by decide)
      have h2 : m₁ i % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
      omega⟩
  have hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m₁ i [ZMOD (2 : ℤ)] := fun i => by
    show ((m₀ i).1 : ℤ) % 2 = m₁ i % 2
    have h0 : 0 ≤ m₁ i % 2 := Int.emod_nonneg _ (by decide)
    simp only [m₀]; rw [Int.toNat_of_nonneg h0, Int.emod_emod]
  have hm₀_wf : WitnessFreeLiftBase 17 (2 * Q') 2 (stdBase 17) (fun i => ((m₀ i).1 : ℤ)) :=
    (witnessFreeLiftBase_congr (by decide) hQ hm₀_mod).mpr hm₁_wf
  have hm₀_0 : (m₀ ⟨0, by decide⟩).1 = 0 := by
    have hm10 : m₁ ⟨0, by decide⟩ = 2 * ((Q' : ℤ) * a * m ⟨0, by decide⟩) := by
      dsimp only [m₁, a]; push_cast; ring
    dsimp only [m₀]; rw [hm10]; simp
  have hall := fun i => testBit_init_fixed0 (by decide : 0 < 17) (by decide : 0 < 2) hm₀_0 i
  obtain ⟨j, hj⟩ := diagLiftBase_of_checkIndexedMaskTreeAux_k18
    (by decide : 2 ∣ 18) hQ htbl hm₀_wf t _ hall ht
  exact diagLift_of_concrete_affine_unit_std hunit (diagLift_of_mod_diag_k18 hm₀_mod j.1 hj)

/-- Soundness of `×3` zero-0 `checkZero0IndexedMaskTree` for `k = 18, d = 3` and `3 ∣ Q`. -/
theorem diagLift_17_3_of_zero0_dvd3 {Q : ℕ} (hQ : 0 < Q) (hQ3 : 3 ∣ Q)
    {tbl : Trie8 IndexedBoxEntry}
    (htbl : checkIndexedBoxTrie 17 (stdBase 17) 3 tbl = true)
    {t : IndexedMaskTree} (ht : checkZero0IndexedMaskTree 17 3 Q tbl t = true)
    {m : Fin 17 → ℤ} (hm : WitnessFreeLift 17 Q 3 m) :
    DiagLift 17 3 m := by
  obtain ⟨Q', rfl⟩ := hQ3
  let a : ℤ := -m ⟨0, by decide⟩
  let m₁ : Fin 17 → ℤ := fun i => (1 + ((3 * Q' : ℕ) : ℤ) * a) * m i + a * (((i : ℕ) : ℤ) + 1)
  have hunit : (1 + ((3 * Q' : ℕ) : ℤ) * a) * 1 ≡ 1 [ZMOD (3 : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-(Q' : ℤ) * a, by push_cast; ring⟩
  have hm₁_wf : WitnessFreeLiftBase 17 (3 * Q') 3 (stdBase 17) m₁ := by
    have h := witnessFreeLiftBase_concrete_affine (witnessFreeLiftBase_std_of_witnessFreeLift hm) a
    convert h using 1; funext i; simp [m₁, stdBase]
  let m₀ : Fin 17 → Fin 3 := fun i =>
    ⟨(m₁ i % 3).toNat, by
      have h0 : 0 ≤ m₁ i % 3 := Int.emod_nonneg _ (by decide)
      have h3 : m₁ i % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
      omega⟩
  have hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m₁ i [ZMOD (3 : ℤ)] := fun i => by
    show ((m₀ i).1 : ℤ) % 3 = m₁ i % 3
    have h0 : 0 ≤ m₁ i % 3 := Int.emod_nonneg _ (by decide)
    simp only [m₀]; rw [Int.toNat_of_nonneg h0, Int.emod_emod]
  have hm₀_wf : WitnessFreeLiftBase 17 (3 * Q') 3 (stdBase 17) (fun i => ((m₀ i).1 : ℤ)) :=
    (witnessFreeLiftBase_congr (by decide) hQ hm₀_mod).mpr hm₁_wf
  have hm₀_0 : (m₀ ⟨0, by decide⟩).1 = 0 := by
    have hm10 : m₁ ⟨0, by decide⟩ = 3 * ((Q' : ℤ) * a * m ⟨0, by decide⟩) := by
      dsimp only [m₁, a]; push_cast; ring
    dsimp only [m₀]; rw [hm10]; simp
  have hall := fun i => testBit_init_fixed0 (by decide : 0 < 17) (by decide : 0 < 3) hm₀_0 i
  obtain ⟨j, hj⟩ := diagLiftBase_of_checkIndexedMaskTreeAux_k18
    (by decide : 3 ∣ 18) hQ htbl hm₀_wf t _ hall ht
  exact diagLift_of_concrete_affine_unit_std hunit (diagLift_of_mod_diag_k18 hm₀_mod j.1 hj)

/-- Branch-B indexed mask-tree checker for `k = 18, d = 3, 3 ∤ Q`: fixes `m₀ 0 = 3 - Q % 3`. -/
def checkBranchBIndexedMaskTree17 (Q : ℕ) (tbl : Trie8 IndexedBoxEntry) (t : IndexedMaskTree) : Bool :=
  let r0 := 3 - Q % 3
  let init := (2 ^ (17 * 3) - 1) ^^^ ((2 ^ 3 - 1) ^^^ (1 <<< r0))
  checkIndexedMaskTreeAux 17 (stdBase 17) 3 Q tbl init t

/-- Soundness of exact 2-branch `(1 + Q * a)` `IndexedMaskTree` verification for `k = 18, d = 3, 3 ∤ Q`. -/
theorem diagLift_17_3_of_twoBranch {Q : ℕ} (hQ : 0 < Q) (hQndvd : Q % 3 ≠ 0)
    {tbl : Trie8 IndexedBoxEntry}
    (htbl : checkIndexedBoxTrie 17 (stdBase 17) 3 tbl = true)
    {tA tB : IndexedMaskTree}
    (htA : checkZero0IndexedMaskTree 17 3 Q tbl tA = true)
    (htB : checkBranchBIndexedMaskTree17 Q tbl tB = true)
    {m : Fin 17 → ℤ} (hm : WitnessFreeLift 17 Q 3 m) :
    DiagLift 17 3 m := by
  by_cases hdiv : (3 : ℤ) ∣ ((Q : ℤ) * m ⟨0, by decide⟩ + 1)
  · -- Branch B: `Q * m 0 + 1 ≡ 0 [ZMOD 3]`, so `m 0 % 3 = 3 - Q % 3`.
    let m₀ : Fin 17 → Fin 3 := fun i =>
      ⟨(m i % 3).toNat, by
        have h0 : 0 ≤ m i % 3 := Int.emod_nonneg _ (by decide)
        have h3 : m i % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
        omega⟩
    have hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m i [ZMOD (3 : ℤ)] := fun i => by
      show ((m₀ i).1 : ℤ) % 3 = m i % 3
      have h0 : 0 ≤ m i % 3 := Int.emod_nonneg _ (by decide)
      simp only [m₀]; rw [Int.toNat_of_nonneg h0, Int.emod_emod]
    have hm₀_wf : WitnessFreeLiftBase 17 Q 3 (stdBase 17) (fun i => ((m₀ i).1 : ℤ)) :=
      (witnessFreeLiftBase_congr (by decide) hQ hm₀_mod).mpr (witnessFreeLiftBase_std_of_witnessFreeLift hm)
    have hr0_lt : 3 - Q % 3 < 3 := by omega
    have hm₀_0 : (m₀ ⟨0, by decide⟩).1 = 3 - Q % 3 := by
      have hmod0 : ((Q : ℤ) * ((m₀ ⟨0, by decide⟩).1 : ℤ) + 1) % 3 = 0 := by
        have h1 : (Q : ℤ) * ((m₀ ⟨0, by decide⟩).1 : ℤ) + 1 ≡ (Q : ℤ) * m ⟨0, by decide⟩ + 1 [ZMOD (3 : ℤ)] :=
          ((hm₀_mod ⟨0, by decide⟩).mul_left (Q : ℤ)).add_right 1
        have h2 : (Q : ℤ) * m ⟨0, by decide⟩ + 1 ≡ 0 [ZMOD (3 : ℤ)] :=
          Int.modEq_zero_iff_dvd.mpr hdiv
        exact h1.trans h2
      have hnat : (Q * (m₀ ⟨0, by decide⟩).1 + 1) % 3 = 0 := by exact_mod_cast hmod0
      have hlt3 := (m₀ ⟨0, by decide⟩).2
      have hm_cases : (m₀ ⟨0, by decide⟩).1 = 0 ∨ (m₀ ⟨0, by decide⟩).1 = 1 ∨ (m₀ ⟨0, by decide⟩).1 = 2 := by omega
      have hQ12 : Q % 3 = 1 ∨ Q % 3 = 2 := by omega
      rcases hm_cases with hm0 | hm1 | hm2
      · rw [hm0] at hnat ⊢; rcases hQ12 with hq1 | hq2 <;> omega
      · rw [hm1] at hnat ⊢; rcases hQ12 with hq1 | hq2 <;> omega
      · rw [hm2] at hnat ⊢; rcases hQ12 with hq1 | hq2 <;> omega
    have hall := fun i => testBit_init_fixed0 (by decide : 0 < 17) hr0_lt hm₀_0 i
    obtain ⟨j, hj⟩ := diagLiftBase_of_checkIndexedMaskTreeAux_k18
      (by decide : 3 ∣ 18) hQ htbl hm₀_wf tB _ hall htB
    exact diagLift_of_mod_diag_k18 hm₀_mod j.1 hj
  · -- Branch A: `¬ 3 ∣ (Q * m 0 + 1)` -> exact `(1 + Q * a)` shift maps `m 0` to `0 mod 3`.
    let y0 : ℤ := (Q : ℤ) * m ⟨0, by decide⟩ + 1
    let r : ℤ := y0 % 3
    have hr_sq : r * y0 ≡ 1 [ZMOD (3 : ℤ)] := by
      have hr12 : r = 1 ∨ r = 2 := by
        have h0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
        have h3 : r < 3 := Int.emod_lt_of_pos _ (by decide)
        have hne : r ≠ 0 := fun h => hdiv (Int.dvd_of_emod_eq_zero h)
        omega
      rcases hr12 with h1 | h2
      · show (r * y0) % 3 = 1 % 3
        rw [Int.mul_emod]; dsimp only [r] at h1 ⊢; rw [h1]; decide
      · show (r * y0) % 3 = 1 % 3
        rw [Int.mul_emod]; dsimp only [r] at h2 ⊢; rw [h2]; decide
    let a : ℤ := -m ⟨0, by decide⟩ * r
    have hm10_mod : (1 + (Q : ℤ) * a) * m ⟨0, by decide⟩ + a ≡ 0 [ZMOD (3 : ℤ)] := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hr_sq
      refine Int.modEq_iff_dvd.mpr ⟨-m ⟨0, by decide⟩ * q, ?_⟩
      dsimp only [a, y0] at hq ⊢; linear_combination -m ⟨0, by decide⟩ * hq
    have hunit : (1 + (Q : ℤ) * a) * y0 ≡ 1 [ZMOD (3 : ℤ)] := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hm10_mod
      refine Int.modEq_iff_dvd.mpr ⟨(Q : ℤ) * q, ?_⟩
      dsimp only [y0]; linear_combination (Q : ℤ) * hq
    let m₁ : Fin 17 → ℤ := fun i => (1 + (Q : ℤ) * a) * m i + a * (((i : ℕ) : ℤ) + 1)
    have hm₁_wf : WitnessFreeLiftBase 17 Q 3 (stdBase 17) m₁ := by
      have h := witnessFreeLiftBase_concrete_affine (witnessFreeLiftBase_std_of_witnessFreeLift hm) a
      convert h using 1; funext i; simp [m₁, stdBase]
    let m₀ : Fin 17 → Fin 3 := fun i =>
      ⟨(m₁ i % 3).toNat, by
        have h0 : 0 ≤ m₁ i % 3 := Int.emod_nonneg _ (by decide)
        have h3 : m₁ i % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
        omega⟩
    have hm₀_mod : ∀ i, ((m₀ i).1 : ℤ) ≡ m₁ i [ZMOD (3 : ℤ)] := fun i => by
      show ((m₀ i).1 : ℤ) % 3 = m₁ i % 3
      have h0 : 0 ≤ m₁ i % 3 := Int.emod_nonneg _ (by decide)
      simp only [m₀]; rw [Int.toNat_of_nonneg h0, Int.emod_emod]
    have hm₀_wf : WitnessFreeLiftBase 17 Q 3 (stdBase 17) (fun i => ((m₀ i).1 : ℤ)) :=
      (witnessFreeLiftBase_congr (by decide) hQ hm₀_mod).mpr hm₁_wf
    have hm₀_0 : (m₀ ⟨0, by decide⟩).1 = 0 := by
      have h0 : m₁ ⟨0, by decide⟩ % 3 = 0 := by
        simpa [m₁, Int.ModEq] using hm10_mod
      dsimp only [m₀]; rw [h0]; rfl
    have hall := fun i => testBit_init_fixed0 (by decide : 0 < 17) (by decide : 0 < 3) hm₀_0 i
    obtain ⟨j, hj⟩ := diagLiftBase_of_checkIndexedMaskTreeAux_k18
      (by decide : 3 ∣ 18) hQ htbl hm₀_wf tA _ hall htA
    exact diagLift_of_concrete_affine_unit_std hunit (diagLift_of_mod_diag_k18 hm₀_mod j.1 hj)

/-- Unified `k = 18` concrete-`Q` certificate record closing BOTH `d = 2` and `d = 9 = 3²`. -/
structure K18ConcreteCert where
  Q : ℕ
  tD2 : IndexedMaskTree
  tD3A : IndexedMaskTree
  tD3B : Option IndexedMaskTree
  tD3_3Q : Option IndexedMaskTree

/-- Pure-kernel verifier for one `K18ConcreteCert` entry. -/
def checkK18ConcreteCert (tbl2 tbl3 : Trie8 IndexedBoxEntry) (c : K18ConcreteCert) : Bool :=
  Nat.blt 0 c.Q &&
  (if c.Q % 2 == 0 then checkZero0IndexedMaskTree 17 2 c.Q tbl2 c.tD2
   else checkIndexedMaskTree 17 2 c.Q tbl2 c.tD2) &&
  checkZero0IndexedMaskTree 17 3 c.Q tbl3 c.tD3A &&
  (if c.Q % 3 == 0 then true
   else match c.tD3B with
     | some tB => checkBranchBIndexedMaskTree17 c.Q tbl3 tB
     | none => false) &&
  (if Nat.ble 1621 (3 * c.Q) then true
   else match c.tD3_3Q with
     | some t3Q => checkZero0IndexedMaskTree 17 3 (3 * c.Q) tbl3 t3Q
     | none => false)

/-- Soundness of `checkK18ConcreteCert`: yields full unconditional `HypTightH 17 c.Q`. -/
theorem hypTightH_17_of_checkK18ConcreteCert {tbl2 tbl3 : Trie8 IndexedBoxEntry}
    (htbl2 : checkIndexedBoxTrie 17 (stdBase 17) 2 tbl2 = true)
    (htbl3 : checkIndexedBoxTrie 17 (stdBase 17) 3 tbl3 = true)
    {c : K18ConcreteCert} (hc : checkK18ConcreteCert tbl2 tbl3 c = true) :
    HypTightH 17 c.Q := by
  unfold checkK18ConcreteCert at hc
  simp only [Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨hQ, hd2c⟩, hd3Ac⟩, hd3Bc⟩, hd3_3Qc⟩ := hc
  refine hypTightH_17_of_d2_d3_3Q hQ ?_ ?_ ?_
  · intro m hm
    by_cases heven : c.Q % 2 = 0
    · simp only [heven, beq_self_eq_true, ↓reduceIte] at hd2c
      exact diagLift_17_2_of_zero0_even hQ (Nat.dvd_of_mod_eq_zero heven) htbl2 hd2c hm
    · simp only [beq_false_of_ne heven, Bool.false_eq_true, ↓reduceIte] at hd2c
      exact diagLift_of_checkIndexedMaskTree (by decide : 2 ∣ 18) hQ htbl2 hd2c hm
  · intro m hm
    by_cases h3 : c.Q % 3 = 0
    · exact diagLift_17_3_of_zero0_dvd3 hQ (Nat.dvd_of_mod_eq_zero h3) htbl3 hd3Ac hm
    · simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte] at hd3Bc
      cases hopt : c.tD3B with
      | none => rw [hopt] at hd3Bc; cases hd3Bc
      | some tB =>
        rw [hopt] at hd3Bc
        exact diagLift_17_3_of_twoBranch hQ h3 htbl3 hd3Ac hd3Bc hm
  · intro k hk
    by_cases hge : 1621 ≤ 3 * c.Q
    · exact diagLift_17_3_ge1621 hge hk
    · have hble : Nat.ble 1621 (3 * c.Q) = false := by
        cases hb : Nat.ble 1621 (3 * c.Q)
        · rfl
        · rw [Nat.ble_eq] at hb; omega
      rw [hble] at hd3_3Qc
      simp only [Bool.false_eq_true, ↓reduceIte] at hd3_3Qc
      cases hopt : c.tD3_3Q with
      | none => rw [hopt] at hd3_3Qc; cases hd3_3Qc
      | some t3Q =>
        rw [hopt] at hd3_3Qc
        exact diagLift_17_3_of_zero0_dvd3 (by omega) (Nat.dvd_mul_right 3 c.Q) htbl3 hd3_3Qc hk

private theorem hypTightH_17_of_batch {tbl2 tbl3 : Trie8 IndexedBoxEntry}
    (htbl2 : checkIndexedBoxTrie 17 (stdBase 17) 2 tbl2 = true)
    (htbl3 : checkIndexedBoxTrie 17 (stdBase 17) 3 tbl3 = true)
    {certs : List K18ConcreteCert}
    (hall : certs.all (checkK18ConcreteCert tbl2 tbl3) = true)
    {Q : ℕ} (hmem : Q ∈ certs.map K18ConcreteCert.Q) :
    HypTightH 17 Q := by
  rw [List.mem_map] at hmem
  obtain ⟨c, hc_mem, rfl⟩ := hmem
  rw [List.all_eq_true] at hall
  exact hypTightH_17_of_checkK18ConcreteCert htbl2 htbl3 (hall c hc_mem)
"""


def emit_k18_lean(
    out_path: Path,
    max_prime: int = 773,
    batch_size: int = 16,
    badalls0_q: int = 1290,
    workers: int = 4,
) -> Dict[str, object]:
    t0 = time.time()
    ivs = sq0.get_intervals_base(K, BASE)
    primes = ecq.primes_in(19, max_prime)
    moduli = sorted(set(k18_concrete_q_for_prime(p)[1] for p in primes))
    print(f"[emit_k18] Building certs for {len(primes)} primes in [19, {max_prime}] ({len(moduli)} distinct moduli)...", flush=True)

    with ThreadPoolExecutor(max_workers=workers) as ex:
        certs = list(ex.map(lambda q: build_cert_for_q(q, ivs), moduli))

    print(f"[emit_k18] Built all {len(certs)} moduli in {time.time() - t0:.2f}s. Deduplicating boxes...", flush=True)

    box2_map: Dict[Tuple[int, int, int, int, int], int] = {}
    box3_map: Dict[Tuple[int, int, int, int, int], int] = {}
    tot_d2 = 0
    tot_d3a = 0
    tot_d3b = 0
    tot_d3_3q = 0
    for c in certs:
        t2: ecq.MaskNode = c["t2"]  # type: ignore
        t3a: ecq.MaskNode = c["t3a"]  # type: ignore
        t3b: Optional[ecq.MaskNode] = c["t3b"]  # type: ignore
        t3_3q: Optional[ecq.MaskNode] = c["t3_3q"]  # type: ignore
        tot_d2 += t2.size()
        tot_d3a += t3a.size()
        collect_boxes_from_tree(t2, box2_map)
        collect_boxes_from_tree(t3a, box3_map)
        if t3b is not None:
            tot_d3b += t3b.size()
            collect_boxes_from_tree(t3b, box3_map)
        if t3_3q is not None:
            tot_d3_3q += t3_3q.size()
            collect_boxes_from_tree(t3_3q, box3_map)

    boxes2 = sorted(box2_map.keys())
    boxes3 = sorted(box3_map.keys())
    idx2 = {k: i for i, k in enumerate(boxes2)}
    idx3 = {k: i for i, k in enumerate(boxes3)}

    print(
        f"[emit_k18] Unique boxes: d=2 -> {len(boxes2)}, d=3 -> {len(boxes3)}; "
        f"nodes: d2={tot_d2:,}, d3A={tot_d3a:,}, d3B={tot_d3b:,}, d3(3Q)={tot_d3_3q:,} "
        f"(grand total {tot_d2 + tot_d3a + tot_d3b + tot_d3_3q:,})",
        flush=True,
    )

    # Build flagship BadAllS0 non-coprime 6|Q closure
    ts2_b, ts3_b = build_badalls0_flagship(badalls0_q, ivs)
    b2_nodes = sum(t.size() for t in ts2_b)
    b3_nodes = sum(t.size() for t in ts3_b)
    print(f"[emit_k18] Flagship BadAllS0 Q={badalls0_q} (6|Q): d2={b2_nodes} nodes, d3={b3_nodes} nodes", flush=True)

    lines: List[str] = [LEAN_HEADER]

    # §3 Deduplicated Box Tries
    lines.append("/-! ### §3  Deduplicated `d = 2` and `d = 3` `IndexedBoxEntry` Tries -/\n")
    t2_lines, tbl2_name = emit_indexed_box_trie_defs("k18D2BoxTrie", 2, boxes2)
    lines.extend(t2_lines)
    lines.append("")
    t3_lines, tbl3_name = emit_indexed_box_trie_defs("k18D3BoxTrie", 3, boxes3)
    lines.extend(t3_lines)
    lines.append("")

    # §4 Batched Concrete-Q Certificates (all 130 moduli)
    lines.append(
        f"/-! ### §4  Complete Pure-Kernel `k = 18` Concrete-`Q` Closures ({len(certs)} Moduli, All Primes `p ∈ [19, {max_prime}]`) -/\n"
    )
    batches: List[List[Dict[str, object]]] = [
        certs[i : i + batch_size] for i in range(0, len(certs), batch_size)
    ]
    batch_names: List[str] = []
    for bi, batch in enumerate(batches):
        bname = f"k18Certs_b{bi}"
        vname = f"{bname}_valid"
        batch_names.append(bname)
        lines.append(f"private noncomputable def {bname} : List K18ConcreteCert := [")
        for ci, c in enumerate(batch):
            Q = c["Q"]
            s2 = c["t2"].to_indexed_lean(idx2)  # type: ignore
            s3a = c["t3a"].to_indexed_lean(idx3)  # type: ignore
            s3b = f"(some ({c['t3b'].to_indexed_lean(idx3)}))" if c["t3b"] is not None else "none"  # type: ignore
            s3_3q = f"(some ({c['t3_3q'].to_indexed_lean(idx3)}))" if c["t3_3q"] is not None else "none"  # type: ignore
            comma = "," if ci + 1 < len(batch) else ""
            lines.append(f"  ⟨{Q}, {s2}, {s3a}, {s3b}, {s3_3q}⟩{comma}")
        lines.append("]")
        lines.append(
            f"private theorem {vname} : {bname}.all (checkK18ConcreteCert {tbl2_name} {tbl3_name}) = true := by decide +kernel\n"
        )

    # Master concrete moduli list and unified HypTightH + HasLR theorems
    lines.append(f"/-- All {len(moduli)} pure-kernel certified `k = 18` concrete-`Q` moduli (covering all primes `p ∈ [19, {max_prime}]`). -/")
    mod_str = ", ".join(str(q) for q in moduli)
    lines.append(f"def k18ConcreteModuli : List ℕ := [{mod_str}]\n")

    # Build batch list membership equivalence
    concat_expr = " ++ ".join(f"{b}.map K18ConcreteCert.Q" for b in batch_names)
    lines.append(f"private theorem k18ConcreteModuli_eq : k18ConcreteModuli = {concat_expr} := by decide +kernel\n")

    lines.append(
        "/-- **Main Bulk `k = 18` Concrete-`Q` Closure:** every modulus `Q ∈ k18ConcreteModuli`\n"
        "satisfies full unconditional `HypTightH 17 Q` (both `d = 2` and `d = 9 = 3²`). -/\n"
        "theorem hypTightH_17_of_mem_concreteModuli {Q : ℕ} (hmem : Q ∈ k18ConcreteModuli) :\n"
        "    HypTightH 17 Q := by\n"
        "  rw [k18ConcreteModuli_eq] at hmem"
    )
    # Unpack List.mem_append chain
    n_b = len(batch_names)
    if n_b == 1:
        lines.append(f"  exact hypTightH_17_of_batch {tbl2_name}_valid {tbl3_name}_valid {batch_names[0]}_valid hmem")
    else:
        lines.append("  simp only [List.mem_append] at hmem")
        # Build nested rcases
        # In Lean, (a ++ b ++ c) associates left: (((a ∨ b) ∨ c) ∨ ...)
        pat = "h0"
        for i in range(1, n_b):
            pat = f"({pat} | h{i})"
        lines.append(f"  rcases hmem with {pat}")
        for i in range(n_b):
            lines.append(
                f"  · exact hypTightH_17_of_batch {tbl2_name}_valid {tbl3_name}_valid {batch_names[i]}_valid h{i}"
            )
    lines.append("")

    lines.append(
        "/-- **Unified `k = 18` Concrete-`Q` `HasLR` Closure (with Divisibility Lifting):**\n"
        "if `Q₁ ∈ k18ConcreteModuli` and `Q₁ ∣ Q₂`, every primitive tight lift of `k = 18` mod `Q₂`\n"
        "satisfies `LonelyRunner.HasLR v`. -/\n"
        "theorem hasLR_tightLift17_of_dvd_mem_concreteModuli {Q₁ Q₂ : ℕ}\n"
        "    (hmem : Q₁ ∈ k18ConcreteModuli) (hdvd : Q₁ ∣ Q₂) {v : Fin 17 → ℕ}\n"
        "    (hgcd : speedGcd v = 1) (hlift : IsTightLift 17 Q₂ (fun i => (v i : ℤ))) :\n"
        "    HasLR v :=\n"
        "  hasLR_tightLift_of_dvd hdvd (hypTightH_17_of_mem_concreteModuli hmem) hgcd hlift\n"
    )

    # Named flagship corollaries
    flagships = [
        (158, "global minimum `Q = 158 = 2 · 79` (`10.26×` below asymptotic `Q₀ = 1621`)"),
        (173, "lowest `L = 1` prime `Q = 173` (`9.37×` below asymptotic `Q₀ = 1621`)"),
        (337, "start of the consecutive `L = 1` top-prime block (`p ≥ 337`)"),
        (422, "floor-boundary prime `p = 211` at `L = 2` (`Q = 422`, vs `L = 8, Q = 1688`)"),
        (508, "floor prime `p = 127` at `L = 4` (`Q = 508`, vs `L = 16, Q = 2032`)"),
    ]
    for q, desc in flagships:
        lines.append(f"/-- Full `HypTightH 17 {q}`: {desc}. -/")
        lines.append(f"theorem hypTightH_17_{q} : HypTightH 17 {q} :=")
        lines.append(f"  hypTightH_17_of_mem_concreteModuli (by decide : {q} ∈ k18ConcreteModuli)\n")
        lines.append(f"/-- Every primitive tight lift of `k = 18` modulo `{q}` satisfies `HasLR v`. -/")
        lines.append(f"theorem hasLR_tightLift17_{q} {{v : Fin 17 → ℕ}} (hgcd : speedGcd v = 1)")
        lines.append(f"    (hlift : IsTightLift 17 {q} (fun i => (v i : ℤ))) : HasLR v :=")
        lines.append(f"  tight_lift_hasLR_of_H_nat hypTightH_17_{q} hgcd hlift\n")

    # §5 Flagship Theorem 1B (BadAllS0) Non-Coprime 6 | Q Full Closure
    lines.append(
        f"/-! ### §5  Theorem 1B (`BadAllS₀`) Non-Coprime `6 ∣ Q` Full Closure (`Q = {badalls0_q} < 1621`) -/\n"
    )
    lines.append(
        f"private noncomputable def badAllS0Trees_17_2_{badalls0_q} : Fin 16 → TightMaskTree 17 := fun idx =>\n"
        f"  match idx.1 with"
    )
    for idx, tr in enumerate(ts2_b):
        lines.append(f"  | {idx} => {tr.to_tight_lean(0).replace(chr(10), ' ')}")
    lines.append("  | _ => .diag 0")
    lines.append("")
    lines.append(
        f"private theorem badAllS0Trees_17_2_{badalls0_q}_valid :\n"
        f"    checkNormMaskTreesBadAllS0 17 2 {badalls0_q} badAllS0Trees_17_2_{badalls0_q} = true := by decide +kernel\n"
    )
    lines.append(
        f"private noncomputable def badAllS0Trees_17_3_{badalls0_q} : Fin 16 → TightMaskTree 17 := fun idx =>\n"
        f"  match idx.1 with"
    )
    for idx, tr in enumerate(ts3_b):
        lines.append(f"  | {idx} => {tr.to_tight_lean(0).replace(chr(10), ' ')}")
    lines.append("  | _ => .diag 0")
    lines.append("")
    lines.append(
        f"private theorem badAllS0Trees_17_3_{badalls0_q}_valid :\n"
        f"    checkNormMaskTreesBadAllS0 17 3 {badalls0_q} badAllS0Trees_17_3_{badalls0_q} = true := by decide +kernel\n"
    )
    lines.append(
        f"/-- Unconditional `BadAllS₀` (Theorem 1B) non-coprime `d = 2` closure at `Q = {badalls0_q}` (`2 ∣ {badalls0_q}`). -/\n"
        f"theorem diagLift_17_2_{badalls0_q}_badAllS0 {{m : Fin 17 → ℤ}}\n"
        f"    (hm : WitnessFreeLift 17 {badalls0_q} 2 m) : DiagLift 17 2 m :=\n"
        f"  diagLift_of_badAllS0_norm (by decide) (by decide : Nat.Prime 2) (by decide : 2 ∣ 18)\n"
        f"    (by decide) badAllS0Trees_17_2_{badalls0_q}_valid hm\n"
    )
    lines.append(
        f"/-- Unconditional `BadAllS₀` (Theorem 1B) non-coprime `d = 3` closure at `Q = {badalls0_q}` (`3 ∣ {badalls0_q}`). -/\n"
        f"theorem diagLift_17_3_{badalls0_q}_badAllS0 {{m : Fin 17 → ℤ}}\n"
        f"    (hm : WitnessFreeLift 17 {badalls0_q} 3 m) : DiagLift 17 3 m :=\n"
        f"  diagLift_of_badAllS0_norm (by decide) (by decide : Nat.Prime 3) (by decide : 3 ∣ 18)\n"
        f"    (by decide) badAllS0Trees_17_3_{badalls0_q}_valid hm\n"
    )
    lines.append(
        f"/-- Full unconditional `HypTightH 17 {badalls0_q}` via Theorem 1B (`BadAllS₀`, `6 ∣ {badalls0_q}`, `< 1621`)\n"
        f"plus Concrete-`Q` Prime-Power Collapse (`3 · {badalls0_q} = {3 * badalls0_q} ≥ 1621`). -/\n"
        f"theorem hypTightH_17_{badalls0_q}_badAllS0 : HypTightH 17 {badalls0_q} :=\n"
        f"  hypTightH_17_of_d2_d3_3Q (by decide)\n"
        f"    (fun _ hm => diagLift_17_2_{badalls0_q}_badAllS0 hm)\n"
        f"    (fun _ hm => diagLift_17_3_{badalls0_q}_badAllS0 hm)\n"
        f"    (fun _ hk => diagLift_17_3_ge1621 (by decide : 1621 ≤ 3 * {badalls0_q}) hk)\n"
    )
    lines.append(
        f"/-- Every primitive tight lift of `k = 18` modulo non-coprime `{badalls0_q}` satisfies `HasLR v`. -/\n"
        f"theorem hasLR_tightLift17_{badalls0_q}_badAllS0 {{v : Fin 17 → ℕ}} (hgcd : speedGcd v = 1)\n"
        f"    (hlift : IsTightLift 17 {badalls0_q} (fun i => (v i : ℤ))) : HasLR v :=\n"
        f"  tight_lift_hasLR_of_H_nat hypTightH_17_{badalls0_q}_badAllS0 hgcd hlift\n"
    )
    lines.append("end LonelyRunner.CompositeTight\n")

    out_path.write_text("\n".join(lines))
    sz_bytes = out_path.stat().st_size
    print(f"[emit_k18] Wrote {out_path} ({sz_bytes:,} bytes) in {time.time() - t0:.2f}s", flush=True)
    return {
        "max_prime": max_prime,
        "num_primes": len(primes),
        "num_moduli": len(moduli),
        "moduli": moduli,
        "boxes_d2": len(boxes2),
        "boxes_d3": len(boxes3),
        "nodes_d2": tot_d2,
        "nodes_d3a": tot_d3a,
        "nodes_d3b": tot_d3b,
        "nodes_d3_3q": tot_d3_3q,
        "badalls0_q": badalls0_q,
        "badalls0_d2_nodes": b2_nodes,
        "badalls0_d3_nodes": b3_nodes,
        "lean_bytes": sz_bytes,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit pure-kernel ConcreteQCertsK18.lean for k = 18.")
    ap.add_argument(
        "--out",
        type=Path,
        default=REPO_ROOT / "LonelyRunner" / "Sieve" / "ConcreteQCertsK18.lean",
        help="Output Lean file path",
    )
    ap.add_argument("--max-prime", type=int, default=773, help="Max prime p to include (default 773)")
    ap.add_argument("--batch-size", type=int, default=16, help="Moduli per decide+kernel batch")
    ap.add_argument("--badalls0-q", type=int, default=1290, help="Non-coprime 6|Q BadAllS0 flagship")
    ap.add_argument("--workers", type=int, default=4, help="Parallel Python worker threads")
    ap.add_argument("--dump-json", type=Path, default=None, help="Optional JSON summary output path")
    args = ap.parse_args()

    meta = emit_k18_lean(
        out_path=args.out,
        max_prime=args.max_prime,
        batch_size=args.batch_size,
        badalls0_q=args.badalls0_q,
        workers=args.workers,
    )
    if args.dump_json is not None:
        args.dump_json.parent.mkdir(parents=True, exist_ok=True)
        args.dump_json.write_text(json.dumps(meta, indent=2) + "\n")
        print(f"[emit_k18] Saved metadata JSON to {args.dump_json}")


if __name__ == "__main__":
    main()
