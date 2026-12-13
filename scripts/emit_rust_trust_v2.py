#!/usr/bin/env python3
"""Generate LonelyRunner/Sieve/RustTrustV2.lean from audited lr-proof-bundle-v2 bundles.

Reads:
  - proof_bundles/k*/{manifest.json,primes.tsv}  (k = 12..17, and drop-in k = 18..21)
  - proof_bundles/pp_gates/*/manifest.json       (audited EMPTY prime-power gates)
  - LonelyRunner/Sieve/StagedCellsW17Quartic{k}.lean (B_target rational for W17QuarticPrimeCert)

Verifies schema_version == "lr-proof-bundle-v2", audit_verdict == "NO GAP", and
verdict in {"EMPTY", "TIGHT"} before emitting LonelyRunner/Sieve/RustTrustV2.lean.

Python 3.9+ standard-library only.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Tuple


SCHEMA_VERSION = "lr-proof-bundle-v2"
VALID_VERDICTS = ("EMPTY", "TIGHT")

# Exact Q0 thresholds for tight-lift elimination (ell * p >= Q0) from
# CompositeTightBridge / CompositeTightQ0 / ConcreteQCertsK17.
TIGHT_LIFT_Q0_BY_K: Dict[int, int] = {
    12: 505,
    13: 144,
    14: 771,
    15: 901,
    16: 881,
    17: 256,
    18: 1621,
    19: 325,
    20: 1901,
    21: 7141,
}

# Exact prime-k linPatterns thresholds (p >= P0) for TightOrbitAssembly / ConcreteQCertsK17.
PRIME_K_LINPATTERNS_P0: Dict[int, int] = {
    13: 145,
    17: 257,
    19: 331,
}


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def factor_prime_power(qa: int) -> Tuple[int, int]:
    """Return (q, a) with q prime, a >= 2, and q^a == qa."""
    if qa < 4:
        raise ValueError("Expected prime power >= 4, got %d" % qa)
    q = 2
    while q * q <= qa:
        if qa % q == 0:
            break
        q += 1
    else:
        raise ValueError("Expected prime power q^a with a >= 2, got prime %d" % qa)
    if not is_prime(q):
        raise ValueError("Smallest divisor %d of %d is not prime" % (q, qa))
    a = 0
    rem = qa
    while rem % q == 0:
        rem //= q
        a += 1
    if rem != 1 or a < 2:
        raise ValueError("%d is not a prime power q^a (a >= 2)" % qa)
    return q, a


def load_prime_bundles(bundles_root: Path) -> List[dict]:
    """Load and validate all proof_bundles/k* directories sorted by integer k."""
    found: List[Tuple[int, Path]] = []
    for entry in bundles_root.iterdir():
        if not entry.is_dir():
            continue
        m = re.fullmatch(r"k(\d+)", entry.name)
        if m:
            found.append((int(m.group(1)), entry))
    found.sort(key=lambda pair: pair[0])

    bundles: List[dict] = []
    for k_dir_num, bdir in found:
        manifest_path = bdir / "manifest.json"
        tsv_path = bdir / "primes.tsv"
        if not manifest_path.is_file() or not tsv_path.is_file():
            raise FileNotFoundError(
                "Bundle %s missing manifest.json or primes.tsv" % bdir
            )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        if manifest.get("schema_version") != SCHEMA_VERSION:
            raise ValueError(
                "%s: schema_version=%r != %r"
                % (manifest_path, manifest.get("schema_version"), SCHEMA_VERSION)
            )
        if manifest.get("audit_verdict") != "NO GAP":
            raise ValueError(
                "%s: audit_verdict=%r != 'NO GAP'"
                % (manifest_path, manifest.get("audit_verdict"))
            )
        k = int(manifest["k"])
        n = int(manifest["n"])
        if k != k_dir_num or n != k - 1:
            raise ValueError(
                "%s: inconsistent k=%d, n=%d for dir %s" % (manifest_path, k, n, bdir.name)
            )
        expect = manifest.get("expect")
        if expect not in VALID_VERDICTS:
            raise ValueError(
                "%s: expect=%r not in %r" % (manifest_path, expect, VALID_VERDICTS)
            )

        in_bundle_pp = set(int(x) for x in manifest.get("in_bundle_pp_gates", []))
        rows: List[dict] = []
        in_bundle_pp_rows: List[dict] = []
        with tsv_path.open("r", encoding="utf-8", newline="") as fh:
            reader = csv.DictReader(fh, delimiter="\t")
            for row in reader:
                verdict = row["verdict"].strip()
                if verdict not in VALID_VERDICTS:
                    raise ValueError(
                        "%s: invalid verdict %r for p=%s"
                        % (tsv_path, verdict, row.get("p"))
                    )
                p = int(row["p"])
                ell = int(row["ell"])
                if ell <= 0:
                    raise ValueError("%s: non-positive ell=%d" % (tsv_path, ell))
                if p in in_bundle_pp:
                    q_base, q_exp = factor_prime_power(p)
                    in_bundle_pp_rows.append(
                        {"name": "%s_pp%d" % (bdir.name, p), "k": k, "n": n, "ell": ell, "q": q_base, "a": q_exp, "qa": p}
                    )
                    continue
                if not is_prime(p):
                    raise ValueError("%s: non-prime p=%d" % (tsv_path, p))
                rows.append({"n": n, "k": k, "ell": ell, "p": p, "verdict": verdict})

        tsv_primes = [r["p"] for r in rows]
        manifest_primes = [int(p) for p in manifest.get("primes", [])]
        if tsv_primes != manifest_primes:
            raise ValueError(
                "%s: primes.tsv (%d primes) does not match manifest.json (%d primes)"
                % (bdir, len(tsv_primes), len(manifest_primes))
            )

        bundles.append(
            {
                "k": k,
                "n": n,
                "ell": int(manifest["ell"]),
                "expect": expect,
                "base_lcm": int(manifest["base_lcm"]),
                "effective_base_d": int(manifest["effective_base_d"]),
                "prime_power_gates": [int(x) for x in manifest.get("prime_power_gates", [])],
                "in_bundle_pp_rows": in_bundle_pp_rows,
                "tight_lift_info": manifest.get("tight_lift_info", {}),
                "rows": rows,
                "bundle_id": manifest.get("bundle_id", bdir.name),
            }
        )
    return bundles


def load_pp_gate_bundles(bundles_root: Path) -> List[dict]:
    """Load and validate all proof_bundles/pp_gates/*/manifest.json entries."""
    pp_root = bundles_root / "pp_gates"
    if not pp_root.is_dir():
        return []

    entries: List[dict] = []
    for entry in sorted(pp_root.iterdir(), key=lambda p: p.name):
        if not entry.is_dir():
            continue
        manifest_path = entry / "manifest.json"
        if not manifest_path.is_file():
            continue
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        if manifest.get("schema_version") != SCHEMA_VERSION:
            raise ValueError(
                "%s: schema_version=%r != %r"
                % (manifest_path, manifest.get("schema_version"), SCHEMA_VERSION)
            )
        if manifest.get("audit_verdict") != "NO GAP":
            raise ValueError(
                "%s: audit_verdict=%r != 'NO GAP'"
                % (manifest_path, manifest.get("audit_verdict"))
            )
        expect = manifest.get("expect")
        if expect not in VALID_VERDICTS or expect != "EMPTY":
            raise ValueError(
                "%s: pp_gate expect=%r (must be 'EMPTY')" % (manifest_path, expect)
            )
        if int(manifest.get("survivors_count", -1)) != 0:
            raise ValueError(
                "%s: pp_gate survivors_count=%r != 0"
                % (manifest_path, manifest.get("survivors_count"))
            )
        k = int(manifest["k"])
        n = int(manifest["n"])
        ell = int(manifest["ell"])
        if n != k - 1 or ell <= 0:
            raise ValueError(
                "%s: inconsistent k=%d, n=%d, ell=%d" % (manifest_path, k, n, ell)
            )
        pp_list = [int(x) for x in manifest.get("prime_power_gates", [])]
        if not pp_list:
            raise ValueError("%s: empty prime_power_gates" % manifest_path)
        for qa in pp_list:
            q, a = factor_prime_power(qa)
            entries.append(
                {
                    "name": entry.name,
                    "k": k,
                    "n": n,
                    "ell": ell,
                    "q": q,
                    "a": a,
                    "qa": qa,
                }
            )
    entries.sort(key=lambda e: (e["n"], e["q"], e["a"], e["ell"]))
    return entries


def parse_w17_quartic_target(repo_root: Path, k: int) -> Optional[Tuple[str, str, Fraction]]:
    """Parse (module_stem, def_name, Fraction(num, den)) of B_target from StagedCellsW17Sound{k}.lean
    (falling back to legacy StagedCellsW17Quartic{k}.lean if the Sound module is absent)."""
    for prefix in ("StagedCellsW17Sound", "StagedCellsW17Quartic"):
        module_stem = "%s%d" % (prefix, k)
        lean_path = repo_root / "LonelyRunner" / "Sieve" / ("%s.lean" % module_stem)
        if not lean_path.is_file():
            continue
        text = lean_path.read_text(encoding="utf-8")
        m = re.search(
            r"^def\s+(B_target_\w+)\s*:\s*ℚ\s*:=\s*\((\d+)\s*:\s*ℚ\)\s*/\s*(\d+)",
            text,
            flags=re.MULTILINE,
        )
        if not m:
            raise ValueError("Could not find B_target definition in %s" % lean_path)
        return module_stem, m.group(1), Fraction(int(m.group(2)), int(m.group(3)))
    return None


def find_prime_cert_params(
    D: int, B: Fraction, primes: List[int]
) -> Optional[Tuple[int, int, int, int, int]]:
    """Find (m_c, k_c, c_c, d_c, modulus) satisfying LinearMetricW.checkPrimeCert."""
    if D <= 0:
        return None
    for i in range(len(primes) - 1):
        if primes[i] >= primes[i + 1]:
            return None
    modulus = D
    for p in primes:
        if D % p == 0:
            return None
        modulus *= p

    m_base = math.ceil(float(B))
    # First try k_c = 1, c_c = 0, d_c = 1 (fastest for Lean kernel)
    for m_c in (m_base, m_base + 1):
        if B <= Fraction(m_c):
            if (13591409143 ** m_c) < modulus * (5000000000 ** m_c):
                return (m_c, 1, 0, 1, modulus)

    # Fallback with rational slack k_c * c_c / d_c <= m_c - B
    for m_c in (m_base, m_base + 1):
        slack = Fraction(m_c) - B
        if slack <= 0:
            continue
        for k_c in (1, 2, 4, 8):
            for d_c in (100, 1000, 10000):
                c_c = int((slack * d_c) // k_c)
                if c_c <= 0:
                    continue
                if B + Fraction(k_c * c_c, d_c) <= Fraction(m_c):
                    lhs = (13591409143 ** m_c) * (d_c ** k_c)
                    rhs = modulus * (5000000000 ** m_c) * ((c_c + d_c) ** k_c)
                    if lhs < rhs:
                        return (m_c, k_c, c_c, d_c, modulus)
    return None


def select_w17_subset(D: int, B: Fraction, primes: List[int]) -> Tuple[List[int], Tuple[int, int, int, int, int]]:
    """Select the shortest prefix of audited bundle primes whose checkPrimeCert passes."""
    # Filter primes coprime to D (all audited primes already satisfy this)
    cand = [p for p in primes if D % p != 0]
    log_sum = math.log(D)
    target_f = float(B)
    for idx, p in enumerate(cand):
        log_sum += math.log(p)
        if log_sum > target_f + 0.01:
            prefix = cand[: idx + 1]
            params = find_prime_cert_params(D, B, prefix)
            if params is not None:
                return prefix, params
    raise RuntimeError(
        "Audited bundle primes (D=%d, %d primes) do not beat B_target=%s"
        % (D, len(cand), B)
    )


def format_triple_list(items: List[Tuple[int, int, int]]) -> str:
    if not items:
        return "[]"
    lines = ["  ["]
    for i, (n, ell, p) in enumerate(items):
        comma = "," if i + 1 < len(items) else ""
        lines.append("    (%d, %d, %d)%s" % (n, ell, p, comma))
    lines.append("  ]")
    return "\n".join(lines)


def format_quad_list(items: List[Tuple[int, int, int, int]]) -> str:
    if not items:
        return "[]"
    lines = ["  ["]
    for i, (n, ell, q, a) in enumerate(items):
        comma = "," if i + 1 < len(items) else ""
        lines.append("    (%d, %d, %d, %d)%s" % (n, ell, q, a, comma))
    lines.append("  ]")
    return "\n".join(lines)


def emit_lean(
    repo_root: Path,
    bundles: List[dict],
    pp_entries: List[dict],
) -> Tuple[str, List[dict]]:
    empty_log: List[Tuple[int, int, int]] = []
    tight_log: List[Tuple[int, int, int]] = []
    tight_lift_log: List[Tuple[int, int, int]] = []
    pp_log: List[Tuple[int, int, int, int]] = []

    q0_gaps: List[str] = []

    for b in bundles:
        k = b["k"]
        k_prime = is_prime(k)
        q0_req = TIGHT_LIFT_Q0_BY_K.get(k)
        for row in b["rows"]:
            triple = (row["n"], row["ell"], row["p"])
            if row["verdict"] == "EMPTY":
                empty_log.append(triple)
            else:
                tight_lift_log.append(triple)
                if k_prime:
                    tight_log.append(triple)
                if q0_req is not None and row["ell"] * row["p"] < q0_req:
                    q0_gaps.append(
                        "k=%d p=%d ell=%d ell*p=%d < Q0=%d"
                        % (k, row["p"], row["ell"], row["ell"] * row["p"], q0_req)
                    )

    if q0_gaps:
        raise ValueError("Q0 gap(s) detected in TIGHT bundles: " + "; ".join(q0_gaps))

    # Merge in-bundle pp_gates into pp_entries (preserving standalone proof_bundles/pp_gates/ entries)
    merged_pp_entries: List[dict] = list(pp_entries)
    seen_pp = set((e["k"], e["qa"], e["ell"]) for e in merged_pp_entries)
    for b in bundles:
        for e in b.get("in_bundle_pp_rows", []):
            key = (e["k"], e["qa"], e["ell"])
            if key not in seen_pp:
                seen_pp.add(key)
                merged_pp_entries.append(e)
    merged_pp_entries.sort(key=lambda e: (e["n"], e["q"], e["a"], e["ell"]))

    for e in merged_pp_entries:
        pp_log.append((e["n"], e["ell"], e["q"], e["a"]))

    # Deduplicate while preserving sorted order
    empty_log = sorted(set(empty_log))
    tight_log = sorted(set(tight_log))
    tight_lift_log = sorted(set(tight_lift_log))
    pp_log = sorted(set(pp_log))

    # Build W17QuarticPrimeCert data for every bundle that has StagedCellsW17Quartic{k}.lean
    cert_infos: List[dict] = []
    for b in bundles:
        k = b["k"]
        target_info = parse_w17_quartic_target(repo_root, k)
        if target_info is None:
            continue
        b_target_module, b_target_name, b_target_frac = target_info
        D = b["effective_base_d"]
        all_primes = [r["p"] for r in b["rows"]]
        sel_primes, (m_c, k_c, c_c, d_c, modulus) = select_w17_subset(D, b_target_frac, all_primes)
        # Map prime -> (ell, verdict) for selected primes
        sel_set = set(sel_primes)
        sel_rows = [r for r in b["rows"] if r["p"] in sel_set]
        ell_set = sorted(set(r["ell"] for r in sel_rows))
        verdict_set = sorted(set(r["verdict"] for r in sel_rows))
        is_mixed_cert = (len(ell_set) > 1) or (len(verdict_set) > 1)
        ell = ell_set[0] if len(ell_set) == 1 else 0
        # Find pp_gate entry if bundle uses prime_power_gates (prefer in-bundle entry first)
        pp_used: List[dict] = []
        in_b_pp = b.get("in_bundle_pp_rows", [])
        for qa in b["prime_power_gates"]:
            matches = [e for e in in_b_pp if e["k"] == k and e["qa"] == qa]
            if not matches:
                matches = [e for e in merged_pp_entries if e["k"] == k and e["qa"] == qa]
            if not matches:
                raise ValueError(
                    "k=%d requires pp_gate %d, not found in bundle or proof_bundles/pp_gates/"
                    % (k, qa)
                )
            pp_used.append(matches[0])
        cert_infos.append(
            {
                "k": k,
                "n": b["n"],
                "ell": ell,
                "ell_set": ell_set,
                "is_mixed_cert": is_mixed_cert,
                "sel_rows": sel_rows,
                "expect": b["expect"],
                "D": D,
                "base_lcm": b["base_lcm"],
                "b_target_module": b_target_module,
                "b_target_name": b_target_name,
                "b_target_frac": b_target_frac,
                "all_primes_count": len(all_primes),
                "all_primes_max": max(all_primes),
                "sel_primes": sel_primes,
                "dropped_primes": [p for p in all_primes if p not in set(sel_primes)],
                "m_c": m_c,
                "k_c": k_c,
                "c_c": c_c,
                "d_c": d_c,
                "modulus": modulus,
                "pp_used": pp_used,
            }
        )

    lines: List[str] = []
    lines.append("module")
    lines.append("")
    lines.append("public import LonelyRunner.Sieve.ExtAssembly")
    lines.append("public import LonelyRunner.Sieve.TightOrbitAssembly")
    lines.append("public import LonelyRunner.Sieve.CompositeTightBridge")
    lines.append("public import LonelyRunner.Sieve.CompositeTightQ0")
    lines.append("public import LonelyRunner.Sieve.ConcreteQCertsK17")
    lines.append("public import LonelyRunner.Sieve.PrimePowerGate")
    lines.append("public import LonelyRunner.Sieve.PrimePowerGateHigh")
    lines.append("public import LonelyRunner.Sieve.QuarticColoopBridge")
    for ci in cert_infos:
        lines.append("public import LonelyRunner.Sieve.%s" % ci["b_target_module"])
    lines.append("")
    lines.append("@[expose] public section")
    lines.append("")
    lines.append("/-!")
    lines.append("# Standardized `lr-proof-bundle-v2` External-Sieve Trust Layer (`RustTrustV2`)")
    lines.append("")
    lines.append("**Generated deterministically by `scripts/emit_rust_trust_v2.py`. Do not hand-edit.**")
    lines.append("")
    lines.append("Replaces ad-hoc per-`k` Rust solver logs with 4 uniform audited `lr-proof-bundle-v2` logs")
    lines.append("and 4 uniform trust axioms, leaving legacy `RustTrust.lean` / `RustTrustLog.lean` untouched:")
    lines.append("")
    lines.append("1. `rustEmptyLogV2` (`%d` entries) / `rustEmptyLogV2_sound` -> `ExtAssembly`" % len(empty_log))
    lines.append("2. `rustTightLogV2` (`%d` entries) / `rustTightLogV2_sound` -> `TightOrbitAssembly`" % len(tight_log))
    lines.append("3. `rustTightLiftLogV2` (`%d` entries) / `rustTightLiftLogV2_sound` -> `CompositeTightBridge` / `ConcreteQCertsK17`" % len(tight_lift_log))
    lines.append("4. `rustPrimePowEmptyLogV2` (`%d` entries) / `rustPrimePowEmptyLogV2_sound` -> `PrimePowerGate` / `PrimePowerGateHigh`" % len(pp_log))
    lines.append("")
    lines.append("Also provides `decide +kernel` `W17QuarticPrimeCert` certificates (`bundleCert_W17_k{12..17}`)")
    lines.append("and pure-kernel `decide` membership / `Q0` / coprimality lemmas connecting the audited")
    lines.append("`proof_bundles/k{12..17}` (+ `proof_bundles/pp_gates/`) runs directly to")
    lines.append("`StagedCellsW17Quartic{12..17}`, ready as a drop-in layer for `k = 18..21`.")
    lines.append("-/")
    lines.append("")
    lines.append("namespace LonelyRunner")
    lines.append("")
    lines.append("open scoped BigOperators")
    lines.append("")
    lines.append("/-! ## §1  Audited `lr-proof-bundle-v2` Logs -/")
    lines.append("")
    lines.append("/-- Audited `(n, ell, p)` triples with `EMPTY` verdict (`schema_version = lr-proof-bundle-v2`). -/")
    lines.append("def rustEmptyLogV2 : List (Nat × Nat × Nat) :=")
    lines.append(format_triple_list(empty_log))
    lines.append("")
    lines.append("/-- Audited `(n, ell, p)` triples with `TIGHT` verdict (prime-`k` mod-`p` tight orbit). -/")
    lines.append("def rustTightLogV2 : List (Nat × Nat × Nat) :=")
    lines.append(format_triple_list(tight_log))
    lines.append("")
    lines.append("/-- Audited `(n, ell, p)` triples with `TIGHT` verdict for composite/prime `Q0 ≤ ell * p`. -/")
    lines.append("def rustTightLiftLogV2 : List (Nat × Nat × Nat) :=")
    lines.append(format_triple_list(tight_lift_log))
    lines.append("")
    lines.append("/-- Audited `(n, ell, q, a)` prime-power gates `q ^ a` with `EMPTY` verdict in `proof_bundles/pp_gates/`. -/")
    lines.append("def rustPrimePowEmptyLogV2 : List (Nat × Nat × Nat × Nat) :=")
    lines.append(format_quad_list(pp_log))
    lines.append("")
    lines.append("/-! ## §2  Uniform `lr-proof-bundle-v2` Trust Axioms -/")
    lines.append("")
    lines.append("/-- **TRUSTED v2 empty search.** Every `(n, ell, p) ∈ rustEmptyLogV2` has `I_ext(n, ell, p) = ∅`. -/")
    lines.append("public axiom rustEmptyLogV2_sound {n ell p : ℕ}")
    lines.append("    (h : (n, ell, p) ∈ rustEmptyLogV2) :")
    lines.append("    ∀ u : Fin n → ℕ, ¬ isExtImproper ell p u")
    lines.append("")
    lines.append("/-- **TRUSTED v2 tight-orbit search.** Every `(n, ell, p) ∈ rustTightLogV2` has all")
    lines.append("`I_ext(n, ell, p)` survivors in the signed unit-orbit of `(1, …, n)` modulo `p`. -/")
    lines.append("public axiom rustTightLogV2_sound {n ell p : ℕ}")
    lines.append("    (h : (n, ell, p) ∈ rustTightLogV2) :")
    lines.append("    ∀ u : Fin n → ℕ, isExtImproper ell p u → inTightOrbitOf p u")
    lines.append("")
    lines.append("/-- **TRUSTED v2 tight-lift search.** Every `(n, ell, p) ∈ rustTightLiftLogV2` has all")
    lines.append("`I_ext(n, ell, p)` survivors satisfying `isTightLiftMod (ell * p) u`. -/")
    lines.append("public axiom rustTightLiftLogV2_sound {n ell p : ℕ}")
    lines.append("    (h : (n, ell, p) ∈ rustTightLiftLogV2) :")
    lines.append("    ∀ u : Fin n → ℕ, isExtImproper ell p u → isTightLiftMod (ell * p) u")
    lines.append("")
    lines.append("/-- **TRUSTED v2 prime-power empty search.** Every `(n, ell, q, a) ∈ rustPrimePowEmptyLogV2`")
    lines.append("has no product-nondivisible `(n, ell, q^a)`-extended-improper tuple. -/")
    lines.append("public axiom rustPrimePowEmptyLogV2_sound {n ell q a : ℕ}")
    lines.append("    (h : (n, ell, q, a) ∈ rustPrimePowEmptyLogV2) :")
    lines.append("    ∀ w : Fin n → ℕ, ¬ isExtPrimePowImproper ell q a w")
    lines.append("")
    lines.append("/-! ## §3  Uniform Prime & Prime-Power Gate Helpers -/")
    lines.append("")
    lines.append("/-- Prime gate from a `rustEmptyLogV2` entry, wired to `ExtAssembly`. -/")
    lines.append("theorem dvd_speedProd_of_rustEmptyV2 {n ell p : ℕ}")
    lines.append("    (hlog : (n, ell, p) ∈ rustEmptyLogV2)")
    lines.append("    (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)")
    lines.append("    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    lines.append("    {v : Fin n → ℕ} (hinj : Function.Injective v)")
    lines.append("    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :")
    lines.append("    p ∣ speedProd v :=")
    lines.append("  dvd_speedProd_of_no_extImproper_prev hn hell hp hprev")
    lines.append("    (rustEmptyLogV2_sound hlog) hinj hpos hce")
    lines.append("")
    lines.append("/-- Prime-`K` prime gate from a `rustTightLogV2` entry, wired to `TightOrbitAssembly`. -/")
    lines.append("theorem dvd_speedProd_of_rustTightV2 {K ell p : ℕ}")
    lines.append("    [Fact K.Prime] [Fintype (ZMod K)ˣ]")
    lines.append("    (hlog : (K - 1, ell, p) ∈ rustTightLogV2)")
    lines.append("    (hK : 4 ≤ K) (hp : Nat.Prime p) (hKp : K < p)")
    lines.append("    (hell : 0 < ell) (hcopEll : Nat.Coprime ell K)")
    lines.append("    (hlin : linPatterns p K = true)")
    lines.append("    (hprev : ∀ m < K - 1, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    lines.append("    {v : Fin (K - 1) → ℕ} (hinj : Function.Injective v)")
    lines.append("    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :")
    lines.append("    p ∣ speedProd v :=")
    lines.append("  dvd_speedProd_of_tight_stage hK hp hKp hell hcopEll hlin hprev")
    lines.append("    (rustTightLogV2_sound hlog) hinj hpos hce")
    lines.append("")
    lines.append("/-- Composite- or prime-`K` prime gate from a `rustTightLiftLogV2` entry and a tight-lift")
    lines.append("`HasLR` theorem at modulus `ell * p`, wired to `CompositeTightBridge`. -/")
    lines.append("theorem dvd_speedProd_of_rustTightLiftV2 {n ell p : ℕ}")
    lines.append("    (hlog : (n, ell, p) ∈ rustTightLiftLogV2)")
    lines.append("    (hn : 3 ≤ n) (hell : 0 < ell) (hp : Nat.Prime p)")
    lines.append("    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    lines.append("    (hTL : ∀ v : Fin n → ℕ, speedGcd v = 1 → isTightLiftMod (ell * p) v → HasLR v)")
    lines.append("    {v : Fin n → ℕ} (hinj : Function.Injective v)")
    lines.append("    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :")
    lines.append("    p ∣ speedProd v := by")
    lines.append("  by_contra hnd")
    lines.append("  let g := speedGcd v")
    lines.append("  have hgpos : 0 < g := speedGcd_pos hpos (by omega)")
    lines.append("  let v' : Fin n → ℕ := fun i => v i / g")
    lines.append("  have hv : ∀ i, v i = g * v' i := fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm")
    lines.append("  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hgpos")
    lines.append("  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)")
    lines.append("  have hprim : speedGcd v' = 1 := speedGcd_div hgpos")
    lines.append("  have hnot' : ¬ HasLR v' := fun hLR =>")
    lines.append("    hce (by have : v = fun i => g * v' i := funext hv; rw [this]; exact hasLR_mul hgpos hLR)")
    lines.append("  have hnd' : ¬ p ∣ speedProd v' := fun hp' =>")
    lines.append("    hnd (by")
    lines.append("      have hprod : speedProd v = g ^ n * speedProd v' := by")
    lines.append("        have : v = fun i => g * v' i := funext hv; rw [this, speedProd_mul]")
    lines.append("      rw [hprod]; exact dvd_mul_of_dvd_right hp' _)")
    lines.append("  have hextImp : isExtImproper ell p (fun i => v' i % (ell * p)) :=")
    lines.append("    isExtImproper_mod_of_not_hasLR hn hell hp.pos hprev hinj' hpos' hprim hnot' hnd'")
    lines.append("  exact hnot' (hTL v' hprim (isTightLiftMod_of_mod (rustTightLiftLogV2_sound hlog _ hextImp)))")
    lines.append("")
    lines.append("/-- Prime-power gate `q ^ a ∣ speedProd v` from a `rustPrimePowEmptyLogV2` entry,")
    lines.append("wired to `PrimePowerGate`. -/")
    lines.append("theorem dvd_speedProd_of_rustPrimePowEmptyV2 {n ell q a : ℕ}")
    lines.append("    (hlog : (n, ell, q, a) ∈ rustPrimePowEmptyLogV2)")
    lines.append("    (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q)")
    lines.append("    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    lines.append("    {v : Fin n → ℕ} (hinj : Function.Injective v)")
    lines.append("    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :")
    lines.append("    q ^ a ∣ speedProd v :=")
    lines.append("  dvd_speedProd_of_no_extPrimePowImproper hn hell hq hprev")
    lines.append("    (rustPrimePowEmptyLogV2_sound hlog) hinj hpos hce")
    lines.append("")
    lines.append("/-- Composable `PrimePowerGateHigh` multiplier + log boost from a `rustPrimePowEmptyLogV2` entry. -/")
    lines.append("theorem log_speedProd_add_rustPrimePowEmptyV2 {n ell q a e0 D : ℕ}")
    lines.append("    (hlog : (n, ell, q, a) ∈ rustPrimePowEmptyLogV2)")
    lines.append("    (hn : 3 ≤ n) (hell : 0 < ell) (hq : 0 < q) (hD : 0 < D)")
    lines.append("    (he : e0 ≤ a) (hg : Nat.gcd (q ^ a) D = q ^ e0)")
    lines.append("    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    lines.append("    {v : Fin n → ℕ} (hinj : Function.Injective v)")
    lines.append("    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) (hD_dvd : D ∣ speedProd v) :")
    lines.append("    q ^ (a - e0) * D ∣ speedProd v ∧")
    lines.append("      Real.log (D : ℝ) + ((a - e0 : ℕ) : ℝ) * Real.log (q : ℝ) ≤ Real.log (speedProd v : ℝ) :=")
    lines.append("  log_speedProd_add_primePow_mul hn hell hq hD he hg hprev")
    lines.append("    (rustPrimePowEmptyLogV2_sound hlog) hinj hpos hce hD_dvd")
    lines.append("")
    lines.append("/-! ### Per-`k` Tight-Lift & Tight-Orbit Specializations (`k = 12..21` Drop-In) -/")
    lines.append("")
    lines.append("private instance fact_prime_thirteen_v2 : Fact (Nat.Prime 13) := ⟨by decide⟩")
    lines.append("private instance fact_prime_seventeen_v2 : Fact (Nat.Prime 17) := ⟨by decide⟩")
    lines.append("")

    # Per-k tight-lift specializations for k = 12..21 (all drop-in ready)
    tight_lift_specs = [
        ("twelve", 11, 505, "CompositeTight.hasLR_tightLift11_ge505"),
        ("thirteen", 12, 144, "ConcreteQCertsK17.hasLR_tightLift12_ge144"),
        ("fourteen", 13, 771, "CompositeTight.hasLR_tightLift13_ge771"),
        ("fifteen", 14, 901, "CompositeTight.hasLR_tightLift14_ge901"),
        ("sixteen", 15, 881, "CompositeTight.hasLR_tightLift15_ge881"),
        ("seventeen", 16, 256, "ConcreteQCertsK17.hasLR_tightLift16_ge256"),
        ("eighteen", 17, 1621, "CompositeTight.hasLR_tightLift17_ge1621"),
        ("twenty", 19, 1901, "CompositeTight.hasLR_tightLift19_ge1901"),
        ("twentyOne", 20, 7141, "CompositeTight.hasLR_tightLift20_ge7141"),
    ]
    for word, n_val, q0_val, thm_name in tight_lift_specs:
        k_val = n_val + 1
        lines.append(
            "/-- `k = %d` (`n = %d`) prime gate from `rustTightLiftLogV2` when `%d ≤ ell * p`. -/"
            % (k_val, n_val, q0_val)
        )
        lines.append("theorem dvd_speedProd_%s_of_rustTightLiftV2 {ell p : ℕ}" % word)
        lines.append("    (hlog : (%d, ell, p) ∈ rustTightLiftLogV2)" % n_val)
        lines.append("    (hell : 0 < ell) (hp : Nat.Prime p) (hQ : %d ≤ ell * p)" % q0_val)
        lines.append("    (hprev : ∀ m < %d, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))" % n_val)
        lines.append("    {v : Fin %d → ℕ} (hinj : Function.Injective v)" % n_val)
        lines.append("    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :")
        lines.append("    p ∣ speedProd v :=")
        lines.append("  dvd_speedProd_of_rustTightLiftV2 hlog (by omega) hell hp hprev")
        lines.append("    (fun _ hgcd htl => %s hQ hgcd htl)" % thm_name)
        lines.append("    hinj hpos hce")
        lines.append("")

    # Prime-k TightOrbit specializations for k = 13, 17, 19
    lines.append("/-- `k = 13` (`n = 12`, prime) prime gate from `rustTightLogV2` when `145 ≤ p` and `Nat.Coprime ell 13`. -/")
    lines.append("theorem dvd_speedProd_thirteen_of_rustTightV2 {ell p : ℕ}")
    lines.append("    (hlog : (12, ell, p) ∈ rustTightLogV2)")
    lines.append("    (hell : 0 < ell) (hcop : Nat.Coprime ell 13)")
    lines.append("    (hp : Nat.Prime p) (hge : 145 ≤ p)")
    lines.append("    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    lines.append("    {v : Fin 12 → ℕ} (hinj : Function.Injective v)")
    lines.append("    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :")
    lines.append("    p ∣ speedProd v :=")
    lines.append("  dvd_speedProd_of_rustTightV2 (K := 13) hlog (by omega) hp (by omega) hell hcop")
    lines.append("    (ConcreteQCertsK17.linPatterns_thirteen_ge145 hge) hprev hinj hpos hce")
    lines.append("")
    lines.append("/-- `k = 17` (`n = 16`, prime) prime gate from `rustTightLogV2` when `257 ≤ p` and `Nat.Coprime ell 17`. -/")
    lines.append("theorem dvd_speedProd_seventeen_of_rustTightV2 {ell p : ℕ}")
    lines.append("    (hlog : (16, ell, p) ∈ rustTightLogV2)")
    lines.append("    (hell : 0 < ell) (hcop : Nat.Coprime ell 17)")
    lines.append("    (hp : Nat.Prime p) (hge : 257 ≤ p)")
    lines.append("    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    lines.append("    {v : Fin 16 → ℕ} (hinj : Function.Injective v)")
    lines.append("    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :")
    lines.append("    p ∣ speedProd v :=")
    lines.append("  dvd_speedProd_of_rustTightV2 (K := 17) hlog (by omega) hp (by omega) hell hcop")
    lines.append("    (ConcreteQCertsK17.linPatterns_seventeen_ge257 hge) hprev hinj hpos hce")
    lines.append("")
    lines.append("/-- `k = 19` (`n = 18`, prime) prime gate from `rustTightLogV2` when `331 ≤ p` and `Nat.Coprime ell 19`. -/")
    lines.append("theorem dvd_speedProd_nineteen_of_rustTightV2 {ell p : ℕ}")
    lines.append("    (hlog : (18, ell, p) ∈ rustTightLogV2)")
    lines.append("    (hell : 0 < ell) (hcop : Nat.Coprime ell 19)")
    lines.append("    (hp : Nat.Prime p) (hge : 331 ≤ p)")
    lines.append("    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    lines.append("    {v : Fin 18 → ℕ} (hinj : Function.Injective v)")
    lines.append("    (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :")
    lines.append("    p ∣ speedProd v :=")
    lines.append("  dvd_speedProd_of_rustTightV2 (K := 19) hlog (by omega) hp (by omega) hell hcop")
    lines.append("    (linPatterns_nineteen_of_prime_ge hp hge) hprev hinj hpos hce")
    lines.append("")

    # §4 W17QuarticPrimeCert Certificates & Membership Lemmas
    lines.append("/-! ## §4  Audited `W17QuarticPrimeCert` Certificates & Log-Membership Lemmas -/")
    lines.append("")

    for ci in cert_infos:
        k = ci["k"]
        n = ci["n"]
        ell = ci["ell"]
        D = ci["D"]
        frac = ci["b_target_frac"]
        b_full = "%s.%s" % (ci["b_target_module"], ci["b_target_name"])
        sel = ci["sel_primes"]
        dropped = ci["dropped_primes"]
        primes_str = "[" + ", ".join(str(p) for p in sel) + "]"
        dropped_str = ", ".join(str(p) for p in dropped) if dropped else "none"
        pp_desc = ""
        if ci["pp_used"]:
            pp_desc = " + pp_gates " + ", ".join(
                "%s (%d^%d=%d)" % (e["name"], e["q"], e["a"], e["qa"]) for e in ci["pp_used"]
            )

        lines.append("/-! ### `k = %d` (`n = %d`, `ell = %d`, `%s`%s) -/" % (k, n, ell, ci["expect"], pp_desc))
        lines.append("")
        lines.append(
            "/-- Audited `W17QuarticPrimeCert` for `k = %d`: `%d/%d` primes from `proof_bundles/k%d`"
            % (k, len(sel), ci["all_primes_count"], k)
        )
        lines.append(
            "(dropping unneeded top primes `[%s]`, `D = %d`, `B_cert = %d / %d`). -/"
            % (dropped_str, D, frac.numerator, frac.denominator)
        )
        lines.append("def bundleCert_W17_k%d : QuarticColoopBridge.W17QuarticPrimeCert where" % k)
        lines.append("  D := %d" % D)
        lines.append("  B_cert := (%d : ℚ) / %d" % (frac.numerator, frac.denominator))
        lines.append("  primes := %s" % primes_str)
        lines.append("  m_c := %d" % ci["m_c"])
        lines.append("  k_c := %d" % ci["k_c"])
        lines.append("  c_c := %d" % ci["c_c"])
        lines.append("  d_c := %d" % ci["d_c"])
        lines.append("  modulus := %d" % ci["modulus"])
        lines.append("")
        lines.append("theorem bundleCert_W17_k%d_check : bundleCert_W17_k%d.check = true := by" % (k, k))
        lines.append("  decide +kernel")
        lines.append("")
        lines.append("theorem bundleCert_W17_k%d_B_le : %s ≤ bundleCert_W17_k%d.B_cert := by" % (k, b_full, k))
        lines.append("  decide +kernel")
        lines.append("")

        if ci.get("is_mixed_cert"):
            q0_req = TIGHT_LIFT_Q0_BY_K[k]
            ells_lit = "[" + ", ".join(str(x) for x in ci["ell_set"]) + "]"
            lines.append(
                "theorem bundleCert_W17_k%d_mem_mixed : ∀ p ∈ bundleCert_W17_k%d.primes, "
                "(∃ ell ∈ (%s : List ℕ), (%d, ell, p) ∈ rustEmptyLogV2) ∨ "
                "(∃ ell ∈ (%s : List ℕ), (%d, ell, p) ∈ rustTightLiftLogV2 ∧ %d ≤ ell * p) := by"
                % (k, k, ells_lit, n, ells_lit, n, q0_req)
            )
            lines.append("  decide")
            lines.append("")
        elif ci["expect"] == "EMPTY":
            lines.append(
                "theorem bundleCert_W17_k%d_mem_log : ∀ p ∈ bundleCert_W17_k%d.primes, (%d, %d, p) ∈ rustEmptyLogV2 := by"
                % (k, k, n, ell)
            )
            lines.append("  decide")
            lines.append("")
        else:
            q0_req = TIGHT_LIFT_Q0_BY_K[k]
            lines.append(
                "theorem bundleCert_W17_k%d_mem_tightLiftLog : ∀ p ∈ bundleCert_W17_k%d.primes, (%d, %d, p) ∈ rustTightLiftLogV2 := by"
                % (k, k, n, ell)
            )
            lines.append("  decide")
            lines.append("")
            lines.append(
                "theorem bundleCert_W17_k%d_Q0_ok : ∀ p ∈ bundleCert_W17_k%d.primes, %d ≤ %d * p := by"
                % (k, k, q0_req, ell)
            )
            lines.append("  decide")
            lines.append("")
            if is_prime(k):
                lines.append(
                    "theorem bundleCert_W17_k%d_mem_tightLog : ∀ p ∈ bundleCert_W17_k%d.primes, (%d, %d, p) ∈ rustTightLogV2 := by"
                    % (k, k, n, ell)
                )
                lines.append("  decide")
                lines.append("")
                lines.append(
                    "theorem bundleCert_W17_k%d_coprime_ell : Nat.Coprime %d %d := by"
                    % (k, ell, k)
                )
                lines.append("  decide")
                lines.append("")
                p0_req = PRIME_K_LINPATTERNS_P0.get(k)
                if p0_req is not None and all(p >= p0_req for p in sel):
                    lines.append(
                        "theorem bundleCert_W17_k%d_linPatterns_ok : ∀ p ∈ bundleCert_W17_k%d.primes, %d ≤ p := by"
                        % (k, k, p0_req)
                    )
                    lines.append("  decide")
                    lines.append("")

        for e in ci["pp_used"]:
            lines.append(
                "theorem bundleCert_W17_k%d_pp%d_mem : (%d, %d, %d, %d) ∈ rustPrimePowEmptyLogV2 := by"
                % (k, e["qa"], e["n"], e["ell"], e["q"], e["a"])
            )
            lines.append("  decide")
            lines.append("")
        if ci["pp_used"]:
            lcm_expr = "baseLcm %d" % n
            for e in reversed(ci["pp_used"]):
                lcm_expr = "Nat.lcm (%d ^ %d) (%s)" % (e["q"], e["a"], lcm_expr)
            lines.append(
                "theorem bundleCert_W17_k%d_D_lcm : %s = bundleCert_W17_k%d.D := by"
                % (k, lcm_expr, k)
            )
            lines.append("  rw [highBaseLcm_%d]; decide" % n)
            lines.append("")

    lines.append("end LonelyRunner")
    lines.append("")
    return "\n".join(lines), cert_infos


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Emit LonelyRunner/Sieve/RustTrustV2.lean from audited lr-proof-bundle-v2 bundles."
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root containing proof_bundles/ and LonelyRunner/.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Output Lean file path (default: <repo-root>/LonelyRunner/Sieve/RustTrustV2.lean).",
    )
    args = parser.parse_args()

    repo_root: Path = args.repo_root.resolve()
    bundles_root = repo_root / "proof_bundles"
    out_path: Path = args.out.resolve() if args.out else (repo_root / "LonelyRunner" / "Sieve" / "RustTrustV2.lean")

    bundles = load_prime_bundles(bundles_root)
    pp_entries = load_pp_gate_bundles(bundles_root)
    lean_src, cert_infos = emit_lean(repo_root, bundles, pp_entries)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(lean_src, encoding="utf-8")

    print("Wrote %s (%d lines)" % (out_path, len(lean_src.splitlines())))
    print("  Bundles: %s" % ", ".join("k%d(%s,%d)" % (b["k"], b["expect"], len(b["rows"])) for b in bundles))
    print("  PP gates: %d (%s)" % (len(pp_entries), ", ".join(e["name"] for e in pp_entries)))
    for ci in cert_infos:
        print(
            "  bundleCert_W17_k%d: D=%d, %d/%d primes [%d..%d] (dropped %d: %s), m_c=%d"
            % (
                ci["k"],
                ci["D"],
                len(ci["sel_primes"]),
                ci["all_primes_count"],
                ci["sel_primes"][0],
                ci["sel_primes"][-1],
                len(ci["dropped_primes"]),
                ci["dropped_primes"],
                ci["m_c"],
            )
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
