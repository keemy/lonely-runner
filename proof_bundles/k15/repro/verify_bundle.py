#!/usr/bin/env python3
"""Standalone, zero-dependency 90-digit verifier for Lonely Runner proof bundles (lr-proof-bundle-v2).

Can be run either from inside a bundle directory with zero arguments:
    python3 repro/verify_bundle.py
or from anywhere pointing at a bundle directory:
    python3 tools/fleet/verify_bundle.py proof_bundles/k14 --replay 3 --ref-cpu

Verifies:
  1. SHA256SUMS integrity of every file in the bundle, plus no missing required files
     and no unexpected untracked files.
  2. Exact primality, strict ordering, coprimality to effective base D0, exact integer
     modulus D = D0 * prod(primes), and 90-digit Decimal ln(D) >= bound_log_b.
  3. Shard partition completeness (0..N-1 per prime, sum(work_items) == total_work_items),
     verdict validity, and additive 128-bit L1-cover fingerprint (sum mod 2^128).
  4. Cross-check of primes.tsv (including 6-dp log_p and per-prime artifact_sha256 over
     sorted canonical shard JSON lines).
  5. Pure-Python in_tight_orbit_mod_p check on every tuple in survivors.jsonl.
  6. Non-sieve proof dependency files under inputs/:
       - inputs/genum_caps.json (and inputs/genum_thmk_certs.json if present)
       - inputs/relation_caps.json
       - inputs/wbounds_scenario.json
       - inputs/lean_manifest.json
       - inputs/prime_power_gates.json
  7. Recorded replay audit records in replays.json.
  8. Optional live independent replay (--replay N [--ref-cpu] [--solver PATH]).
"""
from __future__ import annotations

import argparse
import csv
import decimal
import hashlib
import json
import math
import os
import random
import re
import subprocess
import sys
import time
from collections import defaultdict
from decimal import Decimal
from typing import Any, Dict, List, Optional, Tuple

MOD_128 = 1 << 128
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def is_prime(x: int) -> bool:
    if x < 2:
        return False
    if x % 2 == 0:
        return x == 2
    d = 3
    while d * d <= x:
        if x % d == 0:
            return False
        d += 2
    return True


def parse_prime_power(m: int) -> Optional[Tuple[int, int]]:
    """Return (q, e) if m == q^e with q prime and e >= 2, else None."""
    if m < 4:
        return None
    d = 2
    while d * d <= m:
        if m % d == 0:
            q = d
            e = 0
            x = m
            while x % q == 0:
                x //= q
                e += 1
            return (q, e) if (x == 1 and e >= 2 and is_prime(q)) else None
        d = 3 if d == 2 else d + 2
    return None


def is_prime_power(m: int) -> bool:
    return parse_prime_power(m) is not None


def in_tight_orbit_mod_p(n: int, p: int, v: List[int]) -> bool:
    """Pure-math check: exists c in (Z/pZ)* such that { +/- (c * v_i mod p) } == { +/- 1..n }."""
    if len(v) != n:
        return False
    half = p // 2
    if n > half:
        return False
    target = list(range(1, n + 1))
    mods = [x % p for x in v]
    if any(m == 0 for m in mods):
        return False
    inv0 = pow(mods[0], p - 2, p)
    for r in range(1, n + 1):
        c = (inv0 * r) % p
        imgs = []
        for m in mods:
            y = (c * m) % p
            if y > half:
                y = p - y
            imgs.append(y)
        imgs.sort()
        if imgs == target:
            return True
    return False


def parse_solver_basic(stdout: str, stderr: str) -> Dict[str, Any]:
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    work_items = None
    total_work_items = None
    m_sh = re.search(r"SHARD\s+\d+/\d+:\s+(\d+)\s+of\s+(\d+)\s+work items", stderr)
    if m_sh:
        work_items = int(m_sh.group(1))
        total_work_items = int(m_sh.group(2))

    # Support JSON output lines from lr_hybrid and lr_tree_pure
    for ln in reversed(lines):
        if ln.startswith("{") and ln.endswith("}"):
            try:
                d = json.loads(ln)
                if "verdict" in d:
                    verdict = str(d["verdict"]).upper()
                    surv = int(d.get("survivors", 0))
                    tight_only = 1 if verdict == "TIGHT" else (0 if verdict == "SURVIVOR" else None)
                    non_tight = 0 if verdict in ("EMPTY", "TIGHT") else surv
                    lh_raw = d.get("l1_hash")
                    wi = int(d["work_items"]) if d.get("work_items") is not None else work_items
                    twi = int(d["total_work_items"]) if d.get("total_work_items") is not None else total_work_items
                    return {
                        "verdict": verdict,
                        "l1_covers": int(d["l1_covers"]) if "l1_covers" in d else None,
                        "l1_hash": str(lh_raw).lower() if lh_raw else None,
                        "lifts": int(d.get("lifts", d.get("census_covers", 0))),
                        "tight_only": tight_only,
                        "non_tight": non_tight,
                        "work_items": wi,
                        "total_work_items": twi,
                    }
            except Exception:
                pass

    l0 = lines[0] if lines else ""
    verdict = l0.split()[0] if l0 else "NONE"

    def grab_int(pat: str, txt: str) -> Optional[int]:
        m = re.search(pat, txt)
        return int(m.group(1)) if m else None

    m_lh = re.search(r"l1_hash=([0-9a-fA-F]{32})", stdout)
    tight_only = 1 if "tight_only=true" in stdout else (0 if "tight_only=false" in stdout else None)
    return {
        "verdict": verdict,
        "l1_covers": grab_int(r"l1_covers=(\d+)", stdout),
        "l1_hash": m_lh.group(1).lower() if m_lh else None,
        "lifts": grab_int(r"lifts=(\d+)", stdout),
        "tight_only": tight_only,
        "non_tight": grab_int(r"non_tight=(\d+)", stdout),
        "work_items": work_items,
        "total_work_items": total_work_items,
    }


def _resolve_engine_bin(
    solver_bin: str,
    engine: str,
    solver_hybrid: Optional[str] = None,
    solver_tree_pure: Optional[str] = None,
) -> str:
    if engine == "hybrid":
        if solver_hybrid:
            return solver_hybrid
        exe = "lr_hybrid.exe" if os.name == "nt" else "lr_hybrid"
        return os.path.join(os.path.dirname(os.path.abspath(solver_bin)), exe)
    if engine == "tree-pure":
        if solver_tree_pure:
            return solver_tree_pure
        exe = "lr_tree_pure.exe" if os.name == "nt" else "lr_tree_pure"
        return os.path.join(os.path.dirname(os.path.abspath(solver_bin)), exe)
    return solver_bin


def verify_inputs(
    bundle_dir: str,
    manifest: Dict[str, Any],
    d_eff: int,
    errors: List[str],
) -> None:
    k = int(manifest["k"])
    n = int(manifest["n"])
    track = manifest["track"]

    # 1. inputs/genum_caps.json (+ optional inputs/genum_thmk_certs.json)
    gc_path = os.path.join(bundle_dir, "inputs", "genum_caps.json")
    if not os.path.exists(gc_path):
        errors.append("Missing inputs/genum_caps.json")
    else:
        gc = json.load(open(gc_path, encoding="utf-8"))
        if int(gc.get("k", -1)) != k or int(gc.get("n", -1)) != n:
            errors.append(f"inputs/genum_caps.json (k,n)=({gc.get('k')},{gc.get('n')}) != ({k},{n})")
        if bool(gc.get("genum_required")) != bool(manifest.get("genum_required")):
            errors.append("inputs/genum_caps.json genum_required mismatch vs manifest")
        cells = gc.get("cells", [])
        if gc.get("genum_required"):
            if not cells:
                errors.append("inputs/genum_caps.json has genum_required=true but empty cells")
            cap_orbit_counts: Dict[Tuple[int, int], int] = {}
            for c in cells:
                r_v = c.get("r")
                a_v = c.get("a")
                mg = c.get("maxg")
                if not (isinstance(r_v, int) and isinstance(a_v, int) and isinstance(mg, int)):
                    errors.append(f"inputs/genum_caps.json malformed cell: {c}")
                    continue
                if not (0 < r_v < a_v <= n and mg >= 0):
                    errors.append(f"inputs/genum_caps.json invalid bounds on cell (r={r_v}, a={a_v}, maxg={mg})")
                if "surviving_orbits_count" in c and int(c["surviving_orbits_count"]) > 0:
                    cap_orbit_counts[(r_v, a_v)] = int(c["surviving_orbits_count"])
            thmk_path = os.path.join(bundle_dir, "inputs", "genum_thmk_certs.json")
            if os.path.exists(thmk_path):
                thmk = json.load(open(thmk_path, encoding="utf-8"))
                thmk_counts: Dict[Tuple[int, int], int] = {}
                for tc in thmk.get("cells", []):
                    thmk_counts[(int(tc["r"]), int(tc["a"]))] = len(tc.get("surviving_orbits", []))
                if thmk_counts != cap_orbit_counts:
                    errors.append(
                        f"inputs/genum_thmk_certs.json orbit counts mismatch vs genum_caps.json"
                    )
            elif cap_orbit_counts:
                errors.append(
                    "inputs/genum_caps.json reports surviving_orbits > 0 but inputs/genum_thmk_certs.json is missing"
                )
        else:
            if cells:
                errors.append("inputs/genum_caps.json has genum_required=false but non-empty cells")

    # 2. inputs/relation_caps.json
    rc_path = os.path.join(bundle_dir, "inputs", "relation_caps.json")
    if not os.path.exists(rc_path):
        errors.append("Missing inputs/relation_caps.json")
    else:
        rc = json.load(open(rc_path, encoding="utf-8"))
        if int(rc.get("k", -1)) != k or int(rc.get("n", -1)) != n:
            errors.append(f"inputs/relation_caps.json (k,n) mismatch vs manifest")
        if bool(rc.get("relation_caps_required")) != bool(manifest.get("relation_caps_required")):
            errors.append("inputs/relation_caps.json relation_caps_required mismatch vs manifest")
        rows = rc.get("rows", [])
        if rc.get("relation_caps_required"):
            if not rows:
                errors.append("inputs/relation_caps.json has relation_caps_required=true but empty rows")
            for row in rows:
                r_v = row.get("r")
                if not isinstance(r_v, int) or r_v <= 0 or r_v >= n:
                    errors.append(f"inputs/relation_caps.json invalid rank r={r_v}")
                    continue
                for ent in row.get("entries", []):
                    a_v = ent.get("a")
                    cap = ent.get("cap")
                    if not (isinstance(a_v, int) and isinstance(cap, int) and r_v < a_v <= n and cap >= 0):
                        errors.append(f"inputs/relation_caps.json invalid entry r={r_v}, a={a_v}, cap={cap}")

    # 3. inputs/wbounds_scenario.json
    wb_path = os.path.join(bundle_dir, "inputs", "wbounds_scenario.json")
    if not os.path.exists(wb_path):
        errors.append("Missing inputs/wbounds_scenario.json")
    else:
        wb = json.load(open(wb_path, encoding="utf-8"))
        if int(wb.get("k", -1)) != k or int(wb.get("n", -1)) != n:
            errors.append("inputs/wbounds_scenario.json (k,n) mismatch vs manifest")
        if wb.get("track") != track:
            errors.append(f"inputs/wbounds_scenario.json track={wb.get('track')} != {track}")
        b_tgt = wb.get("B_target")
        if b_tgt is not None and float(b_tgt) > float(manifest["bound_log_b"]) + 1e-6:
            errors.append(
                f"inputs/wbounds_scenario.json B_target={b_tgt} > manifest bound_log_b={manifest['bound_log_b']}"
            )

    # 4. inputs/lean_manifest.json
    lm_path = os.path.join(bundle_dir, "inputs", "lean_manifest.json")
    if not os.path.exists(lm_path):
        errors.append("Missing inputs/lean_manifest.json")
    else:
        lm = json.load(open(lm_path, encoding="utf-8"))
        if lm.get("lean_toolchain") != manifest.get("lean_toolchain"):
            errors.append("inputs/lean_manifest.json lean_toolchain mismatch vs manifest")
        lfiles = lm.get("lean_files", [])
        if len(lfiles) != int(lm.get("lean_files_count", -1)) or len(lfiles) != int(manifest.get("lean_files_count", -1)):
            errors.append("inputs/lean_manifest.json lean_files_count mismatch")
        if len(lfiles) < 1:
            errors.append("inputs/lean_manifest.json has zero lean_files")
        for lf in lfiles:
            sha = str(lf.get("sha256", ""))
            sz = lf.get("bytes", 0)
            if not HEX64_RE.match(sha) or not isinstance(sz, int) or sz <= 0:
                errors.append(f"inputs/lean_manifest.json invalid file record: {lf}")

    # 5. inputs/prime_power_gates.json
    pp_path = os.path.join(bundle_dir, "inputs", "prime_power_gates.json")
    if not os.path.exists(pp_path):
        errors.append("Missing inputs/prime_power_gates.json")
    else:
        pp = json.load(open(pp_path, encoding="utf-8"))
        if int(pp.get("base_lcm", -1)) != int(manifest["base_lcm"]):
            errors.append("inputs/prime_power_gates.json base_lcm mismatch vs manifest")
        if pp.get("prime_power_gates") != manifest.get("prime_power_gates"):
            errors.append("inputs/prime_power_gates.json prime_power_gates mismatch vs manifest")
        if int(pp.get("effective_base_d", -1)) != d_eff:
            errors.append("inputs/prime_power_gates.json effective_base_d mismatch")
        facs = pp.get("effective_base_d_factored", [])
        prod_fac = 1
        for pair in facs:
            if not (isinstance(pair, list) and len(pair) == 2 and is_prime(int(pair[0])) and int(pair[1]) >= 1):
                errors.append(f"inputs/prime_power_gates.json invalid factor pair: {pair}")
            else:
                prod_fac *= int(pair[0]) ** int(pair[1])
        if prod_fac != d_eff:
            errors.append(
                f"inputs/prime_power_gates.json effective_base_d_factored product {prod_fac} != {d_eff}"
            )
        pp_list = [int(x) for x in pp.get("prime_power_gates", [])]
        for m in pp_list:
            if parse_prime_power(m) is None:
                errors.append(f"inputs/prime_power_gates.json invalid prime power modulus {m}")
            if m <= k:
                errors.append(f"inputs/prime_power_gates.json modulus {m} <= k={k}")
        if manifest.get("bundle_kind") == "prime_power_gate":
            if pp.get("pp_gate_lean_file") != "LonelyRunner/Sieve/PrimePowerGate.lean":
                errors.append("inputs/prime_power_gates.json missing LonelyRunner/Sieve/PrimePowerGate.lean reference")
            if not HEX64_RE.match(str(pp.get("pp_gate_lean_sha256", ""))):
                errors.append("inputs/prime_power_gates.json missing valid pp_gate_lean_sha256")
            if not pp.get("pp_gate_lean_theorem"):
                errors.append("inputs/prime_power_gates.json missing pp_gate_lean_theorem")
            gates_meta = pp.get("gates", [])
            if not isinstance(gates_meta, list) or sorted(int(g.get("modulus", -1)) for g in gates_meta) != sorted(pp_list):
                errors.append("inputs/prime_power_gates.json gates list mismatch vs prime_power_gates")
            else:
                for g in gates_meta:
                    gm = int(g["modulus"])
                    gq = int(g.get("q", -1))
                    ge = int(g.get("e", -1))
                    if not (is_prime(gq) and ge >= 2 and gq ** ge == gm):
                        errors.append(f"inputs/prime_power_gates.json invalid (q,e)=({gq},{ge}) for modulus {gm}")
                    if not g.get("chain") or not g.get("lean_theorem"):
                        errors.append(f"inputs/prime_power_gates.json missing chain/lean_theorem for modulus {gm}")
                    if g.get("verdict") not in ("EMPTY", "TIGHT"):
                        errors.append(f"inputs/prime_power_gates.json invalid verdict {g.get('verdict')} for modulus {gm}")


def verify_bundle(
    bundle_dir: str,
    live_replays: int = 0,
    ref_cpu: bool = True,
    solver_bin: str = "tools/solver/target/release/lr-solver",
    threads: int = max(1, os.cpu_count() or 4),
    seed: int = 20261208,
    engine_override: str = "auto",
    solver_hybrid: Optional[str] = None,
    solver_tree_pure: Optional[str] = None,
    replay_gpu: Optional[bool] = None,
) -> Tuple[bool, List[str]]:
    errors: List[str] = []

    # 1. SHA256SUMS verification
    sums_path = os.path.join(bundle_dir, "SHA256SUMS")
    if not os.path.exists(sums_path):
        return False, ["Missing SHA256SUMS"]
    checked_files = set()
    with open(sums_path, "r", encoding="utf-8") as f:
        for ln in f:
            ln = ln.strip()
            if not ln:
                continue
            parts = ln.split(None, 1)
            if len(parts) != 2:
                errors.append(f"Malformed SHA256SUMS line: {ln}")
                continue
            expected_sha, rel = parts[0].lower(), parts[1].strip()
            fpath = os.path.join(bundle_dir, rel)
            if not os.path.exists(fpath):
                errors.append(f"Missing bundle file listed in SHA256SUMS: {rel}")
                continue
            actual_sha = sha256_file(fpath)
            if actual_sha != expected_sha:
                errors.append(f"SHA256 mismatch on {rel}: expected {expected_sha}, got {actual_sha}")
            checked_files.add(rel)

    manifest_path = os.path.join(bundle_dir, "manifest.json")
    if not os.path.exists(manifest_path):
        return False, errors + ["Missing manifest.json"]
    manifest = json.load(open(manifest_path, encoding="utf-8"))

    required = {
        "EVIDENCE_ANCHOR.txt",
        "README.md",
        "manifest.json",
        "primes.tsv",
        "shards.jsonl",
        "replays.json",
        "survivors.jsonl",
        "inputs/genum_caps.json",
        "inputs/relation_caps.json",
        "inputs/wbounds_scenario.json",
        "inputs/lean_manifest.json",
        "inputs/prime_power_gates.json",
        "repro/verify_bundle.py",
    }
    for inp_rel in manifest.get("inputs_included", []):
        required.add(inp_rel)
    missing_req = required - checked_files
    if missing_req:
        errors.append(f"SHA256SUMS missing required files: {sorted(missing_req)}")

    # Check for unexpected untracked files inside bundle_dir (ignoring SHA256SUMS and .DS_Store)
    disk_files = set()
    for root, _dirs, files in os.walk(bundle_dir):
        for fn in files:
            if fn in ("SHA256SUMS", ".DS_Store"):
                continue
            rel_p = os.path.relpath(os.path.join(root, fn), bundle_dir).replace(os.sep, "/")
            disk_files.add(rel_p)
    untracked = disk_files - checked_files
    if untracked:
        errors.append(f"Unexpected untracked files in bundle not covered by SHA256SUMS: {sorted(untracked)}")

    # 2. Verify 90-digit Decimal threshold math & exact modulus D
    k = int(manifest["k"])
    n = int(manifest["n"])
    if n != k - 1:
        errors.append(f"manifest n={n} != k-1={k-1}")
    bundle_kind = manifest.get("bundle_kind", "prime_sieve")
    primes = [int(p) for p in manifest["primes"]]
    if len(primes) != len(set(primes)) or primes != sorted(primes):
        errors.append("manifest primes not strictly sorted / distinct")
    pp_gates = [int(q) for q in manifest.get("prime_power_gates", [])]
    if len(pp_gates) != len(set(pp_gates)):
        errors.append("manifest prime_power_gates contains duplicates")
    for m in pp_gates:
        if parse_prime_power(m) is None:
            errors.append(f"Non-prime-power in manifest prime_power_gates: {m}")
        if m <= k:
            errors.append(f"Prime-power gate {m} must exceed k={k}")
    base_lcm = int(manifest["base_lcm"])
    d_eff = base_lcm
    for q in pp_gates:
        d_eff = math.lcm(d_eff, q)
    if d_eff != int(manifest.get("effective_base_d", -1)):
        errors.append(f"effective_base_d mismatch: computed={d_eff} vs manifest={manifest.get('effective_base_d')}")
    for p in primes:
        if not is_prime(p):
            errors.append(f"Non-prime in manifest: {p}")
        if math.gcd(p, d_eff) != 1:
            errors.append(f"Prime {p} is not coprime to effective base D0={d_eff}")

    if bundle_kind == "prime_power_gate":
        if primes:
            errors.append("prime_power_gate bundle must have empty manifest primes list")
        if not pp_gates:
            errors.append("prime_power_gate bundle must have non-empty prime_power_gates")
        expected_moduli = sorted(pp_gates)
    else:
        in_bundle_pp = [int(q) for q in manifest.get("in_bundle_pp_gates", [])]
        for m in in_bundle_pp:
            if m not in pp_gates:
                errors.append(f"in_bundle_pp_gates modulus {m} not listed in prime_power_gates")
        expected_moduli = sorted(set(primes) | set(in_bundle_pp))

    exact_d_int = d_eff * math.prod(primes)
    if str(exact_d_int) != str(manifest.get("exact_modulus_d")):
        errors.append("exact_modulus_d mismatch vs d_eff * prod(primes)")

    with decimal.localcontext() as ctx:
        ctx.prec = 90
        ln_d_dec = Decimal(d_eff).ln() + sum((Decimal(p).ln() for p in primes), Decimal(0))
        bound_str = manifest.get("bound_log_b_str", str(manifest["bound_log_b"]))
        bound_dec = Decimal(str(bound_str))
        margin_dec = ln_d_dec - bound_dec
        if margin_dec < 0:
            errors.append(f"Threshold NOT met (90-digit): ln(D)={ln_d_dec} < bound={bound_dec}")
        tol = Decimal("1e-80")
        m_ln_90 = manifest.get("ln_d_exact_90")
        m_mg_90 = manifest.get("margin_exact_90")
        if m_ln_90 is None or abs(Decimal(str(m_ln_90)) - ln_d_dec) > tol:
            errors.append(f"ln_d_exact_90 mismatch beyond 1e-80: manifest={m_ln_90} vs calc={ln_d_dec}")
        if m_mg_90 is None or abs(Decimal(str(m_mg_90)) - margin_dec) > tol:
            errors.append(f"margin_exact_90 mismatch beyond 1e-80: manifest={m_mg_90} vs calc={margin_dec}")
        expected_log_p = {m: f"{Decimal(m).ln():.6f}" for m in expected_moduli}

    # 3. Verify inputs/*
    verify_inputs(bundle_dir, manifest, d_eff, errors)

    # 4. Verify shards.jsonl completeness and additive l1_hash
    shards: List[Dict[str, Any]] = []
    with open(os.path.join(bundle_dir, "shards.jsonl"), encoding="utf-8") as f:
        for ln in f:
            if ln.strip():
                shards.append(json.loads(ln))
    by_p: Dict[int, List[Dict[str, Any]]] = defaultdict(list)
    for sh in shards:
        by_p[int(sh["p"])].append(sh)

    if sorted(by_p.keys()) != expected_moduli:
        errors.append("shards.jsonl modulus set mismatch vs manifest")

    expect = manifest["expect"]
    calc_l1_total = 0
    calc_hash_total: Optional[int] = 0
    per_prime_calc: Dict[int, Dict[str, Any]] = {}
    for p in expected_moduli:
        rows = sorted(by_p[p], key=lambda r: int(r["shard_idx"]))
        totals = {int(r["shard_total"]) for r in rows}
        if len(totals) != 1:
            errors.append(f"p={p}: inconsistent shard_total {totals}")
            continue
        n_sh = next(iter(totals))
        idxs = [int(r["shard_idx"]) for r in rows]
        if idxs != list(range(n_sh)):
            errors.append(f"p={p}: incomplete shard indices {idxs} vs 0..{n_sh-1}")
        if n_sh > 1:
            wis = [r.get("work_items") for r in rows]
            twis = [r.get("total_work_items") for r in rows]
            if any(v is None for v in wis) or any(v is None for v in twis):
                errors.append(f"p={p}: missing work_items/total_work_items on sharded prime")
            elif len(set(twis)) != 1 or sum(wis) != twis[0]:
                errors.append(f"p={p}: work_items partition mismatch sum={sum(wis)} vs total={twis}")
        verdicts = set()
        for r in rows:
            v = r.get("verdict")
            verdicts.add(v)
            sh_expect = r.get("expect") or expect
            if manifest.get("engine") == "mixed":
                sh_eng_check = r.get("engine")
                if sh_eng_check not in ("lr-solver", "hybrid", "tree-pure"):
                    errors.append(
                        f"p={p} shard={r['shard_idx']}: mixed bundle missing valid shard engine ({sh_eng_check!r})"
                    )
            ok_v = (
                (v == "EMPTY")
                or (sh_expect == "TIGHT" and v == "TIGHT" and r.get("non_tight") in (None, 0))
                or (sh_expect == "TIGHT" and v == "SURVIVOR" and r.get("tight_only") == 1 and r.get("non_tight") == 0)
            )
            if not ok_v:
                errors.append(f"p={p} shard={r['shard_idx']}: invalid verdict {v} (expect={sh_expect})")

        p_verdict = "EMPTY" if verdicts == {"EMPTY"} else "TIGHT"
        p_l1 = sum(int(r.get("l1_covers") or 0) for r in rows)
        calc_l1_total += p_l1
        if all(r.get("l1_hash") for r in rows):
            p_h = sum(int(r["l1_hash"], 16) for r in rows) % MOD_128
            p_h_hex = f"{p_h:032x}"
            if calc_hash_total is not None:
                calc_hash_total = (calc_hash_total + p_h) % MOD_128
        else:
            p_h_hex = ""
            calc_hash_total = None
        canon_bytes = "".join(json.dumps(r, sort_keys=True) + "\n" for r in rows).encode("utf-8")
        art_sha = hashlib.sha256(canon_bytes).hexdigest()
        per_prime_calc[p] = {
            "shards": len(rows),
            "verdict": p_verdict,
            "l1_covers": p_l1,
            "l1_hash": p_h_hex,
            "lifts": sum(int(r.get("lifts") or 0) for r in rows),
            "cover_nodes": sum(int(r.get("cover_nodes") or 0) for r in rows),
            "gpu_nodes": sum(int(r.get("gpu_nodes") or 0) for r in rows),
            "work_items": sum(int(r.get("work_items") or 0) for r in rows),
            "artifact_sha256": art_sha,
        }

    if calc_l1_total != manifest["total_l1_covers"]:
        errors.append(f"total_l1_covers mismatch: manifest={manifest['total_l1_covers']} vs shards={calc_l1_total}")
    if calc_hash_total is not None:
        calc_hash_hex = f"{calc_hash_total:032x}"
        if manifest.get("total_l1_hash") != calc_hash_hex:
            errors.append(f"total_l1_hash mismatch: manifest={manifest.get('total_l1_hash')} vs shards={calc_hash_hex}")

    # 5. Cross-check primes.tsv (including log_p and artifact_sha256)
    with open(os.path.join(bundle_dir, "primes.tsv"), encoding="utf-8") as f:
        tsv_rows = list(csv.DictReader(f, delimiter="\t"))
    if len(tsv_rows) != len(expected_moduli):
        errors.append(f"primes.tsv row count {len(tsv_rows)} != {len(expected_moduli)}")
    for tr in tsv_rows:
        p = int(tr["p"])
        cc = per_prime_calc.get(p)
        if cc is None:
            errors.append(f"primes.tsv unexpected modulus {p}")
            continue
        if tr.get("log_p") != expected_log_p[p]:
            errors.append(f"primes.tsv log_p mismatch on p={p}: {tr.get('log_p')} vs {expected_log_p[p]}")
        if (
            int(tr["shards"]) != cc["shards"]
            or tr["verdict"] != cc["verdict"]
            or int(tr["l1_covers"]) != cc["l1_covers"]
            or tr["l1_hash"] != cc["l1_hash"]
            or int(tr["lifts"]) != cc["lifts"]
            or int(tr["cover_nodes"]) != cc["cover_nodes"]
            or int(tr["gpu_nodes"]) != cc["gpu_nodes"]
            or int(tr["work_items"]) != cc["work_items"]
            or tr["artifact_sha256"] != cc["artifact_sha256"]
        ):
            errors.append(f"primes.tsv mismatch on p={p}")

    # Cross-check inputs/prime_power_gates.json per-gate l1_covers & l1_hash on prime_power_gate bundles
    if bundle_kind == "prime_power_gate":
        pp_path = os.path.join(bundle_dir, "inputs", "prime_power_gates.json")
        if os.path.exists(pp_path):
            pp_doc = json.load(open(pp_path, encoding="utf-8"))
            for g in pp_doc.get("gates", []):
                gm = int(g["modulus"])
                cc = per_prime_calc.get(gm)
                if cc is not None:
                    if int(g.get("l1_covers", -1)) != cc["l1_covers"] or g.get("l1_hash") != cc["l1_hash"]:
                        errors.append(f"inputs/prime_power_gates.json l1_covers/l1_hash mismatch on modulus {gm}")

    # 6. Verify survivors.jsonl (for TIGHT runs, independently verify inTightOrbitOf in pure Python)
    survivors: List[Dict[str, Any]] = []
    with open(os.path.join(bundle_dir, "survivors.jsonl"), encoding="utf-8") as f:
        for ln in f:
            if ln.strip():
                survivors.append(json.loads(ln))
    if expect == "EMPTY" and survivors:
        errors.append(f"EMPTY bundle contains {len(survivors)} survivors")
    for sv in survivors:
        sp = int(sv["p"])
        vec = [int(x) for x in sv["v"]]
        if not in_tight_orbit_mod_p(n, sp, vec):
            errors.append(f"Non-tight survivor in survivors.jsonl at p={sp}: {vec}")

    # 7. Verify recorded replays.json
    replays = json.load(open(os.path.join(bundle_dir, "replays.json"), encoding="utf-8"))
    for rp in replays:
        if not rp.get("match"):
            errors.append(f"Recorded replay FAILED: p={rp.get('p')} shard={rp.get('shard')} diffs={rp.get('diffs')}")
        if rp.get("prod_l1_hash") is not None and not rp.get("l1_hash_match"):
            errors.append(f"Recorded replay l1_hash mismatch: p={rp.get('p')} shard={rp.get('shard')}")

    # 8. Optional live independent replay
    if live_replays > 0 and shards:
        rng = random.Random(seed)
        cnt = min(live_replays, len(shards))
        sampled = sorted(rng.sample(shards, cnt), key=lambda r: (r["p"], r["shard_idx"]))
        print(
            f"[verify] Live replaying {cnt}/{len(shards)} shards (ref_cpu={ref_cpu}, threads={threads})...",
            flush=True,
        )
        for sh in sampled:
            sh_engine = sh.get("engine") or manifest.get("engine") or "lr-solver"
            if sh_engine == "mixed":
                errors.append(f"p={sh['p']} shard={sh['shard_idx']}: missing per-shard engine in mixed bundle")
                continue
            if engine_override != "auto":
                sh_engine = engine_override
            bin_path = _resolve_engine_bin(solver_bin, sh_engine, solver_hybrid, solver_tree_pure)
            env = os.environ.copy()
            sh_env = {str(ek): str(ev) for ek, ev in (sh.get("env") or {}).items()}
            env.update(sh_env)
            if sh_engine == "lr-solver":
                if ref_cpu:
                    for ek in (
                        "LR_GPU",
                        "LR_WGAIN",
                        "LR_HW",
                        "LR_CLIQUE",
                        "LR_BRANCH",
                        "LR_DUALINH",
                        "LR_IRRED",
                        "LR_NOGOOD",
                        "LR_DOM3",
                        "LR_SAT_JOINT",
                    ):
                        env[ek] = "0"
                elif replay_gpu is not None:
                    env["LR_GPU"] = "1" if replay_gpu else "0"
                if sh.get("modulus_kind") == "prime_power" or not is_prime(int(sh["p"])):
                    if "LR_ORDERLY" not in sh_env:
                        env["LR_ORDERLY"] = "0"
                    if "LR_ORDERLY_LEAF" not in sh_env:
                        env["LR_ORDERLY_LEAF"] = "0"
            elif sh_engine == "hybrid":
                eff_hybrid_gpu = False if ref_cpu else (
                    replay_gpu
                    if replay_gpu is not None
                    else (str(sh_env.get("LR_GPU", "0")).strip() not in ("", "0"))
                )
                env["LR_GPU"] = "1" if eff_hybrid_gpu else "0"
            env["LR_SPLIT_DEPTH"] = str(sh["split_depth"])
            env["LR_SHARD_INFO"] = "1"
            env["LR_SHARD"] = f"{sh['shard_idx']}/{sh['shard_total']}"
            max_surv = 1 if expect == "EMPTY" else 10000
            if sh_engine == "hybrid":
                cmd = [
                    bin_path, str(n), str(sh["p"]),
                    "--threads", str(1 if ref_cpu else threads),
                    "--shard", f"{sh['shard_idx']}/{sh['shard_total']}",
                ]
                if sh_env.get("LR_HYBRID_S0"):
                    cmd += ["--s0", sh_env["LR_HYBRID_S0"]]
                if sh_env.get("LR_MAX_E"):
                    cmd += ["--max-e", sh_env["LR_MAX_E"]]
                if sh_env.get("LR_Q0"):
                    cmd += ["--q0", sh_env["LR_Q0"]]
                if ref_cpu:
                    cmd += ["--no-gpu", "--no-wgain"]
                else:
                    cmd.append("--gpu" if eff_hybrid_gpu else "--no-gpu")
            elif sh_engine == "tree-pure":
                cmd = [
                    bin_path, str(n), str(sh["p"]),
                    "--threads", str(1 if ref_cpu else threads),
                    "--shard", f"{sh['shard_idx']}/{sh['shard_total']}",
                    "--timeout-ms", str(sh_env.get("LR_TIMEOUT_MS", "3600000")),
                ]
                if sh_env.get("LR_MAX_E"):
                    cmd += ["--max-e", sh_env["LR_MAX_E"]]
                if sh_env.get("LR_Q0"):
                    cmd += ["--q0", sh_env["LR_Q0"]]
                if ref_cpu:
                    cmd.append("--no-wgain")
            else:
                cmd = [
                    bin_path, "solve", str(n), str(sh["p"]), str(sh["chain"]),
                    "--threads", str(threads), "--max-survivors", str(max_surv),
                ]
            t0 = time.perf_counter()
            proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
            dt_s = time.perf_counter() - t0
            if proc.returncode != 0:
                errors.append(f"Live replay crashed p={sh['p']} shard={sh['shard_idx']}: rc={proc.returncode}")
                continue
            rep = parse_solver_basic(proc.stdout, proc.stderr)
            diffs = []
            for fld in ("verdict", "l1_covers", "l1_hash", "tight_only", "non_tight", "work_items", "total_work_items"):
                if sh.get(fld) is not None and rep.get(fld) != sh.get(fld):
                    diffs.append(f"{fld}: bundle={sh.get(fld)} vs live={rep.get(fld)}")
            ok = len(diffs) == 0
            print(
                f"  {'MATCH' if ok else 'MISMATCH':8s} p={sh['p']:4d} shard={sh['shard_idx']}/{sh['shard_total']} "
                f"l1={rep['l1_covers']} hash={rep['l1_hash']} ({dt_s:.3f}s)",
                flush=True,
            )
            if not ok:
                errors.append(f"Live replay mismatch p={sh['p']} shard={sh['shard_idx']}: {diffs}")

    return len(errors) == 0, errors


def resolve_default_bundle_dir() -> str:
    here = os.path.dirname(os.path.abspath(__file__))
    if os.path.basename(here) == "repro":
        return os.path.dirname(here)
    return "."


def main() -> None:
    ap = argparse.ArgumentParser(description="Standalone 90-digit verifier for Lonely Runner proof bundles (v2)")
    ap.add_argument(
        "bundle_dir",
        nargs="?",
        default=None,
        help="Path to proof bundle directory (defaults to parent dir when run as repro/verify_bundle.py)",
    )
    ap.add_argument("--replay", type=int, default=0, help="Number of random shards to live-replay via lr-solver")
    ap.add_argument("--ref-cpu", action="store_true", help="Use minimal scalar CPU reference mode for live replays")
    gpu_grp = ap.add_mutually_exclusive_group()
    gpu_grp.add_argument("--gpu", dest="replay_gpu", action="store_true", default=None, help="Force GPU on live replays (ignored when --ref-cpu)")
    gpu_grp.add_argument("--no-gpu", dest="replay_gpu", action="store_false", help="Force CPU on live replays")
    ap.add_argument("--solver", default="tools/solver/target/release/lr-solver")
    ap.add_argument(
        "--engine",
        choices=("auto", "lr-solver", "hybrid", "tree-pure"),
        default="auto",
        help="Solver engine override for live replays (default: auto from bundle manifest/shard)",
    )
    ap.add_argument("--solver-hybrid", default=None)
    ap.add_argument("--solver-tree-pure", default=None)
    ap.add_argument("--threads", type=int, default=max(1, os.cpu_count() or 4))
    ap.add_argument("--seed", type=int, default=20261208)
    args = ap.parse_args()

    bundle_dir = args.bundle_dir if args.bundle_dir is not None else resolve_default_bundle_dir()

    ok, errs = verify_bundle(
        bundle_dir=bundle_dir,
        live_replays=args.replay,
        ref_cpu=args.ref_cpu,
        solver_bin=args.solver,
        threads=args.threads,
        seed=args.seed,
        engine_override=args.engine,
        solver_hybrid=args.solver_hybrid,
        solver_tree_pure=args.solver_tree_pure,
        replay_gpu=args.replay_gpu,
    )
    if ok:
        m = json.load(open(os.path.join(bundle_dir, "manifest.json"), encoding="utf-8"))
        mod_desc = (
            f"{len(m.get('prime_power_gates', []))} pp_gates {m.get('prime_power_gates', [])}"
            if m.get("bundle_kind") == "prime_power_gate"
            else f"{m['primes_count']}p"
        )
        print(
            f"\nBUNDLE VERIFY PASS ({m.get('schema_version')}): {m['bundle_id']} "
            f"(k={m['k']}, track={m['track']}, {mod_desc}, {m['total_shards']} shards, "
            f"lnD={m['ln_d']:.6f} >= {m['bound_log_b']}, margin={m['margin']:+.6f}, "
            f"l1={m['total_l1_covers']:,}, total_l1_hash={m['total_l1_hash']}, "
            f"survivors={m['survivors_count']}, replays={m['ref_replays_passed']}/{m['ref_replays_total']}, "
            f"lean_files={m['lean_files_count']}, genum_req={m['genum_required']})"
        )
        sys.exit(0)
    else:
        print("\nBUNDLE VERIFY FAIL:")
        for e in errs:
            print(f"  - {e}")
        sys.exit(1)


if __name__ == "__main__":
    main()
