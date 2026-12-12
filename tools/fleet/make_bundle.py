#!/usr/bin/env python3
"""Build a self-contained, Zenodo-style tamper-evident sieve proof bundle (lr-proof-bundle-v2).

Subcommands:
  run     Run lr-solver directly across a prime list (with optional sharding and
          minimal scalar CPU reference replays) and write a complete bundle.
  export  Export a completed fleet.db run_id into the same bundle format.

Output directory contents:
  EVIDENCE_ANCHOR.txt         Human-readable verification anchor card
  README.md                   Certificate summary & offline verification guide
  manifest.json               Full proof metadata, 90-digit Decimal threshold math, provenance
  primes.tsv                  Per-prime ledger (log_p, verdict, l1_covers, l1_hash, artifact_sha256)
  shards.jsonl                Per-shard execution ledger (work items, l1_hash, binary_sha256, git_sha)
  replays.json                Independent minimal scalar CPU reference replay records
  survivors.jsonl             Collected survivor tuples (empty for EMPTY; tight tuples for TIGHT)
  inputs/genum_caps.json      Audited genum relation-cell caps (or explicit genum_required=false)
  inputs/genum_thmk_certs.json  (Optional, when surviving_orbits non-empty) Theorem K certs
  inputs/relation_caps.json   Pure-kernel scCap Gram-determinant caps (or relation_caps_required=false)
  inputs/wbounds_scenario.json  W-sliced geometry scenario summary & intervals
  inputs/lean_manifest.json   Lean toolchain, axiom footprint, and transitive Lean file SHA-256 closure
  inputs/prime_power_gates.json  Base divisor & prime-power gate factorization/theorem record
  repro/verify_bundle.py      Bundled standalone zero-dependency 90-digit offline verifier
  SHA256SUMS                  sha256sum-compatible checksums for every file in the bundle
"""
from __future__ import annotations

import argparse
import csv
import datetime as dt
import decimal
import hashlib
import json
import math
import os
import random
import re
import shutil
import socket
import sqlite3
import subprocess
import sys
import tempfile
import time
from collections import defaultdict, deque
from decimal import Decimal
from typing import Any, Dict, List, Optional, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, "..", ".."))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from server import (  # noqa: E402
    BASE_LCM_BY_K,
    PP_GATE_SAFE_CHAINS,
    PP_GATE_SUITES,
    parse_prime_power,
    parse_shard_map,
    pp_gate_lean_theorem,
    shards_for_prime,
)
from worker import (  # noqa: E402
    build_engine_cmd,
    detect_git_sha,
    file_sha256,
    parse_solver_output,
    resolve_engine_binary,
)

MOD_128 = 1 << 128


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


def factorize_int(m: int) -> List[List[int]]:
    if m <= 1:
        return []
    facs: List[List[int]] = []
    n = m
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            facs.append([d, e])
        d = 3 if d == 2 else d + 2
    if n > 1:
        facs.append([n, 1])
    return facs


def format_factored(facs: List[List[int]]) -> str:
    if not facs:
        return "1"
    parts = []
    for q, e in facs:
        parts.append(f"{q}^{e}" if e > 1 else str(q))
    return " * ".join(parts)


def format_dec_prefix(val: Decimal, width: int = 90) -> str:
    s = f"{val:.85f}"
    return s[:width]


def parse_chain_ell(chain: str) -> int:
    ell = 1
    for tok in chain.split(","):
        tok = tok.strip()
        if tok:
            ell *= int(tok)
    return ell


def add_hex128(hexes: List[Optional[str]]) -> Optional[str]:
    if not hexes or any(h is None for h in hexes):
        return None
    acc = 0
    for h in hexes:
        acc = (acc + int(h, 16)) % MOD_128  # type: ignore[arg-type]
    return f"{acc:032x}"


def build_genum_inputs(
    n: int, k: int, track: str, genum_key: Optional[str]
) -> Tuple[Dict[str, Any], Optional[Dict[str, Any]]]:
    if track.upper() in ("P", "P_R0"):
        return (
            {
                "schema": "lr-genum-caps-v1",
                "k": k,
                "n": n,
                "track": track,
                "genum_required": False,
                "note": "Track P uses pure-kernel bounds only; zero GenumCaps hypotheses.",
                "cells": [],
            },
            None,
        )

    src_rel = (
        "tools/genum/genum_caps_k16_k17.json"
        if n <= 16
        else "tools/genum/genum_caps_k18_k21.json"
    )
    src_abs = os.path.join(REPO_ROOT, src_rel)
    if not os.path.exists(src_abs):
        raise FileNotFoundError(f"Missing genum source JSON: {src_abs}")

    lean_rel = (
        "LonelyRunner/Sieve/GenumCapsLow.lean"
        if n <= 16
        else "LonelyRunner/Sieve/GenumCaps.lean"
    )
    lean_abs = os.path.join(REPO_ROOT, lean_rel)
    if not os.path.exists(lean_abs):
        raise FileNotFoundError(f"Missing Lean GenumCaps file: {lean_abs}")

    data = json.load(open(src_abs, encoding="utf-8"))
    sec_key = genum_key or f"n{n}"
    if sec_key not in data:
        raise KeyError(f"Section '{sec_key}' not found in {src_rel} (available: {list(data.keys())})")
    sec = data[sec_key]
    raw_cells = sec.get("cells", [])

    summary_cells: List[Dict[str, Any]] = []
    thmk_cells: List[Dict[str, Any]] = []
    surv_total = 0
    nonzero_cap = 0
    thmk_refuted = 0
    for c in raw_cells:
        orbits = c.get("surviving_orbits", [])
        c_sum = {ck: cv for ck, cv in c.items() if ck != "surviving_orbits"}
        if "surviving_orbits" in c:
            c_sum["surviving_orbits_count"] = len(orbits)
        summary_cells.append(c_sum)
        if int(c.get("maxg", 0)) > 0:
            nonzero_cap += 1
        if c.get("thmk_refuted_all"):
            thmk_refuted += 1
        if orbits:
            surv_total += len(orbits)
            thmk_cells.append({
                "r": c["r"],
                "a": c["a"],
                "maxg": c["maxg"],
                "thmk_refuted_all": c.get("thmk_refuted_all"),
                "surviving_orbits": orbits,
            })

    caps_doc: Dict[str, Any] = {
        "schema": "lr-genum-caps-v1",
        "k": k,
        "n": n,
        "track": track,
        "genum_required": True,
        "algo_version": data.get("algo_version"),
        "section_key": sec_key,
        "source_json_path": src_rel,
        "source_json_sha256": sha256_file(src_abs),
        "lean_genum_file": lean_rel,
        "lean_genum_sha256": sha256_file(lean_abs),
        "cells_count": len(summary_cells),
        "nonzero_cap_cells": nonzero_cap,
        "thmk_refuted_cells": thmk_refuted,
        "surviving_orbits_total": surv_total,
        "cells": summary_cells,
    }
    if "total_time_s" in sec:
        caps_doc["total_time_s"] = sec["total_time_s"]

    thmk_doc: Optional[Dict[str, Any]] = None
    if thmk_cells:
        thmk_doc = {
            "schema": "lr-genum-thmk-certs-v1",
            "k": k,
            "n": n,
            "track": track,
            "section_key": sec_key,
            "source_json_path": src_rel,
            "source_json_sha256": caps_doc["source_json_sha256"],
            "cells_with_orbits": len(thmk_cells),
            "surviving_orbits_total": surv_total,
            "cells": thmk_cells,
        }
    return caps_doc, thmk_doc


def build_relation_caps_input(
    n: int, k: int, track: str, pure_r0: bool
) -> Dict[str, Any]:
    if pure_r0:
        return {
            "schema": "lr-relation-caps-v1",
            "k": k,
            "n": n,
            "track": track,
            "relation_caps_required": False,
            "note": "Pure r = 0 W-sliced certificates (no rank r >= 3 RelationCaps required).",
            "rows": [],
        }

    if n < 13:
        return {
            "schema": "lr-relation-caps-v1",
            "k": k,
            "n": n,
            "track": track,
            "relation_caps_required": False,
            "note": f"At n = {n}, Track {track} uses GenumCapsLow / RelationRankLow directly without scCap13..20.",
            "rows": [],
        }

    if 13 <= n <= 16:
        def_rel = "LonelyRunner/Sieve/RelationCapsLow.lean"
        check_rel = def_rel
    elif 17 <= n <= 20:
        def_rel = "LonelyRunner/Sieve/RelationCapsCore.lean"
        check_rel = f"LonelyRunner/Sieve/RelationCaps{n}.lean"
    else:
        raise ValueError(f"Unsupported n={n} for RelationCaps extraction")

    def_abs = os.path.join(REPO_ROOT, def_rel)
    check_abs = os.path.join(REPO_ROOT, check_rel)
    if not os.path.exists(def_abs):
        raise FileNotFoundError(f"Missing RelationCaps definition file: {def_abs}")
    if not os.path.exists(check_abs):
        raise FileNotFoundError(f"Missing RelationCaps check file: {check_abs}")

    def_txt = open(def_abs, encoding="utf-8").read()
    m_def = re.search(
        rf"def\s+scCap{n}\s*\(r\s+a\s*:\s*ℕ\)\s*:\s*ℕ\s*:=\s*\n(.*?)(?=\n(?:def|theorem|end|/-|\Z))",
        def_txt,
        re.S,
    )
    if not m_def:
        raise ValueError(f"Could not parse def scCap{n} in {def_rel}")

    block = m_def.group(1)
    rows: List[Dict[str, Any]] = []
    for m_row in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap\s+a\s*\[([^\]]*)\]", block):
        r_val = int(m_row.group(1))
        pairs_str = m_row.group(2)
        entries = [
            {"a": int(a_s), "cap": int(c_s)}
            for a_s, c_s in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", pairs_str)
        ]
        rows.append({"r": r_val, "entries": entries})

    if not rows:
        raise ValueError(f"No scCap{n} rows parsed from {def_rel}")

    check_txt = open(check_abs, encoding="utf-8").read()
    m_chk = re.search(
        rf"checkCapRowRange\s+{n}\s+\d+\s+(\d+)\s+(\d+)\s+scCap{n}",
        check_txt,
    )
    riesz_thresh = (
        {"num": int(m_chk.group(1)), "den": int(m_chk.group(2))} if m_chk else None
    )

    source_files = [{"path": def_rel, "sha256": sha256_file(def_abs)}]
    if check_rel != def_rel:
        source_files.append({"path": check_rel, "sha256": sha256_file(check_abs)})

    return {
        "schema": "lr-relation-caps-v1",
        "k": k,
        "n": n,
        "track": track,
        "relation_caps_required": True,
        "lean_def_name": f"scCap{n}",
        "riesz_delta_threshold": riesz_thresh,
        "verification_method": "Lean 4 kernel (decide +kernel)",
        "source_files": source_files,
        "rows_count": len(rows),
        "cells_count": sum(len(row["entries"]) for row in rows),
        "rows": rows,
    }


def build_wbounds_scenario_input(
    n: int,
    k: int,
    track: str,
    bound_log_b: float,
    d_eff: int,
    lean_module: str,
    divisor_key: str,
) -> Dict[str, Any]:
    doc: Dict[str, Any] = {
        "schema": "lr-wbounds-scenario-v1",
        "k": k,
        "n": n,
        "track": track,
        "divisor_key": divisor_key,
        "effective_base_d": d_eff,
        "bound_log_b": bound_log_b,
        "lean_module": lean_module,
    }

    if lean_module.startswith("LonelyRunner.Sieve.StagedCellsW17Sound"):
        cert_rel = lean_module.replace(".", "/") + ".lean"
        cert_abs = os.path.join(REPO_ROOT, cert_rel)
        doc["lean_certs_file"] = cert_rel
        if os.path.exists(cert_abs):
            doc["lean_certs_sha256"] = sha256_file(cert_abs)
        doc["mode"] = "pure_kernel_w17sound_quartic"
        doc["B_target"] = bound_log_b
        return doc

    # Special pure r=0 Lean W-cert files for k=12 and k=13 Track P
    if lean_module == "LonelyRunner.TwelveRunnersStaged" and track.upper() == "P":
        cert_rel = "LonelyRunner/Sieve/TwelveWCerts.lean"
        cert_abs = os.path.join(REPO_ROOT, cert_rel)
        doc["lean_certs_file"] = cert_rel
        doc["lean_certs_sha256"] = sha256_file(cert_abs)
        doc["mode"] = "pure_r0_w_sliced_rat"
        doc["Mn"] = "49/31250"
        doc["H0_base"] = 530
        doc["B_target"] = 183.0
        doc["pure_r0_intervals"] = [
            {"index": 0, "W_lo": [1, 2], "W_hi": [1, 1], "H0": "530", "stages": 6, "B_prime_approx": 179.591},
            {"index": 1, "W_lo": [1, 1], "W_hi": [7, 4], "H0": "3508/5", "stages": 6, "B_prime_approx": 180.330},
            {"index": 2, "W_lo": [7, 4], "W_hi": [11, 2], "H0": "72577/50", "stages": 5, "B_prime_approx": 182.927},
        ]
    elif lean_module == "LonelyRunner.ThirteenRunnersW" and track.upper() == "P":
        cert_rel = "LonelyRunner/Sieve/ThirteenWCerts.lean"
        cert_abs = os.path.join(REPO_ROOT, cert_rel)
        doc["lean_certs_file"] = cert_rel
        doc["lean_certs_sha256"] = sha256_file(cert_abs)
        doc["mode"] = "pure_r0_w_sliced_rat_bootstrap"
        doc["Mn"] = "639/500000"
        doc["H0_base"] = 659
        doc["phase1_bootstrap"] = {"B_mid1": 246.0, "B_mid2": 236.0}
        doc["B_target"] = 225.5
        doc["pure_r0_intervals"] = [
            {"index": 0, "W_lo": [1, 2], "W_hi": [7, 8]},
            {"index": 1, "W_lo": [7, 8], "W_hi": [1, 1]},
            {"index": 2, "W_lo": [1, 1], "W_hi": [5, 4]},
            {"index": 3, "W_lo": [5, 4], "W_hi": [7, 4]},
            {"index": 4, "W_lo": [7, 4], "W_hi": [3, 1]},
            {"index": 5, "W_lo": [3, 1], "W_hi": [4, 1]},
            {"index": 6, "W_lo": [4, 1], "W_hi": [6, 1]},
        ]

    # Load compact W-sliced scenario summary from staged_cells_w_*_data.json if present
    src_rel = (
        "scripts/staged_cells_w_low_data.json"
        if n <= 15
        else (
            "scripts/staged_cells_w16_data.json"
            if n == 16
            else "scripts/staged_cells_w_data.json"
        )
    )
    src_abs = os.path.join(REPO_ROOT, src_rel)
    if os.path.exists(src_abs):
        data = json.load(open(src_abs, encoding="utf-8"))
        case = data.get("cases", {}).get(str(n))
        if case:
            s2 = case.get("stage2_W", {}).get(track.upper(), {})
            blk = s2.get(divisor_key)
            if blk:
                intervals_summary = []
                worst_iv = None
                for idx, iv in enumerate(blk.get("intervals", [])):
                    b_iv = iv.get("B_scen_float")
                    entry = {
                        "index": idx,
                        "W_lo": iv.get("W_lo"),
                        "W_hi": iv.get("W_hi"),
                        "S": iv.get("S"),
                        "B_scen_float": b_iv,
                        "cells_count": len(iv.get("cells", [])),
                        "a_init": iv.get("a_init"),
                        "a_final": iv.get("a_final"),
                    }
                    intervals_summary.append(entry)
                    if b_iv is not None and (worst_iv is None or b_iv > worst_iv["B_scen_float"]):
                        worst_iv = {"index": idx, "W_lo": iv.get("W_lo"), "W_hi": iv.get("W_hi"), "B_scen_float": b_iv}

                summary = {
                    "source_json_path": src_rel,
                    "source_json_sha256": sha256_file(src_abs),
                    "metadata": data.get("metadata"),
                    "B_PB_strict_float": case.get("B_PB_strict_float"),
                    "B_rppW_only_float": blk.get("B_rppW_only_float"),
                    "B0_PB_float": blk.get("B0_PB_float"),
                    "B_scen_float": blk.get("B_scen_float"),
                    "B_target_float": blk.get("B_target_float"),
                    "num_intervals": blk.get("num_intervals"),
                    "total_stages": blk.get("total_stages"),
                    "total_dmax_witnesses": blk.get("total_dmax_witnesses"),
                    "total_pd_witnesses": blk.get("total_pd_witnesses"),
                    "worst_interval": worst_iv,
                    "intervals": intervals_summary,
                }
                if "lean_certs_file" in doc:
                    doc["wbounds_reference"] = summary
                else:
                    doc["mode"] = "staged_cells_w_sliced"
                    doc["B_target"] = blk.get("B_target_float")
                    doc.update(summary)

    return doc


def build_lean_manifest_input(
    lean_module: str,
    lean_theorem: str,
    extra_modules: List[str],
    k: int,
    track: str,
    expect: str,
    axiom_footprint: List[str],
    tight_lift_info: Dict[str, Any],
) -> Dict[str, Any]:
    tc_path = os.path.join(REPO_ROOT, "lean-toolchain")
    lean_toolchain = open(tc_path, encoding="utf-8").read().strip() if os.path.exists(tc_path) else "unknown"

    seeds: List[str] = []
    if lean_module:
        seeds.append(lean_module)
    for m in extra_modules:
        if m and m not in seeds:
            seeds.append(m)

    visited = set()
    queue: deque[str] = deque(seeds)
    lean_files: List[Dict[str, Any]] = []
    import_re = re.compile(
        r"^\s*(?:public\s+|meta\s+)*import\s+(LonelyRunner(?:\.[A-Za-z0-9_']+)+)",
        re.M,
    )

    while queue:
        mod = queue.popleft()
        if mod in visited:
            continue
        visited.add(mod)
        rel_path = mod.replace(".", "/") + ".lean"
        abs_path = os.path.join(REPO_ROOT, rel_path)
        if not os.path.exists(abs_path):
            raise FileNotFoundError(f"Lean module '{mod}' expected at missing path: {abs_path}")
        lean_files.append({
            "module": mod,
            "path": rel_path,
            "bytes": os.path.getsize(abs_path),
            "sha256": sha256_file(abs_path),
        })
        txt = open(abs_path, encoding="utf-8").read()
        for m in import_re.finditer(txt):
            imp = m.group(1)
            if imp not in visited:
                queue.append(imp)

    lean_files.sort(key=lambda x: x["module"])
    return {
        "schema": "lr-lean-manifest-v1",
        "k": k,
        "track": track,
        "expect": expect,
        "lean_toolchain": lean_toolchain,
        "entry_module": lean_module,
        "lean_theorem": lean_theorem,
        "extra_modules": extra_modules,
        "lean_files_count": len(lean_files),
        "axiom_footprint": axiom_footprint,
        "tight_lift_info": tight_lift_info,
        "lean_files": lean_files,
    }


def build_pp_gates_input(
    k: int,
    n: int,
    base_lcm: int,
    prime_power_gates: List[int],
    pp_theorem: str,
    gate_records: Optional[List[Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    for m in prime_power_gates:
        if parse_prime_power(m) is None:
            raise ValueError(f"Invalid prime-power gate modulus {m}: expected q^e with q prime and e >= 2")
        if m <= k:
            raise ValueError(f"Prime-power gate modulus {m} must exceed k={k}")

    d_eff = base_lcm
    for q in prime_power_gates:
        d_eff = math.lcm(d_eff, q)
    base_facs = factorize_int(base_lcm)
    eff_facs = factorize_int(d_eff)

    pp_file_rel: Optional[str] = None
    pp_file_sha: Optional[str] = None
    if prime_power_gates:
        pp_file_rel = "LonelyRunner/Sieve/PrimePowerGate.lean"
        pp_file_abs = os.path.join(REPO_ROOT, pp_file_rel)
        if os.path.exists(pp_file_abs):
            pp_file_sha = sha256_file(pp_file_abs)

    doc: Dict[str, Any] = {
        "schema": "lr-prime-power-gates-v1",
        "k": k,
        "n": n,
        "base_lcm": base_lcm,
        "base_lcm_factored": base_facs,
        "base_lcm_factored_str": format_factored(base_facs),
        "prime_power_gates": prime_power_gates,
        "effective_base_d": d_eff,
        "effective_base_d_factored": eff_facs,
        "effective_base_d_factored_str": format_factored(eff_facs),
        "pp_gate_lean_file": pp_file_rel,
        "pp_gate_lean_sha256": pp_file_sha,
        "pp_gate_lean_theorem": pp_theorem or None,
    }
    if prime_power_gates:
        doc["extra_factor"] = d_eff // base_lcm
        doc["log_gain_nats"] = round(math.log(d_eff / base_lcm), 6)
    if gate_records is not None:
        doc["gates"] = gate_records
    return doc


def run_solver_shard(
    solver_bin: str,
    n: int,
    p: int,
    chain: str,
    expect: str,
    split_depth: int,
    shard_idx: int,
    shard_total: int,
    threads: int,
    env_overrides: Dict[str, str],
    use_gpu: bool,
    ref_cpu: bool = False,
    surv_dump_path: Optional[str] = None,
    engine: str = "lr-solver",
    solver_hybrid: Optional[str] = None,
    solver_tree_pure: Optional[str] = None,
) -> Dict[str, Any]:
    bin_path = resolve_engine_binary(solver_bin, engine, solver_hybrid, solver_tree_pure)
    env = os.environ.copy()
    task_env = {str(k): str(v) for k, v in env_overrides.items()}
    env.update(task_env)
    if engine == "lr-solver":
        if ref_cpu:
            env["LR_GPU"] = "0"
            env["LR_WGAIN"] = "0"
            env["LR_HW"] = "0"
            env["LR_CLIQUE"] = "0"
            env["LR_BRANCH"] = "0"
            env["LR_DUALINH"] = "0"
            env["LR_IRRED"] = "0"
            env["LR_NOGOOD"] = "0"
            env["LR_DOM3"] = "0"
            env["LR_SAT_JOINT"] = "0"
        else:
            env["LR_GPU"] = "1" if use_gpu else "0"
    elif engine == "hybrid":
        eff_hybrid_gpu = (not ref_cpu) and bool(use_gpu)
        env["LR_GPU"] = "1" if eff_hybrid_gpu else "0"
    env["LR_SPLIT_DEPTH"] = str(split_depth)
    env["LR_SHARD_INFO"] = "1"
    env["LR_SHARD"] = f"{shard_idx}/{shard_total}"
    if engine == "lr-solver" and surv_dump_path:
        env["LR_DUMP_SURV"] = surv_dump_path
    else:
        env.pop("LR_DUMP_SURV", None)

    max_surv = 1 if expect == "EMPTY" else 10000
    cmd = build_engine_cmd(
        bin_path=bin_path,
        engine=engine,
        n=n,
        p=p,
        chain=chain,
        threads=threads,
        max_surv=max_surv,
        shard_idx=shard_idx,
        shard_total=shard_total,
        task_env=task_env,
        ref_cpu=ref_cpu,
        use_gpu=(False if ref_cpu else bool(use_gpu)) if engine == "hybrid" else None,
    )
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    dt_s = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(
            f"{engine} failed p={p} shard={shard_idx}/{shard_total} rc={proc.returncode}: {proc.stderr}"
        )
    parsed = parse_solver_output(proc.stdout, proc.stderr)
    parsed["wall_s"] = round(dt_s, 4)
    return parsed


def verdict_ok(expect: str, verdict: Optional[str], tight_only: Optional[int], non_tight: Optional[int]) -> bool:
    if verdict == "EMPTY":
        return True
    if expect == "TIGHT" and verdict == "TIGHT" and non_tight in (None, 0):
        return True
    if expect == "TIGHT" and verdict == "SURVIVOR" and tight_only == 1 and non_tight == 0:
        return True
    return False


def default_axioms(track: str, expect: str, n: int) -> List[str]:
    ax = ["propext", "Classical.choice", "Quot.sound"]
    ax.append("LonelyRunner.rustTightLog_sound" if expect == "TIGHT" else "LonelyRunner.rustEmptyLog_sound")
    if track.upper() not in ("P", "P_R0"):
        mod = "GenumCapsLow" if n <= 16 else "GenumCaps"
        ax.append(f"GenumCaps.HasRelationCellCaps {n} {mod}.genumCaps{n}")
    return ax


def build_tight_lift_info(k: int, expect: str, tight_q0: Optional[int]) -> Dict[str, Any]:
    if expect == "EMPTY":
        return {"mode": "not_needed_empty"}
    if is_prime(k):
        return {
            "mode": "prime_k_tight_orbit_mod_p",
            "k_is_prime": True,
            "lean_module": "LonelyRunner.Sieve.TightOrbit",
        }
    return {
        "mode": "composite_k_tight_lift",
        "k_is_prime": False,
        "q0": tight_q0,
        "lean_module": f"LonelyRunner.Sieve.CompositeTightK{k}",
    }


def write_bundle(
    out_dir: str,
    bundle_id: str,
    k: int,
    n: int,
    track: str,
    bound_log_b: float,
    base_lcm: int,
    prime_power_gates: List[int],
    chain: str,
    expect: str,
    lean_theorem: str,
    lean_module: str,
    git_sha: str,
    binary_sha256: str,
    shards: List[Dict[str, Any]],
    replays: List[Dict[str, Any]],
    survivors: List[Dict[str, Any]],
    extra_lean_modules: Optional[List[str]] = None,
    axiom_footprint: Optional[List[str]] = None,
    genum_key: Optional[str] = None,
    divisor_key: str = "baseLcm",
    pp_theorem: str = "",
    tight_q0: Optional[int] = None,
    bundle_kind: str = "prime_sieve",
    engine: str = "lr-solver",
    engines_used: Optional[List[str]] = None,
    source_run_ids: Optional[List[str]] = None,
) -> Dict[str, Any]:
    os.makedirs(out_dir, exist_ok=True)
    inputs_dir = os.path.join(out_dir, "inputs")
    repro_dir = os.path.join(out_dir, "repro")
    os.makedirs(inputs_dir, exist_ok=True)
    os.makedirs(repro_dir, exist_ok=True)

    extra_mods = extra_lean_modules or []
    axioms = axiom_footprint if axiom_footprint else default_axioms(track, expect, n)
    tight_lift_info = build_tight_lift_info(k, expect, tight_q0)

    by_p: Dict[int, List[Dict[str, Any]]] = defaultdict(list)
    for sh in shards:
        by_p[int(sh["p"])].append(sh)

    all_moduli = sorted(by_p.keys())
    if bundle_kind == "prime_power_gate":
        primes: List[int] = []
        pp_sorted = sorted(set(prime_power_gates))
        if all_moduli != pp_sorted:
            raise ValueError(
                f"prime_power_gate bundle moduli {all_moduli} != prime_power_gates {pp_sorted}"
            )
        for m in pp_sorted:
            if parse_prime_power(m) is None:
                raise ValueError(f"Non-prime-power modulus {m} in prime_power_gate bundle")
            if m <= k:
                raise ValueError(f"Prime-power modulus {m} must exceed k={k}")
        prime_power_gates = pp_sorted
    else:
        primes = [m for m in all_moduli if is_prime(m)]
        in_bundle_pp = [m for m in all_moduli if not is_prime(m)]
        for m in in_bundle_pp:
            if parse_prime_power(m) is None:
                raise ValueError(f"Non-prime, non-prime-power modulus {m} in prime_sieve bundle")
            if m <= k:
                raise ValueError(f"Prime-power modulus {m} must exceed k={k}")
        if in_bundle_pp:
            prime_power_gates = sorted(set(prime_power_gates) | set(in_bundle_pp))
            for sh in shards:
                if int(sh["p"]) in in_bundle_pp:
                    sh["modulus_kind"] = "prime_power"
        for m in prime_power_gates:
            if parse_prime_power(m) is None:
                raise ValueError(f"Invalid prime-power gate {m} (expected q^e with q prime, e >= 2)")
            if m <= k:
                raise ValueError(f"Prime-power gate {m} must exceed k={k}")

    ell = parse_chain_ell(chain)

    d_eff = base_lcm
    for q in prime_power_gates:
        d_eff = math.lcm(d_eff, q)

    with decimal.localcontext() as ctx:
        ctx.prec = 90
        ln_d_dec = Decimal(d_eff).ln() + sum((Decimal(p).ln() for p in primes), Decimal(0))
        bound_dec = Decimal(str(bound_log_b))
        margin_dec = ln_d_dec - bound_dec
        ln_d_exact_90 = format_dec_prefix(ln_d_dec, 90)
        margin_exact_90 = format_dec_prefix(margin_dec, 90)
        ln_d_f = float(ln_d_dec)
        margin_f = float(margin_dec)

        prime_rows: List[Dict[str, Any]] = []
        for p in all_moduli:
            rows = sorted(by_p[p], key=lambda r: int(r["shard_idx"]))
            p_chain = str(rows[0].get("chain") or chain)
            p_ell = parse_chain_ell(p_chain)
            sh_eng0 = str(rows[0].get("engine") or engine)
            if sh_eng0 in ("hybrid", "tree-pure"):
                max_e_val: Optional[int] = None
                sh_env0 = rows[0].get("env") or {}
                if sh_env0.get("LR_MAX_E"):
                    try:
                        max_e_val = int(sh_env0["LR_MAX_E"])
                    except (TypeError, ValueError):
                        max_e_val = None
                if max_e_val is None and rows[0].get("stdout_line"):
                    try:
                        st_doc = json.loads(str(rows[0]["stdout_line"]).strip())
                        if isinstance(st_doc, dict) and st_doc.get("max_e") is not None:
                            max_e_val = int(st_doc["max_e"])
                    except Exception:
                        pass
                if max_e_val is not None and max_e_val >= 0:
                    p_ell = max(p_ell, 1 << max_e_val)
            verdicts = {r["verdict"] for r in rows}
            p_verdict = (
                "EMPTY"
                if verdicts == {"EMPTY"}
                else (
                    "TIGHT"
                    if all(
                        verdict_ok(
                            str(r.get("expect") or expect),
                            r["verdict"],
                            r.get("tight_only"),
                            r.get("non_tight"),
                        )
                        for r in rows
                    )
                    else "FAIL"
                )
            )
            p_hash = add_hex128([r.get("l1_hash") for r in rows])
            canon_bytes = "".join(json.dumps(r, sort_keys=True) + "\n" for r in rows).encode("utf-8")
            art_sha = hashlib.sha256(canon_bytes).hexdigest()
            log_p_str = f"{Decimal(p).ln():.6f}"
            prime_rows.append({
                "p": p,
                "log_p": log_p_str,
                "chain": p_chain,
                "ell": p_ell,
                "shards": len(rows),
                "verdict": p_verdict,
                "l1_covers": sum(int(r.get("l1_covers") or 0) for r in rows),
                "l1_hash": p_hash or "",
                "lifts": sum(int(r.get("lifts") or 0) for r in rows),
                "cover_nodes": sum(int(r.get("cover_nodes") or 0) for r in rows),
                "gpu_nodes": sum(int(r.get("gpu_nodes") or 0) for r in rows),
                "work_items": sum(int(r.get("work_items") or 0) for r in rows),
                "wall_s": round(sum(float(r.get("wall_s") or 0.0) for r in rows), 4),
                "artifact_sha256": art_sha,
            })

    exact_modulus_int = d_eff * math.prod(primes)
    base_facs_str = format_factored(factorize_int(base_lcm))
    eff_facs_str = format_factored(factorize_int(d_eff))
    if primes:
        d_factored = f"{eff_facs_str} * prod({len(primes)} primes in [{primes[0]}..{primes[-1]}])"
    elif prime_power_gates:
        d_factored = f"{eff_facs_str} (base_lcm={base_lcm} + pp_gates={prime_power_gates})"
    else:
        d_factored = eff_facs_str

    all_verdicts_ok = all(r["verdict"] in ("EMPTY", "TIGHT") for r in prime_rows)
    all_replays_ok = all(bool(r.get("match")) for r in replays)
    audit_verdict = "NO GAP" if (margin_dec >= 0 and all_verdicts_ok and all_replays_ok) else "GAP/FAIL"

    # Build inputs/*
    pure_r0 = (
        bundle_kind == "prime_power_gate"
        or (
            lean_module in ("LonelyRunner.TwelveRunnersStaged", "LonelyRunner.ThirteenRunnersW")
            and track.upper() == "P"
        )
    )
    genum_caps_doc, genum_thmk_doc = build_genum_inputs(n, k, track, genum_key)
    relation_caps_doc = build_relation_caps_input(n, k, track, pure_r0)
    if bundle_kind == "prime_power_gate":
        wbounds_doc = {
            "schema": "lr-wbounds-scenario-v1",
            "k": k,
            "n": n,
            "track": track,
            "divisor_key": divisor_key,
            "effective_base_d": d_eff,
            "bound_log_b": bound_log_b,
            "lean_module": lean_module,
            "mode": "prime_power_gate_only",
            "note": "Standalone PrimePowerGate divisibility certificate (no W-bounds geometry slice required).",
        }
    else:
        wbounds_doc = build_wbounds_scenario_input(n, k, track, bound_log_b, d_eff, lean_module, divisor_key)
    lean_manifest_doc = build_lean_manifest_input(
        lean_module, lean_theorem, extra_mods, k, track, expect, axioms, tight_lift_info
    )

    gate_records: Optional[List[Dict[str, Any]]] = None
    if bundle_kind == "prime_power_gate":
        replays_by_p: Dict[int, List[Dict[str, Any]]] = defaultdict(list)
        for rp in replays:
            replays_by_p[int(rp["p"])].append(rp)
        gate_records = []
        for pr in prime_rows:
            m = int(pr["p"])
            pp = parse_prime_power(m)
            assert pp is not None
            q_base, q_exp = pp
            inb_prod_used = any(
                str((sh.get("env") or {}).get("LR_INB_PROD", "0")) not in ("", "0")
                for sh in shards
                if int(sh["p"]) == m
            )
            gate_records.append({
                "modulus": m,
                "q": q_base,
                "e": q_exp,
                "chain": pr["chain"],
                "ell": pr["ell"],
                "gate_mode": "product_nondivisible_isExtPrimePowImproper" if inb_prod_used else "coordinatewise_isExtImproper",
                "verdict": pr["verdict"],
                "shards": pr["shards"],
                "l1_covers": pr["l1_covers"],
                "l1_hash": pr["l1_hash"],
                "wall_s": pr["wall_s"],
                "ref_cpu_replays": replays_by_p.get(m, []),
                "lean_theorem": pp_theorem or (
                    "LonelyRunner.dvd_speedProd_of_no_extPrimePowImproper"
                    if inb_prod_used
                    else "LonelyRunner.dvd_speedProd_of_no_extImproper_prime_pow"
                ),
                "core_gate_theorem": (
                    "LonelyRunner.dvd_speedProd_of_no_extPrimePowImproper"
                    if inb_prod_used
                    else "LonelyRunner.dvd_speedProd_of_no_extImproper_prime_pow"
                ),
            })

    pp_gates_doc = build_pp_gates_input(k, n, base_lcm, prime_power_gates, pp_theorem, gate_records=gate_records)

    inputs_written: List[str] = []
    input_payloads: List[Tuple[str, Dict[str, Any]]] = [
        ("inputs/genum_caps.json", genum_caps_doc),
        ("inputs/relation_caps.json", relation_caps_doc),
        ("inputs/wbounds_scenario.json", wbounds_doc),
        ("inputs/lean_manifest.json", lean_manifest_doc),
        ("inputs/prime_power_gates.json", pp_gates_doc),
    ]
    if genum_thmk_doc is not None:
        input_payloads.append(("inputs/genum_thmk_certs.json", genum_thmk_doc))

    for rel, payload in input_payloads:
        abs_p = os.path.join(out_dir, rel)
        with open(abs_p, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2)
            f.write("\n")
        inputs_written.append(rel)
    inputs_written.sort()

    total_l1_covers = sum(r["l1_covers"] for r in prime_rows)
    total_l1_hash = add_hex128([r["l1_hash"] or None for r in prime_rows])
    total_lifts = sum(r["lifts"] for r in prime_rows)
    total_wall_s = round(sum(float(r.get("wall_s") or 0.0) for r in shards), 4)
    created_utc = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    manifest: Dict[str, Any] = {
        "schema_version": "lr-proof-bundle-v2",
        "bundle_id": bundle_id,
        "created_utc": created_utc,
        "k": k,
        "n": n,
        "track": track,
        "bound_log_b": bound_log_b,
        "bound_log_b_str": str(bound_log_b),
        "lean_theorem": lean_theorem,
        "lean_module": lean_module,
        "lean_toolchain": lean_manifest_doc["lean_toolchain"],
        "lean_files_count": lean_manifest_doc["lean_files_count"],
        "lean_axiom_footprint": axioms,
        "base_lcm": base_lcm,
        "prime_power_gates": prime_power_gates,
        "effective_base_d": d_eff,
        "effective_base_d_factored": eff_facs_str,
        "d_factored": d_factored,
        "exact_modulus_d": str(exact_modulus_int),
        "primes_count": len(primes),
        "primes": primes,
        "ln_d": round(ln_d_f, 6),
        "margin": round(margin_f, 6),
        "ln_d_exact_90": ln_d_exact_90,
        "margin_exact_90": margin_exact_90,
        "chain": chain,
        "ell": ell,
        "expect": expect,
        "tight_lift_info": tight_lift_info,
        "genum_required": bool(genum_caps_doc["genum_required"]),
        "relation_caps_required": bool(relation_caps_doc["relation_caps_required"]),
        "inputs_included": inputs_written,
        "audit_verdict": audit_verdict,
        "git_sha": git_sha,
        "solver_binary_sha256": binary_sha256,
        "total_shards": len(shards),
        "total_l1_covers": total_l1_covers,
        "total_l1_hash": total_l1_hash,
        "total_lifts": total_lifts,
        "total_wall_s": total_wall_s,
        "survivors_count": len(survivors),
        "ref_replays_total": len(replays),
        "ref_replays_passed": sum(1 for r in replays if r.get("match")),
    }
    if bundle_kind != "prime_sieve":
        manifest["bundle_kind"] = bundle_kind
        manifest["pp_gates_count"] = len(prime_power_gates)
    elif in_bundle_pp:
        manifest["in_bundle_pp_gates"] = sorted(in_bundle_pp)
    if engine != "lr-solver":
        manifest["engine"] = engine
    if engines_used and len(engines_used) > 1:
        manifest["engines_used"] = engines_used
    if source_run_ids and len(source_run_ids) > 1:
        manifest["source_run_ids"] = source_run_ids

    # 1. manifest.json
    manifest_path = os.path.join(out_dir, "manifest.json")
    with open(manifest_path, "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
        f.write("\n")
    manifest_sha = sha256_file(manifest_path)

    # 2. primes.tsv
    primes_tsv_path = os.path.join(out_dir, "primes.tsv")
    fieldnames = [
        "p", "log_p", "chain", "ell", "shards", "verdict", "l1_covers", "l1_hash",
        "lifts", "cover_nodes", "gpu_nodes", "work_items", "wall_s", "artifact_sha256",
    ]
    with open(primes_tsv_path, "w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames, delimiter="\t", lineterminator="\n")
        w.writeheader()
        for row in prime_rows:
            w.writerow(row)

    # 3. shards.jsonl
    shards_path = os.path.join(out_dir, "shards.jsonl")
    with open(shards_path, "w", encoding="utf-8") as f:
        for sh in sorted(shards, key=lambda r: (int(r["p"]), int(r["shard_idx"]))):
            f.write(json.dumps(sh, sort_keys=True) + "\n")

    # 4. replays.json
    replays_path = os.path.join(out_dir, "replays.json")
    with open(replays_path, "w", encoding="utf-8") as f:
        json.dump(replays, f, indent=2)
        f.write("\n")

    # 5. survivors.jsonl
    surv_path = os.path.join(out_dir, "survivors.jsonl")
    with open(surv_path, "w", encoding="utf-8") as f:
        for sv in survivors:
            f.write(json.dumps(sv, sort_keys=True) + "\n")

    # 6. repro/verify_bundle.py
    verifier_src = os.path.join(SCRIPT_DIR, "verify_bundle.py")
    verifier_dst = os.path.join(repro_dir, "verify_bundle.py")
    shutil.copy2(verifier_src, verifier_dst)
    os.chmod(verifier_dst, 0o755)

    # 7. EVIDENCE_ANCHOR.txt
    inputs_sha_lines = [
        f"  {rel:30s} {sha256_file(os.path.join(out_dir, rel))}"
        for rel in inputs_written
    ]
    genum_line = (
        f"REQUIRED ({genum_caps_doc['cells_count']} cells, {genum_caps_doc['nonzero_cap_cells']} nonzero, "
        f"{genum_caps_doc['surviving_orbits_total']} surviving orbits, algo={genum_caps_doc.get('algo_version')})"
        if genum_caps_doc["genum_required"]
        else "NOT REQUIRED (Track P pure-kernel proof)"
    )
    relcap_line = (
        f"REQUIRED ({relation_caps_doc['lean_def_name']}, {relation_caps_doc['rows_count']} ranks, "
        f"{relation_caps_doc['cells_count']} cells, decide +kernel)"
        if relation_caps_doc["relation_caps_required"]
        else f"NOT REQUIRED ({relation_caps_doc.get('note', 'pure r=0')})"
    )
    sieve_moduli_line = (
        f"{len(primes)} primes [{primes[0]}..{primes[-1]}]"
        if primes
        else f"0 primes (prime-power gate bundle: {prime_power_gates})"
    )
    shards_scope_line = (
        f"{len(shards)} across {len(primes)} primes"
        if primes
        else f"{len(shards)} across {len(prime_power_gates)} prime-power gates"
    )
    anchor_text = f"""================================================================================
LONELY RUNNER PROOF EVIDENCE ANCHOR — {bundle_id} (k = {k}, n = {n})
================================================================================
Schema Version     : lr-proof-bundle-v2
Created (UTC)      : {created_utc}
Audit Verdict      : {audit_verdict}
Git Commit SHA     : {git_sha}
Solver Binary SHA  : {binary_sha256}
Manifest SHA-256   : {manifest_sha}

THEOREM & TRUST BOUNDARY
------------------------
Target Conjecture  : LonelyRunnerConjecture {k} (n = {n} moving runners)
Geometry Track     : Track {track}
Lean Module        : {lean_module}
Lean Theorem       : {lean_theorem}
Lean Toolchain     : {lean_manifest_doc['lean_toolchain']}
Lean Closure Files : {lean_manifest_doc['lean_files_count']} modules (hashes in inputs/lean_manifest.json)
Axiom Footprint    : {', '.join(axioms)}
Tight-Lift Mode    : {json.dumps(tight_lift_info)}

DIVISOR CAPACITY & 90-DIGIT THRESHOLD
-------------------------------------
Base LCM           : {base_lcm} ({base_facs_str})
Prime-Power Gates  : {prime_power_gates}
Effective Base D0  : {d_eff} ({eff_facs_str})
Sieve Primes       : {sieve_moduli_line}
Factored D         : {d_factored}
Geometry Bound B   : {bound_log_b}
ln(D) (90-digit)   : {ln_d_exact_90}
Margin (90-digit)  : {margin_exact_90}

SIEVE EXECUTION LEDGER
----------------------
Lift Chain         : [{chain}] (ell = {ell})
Expectation        : {expect}
Shards Completed   : {shards_scope_line}
Total L1 Covers    : {total_l1_covers:,}
Total L1 Hash128   : {total_l1_hash or 'N/A'}
Total Lifts        : {total_lifts:,}
Survivors Stored   : {len(survivors)}
Ref-CPU Replays    : {manifest['ref_replays_passed']}/{manifest['ref_replays_total']} PASS

NON-SIEVE PROOF DEPENDENCIES (inputs/)
--------------------------------------
Genum Caps         : {genum_line}
Relation Caps      : {relcap_line}
W-Bounds Scenario  : mode={wbounds_doc.get('mode', 'N/A')} (inputs/wbounds_scenario.json)
Input File Hashes  :
{chr(10).join(inputs_sha_lines)}

OFFLINE VERIFICATION COMMANDS
-----------------------------
  shasum -a 256 -c SHA256SUMS
  python3 repro/verify_bundle.py
  python3 repro/verify_bundle.py --replay 5 --ref-cpu --solver ../../tools/solver/target/release/lr-solver
================================================================================
"""
    anchor_path = os.path.join(out_dir, "EVIDENCE_ANCHOR.txt")
    with open(anchor_path, "w", encoding="utf-8") as f:
        f.write(anchor_text)

    # 8. README.md
    readme_path = os.path.join(out_dir, "README.md")
    readme_text = f"""# Lonely Runner Proof Bundle — `{bundle_id}` (`k = {k}`, `n = {n}`)

Self-contained, tamper-evident Zenodo-style certificate package (`lr-proof-bundle-v2`) for `LonelyRunnerConjecture {k}`.
See `EVIDENCE_ANCHOR.txt` for the complete verification anchor card.

## Summary
- **Audit verdict:** `{audit_verdict}`
- **Lean theorem / module:** `{lean_theorem}` (`{lean_module}`, `{lean_manifest_doc['lean_files_count']}` Lean files, `{lean_manifest_doc['lean_toolchain']}`)
- **Geometry track & bound:** Track `{track}`, `log B = {bound_log_b}`
- **Divisor product:** `D = {eff_facs_str} * prod({len(primes)} primes)`, `ln D = {ln_d_f:.6f}` (margin `{margin_f:+.6f}` nats; 90-digit values in `manifest.json`)
- **Lift chain & expectation:** `[{chain}]` (`ell = {ell}`), `expect = {expect}`
- **Shards completed:** `{len(shards)}` across `{len(primes)}` primes (`primes.tsv`, `shards.jsonl`)
- **Total L1 covers:** `{total_l1_covers:,}` | **Additive 128-bit `total_l1_hash`:** `{total_l1_hash or 'N/A'}`
- **Survivors collected:** `{len(survivors)}` (`survivors.jsonl`)
- **Independent minimal-CPU reference replays:** `{manifest['ref_replays_passed']}/{manifest['ref_replays_total']}` PASS (`replays.json`)
- **Non-sieve proof dependencies (`inputs/`):** {', '.join(f'`{p}`' for p in inputs_written)}

## Independent Offline Verification

1. **Verify cryptographic integrity of every file in this bundle:**
   ```bash
   shasum -a 256 -c SHA256SUMS
   ```
2. **Run the bundled zero-dependency 90-digit offline verifier (no external repo needed):**
   ```bash
   python3 repro/verify_bundle.py
   ```
3. **Optionally live-replay random shards on minimal scalar CPU (`--ref-cpu`):**
   ```bash
   python3 repro/verify_bundle.py --replay 5 --ref-cpu --solver ../../tools/solver/target/release/lr-solver
   ```
4. **Verify the Lean 4 bound & assembly module:**
   ```bash
   lake build {lean_module}
   ```
"""
    with open(readme_path, "w", encoding="utf-8") as f:
        f.write(readme_text)

    # 9. SHA256SUMS over EVERY file in out_dir (excluding SHA256SUMS and .DS_Store)
    bundle_files: List[str] = []
    for root, _dirs, files in os.walk(out_dir):
        for fn in files:
            if fn in ("SHA256SUMS", ".DS_Store"):
                continue
            abs_p = os.path.join(root, fn)
            rel_p = os.path.relpath(abs_p, out_dir).replace(os.sep, "/")
            bundle_files.append(rel_p)
    bundle_files.sort()

    sums_path = os.path.join(out_dir, "SHA256SUMS")
    with open(sums_path, "w", encoding="utf-8") as f:
        for rel in bundle_files:
            digest = sha256_file(os.path.join(out_dir, rel))
            f.write(f"{digest}  {rel}\n")

    return manifest


def cmd_run(args: argparse.Namespace) -> None:
    primes = [int(x.strip()) for x in args.primes.split(",") if x.strip()] if args.primes else []
    n = args.k - 1
    pp_gates = [int(x.strip()) for x in args.pp_gates.split(",") if x.strip()] if args.pp_gates else []
    bundle_kind = "prime_power_gate" if (args.pp_gate_bundle or (pp_gates and not primes)) else "prime_sieve"
    if bundle_kind == "prime_power_gate":
        if not pp_gates:
            raise SystemExit("Specify --pp-gates for a prime-power gate bundle.")
        if primes:
            raise SystemExit("Cannot combine --pp-gate-bundle with non-empty --primes.")
        run_moduli = sorted(set(pp_gates))
    else:
        if not primes:
            raise SystemExit("No primes provided.")
        run_moduli = primes

    pp_chains: Dict[int, str] = {}
    if getattr(args, "pp_chains", ""):
        for item in args.pp_chains.split(";"):
            item = item.strip()
            if not item:
                continue
            m_s, ch_s = item.split(":", 1)
            pp_chains[int(m_s.strip())] = ch_s.strip()

    engine = getattr(args, "engine", "lr-solver")
    solver_hybrid = getattr(args, "solver_hybrid", None)
    solver_tree_pure = getattr(args, "solver_tree_pure", None)
    eff_bin = resolve_engine_binary(args.solver, engine, solver_hybrid, solver_tree_pure)
    extra_mods = [x.strip() for x in args.extra_lean_modules.split(",") if x.strip()] if args.extra_lean_modules else []
    axioms = [x.strip() for x in args.axioms.split(",") if x.strip()] if args.axioms else None
    shard_rules = parse_shard_map(args.shard_map)
    git_sha = detect_git_sha()
    bin_sha = file_sha256(eff_bin)
    worker_id = args.worker_id or socket.gethostname()

    base_env = (
        {
            "LR_ORDERLY": str(args.orderly),
            "LR_ORDERLY_LEAF": "1" if args.orderly_leaf else "0",
            "LR_WGAIN": str(args.wgain),
            "LR_HW": str(args.hw),
            "LR_CLIQUE": str(args.clique),
            "LR_BRANCH": str(args.branch),
            "LR_WSHIFT": "1" if args.wshift else "0",
        }
        if engine == "lr-solver"
        else {}
    )
    if getattr(args, "inb_prod", False):
        base_env["LR_INB_PROD"] = "1"
    if getattr(args, "s0", None) is not None:
        base_env["LR_HYBRID_S0"] = str(args.s0)
    if getattr(args, "max_e", None) is not None:
        base_env["LR_MAX_E"] = str(args.max_e)
    if getattr(args, "q0", None) is not None:
        base_env["LR_Q0"] = str(args.q0)

    shards: List[Dict[str, Any]] = []
    survivors: List[Dict[str, Any]] = []
    use_gpu = bool(args.gpu)

    with tempfile.TemporaryDirectory(prefix="lr_bundle_surv_") as tmpdir:
        for p in run_moduli:
            p_chain = pp_chains.get(p, args.chain)
            n_shards = shards_for_prime(p, None, shard_rules)
            for s_idx in range(n_shards):
                surv_file = os.path.join(tmpdir, f"surv_{p}_{s_idx}.txt") if args.expect == "TIGHT" else None
                res = run_solver_shard(
                    solver_bin=args.solver,
                    n=n,
                    p=p,
                    chain=p_chain,
                    expect=args.expect,
                    split_depth=args.split_depth,
                    shard_idx=s_idx,
                    shard_total=n_shards,
                    threads=args.threads,
                    env_overrides=base_env,
                    use_gpu=use_gpu,
                    ref_cpu=False,
                    surv_dump_path=surv_file,
                    engine=engine,
                    solver_hybrid=solver_hybrid,
                    solver_tree_pure=solver_tree_pure,
                )
                if not verdict_ok(args.expect, res["verdict"], res["tight_only"], res["non_tight"]):
                    raise RuntimeError(
                        f"Unexpected verdict on p={p} shard={s_idx}/{n_shards}: {res}"
                    )
                if surv_file and os.path.exists(surv_file):
                    with open(surv_file, "r", encoding="utf-8") as sf:
                        for ln in sf:
                            parts = ln.strip().split()
                            if len(parts) == 4:
                                _, sp, sell, svec = parts
                                survivors.append({
                                    "p": int(sp),
                                    "ell": int(sell),
                                    "shard_idx": s_idx,
                                    "shard_total": n_shards,
                                    "v": [int(x) for x in svec.split(",")],
                                })
                sh_env = dict(base_env)
                sh_env["LR_GPU"] = "1" if use_gpu else "0"
                sh_rec: Dict[str, Any] = {
                    "p": p,
                    "n": n,
                    "chain": p_chain,
                    "expect": args.expect,
                    "split_depth": args.split_depth,
                    "shard_idx": s_idx,
                    "shard_total": n_shards,
                    "work_items": res["work_items"],
                    "total_work_items": res["total_work_items"],
                    "verdict": res["verdict"],
                    "tight_only": res["tight_only"],
                    "non_tight": res["non_tight"],
                    "l1_covers": res["l1_covers"],
                    "l1_hash": res["l1_hash"],
                    "lifts": res["lifts"],
                    "cover_nodes": res["cover_nodes"],
                    "gpu_nodes": res["gpu_nodes"],
                    "wall_s": res["wall_s"],
                    "worker_id": worker_id,
                    "binary_sha256": bin_sha,
                    "git_sha": git_sha,
                    "env": sh_env,
                    "stdout_line": res["stdout_line"],
                }
                if engine != "lr-solver":
                    sh_rec["engine"] = engine
                if bundle_kind == "prime_power_gate":
                    pp = parse_prime_power(p)
                    sh_rec["modulus_kind"] = "prime_power"
                    if pp is not None:
                        sh_rec["q"] = pp[0]
                        sh_rec["e"] = pp[1]
                shards.append(sh_rec)
                print(
                    f"[bundle] p={p:4d} shard={s_idx}/{n_shards} -> {res['verdict']:8s} "
                    f"l1={res['l1_covers']} hash={res['l1_hash']} wall={res['wall_s']:.3f}s",
                    flush=True,
                )

    # Independent minimal scalar CPU reference replays
    replays: List[Dict[str, Any]] = []
    if args.ref_replays > 0 and shards:
        rng = random.Random(args.seed)
        cnt = min(args.ref_replays, len(shards))
        sampled = sorted(rng.sample(shards, cnt), key=lambda r: (r["p"], r["shard_idx"]))
        print(f"[bundle] Running {cnt} minimal scalar CPU reference replays (--ref-cpu)...", flush=True)
        for sh in sampled:
            rep = run_solver_shard(
                solver_bin=args.solver,
                n=n,
                p=sh["p"],
                chain=sh["chain"],
                expect=args.expect,
                split_depth=sh["split_depth"],
                shard_idx=sh["shard_idx"],
                shard_total=sh["shard_total"],
                threads=args.threads,
                env_overrides=base_env,
                use_gpu=False,
                ref_cpu=True,
                engine=engine,
                solver_hybrid=solver_hybrid,
                solver_tree_pure=solver_tree_pure,
            )
            diffs: List[str] = []
            for fld in ("verdict", "l1_covers", "l1_hash", "tight_only", "non_tight", "work_items", "total_work_items"):
                if rep.get(fld) != sh.get(fld):
                    diffs.append(f"{fld}: prod={sh.get(fld)} vs ref_cpu={rep.get(fld)}")
            ok = len(diffs) == 0
            replays.append({
                "p": sh["p"],
                "shard": f"{sh['shard_idx']}/{sh['shard_total']}",
                "mode": "ref_cpu",
                "prod_wall_s": sh["wall_s"],
                "ref_wall_s": rep["wall_s"],
                "verdict": rep["verdict"],
                "l1_covers": rep["l1_covers"],
                "prod_l1_hash": sh["l1_hash"],
                "ref_l1_hash": rep["l1_hash"],
                "l1_hash_match": rep["l1_hash"] == sh["l1_hash"],
                "match": ok,
                "diffs": diffs,
            })
            print(
                f"  {'MATCH' if ok else 'MISMATCH':8s} p={sh['p']:4d} shard={sh['shard_idx']}/{sh['shard_total']} "
                f"l1={rep['l1_covers']} hash={rep['l1_hash']} ({sh['wall_s']:.3f}s -> {rep['wall_s']:.3f}s)",
                flush=True,
            )
            if not ok:
                raise RuntimeError(f"Minimal CPU reference replay mismatch: {diffs}")

    lean_module = args.lean_module or (
        "LonelyRunner.Sieve.PrimePowerGate"
        if bundle_kind == "prime_power_gate"
        else ("LonelyRunner.Sieve.HybridRoute" if engine in ("hybrid", "tree-pure") else "")
    )
    lean_theorem = args.lean_theorem or (
        args.pp_theorem or "LonelyRunner.dvd_speedProd_of_no_extImproper_prime_pow"
        if bundle_kind == "prime_power_gate"
        else (
            "LonelyRunner.HybridRoute.dvd_speedProd_of_hybrid_partition"
            if engine == "hybrid"
            else (
                "LonelyRunner.HybridRoute.dvd_speedProd_of_band1_horn_tree"
                if engine == "tree-pure"
                else ""
            )
        )
    )
    manifest = write_bundle(
        out_dir=args.out,
        bundle_id=args.bundle_id,
        k=args.k,
        n=n,
        track=args.track,
        bound_log_b=args.bound,
        base_lcm=args.base_lcm,
        prime_power_gates=pp_gates,
        chain=args.chain,
        expect=args.expect,
        lean_theorem=lean_theorem,
        lean_module=lean_module,
        git_sha=git_sha,
        binary_sha256=bin_sha,
        shards=shards,
        replays=replays,
        survivors=survivors,
        extra_lean_modules=extra_mods,
        axiom_footprint=axioms,
        genum_key=args.genum_key,
        divisor_key=args.divisor_key,
        pp_theorem=args.pp_theorem or lean_theorem,
        tight_q0=args.tight_q0,
        bundle_kind=bundle_kind,
        engine=engine,
    )
    print(
        f"\nWrote proof bundle (v2) to {args.out}: k={manifest['k']} "
        f"({manifest['primes_count']}p, {len(manifest['prime_power_gates'])} pp_gates, "
        f"{manifest['total_shards']} shards, l1={manifest['total_l1_covers']:,}, "
        f"total_l1_hash={manifest['total_l1_hash']}, replays={manifest['ref_replays_passed']}/{manifest['ref_replays_total']}, "
        f"lean_files={manifest['lean_files_count']}, audit={manifest['audit_verdict']})",
        flush=True,
    )


def cmd_export(args: argparse.Namespace) -> None:
    conn = sqlite3.connect(args.db)
    conn.row_factory = sqlite3.Row
    run_ids = [x.strip() for x in str(args.run_id).split(",") if x.strip()]
    if not run_ids:
        raise SystemExit("No --run-id provided")

    run_rows: List[sqlite3.Row] = []
    all_task_rows: List[Tuple[str, sqlite3.Row, sqlite3.Row]] = []
    for rid in run_ids:
        rr = conn.execute("SELECT * FROM runs WHERE run_id = ?", (rid,)).fetchone()
        if rr is None:
            raise SystemExit(f"run_id '{rid}' not found in {args.db}")
        rows = conn.execute(
            "SELECT * FROM tasks WHERE run_id = ? ORDER BY p ASC, shard_idx ASC",
            (rid,),
        ).fetchall()
        not_done = [r for r in rows if r["status"] != "done"]
        if not_done:
            raise SystemExit(f"run_id '{rid}' has {len(not_done)} non-done shards.")
        run_rows.append(rr)
        for r in rows:
            all_task_rows.append((rid, rr, r))

    rr0 = run_rows[0]
    k_val = int(rr0["k"])
    n_val = int(rr0["n"])
    d_val = int(rr0["d_val"])
    for rr in run_rows[1:]:
        if int(rr["k"]) != k_val or int(rr["n"]) != n_val or int(rr["d_val"]) != d_val:
            raise SystemExit(
                f"Merged runs must share (k, n, d_val): {rr0['run_id']}=({k_val},{n_val},{d_val}) "
                f"vs {rr['run_id']}=({rr['k']},{rr['n']},{rr['d_val']})"
            )

    bound_val = (
        float(args.bound)
        if getattr(args, "bound", None) is not None
        else min(float(rr["bound"]) for rr in run_rows)
    )
    merged_expect = "TIGHT" if any(rr["expect"] == "TIGHT" for rr in run_rows) else "EMPTY"
    solver_hybrid = getattr(args, "solver_hybrid", None)
    solver_tree_pure = getattr(args, "solver_tree_pure", None)

    seen_moduli: Dict[Tuple[int, str], str] = {}
    engines_seen: List[str] = []
    shards: List[Dict[str, Any]] = []
    mod_kinds = set()
    for rid, rr, r in all_task_rows:
        cols = set(r.keys())
        run_cols = set(rr.keys())
        rr_engine = rr["engine"] if "engine" in run_cols and rr["engine"] else "lr-solver"
        if getattr(args, "engine", "auto") != "auto" and len(run_ids) == 1:
            rr_engine = args.engine
        sh_eng = r["engine"] if "engine" in cols and r["engine"] else rr_engine
        if sh_eng not in engines_seen:
            engines_seen.append(sh_eng)
        mkind = r["modulus_kind"] if "modulus_kind" in cols and r["modulus_kind"] else "prime"
        mod_kinds.add(mkind)
        mkey = (int(r["p"]), mkind)
        if mkey in seen_moduli and seen_moduli[mkey] != rid:
            raise SystemExit(
                f"Duplicate modulus p={r['p']} ({mkind}) across merged runs: {seen_moduli[mkey]} and {rid}"
            )
        seen_moduli[mkey] = rid
        sh_dict: Dict[str, Any] = {
            "p": r["p"],
            "n": r["n"],
            "chain": r["chain"],
            "expect": r["expect"],
            "split_depth": r["split_depth"],
            "shard_idx": r["shard_idx"],
            "shard_total": r["shard_total"],
            "work_items": r["work_items"],
            "total_work_items": r["total_work_items"],
            "verdict": r["verdict"],
            "tight_only": r["tight_only"],
            "non_tight": r["non_tight"],
            "l1_covers": r["l1_covers"],
            "l1_hash": r["l1_hash"] if "l1_hash" in cols else None,
            "lifts": r["lifts"],
            "cover_nodes": r["cover_nodes"],
            "gpu_nodes": r["gpu_nodes"],
            "wall_s": round(r["wall_s"] or 0.0, 4),
            "worker_id": r["worker_id"],
            "binary_sha256": r["binary_sha256"] if "binary_sha256" in cols else None,
            "git_sha": r["git_sha"] if "git_sha" in cols else None,
            "env": json.loads(r["env_json"]),
            "stdout_line": r["stdout_line"],
        }
        if sh_eng != "lr-solver" or len(run_ids) > 1:
            sh_dict["engine"] = sh_eng
        if len(run_ids) > 1:
            sh_dict["source_run_id"] = rid
        shards.append(sh_dict)

    engines_used = sorted(set(engines_seen))
    run_engine = "mixed" if len(engines_used) > 1 else (engines_used[0] if engines_used else "lr-solver")
    if len(engines_used) > 1:
        for sh in shards:
            if "engine" not in sh:
                sh["engine"] = "lr-solver"

    git_sha = next((s["git_sha"] for s in shards if s.get("git_sha")), detect_git_sha())
    primary_eng = "lr-solver" if run_engine == "mixed" else run_engine
    eff_bin = resolve_engine_binary(args.solver, primary_eng, solver_hybrid, solver_tree_pure)
    bin_sha = next((s["binary_sha256"] for s in shards if s.get("binary_sha256")), file_sha256(eff_bin))
    replays: List[Dict[str, Any]] = []
    if args.audit_json:
        for aj_path in [x.strip() for x in str(args.audit_json).split(",") if x.strip()]:
            if os.path.exists(aj_path):
                aj = json.load(open(aj_path, encoding="utf-8"))
                for rp in aj.get("replays", []):
                    replays.append({
                        "p": rp["p"],
                        "shard": rp["shard"],
                        "mode": "ref_cpu" if rp.get("ref_cpu") else "replay",
                        "prod_wall_s": rp.get("worker_wall_s"),
                        "ref_wall_s": rp.get("replay_wall_s"),
                        "verdict": rp.get("verdict"),
                        "l1_covers": rp.get("l1_covers"),
                        "prod_l1_hash": rp.get("recorded_l1_hash"),
                        "ref_l1_hash": rp.get("replay_l1_hash"),
                        "l1_hash_match": rp.get("recorded_l1_hash") == rp.get("replay_l1_hash"),
                        "match": rp.get("match"),
                        "diffs": rp.get("diffs", []),
                    })

    pp_gates = [int(x.strip()) for x in args.pp_gates.split(",") if x.strip()] if args.pp_gates else []
    if not pp_gates:
        pp_set: List[int] = []
        for rr in run_rows:
            if "pp_gates" in set(rr.keys()) and rr["pp_gates"]:
                for x in str(rr["pp_gates"]).split(","):
                    if x.strip():
                        v = int(x.strip())
                        if v not in pp_set:
                            pp_set.append(v)
        pp_gates = sorted(pp_set)
    bundle_kind = "prime_power_gate" if mod_kinds == {"prime_power"} else "prime_sieve"
    if bundle_kind == "prime_power_gate":
        for sh in shards:
            sh["modulus_kind"] = "prime_power"
            pp = parse_prime_power(int(sh["p"]))
            if pp is not None:
                sh["q"] = pp[0]
                sh["e"] = pp[1]
        if not pp_gates:
            pp_gates = sorted({int(sh["p"]) for sh in shards})

    extra_mods = [x.strip() for x in args.extra_lean_modules.split(",") if x.strip()] if args.extra_lean_modules else []
    axioms = [x.strip() for x in args.axioms.split(",") if x.strip()] if args.axioms else None
    lean_module = args.lean_module or (
        "LonelyRunner.Sieve.PrimePowerGate"
        if bundle_kind == "prime_power_gate"
        else ("LonelyRunner.Sieve.HybridRoute" if run_engine in ("hybrid", "tree-pure", "mixed") else "")
    )
    lean_theorem = args.lean_theorem or (
        args.pp_theorem or "LonelyRunner.dvd_speedProd_of_no_extImproper_prime_pow"
        if bundle_kind == "prime_power_gate"
        else (
            "LonelyRunner.HybridRoute.dvd_speedProd_of_hybrid_partition"
            if run_engine == "hybrid"
            else (
                "LonelyRunner.HybridRoute.dvd_speedProd_of_band1_horn_tree"
                if run_engine == "tree-pure"
                else ""
            )
        )
    )

    survivors: List[Dict[str, Any]] = []
    if getattr(args, "collect_survivors", False) and merged_expect == "TIGHT":
        surv_shards = [
            sh for sh in shards
            if sh.get("expect") == "TIGHT" and sh.get("verdict") == "SURVIVOR"
        ]
        print(
            f"[export] Collecting tight survivors for {len(surv_shards)}/{len(shards)} SURVIVOR shards...",
            flush=True,
        )
        with tempfile.TemporaryDirectory(prefix="lr_export_surv_") as tmpdir:
            for sh in surv_shards:
                p = int(sh["p"])
                s_idx = int(sh["shard_idx"])
                s_tot = int(sh["shard_total"])
                sh_exp = str(sh.get("expect") or merged_expect)
                sh_eng = str(sh.get("engine") or primary_eng)
                surv_file = os.path.join(tmpdir, f"surv_{p}_{s_idx}.txt")
                sh_env = dict(sh.get("env") or {})
                sh_use_gpu = bool(getattr(args, "gpu", 1))
                res = run_solver_shard(
                    solver_bin=args.solver,
                    n=n_val,
                    p=p,
                    chain=sh["chain"],
                    expect=sh_exp,
                    split_depth=int(sh["split_depth"]),
                    shard_idx=s_idx,
                    shard_total=s_tot,
                    threads=getattr(args, "threads", max(1, os.cpu_count() or 4)),
                    env_overrides=sh_env,
                    use_gpu=sh_use_gpu,
                    ref_cpu=False,
                    surv_dump_path=surv_file,
                    engine=sh_eng,
                    solver_hybrid=solver_hybrid,
                    solver_tree_pure=solver_tree_pure,
                )
                if not verdict_ok(sh_exp, res["verdict"], res["tight_only"], res["non_tight"]):
                    raise RuntimeError(f"Survivor collection verdict mismatch p={p} shard={s_idx}/{s_tot}: {res}")
                if res.get("l1_covers") != sh.get("l1_covers") or (
                    sh.get("l1_hash") is not None and res.get("l1_hash") != sh.get("l1_hash")
                ):
                    raise RuntimeError(
                        f"Survivor collection l1 parity mismatch p={p} shard={s_idx}/{s_tot}: "
                        f"db=({sh.get('l1_covers')},{sh.get('l1_hash')}) vs local=({res.get('l1_covers')},{res.get('l1_hash')})"
                    )
                if os.path.exists(surv_file):
                    with open(surv_file, "r", encoding="utf-8") as sf:
                        for ln in sf:
                            parts = ln.strip().split()
                            if len(parts) == 4:
                                _, sp, sell, svec = parts
                                survivors.append({
                                    "p": int(sp),
                                    "ell": int(sell),
                                    "shard_idx": s_idx,
                                    "shard_total": s_tot,
                                    "v": [int(x) for x in svec.split(",")],
                                })

    manifest = write_bundle(
        out_dir=args.out,
        bundle_id=args.bundle_id or (run_ids[0] if len(run_ids) == 1 else f"k{k_val}_merged"),
        k=k_val,
        n=n_val,
        track=args.track,
        bound_log_b=bound_val,
        base_lcm=d_val,
        prime_power_gates=pp_gates,
        chain=rr0["chain"],
        expect=merged_expect,
        lean_theorem=lean_theorem,
        lean_module=lean_module,
        git_sha=git_sha,
        binary_sha256=bin_sha,
        shards=shards,
        replays=replays,
        survivors=survivors,
        extra_lean_modules=extra_mods,
        axiom_footprint=axioms,
        genum_key=args.genum_key,
        divisor_key=args.divisor_key,
        pp_theorem=args.pp_theorem or lean_theorem,
        tight_q0=args.tight_q0,
        bundle_kind=bundle_kind,
        engine=run_engine,
        engines_used=engines_used,
        source_run_ids=run_ids,
    )
    print(
        f"Exported {','.join(run_ids)} (v2, engine={run_engine}) to {args.out}: {manifest['primes_count']}p, "
        f"{manifest['total_shards']} shards, lean_files={manifest['lean_files_count']}, "
        f"inputs={len(manifest['inputs_included'])}, audit={manifest['audit_verdict']}"
    )


def add_common_metadata_args(p: argparse.ArgumentParser) -> None:
    p.add_argument("--pp-gates", default="")
    p.add_argument("--pp-theorem", default="")
    p.add_argument("--lean-theorem", default="")
    p.add_argument("--lean-module", default="")
    p.add_argument("--extra-lean-modules", default="")
    p.add_argument("--axioms", default="")
    p.add_argument("--genum-key", default=None)
    p.add_argument("--divisor-key", default="baseLcm")
    p.add_argument("--tight-q0", type=int, default=None)
    p.add_argument("--solver", default="tools/solver/target/release/lr-solver")
    p.add_argument("--solver-hybrid", default=None)
    p.add_argument("--solver-tree-pure", default=None)
    p.add_argument("--out", required=True)


def main() -> None:
    ap = argparse.ArgumentParser(description="Zenodo-style Lonely Runner sieve proof bundle builder (v2)")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_run = sub.add_parser("run", help="Run lr-solver directly and emit a complete v2 proof bundle")
    p_run.add_argument("--bundle-id", required=True)
    p_run.add_argument("--k", type=int, required=True)
    p_run.add_argument("--primes", default="", help="Comma-separated list of primes (omit for --pp-gate-bundle)")
    p_run.add_argument(
        "--pp-gate-bundle",
        action="store_true",
        help="Emit a dedicated PrimePowerGate certificate bundle (lr-proof-bundle-v2, bundle_kind=prime_power_gate)",
    )
    p_run.add_argument("--pp-chains", default="", help='Optional per-gate chain overrides, e.g. "121:2,2,3;169:2,2"')
    p_run.add_argument("--base-lcm", type=int, required=True)
    p_run.add_argument("--bound", type=float, required=True)
    p_run.add_argument("--chain", required=True)
    p_run.add_argument("--expect", choices=("EMPTY", "TIGHT"), default="EMPTY")
    p_run.add_argument(
        "--engine",
        choices=("lr-solver", "hybrid", "tree-pure"),
        default="lr-solver",
        help="Solver engine: lr-solver (default), hybrid (lr_hybrid), or tree-pure (lr_tree_pure)",
    )
    p_run.add_argument("--s0", type=int, default=None, help="Hybrid partition threshold s0")
    p_run.add_argument("--max-e", type=int, default=None, help="Max dyadic lift exponent for hybrid/tree-pure")
    p_run.add_argument("--q0", type=int, default=None, help="Tight-orbit threshold Q0 for hybrid/tree-pure")
    p_run.add_argument("--track", default="P")
    p_run.add_argument("--shard-map", default="0:1")
    p_run.add_argument("--split-depth", type=int, default=2)
    p_run.add_argument("--threads", type=int, default=max(1, os.cpu_count() or 4))
    p_run.add_argument("--gpu", nargs="?", const=1, default=1, type=int, help="Enable GPU (1 or bare --gpu; 0 disables)")
    p_run.add_argument("--no-gpu", dest="gpu", action="store_const", const=0, help="Disable GPU")
    p_run.add_argument("--orderly", type=int, default=4)
    p_run.add_argument("--orderly-leaf", type=int, default=1)
    p_run.add_argument("--wgain", type=int, default=4)
    p_run.add_argument("--hw", type=int, default=2)
    p_run.add_argument("--clique", type=int, default=2)
    p_run.add_argument("--branch", type=int, default=4)
    p_run.add_argument("--wshift", type=int, default=1)
    p_run.add_argument("--inb-prod", action="store_true", help="Enable LR_INB_PROD=1 product-nondivisible PrimePowerGate filter")
    p_run.add_argument("--ref-replays", type=int, default=5)
    p_run.add_argument("--seed", type=int, default=20261208)
    p_run.add_argument("--worker-id", default=None)
    add_common_metadata_args(p_run)

    p_exp = sub.add_parser("export", help="Export one or more completed fleet.db runs (comma-separated) into a v2 proof bundle")
    p_exp.add_argument("--db", default="tools/fleet/fleet.db")
    p_exp.add_argument("--run-id", required=True, help="Single run_id or comma-separated run_ids to merge across engines (e.g. main,hyb,cherry)")
    p_exp.add_argument("--bundle-id", default=None)
    p_exp.add_argument("--track", default="G")
    p_exp.add_argument("--bound", type=float, default=None, help="Optional bound log B override (default: min bound across merged runs)")
    p_exp.add_argument("--audit-json", default=None, help="Single audit JSON or comma-separated audit JSONs")
    p_exp.add_argument(
        "--engine",
        choices=("auto", "lr-solver", "hybrid", "tree-pure"),
        default="auto",
        help="Solver engine override for export (default: auto from DB)",
    )
    p_exp.add_argument(
        "--collect-survivors",
        action="store_true",
        help="For TIGHT runs, replay SURVIVOR shards locally with LR_DUMP_SURV and include verified tuples in survivors.jsonl",
    )
    p_exp.add_argument("--threads", type=int, default=max(1, os.cpu_count() or 4))
    p_exp.add_argument("--gpu", nargs="?", const=1, default=1, type=int, help="Enable GPU (1 or bare --gpu; 0 disables)")
    p_exp.add_argument("--no-gpu", dest="gpu", action="store_const", const=0, help="Disable GPU")
    add_common_metadata_args(p_exp)

    args = ap.parse_args()
    if args.cmd == "run":
        cmd_run(args)
    else:
        cmd_export(args)


if __name__ == "__main__":
    main()
