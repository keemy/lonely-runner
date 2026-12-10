#!/usr/bin/env python3
"""Empirical concrete-Q floor-prime validation for k = 20 (p in [23, 317] + 331)
and k = 19 (Q0 = 325 vs 343) using `tools/solver/target/release/lr_tree_pure`.

Measures exact paired wall-time speedups, node reductions, doubling-level savings,
closing verdicts, and bit-exact `l1_hash` parity between:
  * New concrete-Q pure-dyadic thresholds (`Q = 248..736`, 54/59 with v_2(L) <= 3), vs.
  * Old asymptotic threshold (`Q_0 = 1901` for k = 20; `Q_0 = 343` for k = 19).
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_BIN = REPO_ROOT / "tools" / "solver" / "target" / "release" / "lr_tree_pure"


def primes_in(lo: int, hi: int) -> List[int]:
    out: List[int] = []
    for n in range(max(2, lo), hi + 1):
        if all(n % d != 0 for d in range(2, int(n ** 0.5) + 1)):
            out.append(n)
    return out


def run_lr_tree_pure(bin_path: Path, args: List[str], timeout_s: float = 30.0) -> Dict[str, object]:
    proc = subprocess.run(
        [str(bin_path)] + args,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"lr_tree_pure failed ({proc.returncode}): {proc.stderr.strip()}")
    line = proc.stdout.strip().splitlines()[-1]
    return json.loads(line)


def dyadic_level(p: int, q0: int) -> int:
    e = 0
    while (p << e) < q0:
        e += 1
    return e


def validate_k20_floor(
    bin_path: Path,
    primes: List[int],
    timeout_ms: int = 15000,
    repeat_fast: int = 5,
) -> List[Dict[str, object]]:
    rows: List[Dict[str, object]] = []
    for p in primes:
        # Measure NEW concrete-Q (repeat fast runs for stable ms measurement)
        r_new = run_lr_tree_pure(bin_path, ["19", str(p), "--c2-only", "--timeout-ms", str(timeout_ms)])
        if r_new["wall_ms"] < 50.0 and repeat_fast > 1:
            times_new = [float(r_new["wall_ms"])]
            for _ in range(repeat_fast - 1):
                rr = run_lr_tree_pure(bin_path, ["19", str(p), "--c2-only", "--timeout-ms", str(timeout_ms)])
                times_new.append(float(rr["wall_ms"]))
            times_new.sort()
            r_new["wall_ms"] = times_new[len(times_new) // 2]

        # Measure OLD asymptotic Q0 = 1901
        r_old = run_lr_tree_pure(
            bin_path,
            ["19", str(p), "--c2-only", "--q0", "1901", "--timeout-ms", str(timeout_ms)],
        )
        if r_old["wall_ms"] < 50.0 and repeat_fast > 1:
            times_old = [float(r_old["wall_ms"])]
            for _ in range(repeat_fast - 1):
                rr = run_lr_tree_pure(
                    bin_path,
                    ["19", str(p), "--c2-only", "--q0", "1901", "--timeout-ms", str(timeout_ms)],
                )
                times_old.append(float(rr["wall_ms"]))
            times_old.sort()
            r_old["wall_ms"] = times_old[len(times_old) // 2]

        assert r_new["l1_hash"] == r_old["l1_hash"], f"l1_hash mismatch on k=20 p={p}"
        q0_new = int(r_new["q0"])
        e_new = dyadic_level(p, q0_new)
        e_old = dyadic_level(p, 1901)
        w_new = max(float(r_new["wall_ms"]), 0.005)
        w_old = float(r_old["wall_ms"])
        speedup = w_old / w_new
        n_new = int(r_new["nodes"])
        n_old = int(r_old["nodes"])
        node_ratio = n_old / max(n_new, 1)

        row = {
            "p": p,
            "q0_new": q0_new,
            "L_new": 1 << e_new,
            "e_new": e_new,
            "q0_old": 1901,
            "L_old": 1 << e_old,
            "e_old": e_old,
            "doublings_saved": e_old - e_new,
            "verdict_new": r_new["verdict"],
            "verdict_old": r_old["verdict"],
            "wall_ms_new": float(r_new["wall_ms"]),
            "wall_ms_old": float(r_old["wall_ms"]),
            "speedup": speedup,
            "nodes_new": n_new,
            "nodes_old": n_old,
            "node_ratio": node_ratio,
            "l1_hash": r_new["l1_hash"],
            "hash_match": True,
        }
        rows.append(row)
        print(
            f"k=20 p={p:3d}: NEW Q={q0_new:4d}(e={e_new}) {row['verdict_new']:8s} "
            f"{row['wall_ms_new']:7.2f}ms ({n_new:7d}n) | "
            f"OLD Q0=1901(e={e_old}) {row['verdict_old']:8s} "
            f"{row['wall_ms_old']:7.2f}ms ({n_old:7d}n) | "
            f"speedup={speedup:6.1f}x nodes={node_ratio:6.1f}x",
            flush=True,
        )
    return rows


def validate_k19_q325(bin_path: Path, timeout_ms: int = 10000) -> List[Dict[str, object]]:
    rows: List[Dict[str, object]] = []
    for p in [41, 83, 163, 167, 331, 337]:
        r_new = run_lr_tree_pure(bin_path, ["18", str(p), "--c2-only", "--timeout-ms", str(timeout_ms)])
        r_old = run_lr_tree_pure(
            bin_path,
            ["18", str(p), "--c2-only", "--q0", "343", "--timeout-ms", str(timeout_ms)],
        )
        assert r_new["l1_hash"] == r_old["l1_hash"], f"l1_hash mismatch on k=19 p={p}"
        e_new = dyadic_level(p, int(r_new["q0"]))
        e_old = dyadic_level(p, 343)
        w_new = max(float(r_new["wall_ms"]), 0.005)
        w_old = float(r_old["wall_ms"])
        rows.append({
            "p": p,
            "q0_new": int(r_new["q0"]),
            "e_new": e_new,
            "q0_old": 343,
            "e_old": e_old,
            "verdict_new": r_new["verdict"],
            "verdict_old": r_old["verdict"],
            "wall_ms_new": float(r_new["wall_ms"]),
            "wall_ms_old": float(r_old["wall_ms"]),
            "speedup": w_old / w_new,
            "nodes_new": int(r_new["nodes"]),
            "nodes_old": int(r_old["nodes"]),
            "l1_hash": r_new["l1_hash"],
        })
        print(
            f"k=19 p={p:3d}: NEW Q0={r_new['q0']}(e={e_new}) {r_new['verdict']:6s} "
            f"{float(r_new['wall_ms']):6.2f}ms ({int(r_new['nodes']):5d}n) | "
            f"OLD Q0=343(e={e_old}) {r_old['verdict']:6s} "
            f"{float(r_old['wall_ms']):6.2f}ms ({int(r_old['nodes']):5d}n)",
            flush=True,
        )
    return rows


def validate_band1_parity(bin_path: Path, timeout_ms: int = 15000) -> List[Dict[str, object]]:
    cases: List[Tuple[int, int, str, int]] = [
        (19, 37, "0/256", 1901),
        (19, 29, "0/4096", 1901),
        (18, 37, "0/1", 343),
    ]
    out: List[Dict[str, object]] = []
    for n, p, shard, old_q0 in cases:
        r_new = run_lr_tree_pure(
            bin_path,
            [str(n), str(p), "--threads", "4", "--timeout-ms", str(timeout_ms), "--shard", shard],
            timeout_s=timeout_ms / 1000.0 + 15.0,
        )
        r_old = run_lr_tree_pure(
            bin_path,
            [str(n), str(p), "--threads", "4", "--timeout-ms", str(timeout_ms), "--shard", shard, "--q0", str(old_q0)],
            timeout_s=timeout_ms / 1000.0 + 15.0,
        )
        assert r_new["l1_hash"] == r_old["l1_hash"], f"Band-1 l1_hash mismatch on n={n} p={p} shard={shard}"
        assert r_new["l1_covers"] == r_old["l1_covers"]
        out.append({
            "k": n + 1,
            "p": p,
            "shard": shard,
            "q0_new": int(r_new["q0"]),
            "q0_old": old_q0,
            "verdict_new": r_new["verdict"],
            "verdict_old": r_old["verdict"],
            "wall_ms_new": float(r_new["wall_ms"]),
            "wall_ms_old": float(r_old["wall_ms"]),
            "l1_covers": int(r_new["l1_covers"]),
            "l1_hash": r_new["l1_hash"],
        })
        print(
            f"Band-1 k={n+1} p={p} shard={shard}: NEW q0={r_new['q0']} {r_new['verdict']} {float(r_new['wall_ms']):.2f}ms | "
            f"OLD q0={old_q0} {r_old['verdict']} {float(r_old['wall_ms']):.2f}ms | l1_hash={r_new['l1_hash']} EXACT",
            flush=True,
        )
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Validate k=20 concrete-Q floor primes & k=19 Q0=325.")
    parser.add_argument("--bin", type=Path, default=DEFAULT_BIN, help="Path to lr_tree_pure release binary")
    parser.add_argument("--timeout-ms", type=int, default=15000, help="Per-run timeout in ms")
    parser.add_argument("--max-p", type=int, default=331, help="Max floor prime (default 331)")
    parser.add_argument("--out-json", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()

    if not args.bin.exists():
        print(f"ERROR: binary not found at {args.bin}", file=sys.stderr)
        sys.exit(1)

    t0 = time.time()
    floor_primes = primes_in(23, args.max_p)
    print(f"=== Part A: k=20 concrete-Q vs Q0=1901 C.2 validation ({len(floor_primes)} primes in [23, {args.max_p}]) ===", flush=True)
    k20_rows = validate_k20_floor(args.bin, floor_primes, timeout_ms=args.timeout_ms)

    print("\n=== Part B: k=19 Q0=325 vs Q0=343 C.2 validation (6 saving primes) ===", flush=True)
    k19_rows = validate_k19_q325(args.bin, timeout_ms=args.timeout_ms)

    print("\n=== Part C: Full Band-1 lr_tree_pure l1_hash parity checks ===", flush=True)
    b1_rows = validate_band1_parity(args.bin, timeout_ms=args.timeout_ms)

    closed_new = sum(1 for r in k20_rows if r["verdict_new"] in ("TIGHT", "EMPTY"))
    closed_old = sum(1 for r in k20_rows if r["verdict_old"] in ("TIGHT", "EMPTY"))
    tot_new_ms = sum(float(r["wall_ms_new"]) for r in k20_rows)
    tot_old_ms = sum(float(r["wall_ms_old"]) for r in k20_rows)
    print(
        f"\nSUMMARY ({time.time() - t0:.2f}s): k=20 floor [{floor_primes[0]}..{floor_primes[-1]}] "
        f"closed NEW={closed_new}/{len(k20_rows)} ({tot_new_ms:.1f}ms total) vs "
        f"OLD={closed_old}/{len(k20_rows)} ({tot_old_ms:.1f}ms total, agg speedup {tot_old_ms / max(tot_new_ms, 0.01):.1f}x)",
        flush=True,
    )

    if args.out_json is not None:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(
            json.dumps(
                {"k20_floor": k20_rows, "k19_q325": k19_rows, "band1_parity": b1_rows},
                indent=2,
            )
        )
        print(f"Saved JSON results to {args.out_json}", flush=True)


if __name__ == "__main__":
    main()
