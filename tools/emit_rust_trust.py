#!/usr/bin/env python3
"""Emit rust-trust logs from lr-solver results.

Modes:
  empty (default): `I_ext` EMPTY → `RustTrustLog.lean` (`rustEmptyLog`)
  tight: completed tight-only search → `RustTightLog.lean` (`rustTightLog`)

Refuses to write unless the solver printed the required verdict.
Does not invent primes. Does not run Lean native_decide.

Example (n = 11 moving ⇔ Lean k = 12):

  python3 tools/emit_rust_trust.py --n 11 --steps 2,2,3 --primes 47,53

Idea B / prime K (n = 12 ⇔ Lean k = 13), stage-1 `[2,2,2,2]` coprime to 13:

  python3 tools/emit_rust_trust.py --mode tight --n 12 --steps 2,2,2,2 \\
    --primes 167,179 --orderly --timeout-ms 180000 --max-survivors 1000 --threads 8
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOLVER = ROOT / "tools" / "solver" / "target" / "release" / "lr-solver"
LOG = ROOT / "LonelyRunner" / "Sieve" / "RustTrustLog.lean"
TIGHT_LOG = ROOT / "LonelyRunner" / "Sieve" / "RustTightLog.lean"

TRIPLE_RE = re.compile(r"\((\d+),\s*(\d+),\s*(\d+)\)")


def steps_ell(steps: str) -> int:
    parts = [int(x) for x in steps.split(",") if x.strip() and x.strip() != "1"]
    ell = 1
    for q in parts:
        ell *= q
    return ell


def run_solve(
    n: int,
    p: int,
    steps: str,
    threads: int,
    timeout_ms: int | None,
    max_survivors: int | None = None,
    orderly: bool = False,
) -> str:
    cmd = [str(SOLVER), "solve", str(n), str(p), steps, "--threads", str(threads)]
    if timeout_ms is not None:
        cmd += ["--timeout-ms", str(timeout_ms)]
    if max_survivors is not None:
        cmd += ["--max-survivors", str(max_survivors)]
    env = os.environ.copy()
    if orderly:
        env["LR_ORDERLY"] = "4"
        env["LR_ORDERLY_LEAF"] = "1"
    else:
        env.pop("LR_ORDERLY", None)
        env.pop("LR_ORDERLY_LEAF", None)
    proc = subprocess.run(cmd, check=False, capture_output=True, text=True, env=env)
    out = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        raise SystemExit(f"lr-solver failed (exit {proc.returncode}) n={n} p={p}:\n{out}")
    return out


def require_empty(n: int, p: int, steps: str, threads: int, timeout_ms: int | None) -> int:
    out = run_solve(n, p, steps, threads, timeout_ms)
    first = out.strip().splitlines()[0] if out.strip() else ""
    if not first.startswith("EMPTY"):
        raise SystemExit(
            f"refusing to trust n={n} p={p} steps={steps}: solver did not print EMPTY\n{out}"
        )
    m = re.search(r" ell=(\d+)", first)
    if not m:
        raise SystemExit(f"could not parse ell from solver output:\n{first}")
    return int(m.group(1))


def require_tight(
    n: int,
    p: int,
    steps: str,
    threads: int,
    timeout_ms: int | None,
    max_survivors: int,
    orderly: bool,
) -> int:
    """Completed search whose survivors (if any) are all in the tight orbit."""
    if timeout_ms is None:
        raise SystemExit("tight mode needs --timeout-ms so incomplete runs cannot look tight-only")
    out = run_solve(
        n, p, steps, threads, timeout_ms, max_survivors=max_survivors, orderly=orderly
    )
    first = out.strip().splitlines()[0] if out.strip() else ""
    status = first.split()[0] if first else ""
    m_ell = re.search(r" ell=(\d+)", first)
    m_time = re.search(r"time=([0-9.]+)ms", first)
    if not m_ell:
        raise SystemExit(f"could not parse ell from solver output:\n{first}")
    ell = int(m_ell.group(1))
    ms = float(m_time.group(1)) if m_time else 0.0
    # Incomplete runs print SURVIVOR at time == timeout_ms (see p=443). A finish
    # strictly under the limit is complete even if it is close (p=409 at 293s/300s).
    if status == "TIMEOUT" or ms >= timeout_ms:
        raise SystemExit(
            f"refusing to trust n={n} p={p} steps={steps}: search did not complete\n{out}"
        )
    if status == "EMPTY":
        return ell
    if status != "SURVIVOR":
        raise SystemExit(
            f"refusing to trust n={n} p={p} steps={steps}: unexpected status\n{out}"
        )
    m_sv = re.search(
        r"total survivors collected: (\d+) \(tight_only=(true|false), non_tight=(\d+)\)",
        out,
    )
    if not m_sv:
        raise SystemExit(
            f"refusing to trust n={n} p={p}: missing tight_only line\n{out}"
        )
    nsurv, tight, nont = int(m_sv.group(1)), m_sv.group(2) == "true", int(m_sv.group(3))
    if nsurv >= max_survivors:
        raise SystemExit(
            f"refusing to trust n={n} p={p}: hit --max-survivors={max_survivors} cap\n{out}"
        )
    if not tight or nont != 0:
        raise SystemExit(
            f"refusing to trust n={n} p={p}: not tight-only (nontight={nont})\n{out}"
        )
    return ell


def write_log(triples: list[tuple[int, int, int]]) -> None:
    lines = [
        "module",
        "",
        "@[expose] public section",
        "",
        "/-!",
        "# Rust solver emptiness log",
        "",
        "Triples `(n, ell, p)` for which `tools/solver` printed `EMPTY` on `I_ext`.",
        "**Generated by `tools/emit_rust_trust.py`. Do not hand-edit.**",
        "-/",
        "",
        "namespace LonelyRunner",
        "",
        "/-- `(n, ell, p)` emptied by `lr-solver`. -/",
        "def rustEmptyLog : List (Nat × Nat × Nat) :=",
    ]
    if not triples:
        lines.append("  []")
    else:
        lines.append("  [")
        for i, (n, ell, p) in enumerate(triples):
            comma = "," if i + 1 < len(triples) else ""
            lines.append(f"    ({n}, {ell}, {p}){comma}")
        lines.append("  ]")
    lines += ["", "end LonelyRunner", ""]
    LOG.write_text("\n".join(lines), encoding="utf-8")


def write_tight_log(triples: list[tuple[int, int, int]]) -> None:
    lines = [
        "module",
        "",
        "@[expose] public section",
        "",
        "/-!",
        "# Rust solver tight-orbit log",
        "",
        "Triples `(n, ell, p)` for which `lr-solver solve` finished and every",
        "`I_ext` survivor (if any) is in the signed unit-orbit of `(1,…,n)`.",
        "**Generated by `tools/emit_rust_trust.py --mode tight`. Do not hand-edit.**",
        "-/",
        "",
        "namespace LonelyRunner",
        "",
        "/-- `(n, ell, p)` with completed tight-only `I_ext` search. -/",
        "def rustTightLog : List (Nat × Nat × Nat) :=",
    ]
    if not triples:
        lines.append("  []")
    else:
        lines.append("  [")
        for i, (n, ell, p) in enumerate(triples):
            comma = "," if i + 1 < len(triples) else ""
            lines.append(f"    ({n}, {ell}, {p}){comma}")
        lines.append("  ]")
    lines += ["", "end LonelyRunner", ""]
    TIGHT_LOG.write_text("\n".join(lines), encoding="utf-8")


def parse_log(path: Path) -> list[tuple[int, int, int]]:
    if not path.is_file():
        return []
    text = path.read_text(encoding="utf-8")
    return [(int(n), int(ell), int(p)) for n, ell, p in TRIPLE_RE.findall(text)]


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, help="moving runners (Lean k = n+1)")
    ap.add_argument("--steps", help="comma-separated lift factors, e.g. 2,2,3")
    ap.add_argument("--primes", help="comma-separated primes (only these; no extras)")
    ap.add_argument("--threads", type=int, default=0)
    ap.add_argument("--timeout-ms", type=int, default=None)
    ap.add_argument("--verify", action="store_true", help="re-run solver on the existing log")
    ap.add_argument("--append", action="store_true", help="keep existing log entries")
    ap.add_argument(
        "--mode",
        choices=["empty", "tight"],
        default="empty",
        help="empty: I_ext EMPTY (k=12). tight: completed tight-only (prime K / idea B)",
    )
    ap.add_argument(
        "--orderly",
        action="store_true",
        help="set LR_ORDERLY=4 LR_ORDERLY_LEAF=1 (tight mode; rust-trust only)",
    )
    ap.add_argument("--max-survivors", type=int, default=1000, help="tight-mode collection cap")
    args = ap.parse_args()

    if not SOLVER.is_file():
        raise SystemExit(
            f"missing {SOLVER}\nbuild with: cargo build --release --manifest-path tools/solver/Cargo.toml"
        )

    threads = args.threads or 0
    # lr-solver treats 0 as invalid; omit and let it use default by passing 1? README uses T.
    if threads <= 0:
        threads = 1

    log_path = TIGHT_LOG if args.mode == "tight" else LOG

    if args.verify:
        triples = parse_log(log_path)
        if not triples:
            print(f"{log_path.name} is empty; nothing to verify")
            return
        if not args.steps:
            raise SystemExit("--verify needs --steps matching how the log was produced")
        for n, ell, p in triples:
            if args.mode == "tight":
                got = require_tight(
                    n, p, args.steps, threads, args.timeout_ms, args.max_survivors, args.orderly
                )
            else:
                got = require_empty(n, p, args.steps, threads, args.timeout_ms)
            if got != ell:
                raise SystemExit(f"ell mismatch n={n} p={p}: log={ell} solver={got}")
            print(f"OK {args.mode} n={n} ell={ell} p={p}")
        print(f"verified {len(triples)} triples")
        return

    if args.n is None or not args.steps or not args.primes:
        raise SystemExit("need --n --steps --primes (or --verify)")

    primes = [int(x) for x in args.primes.split(",") if x.strip()]
    if not primes:
        raise SystemExit("empty --primes")

    expected_ell = steps_ell(args.steps)
    triples: list[tuple[int, int, int]] = parse_log(log_path) if args.append else []
    seen = set(triples)
    for p in primes:
        if args.mode == "tight":
            ell = require_tight(
                args.n, p, args.steps, threads, args.timeout_ms, args.max_survivors, args.orderly
            )
            tag = "TIGHT"
        else:
            ell = require_empty(args.n, p, args.steps, threads, args.timeout_ms)
            tag = "EMPTY"
        if ell != expected_ell:
            print(f"note: solver ell={ell} vs product(steps)={expected_ell} for p={p}", file=sys.stderr)
        key = (args.n, ell, p)
        if key not in seen:
            triples.append(key)
            seen.add(key)
        print(f"{tag} n={args.n} ell={ell} p={p}", flush=True)
        triples.sort()
        if args.mode == "tight":
            write_tight_log(triples)
        else:
            write_log(triples)

    if args.mode == "tight":
        print(f"wrote {len(triples)} triples to {TIGHT_LOG.relative_to(ROOT)}")
    else:
        print(f"wrote {len(triples)} triples to {LOG.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
