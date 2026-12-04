#!/usr/bin/env python3
"""Emit rust-trust logs from lr-solver results.

Modes:
  empty (default): `I_ext` EMPTY → `RustTrustLog.lean` (`rustEmptyLog`)
  tight: completed tight-only search → `RustTightLog.lean` (`rustTightLog`)

Refuses to write unless the solver printed the required verdict.
Does not invent primes. Does not run Lean native_decide.

All experimental/fast `LR_*` solver levers default OFF and are cleared from the
subprocess environment unless explicitly enabled on the CLI.

Example (n = 11 moving ⇔ Lean k = 12):

  python3 tools/emit_rust_trust.py --n 11 --steps 2,2,3 --primes 47,53

Idea B / prime K (n = 12 ⇔ Lean k = 13), stage-1 `[2,2,2,2]` coprime to 13:

  python3 tools/emit_rust_trust.py --mode tight --n 12 --steps 2,2,2,2 \\
    --primes 167,179 --orderly --timeout-ms 180000 --max-survivors 1000 --threads 4
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
SOLVER = ROOT / "tools" / "solver" / "target" / "release" / "lr-solver"
LOG = ROOT / "LonelyRunner" / "Sieve" / "RustTrustLog.lean"
TIGHT_LOG = ROOT / "LonelyRunner" / "Sieve" / "RustTightLog.lean"

TRIPLE_RE = re.compile(r"\((\d+),\s*(\d+),\s*(\d+)\)")


@dataclass(frozen=True)
class SolverLevers:
    orderly_mode: int = 0
    wshift: bool = False
    wgain: int = 0
    lpactive: bool = False
    lpcut: int | None = None
    lpcut_max: int | None = None
    lpwarm: bool = False
    lprcf: bool = False
    lpcuts: int = 0
    branch: int = 0

    def effective_lpcut(self) -> int:
        if self.lpcut is not None:
            return self.lpcut
        if (
            self.lpactive
            or self.lpwarm
            or self.lprcf
            or self.lpcuts > 0
            or self.branch in (1, 3)
        ):
            return 3
        return 0

    def describe(self) -> list[str]:
        parts: list[str] = []
        if self.orderly_mode > 0:
            parts.append(f"LR_ORDERLY={self.orderly_mode},LR_ORDERLY_LEAF=1")
        if self.wshift:
            parts.append("LR_WSHIFT=1")
        if self.wgain > 0:
            parts.append(f"LR_WGAIN={self.wgain}")
        eff_lpcut = self.effective_lpcut()
        if eff_lpcut > 0:
            parts.append(f"LR_LPCUT={eff_lpcut}")
        if self.lpcut_max is not None and (eff_lpcut > 0 or self.lpcut_max != 20):
            parts.append(f"LR_LPCUT_MAX={self.lpcut_max}")
        if self.lpactive:
            parts.append("LR_LPACTIVE=1")
        if self.lpwarm:
            parts.append("LR_LPWARM=1")
        if self.lprcf:
            parts.append("LR_LPRCF=1")
        if self.lpcuts > 0:
            parts.append(f"LR_LPCUTS={self.lpcuts}")
        if self.branch > 0:
            parts.append(f"LR_BRANCH={self.branch}")
        return parts


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def steps_ell(steps: str) -> int:
    parts = [int(x) for x in steps.split(",") if x.strip() and x.strip() != "1"]
    ell = 1
    for q in parts:
        ell *= q
    return ell


def build_solver_env(p: int, levers: SolverLevers) -> dict[str, str]:
    env = os.environ.copy()
    for k in list(env.keys()):
        if k.startswith("LR_"):
            env.pop(k, None)

    if levers.orderly_mode > 0:
        if is_prime(p):
            env["LR_ORDERLY"] = str(levers.orderly_mode)
            env["LR_ORDERLY_LEAF"] = "1"
        else:
            print(
                f"note: composite p={p}; disabling LR_ORDERLY (requires prime modulus)",
                file=sys.stderr,
            )

    if levers.wshift:
        env["LR_WSHIFT"] = "1"
    if levers.wgain > 0:
        env["LR_WGAIN"] = str(levers.wgain)

    eff_lpcut = levers.effective_lpcut()
    if eff_lpcut > 0:
        env["LR_LPCUT"] = str(eff_lpcut)
    if levers.lpcut_max is not None:
        env["LR_LPCUT_MAX"] = str(levers.lpcut_max)
    if levers.lpactive:
        env["LR_LPACTIVE"] = "1"
    if levers.lpwarm:
        env["LR_LPWARM"] = "1"
    if levers.lprcf:
        env["LR_LPRCF"] = "1"
    if levers.lpcuts > 0:
        env["LR_LPCUTS"] = str(levers.lpcuts)
    if levers.branch > 0:
        env["LR_BRANCH"] = str(levers.branch)

    return env


def parse_solve_metrics(out: str) -> dict[str, Any]:
    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
    first = ""
    for ln in lines:
        if ln.startswith(("EMPTY ", "SURVIVOR ", "TIMEOUT ")):
            first = ln
            break
    if not first and lines:
        first = lines[0]

    def grab_int(pat: str, default: int = 0) -> int:
        m = re.search(pat, out)
        return int(m.group(1)) if m else default

    def grab_float(pat: str, default: float = 0.0) -> float:
        m = re.search(pat, out)
        return float(m.group(1)) if m else default

    status = first.split()[0] if first else ""
    m_ell = re.search(r"\bell=(\d+)", first)
    ell = int(m_ell.group(1)) if m_ell else None
    sv_m = re.search(
        r"total survivors collected: (\d+) \(tight_only=(true|false), non_tight=(\d+)\)",
        out,
    )
    if sv_m:
        survivors = int(sv_m.group(1))
        tight_only = sv_m.group(2) == "true"
        non_tight = int(sv_m.group(3))
    else:
        survivors = 0
        tight_only = status == "EMPTY"
        non_tight = 0

    return {
        "first": first,
        "status": status,
        "ell": ell,
        "time_ms": grab_float(r"\btime=([0-9.]+)ms"),
        "cover_nodes": grab_int(r"\bcover_nodes=(\d+)"),
        "cap_prunes": grab_int(r"\bcap_prunes=(\d+)"),
        "lift_prunes": grab_int(r"\blift_prunes=(\d+)"),
        "l1_covers": grab_int(r"\bl1_covers=(\d+)"),
        "lifts": grab_int(r"\blifts=(\d+)"),
        "few_ext": grab_int(r"\bfew_ext=(\d+)"),
        "wgain_prunes": grab_int(r"WGAINSTATS\b[^\n]*\bprunes=(\d+)"),
        "wgain_dels": grab_int(r"WGAINSTATS\b[^\n]*\bdels=(\d+)"),
        "lp_calls": grab_int(r"LPSTATS\b[^\n]*\bcalls=(\d+)"),
        "lp_prunes": grab_int(r"LPSTATS\b[^\n]*\bprunes=(\d+)"),
        "lp_fixed": grab_int(r"LPSTATS\b[^\n]*\bfixed=(\d+)"),
        "survivors": survivors,
        "tight_only": tight_only,
        "non_tight": non_tight,
    }


def run_solve(
    n: int,
    p: int,
    steps: str,
    threads: int,
    timeout_ms: int | None,
    max_survivors: int | None = None,
    orderly: bool = False,
    levers: SolverLevers | None = None,
) -> str:
    if levers is None:
        levers = SolverLevers(orderly_mode=4 if orderly else 0)
    cmd = [str(SOLVER), "solve", str(n), str(p), steps, "--threads", str(threads)]
    if timeout_ms is not None:
        cmd += ["--timeout-ms", str(timeout_ms)]
    if max_survivors is not None:
        cmd += ["--max-survivors", str(max_survivors)]
    env = build_solver_env(p, levers)
    proc = subprocess.run(cmd, check=False, capture_output=True, text=True, env=env)
    out = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        raise SystemExit(f"lr-solver failed (exit {proc.returncode}) n={n} p={p}:\n{out}")
    return out


def require_empty_with_metrics(
    n: int,
    p: int,
    steps: str,
    threads: int,
    timeout_ms: int | None,
    levers: SolverLevers | None = None,
) -> tuple[int, dict[str, Any]]:
    t0 = time.monotonic()
    out = run_solve(n, p, steps, threads, timeout_ms, levers=levers)
    wall_ms = (time.monotonic() - t0) * 1e3
    metrics = parse_solve_metrics(out)
    metrics["wall_ms"] = wall_ms
    first = metrics["first"]
    if not first.startswith("EMPTY"):
        raise SystemExit(
            f"refusing to trust n={n} p={p} steps={steps}: solver did not print EMPTY\n{out}"
        )
    if metrics["ell"] is None:
        raise SystemExit(f"could not parse ell from solver output:\n{first}")
    return metrics["ell"], metrics


def require_empty(
    n: int,
    p: int,
    steps: str,
    threads: int,
    timeout_ms: int | None,
    orderly: bool = False,
    levers: SolverLevers | None = None,
) -> int:
    if levers is None and orderly:
        levers = SolverLevers(orderly_mode=4)
    ell, _ = require_empty_with_metrics(n, p, steps, threads, timeout_ms, levers=levers)
    return ell


def require_tight_with_metrics(
    n: int,
    p: int,
    steps: str,
    threads: int,
    timeout_ms: int | None,
    max_survivors: int,
    orderly: bool = False,
    levers: SolverLevers | None = None,
) -> tuple[int, dict[str, Any]]:
    """Completed search whose survivors (if any) are all in the tight orbit."""
    if timeout_ms is None:
        raise SystemExit("tight mode needs --timeout-ms so incomplete runs cannot look tight-only")
    if levers is None:
        levers = SolverLevers(orderly_mode=4 if orderly else 0)
    t0 = time.monotonic()
    out = run_solve(
        n,
        p,
        steps,
        threads,
        timeout_ms,
        max_survivors=max_survivors,
        levers=levers,
    )
    wall_ms = (time.monotonic() - t0) * 1e3
    metrics = parse_solve_metrics(out)
    metrics["wall_ms"] = wall_ms
    first = metrics["first"]
    status = metrics["status"]
    if metrics["ell"] is None:
        raise SystemExit(f"could not parse ell from solver output:\n{first}")
    ell = metrics["ell"]
    ms = metrics["time_ms"]
    # Incomplete runs print SURVIVOR at time == timeout_ms (see p=443). A finish
    # strictly under the limit is complete even if it is close (p=409 at 293s/300s).
    if status == "TIMEOUT" or ms >= timeout_ms:
        raise SystemExit(
            f"refusing to trust n={n} p={p} steps={steps}: search did not complete\n{out}"
        )
    if status == "EMPTY":
        return ell, metrics
    if status != "SURVIVOR":
        raise SystemExit(
            f"refusing to trust n={n} p={p} steps={steps}: unexpected status\n{out}"
        )
    if "total survivors collected:" not in out:
        raise SystemExit(
            f"refusing to trust n={n} p={p}: missing tight_only line\n{out}"
        )
    nsurv = metrics["survivors"]
    tight = metrics["tight_only"]
    nont = metrics["non_tight"]
    if nsurv >= max_survivors:
        raise SystemExit(
            f"refusing to trust n={n} p={p}: hit --max-survivors={max_survivors} cap\n{out}"
        )
    if not tight or nont != 0:
        raise SystemExit(
            f"refusing to trust n={n} p={p}: not tight-only (nontight={nont})\n{out}"
        )
    return ell, metrics


def require_tight(
    n: int,
    p: int,
    steps: str,
    threads: int,
    timeout_ms: int | None,
    max_survivors: int,
    orderly: bool = False,
    levers: SolverLevers | None = None,
) -> int:
    ell, _ = require_tight_with_metrics(
        n, p, steps, threads, timeout_ms, max_survivors, orderly=orderly, levers=levers
    )
    return ell


def write_log(
    triples: list[tuple[int, int, int]],
    lever_notes: list[str] | None = None,
) -> None:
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
    ]
    if lever_notes:
        lines.append(
            f"WARNING: generated with experimental/non-certifying solver levers ({', '.join(lever_notes)});"
        )
        lines.append("no standard `fix0` Lean LRC1 certificate replay covers these levers.")
    lines += [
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


def write_tight_log(
    triples: list[tuple[int, int, int]],
    lever_notes: list[str] | None = None,
) -> None:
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
    ]
    if lever_notes:
        lines.append(
            f"WARNING: generated with experimental/non-certifying solver levers ({', '.join(lever_notes)});"
        )
        lines.append("no standard `fix0` Lean LRC1 certificate replay covers these levers.")
    lines += [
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


def format_metrics_suffix(m: dict[str, Any], levers: SolverLevers) -> str:
    parts = [
        f"time={m['time_ms']:.2f}ms",
        f"wall={m['wall_ms']:.2f}ms",
        f"nodes={m['cover_nodes']}",
        f"l1={m['l1_covers']}",
        f"lifts={m['lifts']}",
    ]
    if levers.wshift or m["few_ext"] > 0:
        parts.append(f"few_ext={m['few_ext']}")
    if levers.wgain > 0 or m["wgain_prunes"] > 0 or m["wgain_dels"] > 0:
        parts.append(f"wg_prunes={m['wgain_prunes']}")
        parts.append(f"wg_dels={m['wgain_dels']}")
    if levers.effective_lpcut() > 0 or m["lp_calls"] > 0:
        parts.append(f"lp_calls={m['lp_calls']}")
        parts.append(f"lp_prunes={m['lp_prunes']}")
    if m["survivors"] > 0:
        parts.append(f"surv={m['survivors']}(nt={m['non_tight']})")
    return " ".join(parts)


def resolve_levers(args: argparse.Namespace) -> SolverLevers:
    if args.orderly_mode is not None:
        orderly_mode = args.orderly_mode
    elif args.orderly:
        orderly_mode = 4
    else:
        orderly_mode = 0

    levers = SolverLevers(
        orderly_mode=orderly_mode,
        wshift=args.wshift,
        wgain=args.wgain,
        lpactive=args.lpactive,
        lpcut=args.lpcut,
        lpcut_max=args.lpcut_max,
        lpwarm=args.lpwarm,
        lprcf=args.lprcf,
        lpcuts=args.lpcuts,
        branch=args.branch,
    )
    if args.lpcut is None and levers.effective_lpcut() > 0:
        print(
            f"note: auto-setting LR_LPCUT={levers.effective_lpcut()} for LP lever (override with --lpcut N)",
            file=sys.stderr,
        )
    return levers


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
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
        help="set LR_ORDERLY=4 LR_ORDERLY_LEAF=1 (empty & tight modes; rust-trust only)",
    )
    ap.add_argument(
        "--orderly-mode",
        type=int,
        choices=[0, 1, 3, 4],
        default=None,
        help="explicit LR_ORDERLY level (1, 3, or 4 sets LR_ORDERLY_LEAF=1; 0 disables)",
    )
    ap.add_argument("--wshift", action="store_true", help="set LR_WSHIFT=1 (Toner Lemma C.3 weighted shift)")
    ap.add_argument(
        "--wgain",
        type=int,
        choices=[0, 1, 2, 3],
        default=0,
        help="set LR_WGAIN=0|1|2|3 (sbdd4 weighted-gain pruning)",
    )
    ap.add_argument(
        "--lpactive",
        action="store_true",
        help="set LR_LPACTIVE=1 (active-set LP; auto-sets LR_LPCUT=3 if --lpcut omitted)",
    )
    ap.add_argument("--lpcut", type=int, default=None, help="set LR_LPCUT=N (min rem for LP cut)")
    ap.add_argument("--lpcut-max", type=int, default=None, help="set LR_LPCUT_MAX=N (max rem for LP cut)")
    ap.add_argument(
        "--lpwarm",
        action="store_true",
        help="set LR_LPWARM=1 (warm-start LP; auto-sets LR_LPCUT=3 if --lpcut omitted)",
    )
    ap.add_argument(
        "--lprcf",
        action="store_true",
        help="set LR_LPRCF=1 (LP reduced-cost fixing; auto-sets LR_LPCUT=3 if --lpcut omitted)",
    )
    ap.add_argument(
        "--lpcuts",
        type=int,
        choices=[0, 1, 2],
        default=0,
        help="set LR_LPCUTS=0|1|2 (0-1/2 Chvatal-Gomory cuts)",
    )
    ap.add_argument(
        "--branch",
        type=int,
        choices=[0, 1, 2, 3],
        default=0,
        help="set LR_BRANCH=0|1|2|3 (0=MRV, 1=DualMrv, 2=Cap2Strong, 3=LpDualStrong)",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="run verification & timing across --primes without writing RustTrustLog.lean / RustTightLog.lean",
    )
    ap.add_argument("--max-survivors", type=int, default=1000, help="tight-mode collection cap")
    args = ap.parse_args()

    if not SOLVER.is_file():
        raise SystemExit(
            f"missing {SOLVER}\nbuild with: cargo build --release --manifest-path tools/solver/Cargo.toml"
        )

    threads = args.threads or 0
    if threads <= 0:
        threads = 1

    levers = resolve_levers(args)
    lever_notes = levers.describe()
    log_path = TIGHT_LOG if args.mode == "tight" else LOG

    if args.verify:
        triples = parse_log(log_path)
        if not triples:
            print(f"{log_path.name} is empty; nothing to verify")
            return
        if not args.steps:
            raise SystemExit("--verify needs --steps matching how the log was produced")
        tot_ms = 0.0
        tot_wall = 0.0
        tot_nodes = 0
        tot_l1 = 0
        tot_lifts = 0
        for n, ell, p in triples:
            if args.mode == "tight":
                got, m = require_tight_with_metrics(
                    n, p, args.steps, threads, args.timeout_ms, args.max_survivors, levers=levers
                )
            else:
                got, m = require_empty_with_metrics(
                    n, p, args.steps, threads, args.timeout_ms, levers=levers
                )
            if got != ell:
                raise SystemExit(f"ell mismatch n={n} p={p}: log={ell} solver={got}")
            tot_ms += m["time_ms"]
            tot_wall += m["wall_ms"]
            tot_nodes += m["cover_nodes"]
            tot_l1 += m["l1_covers"]
            tot_lifts += m["lifts"]
            print(f"OK {args.mode} n={n} ell={ell} p={p} {format_metrics_suffix(m, levers)}")
        print(
            f"verified {len(triples)} triples total_solver_ms={tot_ms:.2f} "
            f"total_wall_ms={tot_wall:.2f} total_nodes={tot_nodes} "
            f"total_l1={tot_l1} total_lifts={tot_lifts}"
        )
        return

    if args.n is None or not args.steps or not args.primes:
        raise SystemExit("need --n --steps --primes (or --verify)")

    primes = [int(x) for x in args.primes.split(",") if x.strip()]
    if not primes:
        raise SystemExit("empty --primes")

    expected_ell = steps_ell(args.steps)
    triples: list[tuple[int, int, int]] = [] if args.dry_run else (parse_log(log_path) if args.append else [])
    seen = set(triples)
    tot_ms = 0.0
    tot_wall = 0.0
    tot_nodes = 0
    tot_l1 = 0
    tot_lifts = 0

    for p in primes:
        if args.mode == "tight":
            ell, m = require_tight_with_metrics(
                args.n, p, args.steps, threads, args.timeout_ms, args.max_survivors, levers=levers
            )
            tag = "TIGHT"
        else:
            ell, m = require_empty_with_metrics(
                args.n, p, args.steps, threads, args.timeout_ms, levers=levers
            )
            tag = "EMPTY"
        if ell != expected_ell:
            print(f"note: solver ell={ell} vs product(steps)={expected_ell} for p={p}", file=sys.stderr)
        key = (args.n, ell, p)
        if key not in seen:
            triples.append(key)
            seen.add(key)
        tot_ms += m["time_ms"]
        tot_wall += m["wall_ms"]
        tot_nodes += m["cover_nodes"]
        tot_l1 += m["l1_covers"]
        tot_lifts += m["lifts"]
        print(f"{tag} n={args.n} ell={ell} p={p} {format_metrics_suffix(m, levers)}", flush=True)
        if not args.dry_run:
            triples.sort()
            if args.mode == "tight":
                write_tight_log(triples, lever_notes=lever_notes)
            else:
                write_log(triples, lever_notes=lever_notes)

    if args.dry_run:
        levers_str = ",".join(lever_notes) if lever_notes else "baseline"
        print(
            f"DRY-RUN summary: mode={args.mode} n={args.n} (k={args.n + 1}) steps=[{args.steps}] "
            f"primes={len(primes)} threads={threads} levers=[{levers_str}] "
            f"total_solver_ms={tot_ms:.2f} total_wall_ms={tot_wall:.2f} "
            f"total_nodes={tot_nodes} total_l1={tot_l1} total_lifts={tot_lifts} "
            f"(did not overwrite {log_path.relative_to(ROOT)})"
        )
    elif args.mode == "tight":
        print(f"wrote {len(triples)} triples to {TIGHT_LOG.relative_to(ROOT)}")
    else:
        print(f"wrote {len(triples)} triples to {LOG.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
