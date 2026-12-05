#!/usr/bin/env python3
"""Emit rust-trust logs from lr-solver results.

Modes:
  empty (default): `I_ext` EMPTY → `RustTrustLog.lean` (`rustEmptyLog`)
  tight: completed tight-only search → `RustTightLog.lean` (`rustTightLog`)
  tight-lift: completed tight-lift-only search → `RustTightLiftLog.lean` (`rustTightLiftLog`)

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
import concurrent.futures
from dataclasses import dataclass, replace
import os
import re
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
SOLVER = ROOT / "tools" / "solver" / "target" / "release" / "lr-solver"
LOG = ROOT / "LonelyRunner" / "Sieve" / "RustTrustLog.lean"
TIGHT_LOG = ROOT / "LonelyRunner" / "Sieve" / "RustTightLog.lean"
TIGHT_LIFT_LOG = ROOT / "LonelyRunner" / "Sieve" / "RustTightLiftLog.lean"

TRIPLE_RE = re.compile(r"\((\d+),\s*(\d+),\s*(\d+)\)")


@dataclass(frozen=True)
class SolverLevers:
    orderly_mode: int = 0
    orderly_auto: bool = False
    wshift: bool = False
    wgain: int = 0
    wgain_min_rem: int | None = None
    hw: int = 0
    clique: int = 0
    gpu: bool = False
    gpu_rem: int | None = None
    gpu_cpu_steal: int | None = None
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

    def for_prime(self, n: int, ell: int, p: int) -> SolverLevers:
        """Resolve per-prime levers (e.g., --orderly-auto disables orderly when ell>1 and p<=8*n)."""
        if not self.orderly_auto:
            return self
        eff = 0 if (ell > 1 and p <= 8 * n) else self.orderly_mode
        return replace(self, orderly_mode=eff)

    def describe(self) -> list[str]:
        parts: list[str] = []
        if self.orderly_auto:
            parts.append(f"LR_ORDERLY={self.orderly_mode}(auto,fix0<=8n),LR_ORDERLY_LEAF=1")
        elif self.orderly_mode > 0:
            parts.append(f"LR_ORDERLY={self.orderly_mode},LR_ORDERLY_LEAF=1")
        if self.wshift:
            parts.append("LR_WSHIFT=1")
        if self.wgain > 0:
            parts.append(f"LR_WGAIN={self.wgain}")
        if self.wgain_min_rem is not None:
            parts.append(f"LR_WGAIN_MIN_REM={self.wgain_min_rem}")
        if self.hw > 0:
            parts.append(f"LR_HW={self.hw}")
        if self.clique > 0:
            parts.append(f"LR_CLIQUE={self.clique}")
        if self.gpu:
            parts.append("LR_GPU=1")
        if self.gpu_rem is not None:
            parts.append(f"LR_GPU_REM={self.gpu_rem}")
        if self.gpu_cpu_steal is not None:
            parts.append(f"LR_GPU_CPU_STEAL={self.gpu_cpu_steal}")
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
    if levers.wgain_min_rem is not None:
        env["LR_WGAIN_MIN_REM"] = str(levers.wgain_min_rem)
    if levers.hw > 0:
        env["LR_HW"] = str(levers.hw)
    if levers.clique > 0:
        env["LR_CLIQUE"] = str(levers.clique)
    if levers.gpu:
        env["LR_GPU"] = "1"
    if levers.gpu_rem is not None:
        env["LR_GPU_REM"] = str(levers.gpu_rem)
    if levers.gpu_cpu_steal is not None:
        env["LR_GPU_CPU_STEAL"] = str(levers.gpu_cpu_steal)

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
        r"total survivors collected: (\d+) \(tight_only=(true|false), non_tight=(\d+)",
        out,
    )
    tl_m = re.search(r"\btight_lift_only=(true|false)\b", out)
    if sv_m:
        survivors = int(sv_m.group(1))
        tight_only = sv_m.group(2) == "true"
        non_tight = int(sv_m.group(3))
    else:
        survivors = 0
        tight_only = status == "EMPTY"
        non_tight = 0
    if tl_m:
        tight_lift_only: bool | None = tl_m.group(1) == "true"
    elif status == "EMPTY":
        tight_lift_only = True
    else:
        tight_lift_only = None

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
        "hw_prunes": grab_int(r"ALGSTATS\b[^\n]*\bhw_prunes=(\d+)"),
        "gpu_nodes": grab_int(r"GPUSTATS\b[^\n]*\bnodes=(\d+)"),
        "gpu_batches": grab_int(r"GPUSTATS\b[^\n]*\bbatches=(\d+)"),
        "lp_calls": grab_int(r"LPSTATS\b[^\n]*\bcalls=(\d+)"),
        "lp_prunes": grab_int(r"LPSTATS\b[^\n]*\bprunes=(\d+)"),
        "lp_fixed": grab_int(r"LPSTATS\b[^\n]*\bfixed=(\d+)"),
        "survivors": survivors,
        "tight_only": tight_only,
        "tight_lift_only": tight_lift_only,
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


def _require_tight_kind_with_metrics(
    n: int,
    p: int,
    steps: str,
    threads: int,
    timeout_ms: int | None,
    max_survivors: int,
    kind: str,
    orderly: bool = False,
    levers: SolverLevers | None = None,
) -> tuple[int, dict[str, Any]]:
    """Completed search whose survivors (if any) satisfy tight or tight-lift."""
    if timeout_ms is None:
        raise SystemExit(f"{kind} mode needs --timeout-ms so incomplete runs cannot look {kind}-only")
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
    nsurv = metrics["survivors"]
    if nsurv >= max_survivors:
        raise SystemExit(
            f"refusing to trust n={n} p={p}: hit --max-survivors={max_survivors} cap\n{out}"
        )
    if kind == "tight":
        if "total survivors collected:" not in out:
            raise SystemExit(
                f"refusing to trust n={n} p={p}: missing tight_only line\n{out}"
            )
        tight = metrics["tight_only"]
        nont = metrics["non_tight"]
        if not tight or nont != 0:
            raise SystemExit(
                f"refusing to trust n={n} p={p}: not tight-only (nontight={nont})\n{out}"
            )
    elif kind == "tight-lift":
        tl = metrics["tight_lift_only"]
        if tl is None:
            raise SystemExit(
                f"refusing to trust n={n} p={p}: missing tight_lift_only line\n{out}"
            )
        if not tl:
            raise SystemExit(
                f"refusing to trust n={n} p={p}: not tight-lift-only (tight_lift_only=false)\n{out}"
            )
    else:
        raise ValueError(f"unknown tight mode kind: {kind}")
    return ell, metrics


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
    return _require_tight_kind_with_metrics(
        n,
        p,
        steps,
        threads,
        timeout_ms,
        max_survivors,
        kind="tight",
        orderly=orderly,
        levers=levers,
    )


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


def require_tight_lift_with_metrics(
    n: int,
    p: int,
    steps: str,
    threads: int,
    timeout_ms: int | None,
    max_survivors: int,
    orderly: bool = False,
    levers: SolverLevers | None = None,
) -> tuple[int, dict[str, Any]]:
    """Completed search whose survivors (if any) all lift tight-only."""
    return _require_tight_kind_with_metrics(
        n,
        p,
        steps,
        threads,
        timeout_ms,
        max_survivors,
        kind="tight-lift",
        orderly=orderly,
        levers=levers,
    )


def require_tight_lift(
    n: int,
    p: int,
    steps: str,
    threads: int,
    timeout_ms: int | None,
    max_survivors: int,
    orderly: bool = False,
    levers: SolverLevers | None = None,
) -> int:
    ell, _ = require_tight_lift_with_metrics(
        n, p, steps, threads, timeout_ms, max_survivors, orderly=orderly, levers=levers
    )
    return ell


def _write_lean_log(
    path: Path,
    title: str,
    desc_lines: list[str],
    def_doc: str,
    def_name: str,
    triples: list[tuple[int, int, int]],
    lever_notes: list[str] | None = None,
) -> None:
    lines = [
        "module",
        "",
        "@[expose] public section",
        "",
        "/-!",
        title,
        "",
        *desc_lines,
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
        def_doc,
        f"def {def_name} : List (Nat × Nat × Nat) :=",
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
    path.write_text("\n".join(lines), encoding="utf-8")


def write_log(
    triples: list[tuple[int, int, int]],
    lever_notes: list[str] | None = None,
) -> None:
    _write_lean_log(
        LOG,
        "# Rust solver emptiness log",
        [
            "Triples `(n, ell, p)` for which `tools/solver` printed `EMPTY` on `I_ext`.",
            "**Generated by `tools/emit_rust_trust.py`. Do not hand-edit.**",
        ],
        "/-- `(n, ell, p)` emptied by `lr-solver`. -/",
        "rustEmptyLog",
        triples,
        lever_notes=lever_notes,
    )


def write_tight_log(
    triples: list[tuple[int, int, int]],
    lever_notes: list[str] | None = None,
) -> None:
    _write_lean_log(
        TIGHT_LOG,
        "# Rust solver tight-orbit log",
        [
            "Triples `(n, ell, p)` for which `lr-solver solve` finished and every",
            "`I_ext` survivor (if any) is in the signed unit-orbit of `(1,…,n)`.",
            "**Generated by `tools/emit_rust_trust.py --mode tight`. Do not hand-edit.**",
        ],
        "/-- `(n, ell, p)` with completed tight-only `I_ext` search. -/",
        "rustTightLog",
        triples,
        lever_notes=lever_notes,
    )


def write_tight_lift_log(
    triples: list[tuple[int, int, int]],
    lever_notes: list[str] | None = None,
) -> None:
    _write_lean_log(
        TIGHT_LIFT_LOG,
        "# Rust solver tight-lift log",
        [
            "Triples `(n, ell, p)` for which `lr-solver solve` finished and every",
            "`I_ext` survivor (if any) has all lifts in the signed unit-orbit of `(1,…,n)`.",
            "**Generated by `tools/emit_rust_trust.py --mode tight-lift`. Do not hand-edit.**",
        ],
        "/-- `(n, ell, p)` with completed tight-lift-only `I_ext` search. -/",
        "rustTightLiftLog",
        triples,
        lever_notes=lever_notes,
    )


def mode_log_path(mode: str) -> Path:
    if mode == "tight":
        return TIGHT_LOG
    if mode == "tight-lift":
        return TIGHT_LIFT_LOG
    return LOG


def write_mode_log(
    mode: str,
    triples: list[tuple[int, int, int]],
    lever_notes: list[str] | None = None,
) -> Path:
    if mode == "tight":
        write_tight_log(triples, lever_notes=lever_notes)
        return TIGHT_LOG
    if mode == "tight-lift":
        write_tight_lift_log(triples, lever_notes=lever_notes)
        return TIGHT_LIFT_LOG
    write_log(triples, lever_notes=lever_notes)
    return LOG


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
    if levers.orderly_auto:
        parts.append(f"orderly={levers.orderly_mode}")
    if levers.wshift or m["few_ext"] > 0:
        parts.append(f"few_ext={m['few_ext']}")
    if levers.wgain > 0 or m["wgain_prunes"] > 0 or m["wgain_dels"] > 0:
        parts.append(f"wg_prunes={m['wgain_prunes']}")
        parts.append(f"wg_dels={m['wgain_dels']}")
    if levers.hw > 0 or m.get("hw_prunes", 0) > 0:
        parts.append(f"hw_prunes={m.get('hw_prunes', 0)}")
    if levers.gpu or m.get("gpu_nodes", 0) > 0:
        parts.append(f"gpu_nodes={m.get('gpu_nodes', 0)}")
        parts.append(f"gpu_batches={m.get('gpu_batches', 0)}")
    if levers.effective_lpcut() > 0 or m["lp_calls"] > 0:
        parts.append(f"lp_calls={m['lp_calls']}")
        parts.append(f"lp_prunes={m['lp_prunes']}")
    if m["survivors"] > 0:
        tl = m.get("tight_lift_only")
        if tl is not None:
            parts.append(f"surv={m['survivors']}(nt={m['non_tight']},tl={int(tl)})")
        else:
            parts.append(f"surv={m['survivors']}(nt={m['non_tight']})")
    return " ".join(parts)


def resolve_levers(args: argparse.Namespace) -> SolverLevers:
    if args.orderly_mode is not None:
        orderly_mode = args.orderly_mode
    elif args.orderly or args.orderly_auto:
        orderly_mode = 4
    else:
        orderly_mode = 0

    levers = SolverLevers(
        orderly_mode=orderly_mode,
        orderly_auto=args.orderly_auto,
        wshift=args.wshift,
        wgain=args.wgain,
        wgain_min_rem=args.wgain_min_rem,
        hw=args.hw,
        clique=args.clique,
        gpu=args.gpu,
        gpu_rem=args.gpu_rem,
        gpu_cpu_steal=args.gpu_cpu_steal,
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


def resolve_pool_config(
    jobs: int, threads: int, max_cores: int | None
) -> tuple[int, int, int | None]:
    if jobs < 1:
        raise SystemExit("--jobs must be >= 1")
    if max_cores is not None and max_cores < 1:
        raise SystemExit("--max-cores must be >= 1")
    if jobs > 1 and max_cores is None:
        max_cores = max(1, (os.cpu_count() or 4) // 2)
    if max_cores is not None:
        if jobs > max_cores:
            raise SystemExit(
                f"--jobs={jobs} exceeds core budget --max-cores={max_cores} "
                f"(even with 1 thread/job, {jobs} > {max_cores}); reduce --jobs or pass --max-cores {jobs}"
            )
        if jobs * threads > max_cores:
            clamped = max(1, max_cores // jobs)
            print(
                f"note: clamping --threads {threads} -> {clamped} for core budget "
                f"({jobs} x {clamped} = {jobs * clamped} <= {max_cores})",
                file=sys.stderr,
            )
            threads = clamped
    return jobs, threads, max_cores


def print_pool_header(jobs: int, threads: int, max_cores: int | None) -> None:
    cap_str = str(max_cores) if max_cores is not None else "none"
    print(f"[pool: jobs={jobs} x threads={threads} = {jobs * threads} cores (cap {cap_str})]", flush=True)


def run_mode_for_prime(
    mode: str,
    n: int,
    p: int,
    steps: str,
    threads: int,
    timeout_ms: int | None,
    max_survivors: int,
    levers: SolverLevers,
) -> tuple[int, dict[str, Any], str]:
    if mode == "tight":
        ell, m = require_tight_with_metrics(
            n, p, steps, threads, timeout_ms, max_survivors, levers=levers
        )
        return ell, m, "TIGHT"
    if mode == "tight-lift":
        ell, m = require_tight_lift_with_metrics(
            n, p, steps, threads, timeout_ms, max_survivors, levers=levers
        )
        return ell, m, "TIGHT-LIFT"
    ell, m = require_empty_with_metrics(
        n, p, steps, threads, timeout_ms, levers=levers
    )
    return ell, m, "EMPTY"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--n", type=int, help="moving runners (Lean k = n+1)")
    ap.add_argument("--steps", help="comma-separated lift factors, e.g. 2,2,3")
    ap.add_argument("--primes", help="comma-separated primes (only these; no extras)")
    ap.add_argument("--threads", type=int, default=0, help="solver threads per prime job")
    ap.add_argument("--jobs", type=int, default=1, help="concurrent prime jobs (ThreadPoolExecutor)")
    ap.add_argument(
        "--max-cores",
        type=int,
        default=None,
        help="core budget cap across jobs*threads (default when --jobs>1: half of host CPUs)",
    )
    ap.add_argument(
        "--checkpoint-every",
        type=int,
        default=0,
        help="write sorted log every K completed primes (0 = write once at end)",
    )
    ap.add_argument("--timeout-ms", type=int, default=None)
    ap.add_argument("--verify", action="store_true", help="re-run solver on the existing log")
    ap.add_argument("--append", action="store_true", help="keep existing log entries")
    ap.add_argument(
        "--mode",
        choices=["empty", "tight", "tight-lift"],
        default="empty",
        help="empty: I_ext EMPTY (k=12). tight: tight-only. tight-lift: tight-lift-only",
    )
    ap.add_argument(
        "--orderly",
        action="store_true",
        help="set LR_ORDERLY=4 LR_ORDERLY_LEAF=1 (empty & tight modes; rust-trust only)",
    )
    ap.add_argument(
        "--orderly-mode",
        type=int,
        choices=[0, 1, 3, 4, 5],
        default=None,
        help="explicit LR_ORDERLY level (1, 3, 4, or 5 sets LR_ORDERLY_LEAF=1; 0 disables)",
    )
    ap.add_argument(
        "--orderly-auto",
        action="store_true",
        help="per-prime orderly: force orderly=0 (fix0 ON) when ell>1 and p<=8*n; otherwise use --orderly-mode (default 4)",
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
        "--wgain-min-rem",
        type=int,
        default=None,
        help="set LR_WGAIN_MIN_REM=N (min rem for weighted-gain pruning)",
    )
    ap.add_argument(
        "--hw",
        type=int,
        choices=[0, 1, 2],
        default=0,
        help="set LR_HW=0|1|2 (Hunter-Worsley bound pruning)",
    )
    ap.add_argument(
        "--clique",
        type=int,
        choices=[0, 1, 2],
        default=0,
        help="set LR_CLIQUE=0|1|2 (clique pruning)",
    )
    ap.add_argument(
        "--gpu",
        action="store_true",
        help="set LR_GPU=1 (Metal GPU cover DFS)",
    )
    ap.add_argument(
        "--gpu-rem",
        type=int,
        default=None,
        help="set LR_GPU_REM=N (rem depth to offload to GPU)",
    )
    ap.add_argument(
        "--gpu-cpu-steal",
        type=int,
        choices=[0, 1],
        default=None,
        help="set LR_GPU_CPU_STEAL=0|1 (allow CPU to steal back-of-deque frontier work while GPU runs)",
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
        choices=[0, 1, 2, 3, 4, 5],
        default=0,
        help="set LR_BRANCH=0..5 (0=MRV, 1=DualMrv, 2=Cap2Strong, 3=LpDualStrong, 4=AA^T, 5=AA^T+2)",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="run verification & timing across --primes without writing Lean log files",
    )
    ap.add_argument("--max-survivors", type=int, default=1000, help="tight-mode collection cap")
    args = ap.parse_args()

    if not SOLVER.is_file():
        raise SystemExit(
            f"missing {SOLVER}\nbuild with: cargo build --release --manifest-path tools/solver/Cargo.toml"
        )
    if args.checkpoint_every < 0:
        raise SystemExit("--checkpoint-every must be >= 0")

    raw_threads = args.threads if args.threads and args.threads > 0 else 1
    jobs, threads, max_cores = resolve_pool_config(args.jobs, raw_threads, args.max_cores)

    levers = resolve_levers(args)
    lever_notes = levers.describe()
    log_path = mode_log_path(args.mode)
    io_lock = threading.Lock()

    if args.verify:
        triples = parse_log(log_path)
        if not triples:
            print(f"{log_path.name} is empty; nothing to verify")
            return
        if not args.steps:
            raise SystemExit("--verify needs --steps matching how the log was produced")
        print_pool_header(jobs, threads, max_cores)
        tot_ms = 0.0
        tot_wall = 0.0
        tot_nodes = 0
        tot_l1 = 0
        tot_lifts = 0

        def verify_one(triple: tuple[int, int, int]) -> tuple[int, int, int, dict[str, Any], SolverLevers]:
            n, ell, p = triple
            prime_levers = levers.for_prime(n, ell, p)
            got, m, _ = run_mode_for_prime(
                args.mode,
                n,
                p,
                args.steps,
                threads,
                args.timeout_ms,
                args.max_survivors,
                prime_levers,
            )
            if got != ell:
                raise SystemExit(f"ell mismatch n={n} p={p}: log={ell} solver={got}")
            return n, ell, p, m, prime_levers

        pool_t0 = time.monotonic()
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as executor:
            futures = [executor.submit(verify_one, t) for t in triples]
            try:
                for fut in concurrent.futures.as_completed(futures):
                    n, ell, p, m, prime_levers = fut.result()
                    with io_lock:
                        tot_ms += m["time_ms"]
                        tot_wall += m["wall_ms"]
                        tot_nodes += m["cover_nodes"]
                        tot_l1 += m["l1_covers"]
                        tot_lifts += m["lifts"]
                        print(
                            f"OK {args.mode} n={n} ell={ell} p={p} {format_metrics_suffix(m, prime_levers)}",
                            flush=True,
                        )
            except BaseException:
                for fut in futures:
                    fut.cancel()
                raise
        pool_wall_ms = (time.monotonic() - pool_t0) * 1e3
        print(
            f"verified {len(triples)} triples total_solver_ms={tot_ms:.2f} "
            f"total_wall_ms={tot_wall:.2f} elapsed_ms={pool_wall_ms:.2f} total_nodes={tot_nodes} "
            f"total_l1={tot_l1} total_lifts={tot_lifts}"
        )
        return

    if args.n is None or not args.steps or not args.primes:
        raise SystemExit("need --n --steps --primes (or --verify)")

    primes = [int(x) for x in args.primes.split(",") if x.strip()]
    if not primes:
        raise SystemExit("empty --primes")

    print_pool_header(jobs, threads, max_cores)
    expected_ell = steps_ell(args.steps)
    triples = [] if args.dry_run else (parse_log(log_path) if args.append else [])
    seen = set(triples)
    tot_ms = 0.0
    tot_wall = 0.0
    tot_nodes = 0
    tot_l1 = 0
    tot_lifts = 0
    completed_count = 0

    def solve_one(p: int) -> tuple[int, int, dict[str, Any], str, SolverLevers]:
        prime_levers = levers.for_prime(args.n, expected_ell, p)
        ell, m, tag = run_mode_for_prime(
            args.mode,
            args.n,
            p,
            args.steps,
            threads,
            args.timeout_ms,
            args.max_survivors,
            prime_levers,
        )
        return p, ell, m, tag, prime_levers

    pool_t0 = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as executor:
        futures = [executor.submit(solve_one, p) for p in primes]
        try:
            for fut in concurrent.futures.as_completed(futures):
                p, ell, m, tag, prime_levers = fut.result()
                with io_lock:
                    if ell != expected_ell:
                        print(
                            f"note: solver ell={ell} vs product(steps)={expected_ell} for p={p}",
                            file=sys.stderr,
                            flush=True,
                        )
                    key = (args.n, ell, p)
                    if key not in seen:
                        triples.append(key)
                        seen.add(key)
                    tot_ms += m["time_ms"]
                    tot_wall += m["wall_ms"]
                    tot_nodes += m["cover_nodes"]
                    tot_l1 += m["l1_covers"]
                    tot_lifts += m["lifts"]
                    completed_count += 1
                    print(
                        f"{tag} n={args.n} ell={ell} p={p} {format_metrics_suffix(m, prime_levers)}",
                        flush=True,
                    )
                    if (
                        not args.dry_run
                        and args.checkpoint_every > 0
                        and completed_count % args.checkpoint_every == 0
                    ):
                        triples.sort()
                        write_mode_log(args.mode, triples, lever_notes=lever_notes)
        except BaseException:
            for fut in futures:
                fut.cancel()
            raise
    pool_wall_ms = (time.monotonic() - pool_t0) * 1e3

    if args.dry_run:
        levers_str = ",".join(lever_notes) if lever_notes else "baseline"
        print(
            f"DRY-RUN summary: mode={args.mode} n={args.n} (k={args.n + 1}) steps=[{args.steps}] "
            f"primes={len(primes)} jobs={jobs} threads={threads} levers=[{levers_str}] "
            f"total_solver_ms={tot_ms:.2f} total_wall_ms={tot_wall:.2f} elapsed_ms={pool_wall_ms:.2f} "
            f"total_nodes={tot_nodes} total_l1={tot_l1} total_lifts={tot_lifts} "
            f"(did not overwrite {log_path.relative_to(ROOT)})"
        )
    else:
        triples.sort()
        written_path = write_mode_log(args.mode, triples, lever_notes=lever_notes)
        print(f"wrote {len(triples)} triples to {written_path.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
