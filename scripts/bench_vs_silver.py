#!/usr/bin/env python3
"""Head-to-head benchmark & parity harness comparing our Lonely Runner solver
(`lr-solver`, plus post-port `lr_hybrid` / `lr_tree_pure` when present)
against David H. Silver's `k18` solver architecture & published ledger.

Usage:
    python3 scripts/bench_vs_silver.py
    python3 scripts/bench_vs_silver.py --threads 4 --timeout-ms 20000 --json /tmp/bench.json
    python3 scripts/bench_vs_silver.py --regimes tree-pure,top --silver-dir /path/to/silver-k18
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import re
import subprocess
import sys
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

DEFAULT_SILVER_DIR = Path(
    "/Users/negative/.gemini/antigravity/brain/"
    "a5d9891a-fa39-4282-8c14-315c76afb007/scratch/silver-k18"
)

SILVER_EXPECTED_BINARIES = (
    "sbdd4",
    "sbdd2",
    "sbdd2c",
    "mctree_h",
    "mctree_hp",
    "orbit18f",
    "myrow18f",
    "gate-clean",
    "gate-block",
    "gate-c1v4",
)


@dataclass
class BenchCase:
    regime: str          # tree-pure | hybrid | gate-block | top
    n: int               # moving runners K = k - 1
    p: int               # prime modulus q
    steps: str           # lifting chain, e.g. "2,2,2,2" or "2,2"
    split_depth: int = 0
    shard: str = ""      # e.g. "0/2048"; empty => full prime
    note: str = ""

    @property
    def k(self) -> int:
        return self.n + 1

    @property
    def label(self) -> str:
        sh = f" [sd={self.split_depth} {self.shard}]" if self.shard else " [full]"
        return f"k={self.k} (n={self.n}) p={self.p} ({self.steps}){sh}"


DEFAULT_CASES: List[BenchCase] = [
    # (a) Small tree-pure primes (k=19 Silver tree-pure set: {31, 37, 53, 71, 73})
    BenchCase("tree-pure", 18, 31, "2,2,2,2,2,2", note="Silver Q18 tree-pure (2^7 chain)"),
    BenchCase("tree-pure", 18, 37, "2,2,2,2", note="Silver Q18 tree-pure (Prop 2.5: 16,156 words, 905 orbits)"),
    BenchCase("tree-pure", 18, 53, "2,2,2,2", note="Silver Q18 tree-pure"),
    BenchCase("tree-pure", 18, 71, "2,2,2,2", note="Silver Q18 tree-pure"),
    BenchCase("tree-pure", 18, 73, "2,2,2,2", note="Silver Q18 tree-pure"),
    # (b) Medium hybrid floor primes (k=18/19, p in [127..211])
    BenchCase("hybrid", 17, 127, "2,2,2,2", note="k=18 medium floor"),
    BenchCase("hybrid", 18, 127, "2,2,2,2", note="Silver Q18 hybrid (s0=17)"),
    BenchCase("hybrid", 18, 151, "2,2,2,2", note="Silver Q18 hybrid (s0=17)"),
    BenchCase("hybrid", 18, 173, "2,2,2,2", note="Silver Q18 hybrid (s0=17)"),
    BenchCase("hybrid", 18, 211, "2,2,2,2", note="Silver Q18 hybrid (s0=17)"),
    # (c) Mid gate-block primes (k=19, p in [313..461])
    BenchCase("gate-block", 18, 313, "2,2", split_depth=3, shard="0/4096", note="Silver gate-block-accel (rowsK=8.84B)"),
    BenchCase("gate-block", 18, 331, "2,2", split_depth=3, shard="0/4096", note="Silver gate-block-accel (rowsK=1.66B)"),
    BenchCase("gate-block", 18, 373, "2,2", split_depth=3, shard="0/2048", note="Silver gate-block (byte-id ref)"),
    BenchCase("gate-block", 18, 461, "2,2", split_depth=3, shard="0/2048", note="Silver gate-block (top BLOCK prime)"),
    # (d) Top primes (k=17 p=449,571; k=18 p=557,661; k=19 p=661,701)
    BenchCase("top", 16, 449, "2,2", split_depth=3, shard="0/128", note="k=17 top prime"),
    BenchCase("top", 16, 571, "2,2", split_depth=3, shard="100/8192", note="k=17 top prime"),
    BenchCase("top", 17, 557, "2,2", split_depth=3, shard="100/16384", note="k=18 top prime"),
    BenchCase("top", 17, 661, "2,2", split_depth=4, shard="50000/1000000", note="k=18 top prime"),
    BenchCase("top", 18, 661, "2,2", split_depth=4, shard="1000/1000000", note="Silver Q18 gate-clean"),
    BenchCase("top", 18, 701, "2,2", split_depth=4, shard="1000/1000000", note="Silver Q18 gate-c1v4"),
]


@dataclass
class EngineRun:
    engine: str
    verdict: str         # EMPTY | TIGHT | SURVIVOR | TIMEOUT | ERROR | UNAVAILABLE
    wall_ms: float
    cover_nodes: int = 0
    gpu_nodes: int = 0
    lift_prunes: int = 0
    l1_covers: int = 0
    l1_hash: str = ""
    survivors: int = 0
    tight_only: Optional[bool] = None
    extra: str = ""


@dataclass
class CaseResult:
    regime: str
    n: int
    k: int
    p: int
    steps: str
    shard: str
    note: str
    silver_route: str
    silver_status: str
    silver_ref: str
    runs: Dict[str, EngineRun] = field(default_factory=dict)
    parity: str = "N/A"
    gpu_speedup: Optional[float] = None


def find_repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def resolve_solver_dir(override: Optional[str]) -> Path:
    if override:
        return Path(override).expanduser().resolve()
    repo_root = find_repo_root()
    local_rel = repo_root / "tools" / "solver" / "target" / "release"
    if (local_rel / "lr-solver").is_file():
        return local_rel
    # Fallback to main git worktree if running from a linked worktree
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "--git-common-dir"],
            cwd=str(repo_root),
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        common_dir = Path(out)
        if not common_dir.is_absolute():
            common_dir = (repo_root / common_dir).resolve()
        main_root = common_dir.parent
        main_rel = main_root / "tools" / "solver" / "target" / "release"
        if (main_rel / "lr-solver").is_file():
            return main_rel
    except Exception:
        pass
    return local_rel


def load_silver_metadata(silver_dir: Path) -> Dict[str, Any]:
    info: Dict[str, Any] = {
        "silver_dir": str(silver_dir),
        "exists": silver_dir.is_dir(),
        "binaries": {},
        "primes": {},
        "accel": {},
        "canonical_state": {},
    }
    if not silver_dir.is_dir():
        return info

    # Discover any compiled Silver binaries in silver_dir (maxdepth 3)
    for name in SILVER_EXPECTED_BINARIES:
        for candidate in [silver_dir / name, silver_dir / "bin" / name, silver_dir / "build" / name]:
            if candidate.is_file() and os.access(candidate, os.X_OK):
                info["binaries"][name] = str(candidate)
                break

    primes_tsv = silver_dir / "data" / "k18_primes.tsv"
    if primes_tsv.is_file():
        with primes_tsv.open("r", encoding="utf-8") as fh:
            for row in csv.DictReader(fh, delimiter="\t"):
                q = int(row["q"])
                info["primes"][q] = {
                    "route": row["route"],
                    "status": row["status"],
                    "log_q": float(row["log_q"]),
                    "artifact_sha256": row["artifact_sha256"],
                }

    accel_tsv = silver_dir / "data" / "accel_packages_sha256.tsv"
    if accel_tsv.is_file():
        with accel_tsv.open("r", encoding="utf-8") as fh:
            for row in csv.DictReader(fh, delimiter="\t"):
                q = int(row["q"])
                info["accel"][q] = {
                    "rowsK": int(row["rowsK"]),
                    "rowsKm1": int(row["rowsKm1"]),
                    "rowscheck_method": row["rowscheck_method"],
                    "verify_block": row["verify_block"],
                }

    state_json = silver_dir / "data" / "canonical_state_k18.json"
    if state_json.is_file():
        with state_json.open("r", encoding="utf-8") as fh:
            info["canonical_state"] = json.load(fh)

    return info


_RE_STATUS = re.compile(r"^(EMPTY|SURVIVOR|TIMEOUT)\s+n=(\d+)")
_RE_TIME = re.compile(r"\btime=([0-9.]+)ms\b")
_RE_COVER_NODES = re.compile(r"\bcover_nodes=(\d+)\b")
_RE_LIFT_PRUNES = re.compile(r"\blift_prunes=(\d+)\b")
_RE_L1_COVERS = re.compile(r"\bl1_covers=(\d+)\b")
_RE_L1_HASH = re.compile(r"\bl1_hash=([0-9a-fA-F]+)\b")
_RE_GPU_NODES = re.compile(r"\bGPUSTATS\b.*\bnodes=(\d+)\b")
_RE_SURV_TOTAL = re.compile(r"total survivors collected:\s*(\d+)\s*\(tight_only=(true|false)")
_RE_PARTIAL_SURV = re.compile(r"partial survivors collected before timeout:\s*(\d+)")


def parse_lr_solver_output(engine: str, stdout: str, stderr: str, elapsed_ms: float) -> EngineRun:
    verdict = "ERROR"
    wall_ms = elapsed_ms
    cover_nodes = 0
    gpu_nodes = 0
    lift_prunes = 0
    l1_covers = 0
    l1_hash = ""
    survivors = 0
    tight_only: Optional[bool] = None

    for line in stdout.splitlines():
        s = line.strip()
        m = _RE_STATUS.match(s)
        if m:
            verdict = m.group(1)
            mt = _RE_TIME.search(s)
            if mt:
                wall_ms = float(mt.group(1))
            mc = _RE_COVER_NODES.search(s)
            if mc:
                cover_nodes = int(mc.group(1))
            ml = _RE_LIFT_PRUNES.search(s)
            if ml:
                lift_prunes = int(ml.group(1))
            m1 = _RE_L1_COVERS.search(s)
            if m1:
                l1_covers = int(m1.group(1))
            mh = _RE_L1_HASH.search(s)
            if mh:
                l1_hash = mh.group(1)[:12]
        mg = _RE_GPU_NODES.search(s)
        if mg:
            gpu_nodes = int(mg.group(1))
        ms = _RE_SURV_TOTAL.search(s)
        if ms:
            survivors = int(ms.group(1))
            tight_only = ms.group(2) == "true"
        mp = _RE_PARTIAL_SURV.search(s)
        if mp:
            survivors = int(mp.group(1))

    if verdict == "SURVIVOR" and tight_only is True:
        verdict = "TIGHT"

    extra = ""
    if verdict == "ERROR":
        tail = (stderr or stdout).strip().splitlines()
        extra = tail[-1][:120] if tail else "no output"

    return EngineRun(
        engine=engine,
        verdict=verdict,
        wall_ms=round(wall_ms, 2),
        cover_nodes=cover_nodes,
        gpu_nodes=gpu_nodes,
        lift_prunes=lift_prunes,
        l1_covers=l1_covers,
        l1_hash=l1_hash,
        survivors=survivors,
        tight_only=tight_only,
        extra=extra,
    )


def run_lr_solver(
    binary: Path,
    case: BenchCase,
    *,
    engine_name: str,
    use_gpu: bool,
    threads: int,
    timeout_ms: int,
    full_only: bool,
) -> EngineRun:
    env = os.environ.copy()
    env.update(
        {
            "LR_ORDERLY": "5",
            "LR_ORDERLY_LEAF": "1",
            "LR_WSHIFT": "1",
            "LR_WGAIN": "4",
            "LR_DOM3": "1",
            "LR_GPU": "1" if use_gpu else "0",
        }
    )
    if case.shard and not full_only:
        env["LR_SPLIT_DEPTH"] = str(case.split_depth)
        env["LR_SHARD"] = case.shard
    else:
        env.pop("LR_SPLIT_DEPTH", None)
        env.pop("LR_SHARD", None)

    cmd = [
        str(binary),
        "solve",
        str(case.n),
        str(case.p),
        case.steps,
        "--threads",
        str(threads),
        "--max-survivors",
        "100000",
        "--timeout-ms",
        str(timeout_ms),
    ]
    hard_timeout_s = max(5.0, timeout_ms / 1000.0 + 6.0)
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            cmd,
            env=env,
            capture_output=True,
            text=True,
            timeout=hard_timeout_s,
        )
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return parse_lr_solver_output(engine_name, proc.stdout, proc.stderr, elapsed_ms)
    except subprocess.TimeoutExpired as exc:
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        out = exc.stdout.decode("utf-8", "replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        return EngineRun(
            engine=engine_name,
            verdict="TIMEOUT",
            wall_ms=round(elapsed_ms, 2),
            extra="hard_timeout" + (f" ({out.splitlines()[-1][:60]})" if out.splitlines() else ""),
        )


def run_optional_port_binary(
    binary: Path,
    case: BenchCase,
    *,
    engine_name: str,
    threads: int,
    timeout_ms: int,
) -> EngineRun:
    """Invoke post-port `lr_hybrid` or `lr_tree_pure` binary if present.

    Supports standard `<n> <p> --threads T --timeout-ms MS` CLI and parses either
    `lr-solver`-compatible output lines or JSON output lines.
    """
    cmd = [
        str(binary),
        str(case.n),
        str(case.p),
        "--threads",
        str(threads),
        "--timeout-ms",
        str(timeout_ms),
    ]
    hard_timeout_s = max(5.0, timeout_ms / 1000.0 + 6.0)
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=hard_timeout_s)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        stdout = proc.stdout.strip()
        # Try JSON line first
        for line in reversed(stdout.splitlines()):
            line = line.strip()
            if line.startswith("{") and line.endswith("}"):
                try:
                    d = json.loads(line)
                    return EngineRun(
                        engine=engine_name,
                        verdict=str(d.get("verdict", "EMPTY")).upper(),
                        wall_ms=round(float(d.get("wall_ms", elapsed_ms)), 2),
                        cover_nodes=int(d.get("nodes", d.get("cover_nodes", 0))),
                        l1_covers=int(d.get("l1_covers", 0)),
                        l1_hash=str(d.get("l1_hash", ""))[:12],
                        survivors=int(d.get("survivors", 0)),
                    )
                except Exception:
                    pass
        return parse_lr_solver_output(engine_name, proc.stdout, proc.stderr, elapsed_ms)
    except subprocess.TimeoutExpired:
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return EngineRun(engine=engine_name, verdict="TIMEOUT", wall_ms=round(elapsed_ms, 2))


def check_parity(runs: Dict[str, EngineRun]) -> str:
    completed = [
        r for r in runs.values() if r.verdict in ("EMPTY", "TIGHT", "SURVIVOR")
    ]
    if len(completed) < 2:
        if any(r.verdict == "TIMEOUT" for r in runs.values()):
            return "TIMEOUT"
        return "SINGLE"
    verdicts = {r.verdict for r in completed}
    if len(verdicts) != 1:
        return f"MISMATCH({','.join(f'{r.engine}:{r.verdict}' for r in completed)})"
    # Check l1_hash parity across lr-solver CPU and GPU when both finished
    cpu = runs.get("lr_cpu")
    gpu = runs.get("lr_gpu")
    if (
        cpu
        and gpu
        and cpu.verdict in ("EMPTY", "TIGHT")
        and gpu.verdict in ("EMPTY", "TIGHT")
    ):
        if cpu.l1_covers != gpu.l1_covers or (cpu.l1_hash and gpu.l1_hash and cpu.l1_hash != gpu.l1_hash):
            return f"L1_DIFF({cpu.l1_covers}/{cpu.l1_hash} vs {gpu.l1_covers}/{gpu.l1_hash})"
        return f"EXACT({cpu.verdict}, l1={cpu.l1_covers})"
    return f"EXACT({next(iter(verdicts))})"


def format_ms(ms: float) -> str:
    if ms >= 1000.0:
        return f"{ms / 1000.0:.2f}s"
    return f"{ms:.1f}ms"


def format_int(n: int) -> str:
    if n >= 1_000_000_000:
        return f"{n / 1e9:.2f}G"
    if n >= 1_000_000:
        return f"{n / 1e6:.2f}M"
    if n >= 1_000:
        return f"{n / 1e3:.1f}k"
    return str(n)


def render_markdown(
    results: List[CaseResult],
    silver_info: Dict[str, Any],
    solver_dir: Path,
    available_bins: Dict[str, Optional[Path]],
    threads: int,
    timeout_ms: int,
) -> str:
    lines: List[str] = []
    silver_bins = silver_info.get("binaries", {})
    lines.append(
        f"**Solver dir:** `{solver_dir}` "
        f"(`lr-solver`={'yes' if available_bins['lr-solver'] else 'NO'}, "
        f"`lr_hybrid`={'yes' if available_bins['lr_hybrid'] else 'not yet built'}, "
        f"`lr_tree_pure`={'yes' if available_bins['lr_tree_pure'] else 'not yet built'})"
    )
    lines.append(
        f"**Silver dir:** `{silver_info['silver_dir']}` "
        f"(ledger primes={len(silver_info['primes'])}, "
        f"compiled Silver C++ binaries={len(silver_bins) if silver_bins else '0 — unpublished in silverdavi/lonely-runner & Zenodo'})"
    )
    lines.append(f"**Config:** `--threads {threads}`, `--timeout-ms {timeout_ms}` (strict `< 30s` cap)")
    lines.append("")

    has_hybrid = available_bins["lr_hybrid"] is not None
    has_tree_pure = available_bins["lr_tree_pure"] is not None

    header = [
        "Regime",
        "Case (`k, p, steps, slice`)",
        "Silver `k18` Ref",
        "`lr-solver` CPU (4T)",
        "`lr-solver` GPU (4T+Metal)",
    ]
    if has_tree_pure:
        header.append("`lr_tree_pure`")
    if has_hybrid:
        header.append("`lr_hybrid`")
    header.extend(["GPU/CPU", "Parity"])

    lines.append("| " + " | ".join(header) + " |")
    lines.append("|" + "|".join(["---"] * len(header)) + "|")

    for r in results:
        sh = r.shard if r.shard else "full"
        case_str = f"`k={r.k} p={r.p}` (`{r.steps}`, `{sh}`)"
        sref = f"`{r.silver_route}`" if r.silver_route != "-" else "-"
        if r.silver_ref:
            sref += f" ({r.silver_ref})"

        def fmt_run(key: str) -> str:
            run = r.runs.get(key)
            if run is None:
                return "-"
            nodes = run.cover_nodes + run.gpu_nodes
            node_part = f"n={format_int(nodes)}" if nodes > 0 else f"lp={format_int(run.lift_prunes)}"
            return f"`{run.verdict}` {format_ms(run.wall_ms)} ({node_part}, l1={format_int(run.l1_covers)})"

        row = [
            f"`{r.regime}`",
            case_str,
            sref,
            fmt_run("lr_cpu"),
            fmt_run("lr_gpu"),
        ]
        if has_tree_pure:
            row.append(fmt_run("lr_tree_pure"))
        if has_hybrid:
            row.append(fmt_run("lr_hybrid"))
        sp = "-"
        if r.gpu_speedup is not None:
            sp = f"**{r.gpu_speedup:.2f}×**"
        else:
            cpu_r = r.runs.get("lr_cpu")
            gpu_r = r.runs.get("lr_gpu")
            if cpu_r and gpu_r and cpu_r.wall_ms > 0 and gpu_r.wall_ms > 0:
                cn = cpu_r.cover_nodes + cpu_r.gpu_nodes
                gn = gpu_r.cover_nodes + gpu_r.gpu_nodes
                if cn > 1000 and gn > 1000:
                    rate_ratio = (gn / gpu_r.wall_ms) / (cn / cpu_r.wall_ms)
                    sp = f"~{rate_ratio:.1f}× n/s"
        row.extend([sp, f"`{r.parity}`"])
        lines.append("| " + " | ".join(row) + " |")

    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="Head-to-head benchmark vs Silver k18")
    parser.add_argument("--silver-dir", default=str(DEFAULT_SILVER_DIR), help="Path to cloned silver-k18 repo")
    parser.add_argument("--solver-dir", default=None, help="Path to tools/solver/target/release")
    parser.add_argument("--threads", type=int, default=4, help="CPU worker threads (default: 4)")
    parser.add_argument("--timeout-ms", type=int, default=20000, help="Per-prime timeout in ms (strict < 30000)")
    parser.add_argument(
        "--regimes",
        default="all",
        help="Comma-separated regimes: tree-pure,hybrid,gate-block,top or 'all'",
    )
    parser.add_argument("--no-gpu", action="store_true", help="Skip Metal GPU runs")
    parser.add_argument("--full-only", action="store_true", help="Ignore shard specs and run full-prime probes")
    parser.add_argument("--json", dest="json_out", default=None, help="Write JSON results to file (or '-' for stdout)")
    parser.add_argument("--markdown-out", default=None, help="Write Markdown table to file")
    args = parser.parse_args()

    if args.timeout_ms <= 0 or args.timeout_ms >= 30000:
        print(f"ERROR: --timeout-ms must be in (0, 30000), got {args.timeout_ms}", file=sys.stderr)
        return 2

    silver_dir = Path(args.silver_dir).expanduser().resolve()
    silver_info = load_silver_metadata(silver_dir)

    solver_dir = resolve_solver_dir(args.solver_dir)
    available_bins: Dict[str, Optional[Path]] = {}
    for name in ("lr-solver", "lr_hybrid", "lr_tree_pure"):
        p = solver_dir / name
        available_bins[name] = p if p.is_file() and os.access(p, os.X_OK) else None

    if available_bins["lr-solver"] is None:
        print(f"ERROR: lr-solver not found in {solver_dir}", file=sys.stderr)
        return 1

    wanted = {"tree-pure", "hybrid", "gate-block", "top"}
    if args.regimes != "all":
        wanted = {x.strip() for x in args.regimes.split(",") if x.strip()}

    cases = [c for c in DEFAULT_CASES if c.regime in wanted]
    results: List[CaseResult] = []

    for idx, case in enumerate(cases, 1):
        print(f"[{idx}/{len(cases)}] {case.regime}: {case.label}", file=sys.stderr, flush=True)
        s_prime = silver_info["primes"].get(case.p) if case.n == 18 else None
        s_accel = silver_info["accel"].get(case.p) if case.n == 18 else None
        s_route = s_prime["route"] if s_prime else "-"
        s_status = s_prime["status"] if s_prime else "-"
        s_ref = ""
        if s_accel:
            s_ref = f"rowsK={s_accel['rowsK']:,}"
        elif case.n == 18 and case.p == 37:
            s_ref = "16,156w/905orb"

        runs: Dict[str, EngineRun] = {}
        lr_bin = available_bins["lr-solver"]
        assert lr_bin is not None

        runs["lr_cpu"] = run_lr_solver(
            lr_bin,
            case,
            engine_name="lr_cpu",
            use_gpu=False,
            threads=args.threads,
            timeout_ms=args.timeout_ms,
            full_only=args.full_only,
        )

        # GPU is only meaningful for cover-search regimes (gate-block, top) and medium primes;
        # still run on all regimes unless --no-gpu for uniform comparison.
        if not args.no_gpu:
            runs["lr_gpu"] = run_lr_solver(
                lr_bin,
                case,
                engine_name="lr_gpu",
                use_gpu=True,
                threads=args.threads,
                timeout_ms=args.timeout_ms,
                full_only=args.full_only,
            )

        if case.regime == "tree-pure" and available_bins["lr_tree_pure"] is not None:
            runs["lr_tree_pure"] = run_optional_port_binary(
                available_bins["lr_tree_pure"],
                case,
                engine_name="lr_tree_pure",
                threads=args.threads,
                timeout_ms=args.timeout_ms,
            )

        if case.regime == "hybrid" and available_bins["lr_hybrid"] is not None:
            runs["lr_hybrid"] = run_optional_port_binary(
                available_bins["lr_hybrid"],
                case,
                engine_name="lr_hybrid",
                threads=args.threads,
                timeout_ms=args.timeout_ms,
            )

        gpu_speedup: Optional[float] = None
        cpu_r = runs.get("lr_cpu")
        gpu_r = runs.get("lr_gpu")
        if (
            cpu_r
            and gpu_r
            and cpu_r.verdict in ("EMPTY", "TIGHT", "SURVIVOR")
            and gpu_r.verdict in ("EMPTY", "TIGHT", "SURVIVOR")
            and gpu_r.wall_ms > 0
        ):
            gpu_speedup = round(cpu_r.wall_ms / gpu_r.wall_ms, 2)

        results.append(
            CaseResult(
                regime=case.regime,
                n=case.n,
                k=case.k,
                p=case.p,
                steps=case.steps,
                shard=case.shard if not args.full_only else "",
                note=case.note,
                silver_route=s_route,
                silver_status=s_status,
                silver_ref=s_ref,
                runs=runs,
                parity=check_parity(runs),
                gpu_speedup=gpu_speedup,
            )
        )

    md = render_markdown(results, silver_info, solver_dir, available_bins, args.threads, args.timeout_ms)
    if args.markdown_out:
        Path(args.markdown_out).write_text(md + "\n", encoding="utf-8")

    payload = {
        "threads": args.threads,
        "timeout_ms": args.timeout_ms,
        "solver_dir": str(solver_dir),
        "available_bins": {k: (str(v) if v else None) for k, v in available_bins.items()},
        "silver_info": {
            "silver_dir": silver_info["silver_dir"],
            "exists": silver_info["exists"],
            "binaries": silver_info["binaries"],
            "ledger_prime_count": len(silver_info["primes"]),
            "accel_prime_count": len(silver_info["accel"]),
        },
        "results": [
            {
                **{k: v for k, v in asdict(r).items() if k != "runs"},
                "runs": {ek: asdict(ev) for ek, ev in r.runs.items()},
            }
            for r in results
        ],
    }

    if args.json_out == "-":
        print(json.dumps(payload, indent=2))
    else:
        print(md)
        if args.json_out:
            Path(args.json_out).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
