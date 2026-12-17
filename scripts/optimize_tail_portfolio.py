#!/usr/bin/env python3
"""Hardware-weighted exact tail-prime portfolio optimizer for Lonely Runner k = 18..21.

Matches Lean `LonelyRunner.LinearMetricW.checkPrimeCert` with exact integer arithmetic
(zero floating-point rounding traps), applies the measured `nw12 -> nw14` GPU kernel-width
cliff at `p > 768` (`0.73x` throughput; sensitivity sweep `0.72, 0.73, 0.77`), and supports
closed cherries, clean `Q`-only prime-power credits (`23` from `529`, `29` from `841`),
semiprime disjunction credits (exact min-product vertex cover over `(p, q)` edges), and pinned/excluded primes.
"""
from __future__ import annotations

import argparse
import csv
from functools import lru_cache
import itertools
import json
import math
import sqlite3
import sys
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_TAIL_CSV = REPO_ROOT / "ideas" / "k20_validation" / "tail.csv"
DEFAULT_FLEET_DB = REPO_ROOT / "tools" / "fleet" / "fleet.db"

# Calibrated 2-seed (seed79, seed373) 60,000-probe Knuth scans
# (LR_ORDERLY=4 LR_SPLIT_DEPTH=3, lr-solver knuth <n> <p> 60000 4 <seed>).
# k = 20 (n = 19) is loaded from ideas/k20_validation/tail.csv by default.
BUILTIN_KNUTH: Dict[int, Dict[int, Tuple[float, float]]] = {
    18: {
        613: (1.4401e14, 1.3370e14),
        617: (1.0967e14, 1.1495e14),
        619: (1.0311e14, 9.7321e13),
        631: (1.5697e14, 1.4712e14),
        641: (1.0333e14, 9.5459e13),
        643: (9.3977e13, 9.7192e13),
        647: (7.9084e13, 7.9127e13),
        653: (1.8297e14, 1.9655e14),
        659: (1.4593e14, 1.4082e14),
        661: (1.4065e14, 1.4073e14),
        673: (1.7653e14, 1.8395e14),
        677: (1.6416e14, 1.7800e14),
        683: (1.3047e14, 1.3957e14),
        691: (2.4586e14, 2.3368e14),
        701: (1.6138e14, 1.6055e14),
        709: (2.5904e14, 2.6948e14),
        719: (1.8755e14, 1.8942e14),
    },
    19: {
        577: (5.0743e14, 4.8692e14),
        587: (3.5509e14, 3.4699e14),
        593: (6.2341e14, 6.5759e14),
        599: (5.2748e14, 5.7589e14),
        601: (4.6568e14, 4.6256e14),
        607: (3.8281e14, 3.2861e14),
        613: (7.9622e14, 8.9983e14),
        617: (6.5965e14, 7.2189e14),
        619: (6.4947e14, 6.5787e14),
        631: (8.7476e14, 9.8854e14),
        641: (6.4475e14, 6.0870e14),
        643: (5.6827e14, 5.8831e14),
        647: (1.2559e15, 1.2356e15),
        653: (1.0118e15, 9.4483e14),
        659: (7.5002e14, 7.6464e14),
        661: (6.9766e14, 6.8923e14),
        673: (1.2586e15, 1.2282e15),
        677: (9.5693e14, 1.0170e15),
        683: (7.3634e14, 7.3447e14),
        691: (1.8332e15, 2.0897e15),
        701: (1.1509e15, 1.2050e15),
        709: (2.2101e15, 2.2443e15),
    },
    21: {
        773: (1.2452e17, 1.2304e17),
        787: (1.8580e17, 1.9463e17),
        797: (1.0565e17, 9.5741e16),
        809: (1.8012e17, 1.9267e17),
        811: (1.5657e17, 1.5950e17),
        821: (3.0728e17, 3.2275e17),
        823: (2.6223e17, 2.6794e17),
        827: (2.2995e17, 2.3011e17),
        829: (2.0063e17, 2.3082e17),
        839: (1.2850e17, 1.2724e17),
        853: (2.4465e17, 2.6489e17),
        857: (2.6185e17, 2.2413e17),
        859: (2.0649e17, 2.1163e17),
        863: (4.4162e17, 4.8764e17),
        877: (2.5457e17, 3.1640e17),
        881: (2.2469e17, 2.5013e17),
        883: (7.2817e17, 6.7178e17),
        887: (5.5967e17, 5.8496e17),
    },
}

# Measured M5 Max Metal GPU / Wall Mnodes/s from ideas/RESULTS_k20_p29_e8_pilot.md §3-4
METAL_RATES: Dict[int, Dict[int, Tuple[float, float]]] = {
    19: {
        613: (7.83, 5.51),
        631: (8.46, 6.44),
        643: (8.80, 7.86),
        647: (8.46, 4.91),
        653: (7.23, 6.65),
        659: (11.21, 6.37),
        661: (8.96, 5.97),
        683: (5.32, 1.27),  # under-saturated 20-seed sample; sm_120 steady-state is 45.24 M/s
    },
    20: {
        701: (6.56, 10.71),
        727: (7.08, 11.57),
        733: (6.15, 9.54),
        739: (6.67, 10.30),
        751: (6.52, 9.97),
        757: (7.18, 9.16),
        797: (4.76, 7.18),
    },
    21: {
        809: (6.05, 7.65),
        821: (4.56, 6.60),
        823: (5.75, 8.29),
        839: (4.95, 5.78),
        859: (6.12, 8.31),
        881: (13.22, 7.01),
    },
}

DEFAULTS = {
    18: {
        "D": 12252240,
        "bound": "466.50",
        "cherries": [29, 31, 53, 67, 71],
        "floor": 179,
        "exclude": [],
        "window": (613, 719),
    },
    19: {
        "D": 232792560,
        "bound": "542.00",
        "cherries": [31, 37, 53, 71, 73],
        "floor": 127,
        "exclude": [139, 229, 233],
        "window": (577, 709),
    },
    20: {
        "D": 232792560,
        "bound": "626.20",
        "cherries": [29, 37, 59, 73, 79],
        "floor": 127,
        "exclude": [],
        "window": (641, 859),
    },
    21: {
        "D": 232792560,
        "bound": "725.00",
        "cherries": [31, 37, 41],
        "floor": 127,
        "exclude": [],
        "window": (773, 887),
    },
}


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def primes_between(lo: int, hi: int) -> List[int]:
    return [p for p in range(lo, hi + 1) if is_prime(p)]


def cert_params(bound: Fraction) -> Tuple[int, int, int, int, int]:
    """Return `(N_min, m, k_cert, c, d)` matching `LinearMetricW.checkPrimeCert`.

    Checks `13591409143^m * d^k_cert < N * 5000000000^m * (c + d)^k_cert`
    with `B + (k_cert * c) / d <= m`.
    """
    m = math.ceil(bound)
    diff = Fraction(m) - bound
    if diff == 0:
        k_cert, c, d = 0, 0, 1
    else:
        scaled = diff * 1000
        if scaled.denominator == 1:
            k_cert, c, d = int(scaled), 1, 1000
        else:
            d = diff.denominator
            k_cert, c = diff.numerator, 1
    lhs = (13591409143 ** m) * (d ** k_cert)
    rhs_coeff = (5000000000 ** m) * ((c + d) ** k_cert)
    n_min = lhs // rhs_coeff + 1
    # Exact check that n_min passes and n_min - 1 fails
    assert lhs < n_min * rhs_coeff
    assert not (lhs < (n_min - 1) * rhs_coeff)
    assert bound + Fraction(k_cert * c, d) <= m
    return n_min, m, k_cert, c, d


def verify_check_prime_cert(D: int, bound: Fraction, prime_list: Sequence[int]) -> bool:
    """Exact Python replica of `LonelyRunner.LinearMetricW.checkPrimeCert`."""
    n_min, m, k_cert, c, d = cert_params(bound)
    if not (D > 0 and d > 0):
        return False
    if any(prime_list[i] >= prime_list[i + 1] for i in range(len(prime_list) - 1)):
        return False
    if any((not is_prime(q)) or (D % q == 0) for q in prime_list):
        return False
    N = D * math.prod(prime_list)
    if N <= 0:
        return False
    if bound + Fraction(k_cert * c, d) > m:
        return False
    return (13591409143 ** m) * (d ** k_cert) < N * (5000000000 ** m) * ((c + d) ** k_cert)


def load_knuth_costs(k: int, tail_csv: Path = DEFAULT_TAIL_CSV) -> Dict[int, Tuple[float, float]]:
    """Load 2-seed Knuth node estimates `(seed79, seed373)` for dimension `k` (`n = k - 1`)."""
    costs: Dict[int, Tuple[float, float]] = dict(BUILTIN_KNUTH.get(k, {}))
    n = k - 1
    if tail_csv.exists():
        with tail_csv.open() as f:
            for row in csv.DictReader(f):
                if int(row["n"]) == n:
                    p = int(row["p"])
                    costs[p] = (float(row["seed79"]), float(row["seed373"]))
    return costs


def load_k18_fleet_calibration(fleet_db: Path = DEFAULT_FLEET_DB) -> Dict[int, Tuple[int, int, float, int]]:
    """Read-only lookup of completed k=18 prime timings from fleet.db.

    Returns `{p: (done_shards, total_shards, sum_wall_s, sum_gpu_nodes)}`.
    """
    if not fleet_db.exists():
        return {}
    conn = sqlite3.connect(f"file:{fleet_db}?mode=ro", uri=True)
    try:
        cur = conn.cursor()
        rows = cur.execute(
            """
            SELECT t.p,
                   SUM(CASE WHEN t.status='done' THEN 1 ELSE 0 END) as done,
                   COUNT(*) as total,
                   SUM(CASE WHEN t.status='done' THEN t.wall_s ELSE 0 END) as sum_wall_s,
                   SUM(CASE WHEN t.status='done' THEN t.gpu_nodes ELSE 0 END) as sum_gpu_nodes
            FROM tasks t
            WHERE t.run_id IN ('k18_fs_main', 'k18_fs_hyb', 'k18_fs_finish')
            GROUP BY t.p
            ORDER BY t.p
            """
        ).fetchall()
        return {int(p): (int(done), int(tot), float(ws or 0.0), int(gn or 0)) for p, done, tot, ws, gn in rows}
    finally:
        conn.close()


def choose_exact(costs: Dict[int, int], threshold: int) -> Tuple[int, ...]:
    """Exact minimum-cost subset of `costs` with integer product >= `threshold`.

    Uses a Pareto frontier of `(cost, prod, subset)` keeping strictly increasing `prod`
    at non-decreasing `cost`.
    """
    if threshold <= 1:
        return ()
    frontier: List[Tuple[int, int, Tuple[int, ...]]] = [(0, 1, ())]
    for p in sorted(costs):
        cp = costs[p]
        add = [(c + cp, z * p, ps + (p,)) for c, z, ps in frontier if z < threshold]
        best = 0
        nxt: List[Tuple[int, int, Tuple[int, ...]]] = []
        for c, z, ps in sorted(frontier + add, key=lambda x: (x[0], -x[1])):
            if z > best:
                nxt.append((c, z, ps))
                best = z
                if best >= threshold:
                    break
        frontier = nxt
    if not frontier or frontier[-1][1] < threshold:
        raise ValueError(f"Insufficient candidate primes to reach product threshold {threshold}")
    return frontier[-1][2]


def hw_scale(p: int, speed: int, cliff_p: int = 768) -> int:
    """Exact integer cost multiplier for `nw12 -> nw14` GPU width cliff at `p > cliff_p`.

    `p <= cliff_p` gets weight `speed` (e.g. 73); `p > cliff_p` gets weight `100`,
    so `nw14` primes are `100 / speed` (~1.37x) more expensive per node.
    """
    return speed if p <= cliff_p else 100


@dataclass
class PortfolioResult:
    label: str
    k: int
    D: int
    bound: Fraction
    fixed_primes: List[int]
    window_primes: List[int]
    prefix_picked: List[int]
    speed: int
    picked: List[int]
    dropped: List[int]
    added: List[int]
    full_primes: List[int]
    log_prefix: float
    log_picked: float
    pct_saved_mean: float
    pct_saved_seeds: Tuple[float, float]
    seed_agree: Tuple[bool, bool]
    adj_nodes_e15: float
    cert_ok: bool
    semiprime_witness: List[int] = field(default_factory=list)


@lru_cache(maxsize=None)
def _min_prod_vertex_cover(edges: Tuple[Tuple[int, int], ...]) -> Tuple[int, ...]:
    """Exact minimum-product vertex cover over simple prime-disjunction edges `(p, q)`."""
    if not edges:
        return ()
    u, v = edges[0]

    def take(x: int) -> Tuple[int, ...]:
        rest = tuple(e for e in edges if x not in e)
        return tuple(sorted((x,) + _min_prod_vertex_cover(rest)))

    c_u = take(u)
    c_v = take(v)
    return min((c_u, c_v), key=lambda s: (math.prod(s), s))


def guaranteed_semiprime_credit(
    D: int,
    fixed_primes: Sequence[int],
    edges: Sequence[Tuple[int, int]],
    window_primes: Sequence[int] = (),
) -> Tuple[int, ...]:
    """Worst-case (minimum-product) set of additional primes guaranteed by semiprime disjunctions.

    Each edge `(p, q)` asserts `p | speedProd v ∨ q | speedProd v` for distinct primes
    `p, q` coprime to `D`. Edges already covered by `fixed_primes` contribute no extra
    credit. Rejects any disjunction whose endpoint overlaps `window_primes`.
    """
    fixed_set = set(fixed_primes)
    window_set = set(window_primes)
    uncovered: List[Tuple[int, int]] = []
    for a, b in edges:
        if a == b:
            raise ValueError(f"Semiprime disjunction endpoints must be distinct: ({a}, {b})")
        if not (is_prime(a) and is_prime(b)):
            raise ValueError(f"Semiprime disjunction endpoints must be prime: ({a}, {b})")
        if math.gcd(a, D) != 1 or math.gcd(b, D) != 1:
            raise ValueError(f"Semiprime disjunction endpoints must be coprime to D={D}: ({a}, {b})")
        if a in window_set or b in window_set:
            raise ValueError(
                f"Semiprime disjunction endpoint in ({a}, {b}) overlaps selectable tail window"
            )
        if a not in fixed_set and b not in fixed_set:
            uncovered.append((min(a, b), max(a, b)))
    unique_edges = tuple(sorted(set(uncovered)))
    return _min_prod_vertex_cover(unique_edges)


def optimize_window(
    label: str,
    k: int,
    D: int,
    bound: Fraction,
    fixed_primes: Sequence[int],
    window_primes: Sequence[int],
    knuth: Dict[int, Tuple[float, float]],
    speed: int = 73,
    cliff_p: int = 768,
    semiprime_edges: Sequence[Tuple[int, int]] = (),
) -> PortfolioResult:
    """Optimize prime selection inside `window_primes` given `fixed_primes` and exact `bound`."""
    n_min, _, _, _, _ = cert_params(bound)
    fixed_sorted = sorted(set(fixed_primes))
    win = sorted(p for p in window_primes if p not in fixed_sorted)
    semi_witness = guaranteed_semiprime_credit(D, fixed_sorted, semiprime_edges, win)
    extra_mult = math.prod(semi_witness) if semi_witness else 1
    fixed_prod = D * math.prod(fixed_sorted) * extra_mult
    target = (n_min + fixed_prod - 1) // fixed_prod

    if target <= 1:
        prefix: List[int] = []
    else:
        prefix = []
        acc = 1
        for p in win:
            prefix.append(p)
            acc *= p
            if acc >= target:
                break
        if acc < target:
            raise ValueError(f"[{label}] Window {win[0]}..{win[-1]} cannot reach bound {bound}")

    # Integer-scaled per-seed and combined costs
    s0 = {p: int(round(knuth[p][0])) * hw_scale(p, speed, cliff_p) for p in win}
    s1 = {p: int(round(knuth[p][1])) * hw_scale(p, speed, cliff_p) for p in win}
    comb = {p: s0[p] + s1[p] for p in win}

    picked = list(choose_exact(comb, target))
    p0 = list(choose_exact(s0, target))
    p1 = list(choose_exact(s1, target))

    assert fixed_prod * math.prod(picked) >= n_min

    def wsum(ps: Sequence[int], w: Dict[int, int]) -> int:
        return sum(w[p] for p in ps)

    c_pre = wsum(prefix, comb)
    c_pick = wsum(picked, comb)
    pct_mean = 100.0 * (1.0 - c_pick / c_pre) if c_pre > 0 else 0.0
    pct_s0 = 100.0 * (1.0 - wsum(picked, s0) / wsum(prefix, s0)) if wsum(prefix, s0) > 0 else 0.0
    pct_s1 = 100.0 * (1.0 - wsum(picked, s1) / wsum(prefix, s1)) if wsum(prefix, s1) > 0 else 0.0

    # Combine pairwise-disjoint fixed_primes + picked + worst-case semiprime witness
    full_primes = sorted(set(fixed_sorted) | set(picked) | set(semi_witness))
    cert_ok = verify_check_prime_cert(D, bound, full_primes)

    adj_nodes_e15 = c_pick / (2.0 * speed * 1e15)

    return PortfolioResult(
        label=label,
        k=k,
        D=D,
        bound=bound,
        fixed_primes=fixed_sorted,
        window_primes=win,
        prefix_picked=prefix,
        speed=speed,
        picked=picked,
        dropped=sorted(set(prefix) - set(picked)),
        added=sorted(set(picked) - set(prefix)),
        full_primes=full_primes,
        log_prefix=math.log(fixed_prod * math.prod(prefix)),
        log_picked=math.log(fixed_prod * math.prod(picked)),
        pct_saved_mean=pct_mean,
        pct_saved_seeds=(pct_s0, pct_s1),
        seed_agree=(p0 == picked, p1 == picked),
        adj_nodes_e15=adj_nodes_e15,
        cert_ok=cert_ok,
        semiprime_witness=list(semi_witness),
    )


def analyze_k18_completions(
    knuth18: Dict[int, Tuple[float, float]],
    fleet_cal: Dict[int, Tuple[int, int, float, int]],
) -> List[Dict[str, object]]:
    """Exact 2-prime and 3-prime completion analysis for k = 18 at B = 466.50 and 465.00."""
    D = 12252240
    used = (
        [29, 31, 53, 67, 71, 179, 197, 211, 227, 233, 251]
        + primes_between(257, 607)
        + [641, 643, 647, 661, 677, 683]
    )
    assert len(used) == 74
    candidates = [p for p in primes_between(613, 719) if p not in used]

    # Calibrate wall_s / Knuth_node from completed k18_fs_finish primes {641, 643, 647, 661, 683}
    cal_primes = [641, 643, 647, 661, 683]
    ratios = []
    for p in cal_primes:
        if p in fleet_cal and p in knuth18 and fleet_cal[p][0] == fleet_cal[p][1]:
            k_mean = 0.5 * (knuth18[p][0] + knuth18[p][1])
            ratios.append(fleet_cal[p][2] / k_mean)
    sec_per_knode = sum(ratios) / len(ratios) if ratios else 1.65e-10

    out = []
    for bound_str in ("466.50", "465.00"):
        B = Fraction(bound_str)
        n_min, _, _, _, _ = cert_params(B)
        for pp_credit in ([23], []):
            base_primes = sorted(pp_credit + used)
            base_prod = D * math.prod(base_primes)
            need = (n_min + base_prod - 1) // base_prod
            for r in (1, 2, 3):
                passing = [comb for comb in itertools.combinations(candidates, r) if math.prod(comb) >= need]
                if not passing:
                    continue
                scored = []
                for comb in passing:
                    s0 = sum(knuth18[p][0] for p in comb)
                    s1 = sum(knuth18[p][1] for p in comb)
                    k_mean = 0.5 * (s0 + s1)
                    est_1gpu_h = (k_mean * sec_per_knode) / 3600.0
                    full = sorted(base_primes + list(comb))
                    assert verify_check_prime_cert(D, B, full)
                    scored.append(
                        {
                            "primes": list(comb),
                            "prod": math.prod(comb),
                            "log_total": math.log(base_prod * math.prod(comb)),
                            "knuth_mean": k_mean,
                            "knuth_s79": s0,
                            "knuth_s373": s1,
                            "est_1gpu_h": est_1gpu_h,
                            "full_primes": full,
                        }
                    )
                scored.sort(key=lambda x: x["knuth_mean"])
                lowest_end = min(scored, key=lambda x: (max(x["primes"]), x["prod"]))
                out.append(
                    {
                        "bound": bound_str,
                        "pp_credit": pp_credit,
                        "need_prod": need,
                        "r": r,
                        "num_passing": len(scored),
                        "sec_per_knode": sec_per_knode,
                        "cheapest_top5": scored[:5],
                        "lowest_endpoint": lowest_end,
                        "by_pair": {tuple(x["primes"]): x for x in scored},
                    }
                )
                break
    return out


def emit_lean_snippet(checks: Sequence[Tuple[str, int, Fraction, Sequence[int], bool]]) -> str:
    """Emit a self-contained Lean 4 verification file using `LinearMetricW.checkPrimeCert`."""
    lines = [
        "import LonelyRunner.Sieve.LinearMetricW",
        "open LonelyRunner.LinearMetricW",
        "",
        "namespace TailPortfolioVerify",
        "",
    ]
    for name, D, B, ps, expected in checks:
        _, m, k_cert, c, d = cert_params(B)
        b_lean = f"({B.numerator}/{B.denominator})" if B.denominator != 1 else str(B.numerator)
        ps_str = ", ".join(str(p) for p in sorted(ps))
        exp_str = "true" if expected else "false"
        lines.append(f"def {name} : List ℕ := [{ps_str}]")
        lines.append(
            f"example : checkPrimeCert {D} {b_lean} {name} {m} {k_cert} {c} {d} ({D} * {name}.prod) = {exp_str} := by native_decide"
        )
        lines.append("")
    lines.append("end TailPortfolioVerify")
    return "\n".join(lines) + "\n"


def parse_int_list(s: str) -> List[int]:
    if not s or not s.strip():
        return []
    return [int(x.strip()) for x in s.split(",") if x.strip()]


def parse_semiprimes(s: str) -> List[Tuple[int, int]]:
    """Parse `p*q` or `p:q` semiprime disjunction credits into edge list `[(min(p,q), max(p,q)), ...]`."""
    if not s or not s.strip():
        return []
    out: List[Tuple[int, int]] = []
    for item in s.split(","):
        item = item.strip()
        if not item:
            continue
        sep = "*" if "*" in item else ":"
        if sep not in item:
            raise ValueError(f"Expected p*q or p:q semiprime specification, got {item!r}")
        a, b = [int(v.strip()) for v in item.split(sep, 1)]
        if a == b or not (is_prime(a) and is_prime(b)):
            raise ValueError(f"Semiprime disjunction must have distinct prime endpoints, got {item!r}")
        out.append((min(a, b), max(a, b)))
    return out


def run_suite(args: argparse.Namespace) -> None:
    tail_csv = Path(args.tail_csv)
    fleet_db = Path(args.fleet_db)
    speeds = parse_int_list(args.sweep)
    lean_checks: List[Tuple[str, int, Fraction, Sequence[int], bool]] = []

    # --- k = 18 ---
    knuth18 = load_knuth_costs(18, tail_csv)
    fleet18 = load_k18_fleet_calibration(fleet_db)
    k18_res = analyze_k18_completions(knuth18, fleet18)
    print("=== k = 18 (D = 12252240, 74 completed primes in main/hyb/finish) ===")
    for item in k18_res:
        print(
            f"B={item['bound']} pp={item['pp_credit']} need_prod={item['need_prod']} "
            f"r={item['r']} passing={item['num_passing']}"
        )
        low = item["lowest_endpoint"]
        print(
            f"  lowest-endpoint: {low['primes']} log={low['log_total']:.6f} "
            f"knuth={low['knuth_mean']:.4e} est_1gpu_h={low['est_1gpu_h']:.2f}h"
        )
        for rank, cand in enumerate(item["cheapest_top5"], 1):
            print(
                f"  #{rank} cheapest: {cand['primes']} prod={cand['prod']} log={cand['log_total']:.6f} "
                f"knuth={cand['knuth_mean']:.4e} (s79={cand['knuth_s79']:.4e}, s373={cand['knuth_s373']:.4e}) "
                f"est_1gpu_h={cand['est_1gpu_h']:.2f}h"
            )
        if item["bound"] == "466.50" and item["pp_credit"] == [23]:
            for tag, pair in [("k18_4665_619_701", (619, 701)), ("k18_4665_617_701", (617, 701)), ("k18_4665_653_659", (653, 659))]:
                lean_checks.append((tag, 12252240, Fraction("466.50"), item["by_pair"][pair]["full_primes"], True))
            # Boundary negative check: (617, 619) fails 466.50
            base23 = sorted([23, 29, 31, 53, 67, 71, 179, 197, 211, 227, 233, 251] + primes_between(257, 607) + [641, 643, 647, 661, 677, 683])
            lean_checks.append(("k18_4665_617_619_fail", 12252240, Fraction("466.50"), sorted(base23 + [617, 619]), False))
        if item["bound"] == "465.00" and item["pp_credit"] == [23]:
            lean_checks.append(("k18_4650_617_619", 12252240, Fraction("465.00"), item["by_pair"][(617, 619)]["full_primes"], True))
            lean_checks.append(("k18_4650_no23_fail", 12252240, Fraction("465.00"), sorted(item["by_pair"][(617, 619)]["full_primes"][1:]), False))

    # --- k = 19 ---
    print("\n=== k = 19 (D = 232792560, cherries={31,37,53,71,73}, floor 127 \\ {139,229,233}) ===")
    knuth19 = load_knuth_costs(19, tail_csv)
    fixed19_base = [31, 37, 53, 71, 73] + [p for p in primes_between(127, 576) if p not in (139, 229, 233)]
    win19 = primes_between(577, 709)
    for b_str in ("542.00", "540.50"):
        for pp in ([], [23]):
            lbl = f"k19_B{b_str.replace('.', '')}_{'p23' if pp else 'no23'}"
            r = optimize_window(lbl, 19, 232792560, Fraction(b_str), pp + fixed19_base, win19, knuth19, speed=73)
            print(
                f"B={b_str} pp={pp} prefix_end={r.prefix_picked[-1]} log_pre={r.log_prefix:.5f} | "
                f"drop={r.dropped} add={r.added} log={r.log_picked:.5f} "
                f"saved={r.pct_saved_mean:.2f}% (s79={r.pct_saved_seeds[0]:.2f}%, s373={r.pct_saved_seeds[1]:.2f}%) "
                f"agree={list(r.seed_agree)} cert={r.cert_ok}"
            )
            lean_checks.append((lbl, 232792560, Fraction(b_str), r.full_primes, True))

    # --- k = 20 ---
    print("\n=== k = 20 (D = 232792560, cherries={29,37,59,73,79}, nw12->nw14 cliff at p > 768) ===")
    knuth20 = load_knuth_costs(20, tail_csv)
    win20 = primes_between(641, 859)
    k20_scenarios = [
        ("626.20", 127, [], ()),
        ("626.20", 127, [31], ()),
        ("626.20", 127, [23], ()),
        ("626.20", 127, [23, 31], ()),
        ("625.60", 127, [], ()),
        ("625.60", 127, [31], ()),
        ("625.60", 127, [23], ()),
        ("625.60", 127, [23, 31], ()),
        ("626.20", 179, [], ()),
        ("626.20", 179, [31], ()),
        ("626.20", 179, [23], ()),
        ("626.20", 211, [], ()),
        ("626.20", 211, [31], ()),
        ("626.20", 211, [23], ()),
    ]
    for b_str, fl, extra, skip in k20_scenarios:
        fixed20 = sorted([29, 37, 59, 73, 79] + extra + [p for p in primes_between(fl, 640) if p not in skip])
        for spd in speeds:
            lbl = f"k20_B{b_str.replace('.', '')}_f{fl}_e{'_'.join(map(str, extra)) or '0'}_s{spd}"
            r = optimize_window(lbl, 20, 232792560, Fraction(b_str), fixed20, win20, knuth20, speed=spd)
            if spd == speeds[0]:
                print(f"B={b_str} floor={fl} extra={extra} prefix_end={r.prefix_picked[-1]} log_pre={r.log_prefix:.5f}")
            print(
                f"  spd={spd}% drop={r.dropped} add={r.added} log={r.log_picked:.5f} "
                f"saved={r.pct_saved_mean:.2f}% ({r.pct_saved_seeds[0]:.2f}%, {r.pct_saved_seeds[1]:.2f}%) "
                f"agree={list(r.seed_agree)} adj={r.adj_nodes_e15:.3f}e15 cert={r.cert_ok}"
            )
            if spd == 73:
                lean_checks.append((f"k20_B{b_str.replace('.', '')}_f{fl}_e{'_'.join(map(str, extra)) or '0'}", 232792560, Fraction(b_str), r.full_primes, True))

    # --- k = 21 ---
    print("\n=== k = 21 (D = 232792560, cherries={31,37,41}, floor 127, all nw14 in 773..887) ===")
    knuth21 = load_knuth_costs(21, tail_csv)
    fixed21_base = [31, 37, 41] + primes_between(127, 772)
    win21 = primes_between(773, 887)
    k21_scenarios = [
        ("no_pp", [], ()),
        ("pp529_23", [23], ()),
        ("pp841_29", [29], ()),
        ("pp529_841", [23, 29], ()),
        ("semi_667", [], ((23, 29),)),  # 23*29 = 667 disjunction credit -> worst-case vertex cover (23,)
    ]
    for tag, extra, semi in k21_scenarios:
        r = optimize_window(f"k21_{tag}", 21, 232792560, Fraction("725.00"), extra + fixed21_base, win21, knuth21, speed=73, semiprime_edges=semi)
        print(
            f"B=725.00 {tag:10s} prefix_end={r.prefix_picked[-1]} log_pre={r.log_prefix:.5f} | "
            f"drop={r.dropped} add={r.added} log={r.log_picked:.5f} "
            f"saved={r.pct_saved_mean:.2f}% (s79={r.pct_saved_seeds[0]:.2f}%, s373={r.pct_saved_seeds[1]:.2f}%) "
            f"agree={list(r.seed_agree)} cert={r.cert_ok}"
        )
        if tag != "semi_667":
            lean_checks.append((f"k21_{tag}", 232792560, Fraction("725.00"), r.full_primes, True))

    if args.emit_lean_file:
        out_path = Path(args.emit_lean_file)
        out_path.write_text(emit_lean_snippet(lean_checks))
        print(f"\nWrote {len(lean_checks)} Lean checkPrimeCert checks to {out_path}")


def run_single(args: argparse.Namespace) -> None:
    cfg = DEFAULTS[args.k]
    D = args.D if args.D is not None else cfg["D"]
    B = Fraction(args.bound if args.bound is not None else cfg["bound"])
    cherries = parse_int_list(args.cherries) if args.cherries is not None else list(cfg["cherries"])
    pp_credits = parse_int_list(args.pp_credits)
    semi_edges = parse_semiprimes(args.semiprime_credits)
    floor_p = args.floor if args.floor is not None else cfg["floor"]
    exclude = set(parse_int_list(args.exclude) if args.exclude is not None else cfg["exclude"])
    pinned = parse_int_list(args.pinned)

    if args.window:
        w_lo, w_hi = [int(x) for x in args.window.split(":", 1)]
    else:
        w_lo, w_hi = cfg["window"]

    knuth = load_knuth_costs(args.k, Path(args.tail_csv))
    fixed = sorted(
        set(cherries)
        | set(pp_credits)
        | set(pinned)
        | {p for p in primes_between(floor_p, w_lo - 1) if p not in exclude}
    )
    window = [p for p in primes_between(w_lo, w_hi) if p not in exclude and p not in fixed]
    missing = [p for p in window if p not in knuth]
    if missing:
        raise SystemExit(f"Missing Knuth estimates for k={args.k} primes: {missing}")

    speeds = parse_int_list(args.sweep)
    results = []
    for spd in speeds:
        r = optimize_window(
            label=f"k{args.k}_s{spd}",
            k=args.k,
            D=D,
            bound=B,
            fixed_primes=fixed,
            window_primes=window,
            knuth=knuth,
            speed=spd,
            cliff_p=args.cliff_p,
            semiprime_edges=semi_edges,
        )
        results.append(r)

    if args.json:
        print(json.dumps([r.__dict__ for r in results], default=str, indent=2))
        return

    r0 = results[0]
    print(
        f"k={args.k} D={D} B={B} floor={floor_p} cherries={cherries} pp={pp_credits} "
        f"semi_edges={semi_edges} semi_witness={r0.semiprime_witness} "
        f"prefix_end={r0.prefix_picked[-1]} log_pre={r0.log_prefix:.5f}"
    )
    for r in results:
        print(
            f"  nw14_speed={r.speed}% drop={r.dropped} add={r.added} log={r.log_picked:.5f} "
            f"saved={r.pct_saved_mean:.2f}% (s79={r.pct_saved_seeds[0]:.2f}%, s373={r.pct_saved_seeds[1]:.2f}%) "
            f"agree={list(r.seed_agree)} adj={r.adj_nodes_e15:.3f}e15 cert_ok={r.cert_ok}"
        )
    if args.emit_lean:
        print("\n" + emit_lean_snippet([(f"k{args.k}_opt", D, B, r0.full_primes, True)]))


def run_self_test(tail_csv: Path = DEFAULT_TAIL_CSV) -> None:
    """Self-test exact semiprime vertex cover against 2,048 brute-force graphs and Round 3 counterexamples."""
    D = 232792560

    # 1. Exhaustive 5-vertex brute-force verification (1,024 simple graphs x 2 fixed sets = 2,048 cases)
    verts = (23, 29, 31, 37, 41)
    pairs = list(itertools.combinations(verts, 2))
    subsets = [set(s) for r in range(len(verts) + 1) for s in itertools.combinations(verts, r)]
    checked = 0
    for mask in range(1 << len(pairs)):
        es = [e for j, e in enumerate(pairs) if (mask >> j) & 1]
        for fixed in ([], [31]):
            added = guaranteed_semiprime_credit(D, fixed, es)
            covered_set = set(fixed) | set(added)
            assert all(set(e) & covered_set for e in es), f"Uncovered edge for {es}, fixed={fixed}"
            assert set(added).isdisjoint(fixed), f"Duplicate fixed prime in {added}"
            brute = min(
                math.prod(t - set(fixed))
                for t in subsets
                if all(set(e) & (set(fixed) | t) for e in es)
            )
            assert math.prod(added) == brute, f"Mismatch on {es}, fixed={fixed}: {added} vs {brute}"
            checked += 1
    assert checked == 2048
    print(f"[PASS] Verified all {checked} 5-vertex semiprime disjunction graphs against brute force.")

    # 2. Verify parser and tail-window overlap rejection
    assert parse_semiprimes("29*23, 43:29") == [(23, 29), (29, 43)]
    try:
        guaranteed_semiprime_credit(D, [], [(23, 773)], window_primes=[773, 787])
        raise AssertionError("Expected ValueError on tail-window overlap")
    except ValueError:
        pass
    print("[PASS] Verified edge-preserving parse_semiprimes and tail-window overlap rejection.")

    # 3. Reproduce all 3 Round 3 overcredit counterexamples and verify fixed planner rejects them
    knuth20 = load_knuth_costs(20, tail_csv)
    knuth21 = load_knuth_costs(21, tail_csv)
    fixed21_base = [31, 37, 41] + primes_between(127, 772)
    win21 = primes_between(773, 887)
    fixed20_with31 = [29, 31, 37, 59, 73, 79] + primes_between(127, 640)
    win20 = primes_between(641, 859)

    def naive_overcredit_pick(
        bound: Fraction,
        fixed: Sequence[int],
        win: Sequence[int],
        knuth: Dict[int, Tuple[float, float]],
        edges: Sequence[Tuple[int, int]],
    ) -> Tuple[List[int], float]:
        """Reproduce the old buggy planner that multiplied min(p,q) unconditionally."""
        n_min, _, _, _, _ = cert_params(bound)
        fixed_sorted = sorted(set(fixed))
        naive_mult = math.prod(min(a, b) for a, b in edges)
        naive_prod = D * math.prod(fixed_sorted) * naive_mult
        target = (n_min + naive_prod - 1) // naive_prod
        s0 = {p: int(round(knuth[p][0])) * hw_scale(p, 73) for p in win}
        s1 = {p: int(round(knuth[p][1])) * hw_scale(p, 73) for p in win}
        comb = {p: s0[p] + s1[p] for p in win}
        picked = list(choose_exact(comb, target))
        return picked, math.log(naive_prod * math.prod(picked))

    counterexamples = [
        (
            "k=21 B=720 edges=(23*29, 29*43)",
            21,
            Fraction("720"),
            fixed21_base,
            win21,
            knuth21,
            parse_semiprimes("23*29,29*43"),
            (29,),
        ),
        (
            "k=21 B=720 fixed 23 + edge 23*29",
            21,
            Fraction("720"),
            sorted(fixed21_base + [23]),
            win21,
            knuth21,
            parse_semiprimes("23*29"),
            (),
        ),
        (
            "k=20 B=624.75 fixed 31 + edge 23*31",
            20,
            Fraction("624.75"),
            fixed20_with31,
            win20,
            knuth20,
            parse_semiprimes("23*31"),
            (),
        ),
    ]

    for name, k, B, fixed, win, knuth, edges, exp_witness in counterexamples:
        naive_picked, naive_log = naive_overcredit_pick(B, fixed, win, knuth, edges)
        witness = guaranteed_semiprime_credit(D, fixed, edges, win)
        assert witness == exp_witness, f"{name}: expected witness {exp_witness}, got {witness}"
        naive_actual = sorted(set(fixed) | set(witness) | set(naive_picked))
        naive_actual_log = math.log(D * math.prod(naive_actual))
        assert not verify_check_prime_cert(D, B, naive_actual), (
            f"{name}: expected naive overcredited pick to FAIL exact checkPrimeCert on branch {witness}"
        )

        res = optimize_window(
            label=f"selftest_{k}",
            k=k,
            D=D,
            bound=B,
            fixed_primes=fixed,
            window_primes=win,
            knuth=knuth,
            speed=73,
            semiprime_edges=edges,
        )
        assert res.semiprime_witness == list(exp_witness)
        assert res.cert_ok and verify_check_prime_cert(D, B, res.full_primes), (
            f"{name}: fixed planner result failed exact checkPrimeCert"
        )
        assert set(res.picked) != set(naive_picked), (
            f"{name}: fixed planner unexpectedly matched overcredited pick"
        )
        print(
            f"[PASS] {name}: naive reported {naive_log:.6f} -> actual {naive_actual_log:.6f} (REJECTED); "
            f"fixed witness={list(witness)} log={res.log_picked:.6f} cert_ok={res.cert_ok}"
        )


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--k", type=int, choices=(18, 19, 20, 21), default=20, help="Lonely Runner dimension k")
    ap.add_argument("--bound", type=str, default=None, help="Target rational log bound B (e.g. 626.20)")
    ap.add_argument("--D", type=int, default=None, help="Base modulus D")
    ap.add_argument("--floor", type=int, default=None, help="Hybrid GPU prime floor (e.g. 127, 179, 211)")
    ap.add_argument("--cherries", type=str, default=None, help="Comma-separated closed cherry primes")
    ap.add_argument("--pp-credits", type=str, default="", help="Comma-separated clean Q-only PP prime credits (e.g. 23,29)")
    ap.add_argument("--semiprime-credits", type=str, default="", help="Comma-separated p*q semiprime disjunction credits (exact min-product vertex cover)")
    ap.add_argument("--pinned", type=str, default="", help="Comma-separated already-completed pinned primes")
    ap.add_argument("--exclude", type=str, default=None, help="Comma-separated excluded primes")
    ap.add_argument("--window", type=str, default=None, help="Tail optimization window LO:HI")
    ap.add_argument("--cliff-p", type=int, default=768, help="GPU nw12->nw14 width cliff prime threshold")
    ap.add_argument("--sweep", type=str, default="73,72,77", help="Comma-separated nw14 relative throughput %% values")
    ap.add_argument("--tail-csv", type=str, default=str(DEFAULT_TAIL_CSV), help="Path to tail.csv")
    ap.add_argument("--fleet-db", type=str, default=str(DEFAULT_FLEET_DB), help="Path to read-only fleet.db")
    ap.add_argument("--emit-lean", action="store_true", help="Print Lean checkPrimeCert snippet")
    ap.add_argument("--emit-lean-file", type=str, default=None, help="Write suite Lean checks to a file")
    ap.add_argument("--suite", action="store_true", help="Run full k=18..21 decision suite")
    ap.add_argument("--self-test", action="store_true", help="Run exhaustive semiprime vertex-cover & Round 3 counterexample self-tests")
    ap.add_argument("--json", action="store_true", help="Output JSON (single mode)")
    args = ap.parse_args()

    if args.self_test:
        run_self_test(Path(args.tail_csv))
    elif args.suite:
        run_suite(args)
    else:
        run_single(args)


if __name__ == "__main__":
    main()
