#!/usr/bin/env python3
"""Emit ExtAssembly k=11 fragment and ExtAssemblyHigh.lean for k=12..19."""
from __future__ import annotations

import json
from math import gcd, lcm

WORD = {
    10: "ten",
    11: "eleven",
    12: "twelve",
    13: "thirteen",
    14: "fourteen",
    15: "fifteen",
    16: "sixteen",
    17: "seventeen",
    18: "eighteen",
}

PRIMES_TEN_FAST = [
    19, 31, 43, 53, 97, 103, 107, 109, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
    229, 233, 239, 241, 251,
]

BOUND_THM = {
    10: "ellipsoid_speed_product_bound_ten",
    11: "ellipsoid_speed_product_bound_eleven",
    12: "ellipsoid_speed_product_bound_twelve",
    13: "ellipsoid_speed_product_bound_thirteen",
    14: "ellipsoid_speed_product_bound_fourteen",
    15: "ellipsoid_speed_product_bound_fifteen",
    16: "ellipsoid_speed_product_bound_sixteen",
    17: "ellipsoid_speed_product_bound_seventeen",
    18: "ellipsoid_speed_product_bound_eighteen",
}


def wrap_mul(xs: list[int], first: int, indent: str = "  ") -> str:
    parts = [str(first)] + [str(p) for p in xs]
    lines = []
    acc = indent
    for i, p in enumerate(parts):
        piece = p if i == 0 else " * " + p
        if len(acc) + len(piece) > 86 and i > 0:
            lines.append(acc + " *")
            acc = indent + "  " + p
        else:
            acc += piece
    lines.append(acc)
    return "\n".join(lines)


def wrap_list(xs: list[int], indent: str = "  ") -> str:
    lines = []
    acc = indent + "["
    for i, p in enumerate(xs):
        piece = str(p) + ("]" if i == len(xs) - 1 else ", ")
        if len(acc) + len(piece) > 88 and acc != indent + "[":
            lines.append(acc)
            acc = indent + "  " + piece
        else:
            acc += piece
    lines.append(acc)
    return "\n".join(lines)


def block(n: int, H0: int, ps: list[int], base: int, name: str, role: str, bound_src: str) -> str:
    w = WORD[n]
    k = n + 1
    fast = name.endswith("Fast")
    thresh_name = f"flag_ellipsoid_threshold_{w}" + ("_fast" if fast else "")
    pos_name = f"posInt_{w}_of_primeDivs" + ("_fast" if fast else "")
    lcm_name = f"extSieveLcm_{name}"
    mod_name = f"modulus{w[0].upper() + w[1:]}" + ("Fast" if fast else "")
    mul = wrap_mul(ps, base, "  ")
    lst = wrap_list(ps, "  ")
    comment = role
    return f'''/-! ### Certified `k = {k}` (`n = {n}`, `H₀ = {H0}`) {comment} -/

/-- {comment} -/
def {name} : List ℕ :=
{lst}

/-- Exact modulus `baseLcm {n} * ∏ {name}`. -/
def {mod_name} : ℕ :=
{mul}

theorem {lcm_name} :
    extSieveLcm {n} {name} = {mod_name} := by
  unfold extSieveLcm {name} {mod_name}
  rw [baseLcm_{w}]
  native_decide

set_option maxHeartbeats 4000000 in
/-- Threshold certificate for `k = {k}` (`n = {n}` moving, `H₀ = {H0}`). -/
theorem {thresh_name} :
    1 ≤ ((extSieveLcm {n} {name} : ℚ) ^ 2) * ((({H0} : ℚ) * flagK {n}) ^ {n}) := by
  rw [{lcm_name}]
  unfold {mod_name}
  native_decide

/-- Ready-to-use `k = {k}` (`n = {n}`) sharded assembler for `{name}`. -/
theorem {pos_name}
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ {name}, ∀ v : Fin {n} → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / (({n} : ℕ) + 1)) :=
  posInt_of_primeDivs (n := {n}) (H₀ := {H0}) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) {name} hdiv
    (fun hv_pos hprim hce => {bound_src} hprev hv_pos hprim hce)
    {thresh_name}
'''


def main() -> None:
    with open("/Users/negative/workspace/lonely-runner/scripts/h0_gen_meta.json") as f:
        meta = json.load(f)
    H0s = {int(k): v for k, v in meta["H0"].items()}
    lists = {int(k): v for k, v in meta["lists"].items()}
    base = {int(k): v for k, v in meta["baseLcm"].items()}

    ten = block(
        10, 416, PRIMES_TEN_FAST, 27720, "primesTenFast",
        "Rust-empty 32-prime orbit-CRT list for `k = 11` (`n = 10`, `H₀ = 416`)",
        BOUND_THM[10],
    )
    ten_path = "/Users/negative/workspace/lonely-runner/scripts/_fragment_ten_fast.lean"
    with open(ten_path, "w") as f:
        f.write(ten)
    print("wrote", ten_path)

    high_parts = []
    for n in range(11, 19):
        w = WORD[n]
        name = f"primes{w[0].upper() + w[1:]}"
        src = BOUND_THM[n]
        high_parts.append(
            block(
                n, H0s[n], lists[n], base[n], name,
                f"greedy `p > n+1` threshold list for `k = {n+1}` "
                f"(`n = {n}`, `H₀ = {H0s[n]}`); emptiness not yet certified",
                src,
            )
        )
    header = '''module

public import LonelyRunner.Sieve.ExtAssembly
public import LonelyRunner.Sieve.ProductBoundExtHigh
public meta import LonelyRunner.Sieve.ProductBound

@[expose] public section

/-!
# Thresholds & sharded assemblers for `k = 12..19`

Greedy `p > n+1` lists meeting `ln D ≥ log B` at the certified (or, for
`k ≥ 17`, one-below-numeric) ellipsoid + `C1` `H₀`. Emptiness of
`I_ext(n, ell, p)` is **not** proved here — these are the modulus lists the
verifier will shard, including through `k = 19` even if only `k = 16` or
`17` is run.

`k = 11` (`primesTenFast`) lives in `ExtAssembly`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace LonelyRunner

open scoped BigOperators

'''
    path = "/Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/ExtAssemblyHigh.lean"
    with open(path, "w") as f:
        f.write(header)
        f.write("\n".join(high_parts))
        f.write("\nend LonelyRunner\n")
    print("wrote", path, "bytes", 40 + sum(len(p) for p in high_parts))


if __name__ == "__main__":
    main()
