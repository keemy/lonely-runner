# Breakthrough #1 Results: Concrete-`Q` Interval Model & Unconditional `BadAllS₀` Affine Symmetry (`bt1-concrete-q0`)

## 1. Executive Summary

We formalized **Breakthrough #1** (`ideas/BREAKTHROUGH_RESEARCH_MATH.md` §C) in pure-kernel Lean 4 (`v4.37.0-rc1`, `module` + `public import` + `@[expose] public section`, **0 `sorry`**, **0 `native_decide`**, **0 warnings**, strictly `[propext, Classical.choice, Quot.sound]` on all **58** public theorems):

1. **Theorem 1A — Concrete-`Q` Interval Model (`interval_model_concrete_base`, `interval_model_concrete`):**
   Eliminates the asymptotic interval-width bottleneck $\beta - \alpha > 1/Q_0$ from `CompositeTightOrbit.interval_model`. For any concrete modulus $Q > 0$ (prime or composite, **zero** coprimality assumption $\gcd(Q, K+1)=1$), every breakpoint-free interval $(\alpha, \beta)$ containing a single grid point $\tau = (s + k d)/(d Q)$ yields an exact box-covering clause $(A_i + s \frac{K+1}{d} m_i) \bmod (K+1) \in \{0, K\}$. Verified via pure-$\mathbb{N}$ cross-multiplied checkers:
   - `checkConcreteBoxQBase` / `checkConcreteBoxQ`
   - `checkTightMaskTreeConcreteQBase` / `checkTightMaskTreeConcreteQ` (direct `TightMaskTree` checker)
   - `checkConcreteMaskTreeBase` / `checkConcreteMaskTree` (pure-$\mathbb{N}$ tree checker)
   - `checkIndexedBoxTrie` + `checkIndexedMaskTree` / `checkZero0IndexedMaskTree` (bit-packed single-word `Nat.land`/`Nat.xor` verifier backed by a deduplicated `Trie8 IndexedBoxEntry` table, cutting bulk 124-modulus `decide +kernel` time by nearly 2×).

2. **Exact Concrete-`Q` $(1 + Q a)$ Affine Symmetry (`witnessFreeLiftBase_concrete_affine`):**
   Uses the exact identity $(1 + Q a)(\text{base}_i + Q m_i) = \text{base}_i + Q((1 + Q a) m_i + a\,\text{base}_i)$ to preserve `WitnessFreeLiftBase K Q d base` with **zero loss of concrete-`Q` boxes**:
   - For $d = 4$ and $2 \mid Q$: exact $\times 4$ zero-0 normalization (`exists_zero0_concrete_d4_even`, `diagLift_of_checkZero0MaskTreeConcreteQ_d4_even`, `diagLift_of_checkZero0IndexedMaskTree_d4_even`).
   - For prime $d \mid K+1$ with $d \nmid Q$: exact 2-branch decomposition (`exists_concrete_branches_of_not_diagLiftBase`) — Branch A ($m_0(0)=0, m_0 \neq 0$, $\times(d-1)$ reduction) and Branch B ($Q m_0(0) + \text{base}_0 \equiv 0 \pmod d$ with first non-zero coordinate $y_r = 1$, $\times d(d-1)$ reduction) — wired into static `Trie8` pure-kernel RUP verification (`diagLift_of_concreteStaticRUP_branches`). This cuts `k = 20, d = 5` concrete-`Q` RUP proof sizes by **~3.6×**.

3. **Theorem 1B — Unconditional $\times d(d-1)$ Affine-Symmetry Bridge via `BadAllS₀` (`diagLift_of_badAllS0_norm`, `diagLift_of_badAllS0_staticRUP`):**
   Defines the $0$-inclusive hitting-interval predicate `HitsAllResidues Q d α β` ($\forall s' \in \mathbb{Z},\ \exists k \in \mathbb{Z},\ \alpha < (s' + k d)/(d Q) < \beta$) and `BadAllS0Base` / `BadAllS0`. Proves unconditional invariance under the full affine group $m \mapsto c m + a\,\text{base} \pmod d$ for all $c \in (\mathbb{Z}/d\mathbb{Z})^\times$ and $a \in \mathbb{Z}$ with **zero coprimality** ($\gcd(Q, d)$ arbitrary, including $d \mid Q$!) and **zero Case-2 split** (`badAllS0Base_diag_shift`, `badAllS0Base_unit_smul`, `exists_normalized_of_badAllS0Base`).

---

## 2. Owned Deliverables & File Map

| File | Role | Size |
|---|---|---|
| `LonelyRunner/Sieve/CompositeTightConcreteQ.lean` | Core formalization: §1 Theorem 1A, §2 `TightMaskTree`/`ConcreteMaskTree` checkers, §3 exact $(1+Qa)$ symmetry + §3b bit-packed `IndexedMaskTree`, §4 2-branch static `Trie8` RUP verifier, §5 Theorem 1B (`BadAllS₀`), §6 divisibility-lifting & composite-$K$ glue, §7 flagship concrete-$Q$ & `BadAllS₀` pure-kernel closures (`k=21 d=3 Q=328`, `k=21 d=3 Q=2200 BadAllS₀`, `k=21 d=7 e₆` concrete & `BadAllS₀`, `k=20 d=5 Q=1850 BadAllS₀`, `k=20 u19Base Q=307` & full `u19Base Q=743`) | ~1.05 MB |
| `LonelyRunner/Sieve/ConcreteQCertsK20.lean` | Bulk pure-kernel `k = 20` std certificates: `Q = 254` `TightMaskTree`, deduplicated `1,027`-entry `Trie8 IndexedBoxEntry` + all **124** `d = 4` `IndexedMaskTree` closures covering every prime $p \in [23, 743]$ (`100%` with $v_2(L) \le 3$), plus full `d = 5` 2-branch RUP closure at `Q = 696 = 24 · 29` (`hypTightH_19_696`, `hasLR_tightLift19_696`) | ~1.32 MB |
| `scripts/emit_concrete_q_certs.py` | Reproducible Python generator for the 124-prime schedule, greedy mask trees, deduplicated `IndexedBoxEntry` tries, and trimmed `cdcl_rup` 2-branch / `BadAllS₀` static `Trie8` RUP certificates (`--emit-flagships`, `--emit-k20-certs`, `--d5-moduli`, `--dump-json`) | ~59 KB |
| `ideas/RESULTS_bt1_concrete_q0.md` | This report | — |

---

## 3. Pure-Kernel Closed Moduli in Lean (`by decide +kernel`)

### 3.1 Flagship Threshold Drops vs. Asymptotic `Q₀`

| Orbit / Regime | Old Asymptotic `Q₀` | New Concrete `Q` | Drop Factor | Lean Theorem(s) | Proof Artifact |
|---|---:|---:|---:|---|---|
| `k = 20` std, `d = 4` | `1901` | **`254 = 2 · 127`** | **`7.48×`** | `diagLift_19_4_254` | `159`-node `TightMaskTree 19` (`checkZero0MaskTreeConcreteQ`) |
| `k = 20` std, `d = 4` (all primes $p \in [23, 743]$) | `1901` | **124 moduli** (`254 .. 743`) | up to **`7.48×`** | `diagLift_19_4_of_mem_concreteModuli` | `1,027` deduplicated `IndexedBoxEntry` + `124` `IndexedMaskTree`s (`24,560` nodes) |
| `k = 20` std, **FULL `HypTightH` + `HasLR`** (`d = 4, 5`) | `1901` (`L_old = 128` for $p=29$) | **`696 = 24 · 29`** ($v_2(24) = 3$) | **`2.73×`** ($5.33\times$ vs `3712`) | `diagLift_19_5_696`, `hypTightH_19_696`, `hasLR_tightLift19_696` | `d=4` indexed tree + `d=5` 2-branch RUP (`2,495 + 998 = 3,493` steps) |
| `k = 20` std, `d = 5` **non-coprime `BadAllS₀`** ($5 \mid Q$) | `1901` (required $5 \nmid Q$) | **`1850 = 2 · 5² · 37`** | `< 1901`, $5 \mid Q$ | `diagLift_19_5_1850_badAllS0` | Theorem 1B `diagLift_of_badAllS0_staticRUP` (`250` boxes, `2,255` RUP steps) |
| `k = 20` `u19Base`, `d = 4` | `2081` | **`307`** (prime) | **`6.78×`** | `diagLift_u19_4_307`, `hypTightH_u19_307_of_d5` | `319`-node `TightMaskTree 19` (`checkTightMaskTreeConcreteQBase`) |
| `k = 20` `u19Base`, **FULL `HypTightHBase` + `HasLR`** (`d = 4, 5`) | `2081` | **`743`** (prime) | **`2.80×`** | `diagLift_u19_4_743`, `diagLift_u19_5_743`, `hypTightH_u19_743`, `hasLR_u19Lift_743` | `209`-node `TightMaskTree 19` + `1,153 + 393 = 1,546` RUP steps |
| `k = 21` std, `d = 3` | `2311` | **`328 = 8 · 41`** | **`7.05×`** | `diagLift_20_3_328`, `hypTightH_20_328_of_d7` | `2,007`-node `TightMaskTree 20` (`checkTightMaskTreeConcreteQ`) |
| `k = 21` std, `d = 3` `BadAllS₀` | `2311` | **`2200 = 8 · 5² · 11`** | `< 2311` | `diagLift_20_3_2200_badAllS0` | Theorem 1B `diagLift_of_badAllS0_norm` (`491` normalized nodes) |
| `k = 21` std, `d = 7` `e₆` concrete & `BadAllS₀` bridges | `2311` (asymptotic $e_6$ obstruction) | **`250`** (concrete) & **`2200`** (`BadAllS₀`) | **`9.24×`** / `< 2311` | `diagLift_20_7_of_badAllS0_norm`, `diagLift_20_7_of_badAllS0_staticRUP`, `not_witnessFreeLift_20_7_250_e6`, `not_badAllS0_20_7_2200_e6` | Pure-kernel concrete & `S*_{2200}` box refutations of the asymptotic 1-sparse $e_6$ obstruction |

### 3.2 Divisibility-Lifting Glue Theorems

In §6 of `CompositeTightConcreteQ.lean`, we also proved the exact divisibility-lifting bridges:
- `isTightLift_of_dvd`, `hasLR_tightLift_of_dvd`, `isTightLiftBase_of_dvd`: if $Q_1 \mid Q_2$, any tight lift mod $Q_2$ is a tight lift mod $Q_1$, so closing a single small multiple $Q = L \cdot p$ immediately closes every multiple of $L \cdot p$.
- `hypTightH_19_of_d4_d5`, `hypTightH_u19_of_d4_d5`, `hypTightH_20_of_d3_d7`: prime-power factorization glue for $N = 20 = 2^2 \cdot 5$ and $N = 21 = 3 \cdot 7$ without any coprimality side condition on $Q$.

---

## 4. Updated `k = 20` Concrete-`Q` Floor & Top Prime Schedule ($p \in [23, 743]$)

Every single prime $p \in [23, 743]$ (**124 primes total**) closes **BOTH** $d = 4$ and $d = 5$ at a concrete modulus $Q = L \cdot p$ with **$v_2(L) \le 3$**, completely eliminating the old asymptotic $L \ge 16$ dyadic wall ($L_{\text{old}} \in \{16, 32, 64, 128\}$ at $Q_0 = 1901$):

- **Top consecutive block (`65/65` primes $p \in [337, 743]$):** EVERY prime closes BOTH $d = 4$ and $d = 5$ at **$L = 1$** ($Q = p$). (All 65/65 $d = 4$ trees are materialized and kernel-verified in `ConcreteQCertsK20.lean`; all 65/65 $d = 5$ 2-branch RUP proofs are verified UNSAT by `cdcl_rup` in `4.57s` total across `434,147` combined steps.)
- **Transition prime $p = 331$:** closes both $d = 4, 5$ at $L = 2$ ($Q = 662$; $d = 4$ verified in `ConcreteQCertsK20.lean`).
- **Floor primes (`58/58` primes $p \in [23, 317]$):** **100% achieve $v_2(L) \le 3$** (all 58/58 $d = 4$ trees kernel-verified in `ConcreteQCertsK20.lean`, and all 58/58 $d = 5$ verified UNSAT by `cdcl_sat`; full $d=4, 5$ `HasLR` closure materialized at the worst-case $L = 24$ floor prime $p = 29 \mapsto Q = 696$).

**Floor $L$-distribution (`58` primes $p \in [23, 317]$):**
- $L = 1$ ($v_2 = 0$): **4 primes** (`257, 269, 307, 317`)
- $L = 2$ ($v_2 = 1$): **30 primes** (`127, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 271, 277, 281, 283, 293, 311, 313`)
- $L = 4$ ($v_2 = 2$): **12 primes** (`73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 151`)
- $L = 8$ ($v_2 = 3$): **7 primes** (`37, 47, 53, 59, 61, 67, 71`)
- $L = 12 = 4 \cdot 3$ ($v_2 = 2$): **3 primes** (`31 → 372, 41 → 492, 43 → 516`)
- $L = 24 = 8 \cdot 3$ ($v_2 = 3$): **2 primes** (`23 → 552, 29 → 696`)

### Complete `k = 20` Floor Prime Table ($p \in [23, 317]$ + $p = 331$)

| $p$ | New $L$ | $v_2(L)$ | New $Q = L p$ | Old Dyadic $L_{\text{old}}$ ($Q_0=1901$) | $v_2(L_{\text{old}})$ | Old $Q_{\text{old}}$ | Doublings Saved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 23 | 24 | 3 | 552 | 128 | 7 | 2944 | **4** |
| 29 | 24 | 3 | **696** (full `HasLR`) | 128 | 7 | 3712 | **4** |
| 31 | 12 | 2 | 372 | 64 | 6 | 1984 | **4** |
| 37 | 8 | 3 | 296 | 64 | 6 | 2368 | **3** |
| 41 | 12 | 2 | 492 | 64 | 6 | 2624 | **4** |
| 43 | 12 | 2 | 516 | 64 | 6 | 2752 | **4** |
| 47 | 8 | 3 | 376 | 64 | 6 | 3008 | **3** |
| 53 | 8 | 3 | 424 | 64 | 6 | 3392 | **3** |
| 59 | 8 | 3 | 472 | 64 | 6 | 3776 | **3** |
| 61 | 8 | 3 | 488 | 32 | 5 | 1952 | **2** |
| 67 | 8 | 3 | 536 | 32 | 5 | 2144 | **2** |
| 71 | 8 | 3 | 568 | 32 | 5 | 2272 | **2** |
| 73 | 4 | 2 | 292 | 32 | 5 | 2336 | **3** |
| 79 | 4 | 2 | 316 | 32 | 5 | 2528 | **3** |
| 83 | 4 | 2 | 332 | 32 | 5 | 2656 | **3** |
| 89 | 4 | 2 | 356 | 32 | 5 | 2848 | **3** |
| 97 | 4 | 2 | 388 | 32 | 5 | 3104 | **3** |
| 101 | 4 | 2 | 404 | 32 | 5 | 3232 | **3** |
| 103 | 4 | 2 | 412 | 32 | 5 | 3296 | **3** |
| 107 | 4 | 2 | 428 | 32 | 5 | 3424 | **3** |
| 109 | 4 | 2 | 436 | 32 | 5 | 3488 | **3** |
| 113 | 4 | 2 | 452 | 32 | 5 | 3616 | **3** |
| 127 | 2 | 1 | **254** (min $Q$) | 16 | 4 | 2032 | **3** |
| 131 | 4 | 2 | 524 | 16 | 4 | 2096 | **2** |
| 137 | 2 | 1 | 274 | 16 | 4 | 2192 | **3** |
| 139 | 2 | 1 | 278 | 16 | 4 | 2224 | **3** |
| 149 | 2 | 1 | 298 | 16 | 4 | 2384 | **3** |
| 151 | 4 | 2 | 604 | 16 | 4 | 2416 | **2** |
| 157 | 2 | 1 | 314 | 16 | 4 | 2512 | **3** |
| 163 | 2 | 1 | 326 | 16 | 4 | 2608 | **3** |
| 167 | 2 | 1 | 334 | 16 | 4 | 2672 | **3** |
| 173 | 2 | 1 | 346 | 16 | 4 | 2768 | **3** |
| 179 | 2 | 1 | 358 | 16 | 4 | 2864 | **3** |
| 181 | 2 | 1 | 362 | 16 | 4 | 2896 | **3** |
| 191 | 2 | 1 | 382 | 16 | 4 | 3056 | **3** |
| 193 | 2 | 1 | 386 | 16 | 4 | 3088 | **3** |
| 197 | 2 | 1 | 394 | 16 | 4 | 3152 | **3** |
| 199 | 2 | 1 | 398 | 16 | 4 | 3184 | **3** |
| 211 | 2 | 1 | 422 | 16 | 4 | 3376 | **3** |
| 223 | 2 | 1 | 446 | 16 | 4 | 3568 | **3** |
| 227 | 2 | 1 | 454 | 16 | 4 | 3632 | **3** |
| 229 | 2 | 1 | 458 | 16 | 4 | 3664 | **3** |
| 233 | 2 | 1 | 466 | 16 | 4 | 3728 | **3** |
| 239 | 2 | 1 | 478 | 8 | 3 | 1912 | **2** |
| 241 | 2 | 1 | 482 | 8 | 3 | 1928 | **2** |
| 251 | 2 | 1 | 502 | 8 | 3 | 2008 | **2** |
| 257 | 1 | 0 | 257 | 8 | 3 | 2056 | **3** |
| 263 | 2 | 1 | 526 | 8 | 3 | 2104 | **2** |
| 269 | 1 | 0 | 269 | 8 | 3 | 2152 | **3** |
| 271 | 2 | 1 | 542 | 8 | 3 | 2168 | **2** |
| 277 | 2 | 1 | 554 | 8 | 3 | 2216 | **2** |
| 281 | 2 | 1 | 562 | 8 | 3 | 2248 | **2** |
| 283 | 2 | 1 | 566 | 8 | 3 | 2264 | **2** |
| 293 | 2 | 1 | 586 | 8 | 3 | 2344 | **2** |
| 307 | 1 | 0 | 307 | 8 | 3 | 2456 | **3** |
| 311 | 2 | 1 | 622 | 8 | 3 | 2488 | **2** |
| 313 | 2 | 1 | 626 | 8 | 3 | 2504 | **2** |
| 317 | 1 | 0 | 317 | 8 | 3 | 2536 | **3** |
| 331 | 2 | 1 | 662 | 8 | 3 | 2648 | **2** |

Plus all **65 consecutive primes** $p \in \{337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743\}$ at **$L = 1$** ($Q = p$, saving 2–3 dyadic doublings each over $Q_0 = 1901$).

---

## 5. Updated `k = 21` Concrete-`Q` & `BadAllS₀` Findings

- **`d = 3` concrete-$Q$ threshold:** drops **$7.05\times$** from $Q_0 = 2311$ to **$Q = 328 = 8 \cdot 41$**, materialized and kernel-verified as `diagLift_20_3_328` (`2,007`-node `TightMaskTree 20`), with `hypTightH_20_328_of_d7`.
- **`d = 3` `BadAllS₀` threshold:** closes unconditionally via Theorem 1B at $Q = 1800$ (`727` norm nodes), $Q = 2000$ (`499` norm nodes), and **$Q = 2200$** (`491` norm nodes, `< 2311`, materialized as `diagLift_20_3_2200_badAllS0`).
- **`d = 7` `e₆` asymptotic obstruction eliminated:**
  - Under the asymptotic interval model ($Q_0 = 2311$), the 1-sparse lift $m = e_6$ survives all wide boxes below $Q_0 = 2311$.
  - Under concrete-$Q$ (Theorem 1A), $e_6$ is killed already at **$Q = 250$** (0/114 1-sparse survivors; pure-kernel proof `not_witnessFreeLift_20_7_250_e6` via a single `ConcreteBox` `e6KillBox_20_7_250`).
  - Under `BadAllS₀` (Theorem 1B, full $\times 42$ affine symmetry), $e_6$ is killed at **$Q = 2200 < 2311$** (pure-kernel proof `not_badAllS0_20_7_2200_e6` via `e6KillBox_20_7_2200_badAllS0`), and `cdcl_sat` proves full `BadAllS₀` UNSAT at $Q = 2200$ (`3.88s`, `1,659` boxes) as well as $Q \in \{5000, 6000, 7000\}$ (while $Q = 2250, 2310$ are SAT due to non-monotonicity of concrete grid alignment).
  - Exact parametric pure-kernel bridges `diagLift_20_7_of_badAllS0_norm` and `diagLift_20_7_of_badAllS0_staticRUP` are formalized in `CompositeTightConcreteQ.lean`, ready to consume multi-chunk `d = 7` static `Trie8` RUP proofs at any concrete $Q$ (including $7 \mid Q$) without any Case-2 split.

---

## 6. Verification & Axiom Audit

### Build & Syntax Checks
- `lake build LonelyRunner.Sieve.CompositeTightConcreteQ`: **0 errors, 0 warnings** (`Build completed successfully (18316 jobs)`; `58.1s` unloaded / `90.6s` under concurrent swarm CPU load).
- `lake build LonelyRunner.Sieve.ConcreteQCertsK20`: **0 errors, 0 warnings** (`Build completed successfully (18318 jobs)`; `76.0s` — down from `133s` after introducing the bit-packed `IndexedMaskTree` + deduplicated `1,027`-entry `Trie8 IndexedBoxEntry`).
- `python3 -m py_compile scripts/emit_concrete_q_certs.py`: exit code `0`.

### Complete `#print axioms` Audit (`58/58` Public Theorems)
Every public theorem in `LonelyRunner.Sieve.CompositeTightConcreteQ` (`52` theorems) and `LonelyRunner.Sieve.ConcreteQCertsK20` (`6` theorems) was audited via `lake env lean` with `#print axioms`:
- **58 / 58 theorems** depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
- **0** occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `sorry`, `native_decide`, or custom `axiom`.
