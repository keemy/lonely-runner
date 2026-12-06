# Run Plan: `k = 20` (`n = 19`) and `k = 21` (`n = 20`)

Consolidated solver, floor-schedule, and analytic plan incorporating the validated round-29 ideas (`LR_DOM_MID`, smallest-level-first floor schedule, `LR_DUALINH`, in-process CDCL `LR_SAT_LIFT`, and composite tight-lift / prime-power analytic findings). All numbers below are backed by A/B benchmarks on Apple M5 Max (18 cores) and box-anchored Knuth estimates (`BENCH_stacked_k20_k21.md`).

---

## 1. Solver Configuration & Adopted Levers (`tools/solver`)

| Lever | Default | Status | Verified Effect & Constraints |
|---|---|---|---|
| `LR_DOM_MID=1` (`dom_dfs_prime_lift` on intermediate prime steps `c ∈ {5, 7}`) | **`1` (ON)** | **Adopted** | **`~215×`** on `k=20 p=211` `ℓ=140` sample `5:9` (`>30s` TIMEOUT / `~190s` → **`0.88s`**); `>50×` on shard `1716/3433` (`>20s` → `3.28s` EMPTY); `2.8–7.3×` on medium `n=9..11` full runs. **Never enable for `c = 3` (`LR_DOM3`)** — unsound, drops tight orbit `(1..8)` on `8 43 2,3`. Ignored in `generate_cert`. |
| `coord_rec` `--timeout-ms` polling fix | **Always on** | **Adopted** | Polls `stop`/`deadline` every `16,384` `lift_prunes` in `coord_rec` (previously hung `>180s` during intermediate lifts). `3000ms` cap now stops in `3000.1–3000.6ms`. |
| `LR_SAT_LIFT=1` (in-process Rust CDCL final `×c` lift) | **`1` (ON)** | **Adopted** | Hybrid `dom(2e5) → SAT(1e6) → dom` fallback (`LR_SAT_LIFT=2` forces direct SAT). Zero overhead on easy parents; **`54–536×`** on hard floor `h0` parents (`k20 p127 ℓ32 ×7`: `>15s` → **`199ms`**; `k20 p139 ℓ32 ×7` W=0: `>15s` → **`28ms`**; `k21 p211 ℓ32 ×7`: `>15s` → **`117ms`**; `k21 p167 ℓ8 ×7` hard UNSAT: `>15s` → **`770ms`** W=0 / **`966ms`** W=1). Byte-for-byte identical canonical survivors to `dom_dfs_prime_lift` (sound for both `N > 2c` and `N ≤ 2c`). Ignored in `generate_cert`. |
| `LR_DUALINH=10` (inherited LP dual + dual fixing `LR_DIFIX=1`) | **Opt-in** (`usize::MAX`) | **Adopted (opt-in)** | **`1.31–2.01×`** wall speedup (`4.9–6.6×` fewer nodes) on full primes `n=12..14` (`p=229..353`) with **100% identical `l1_covers` and sorted survivors**; grows with `p` to **`3.7–12.6×`** on `k=20/21` (`11.2×` / `46.2×` fewer nodes on `k20 p1031` sample `94:9`, exact `33,774` nodes). Kept opt-in because small primes (`k ≤ 12, p ≤ 160`) see `~0.88×` LP overhead and optimal `R` scales with `n` (`R=8` for `n=12..14`, `R=10` for `n=19..20`). Ignored in `generate_cert`. |
| `LR_DISG=K` (Lagrangian subgradient bound, `LR_DISGREM=8/9`) | **`0` (OFF)** | **Optional** | Sound (cuts `k20 p1031` sample `94:9` `33,774 → 1,109` nodes, `267ms → 141ms`), but only `0.98–1.24×` across heavy-tail prime averages. Keep optional. |

### Recommended `k = 20 / 21` CPU search invocation
```bash
# Search runs only (NEVER set LR_ORDERLY / LR_DUALINH / LR_WSHIFT when emitting Lean LRC1 certs):
export LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_DUALINH=10
# LR_DOM_MID=1 and LR_SAT_LIFT=1 are ON by default.
./tools/solver/target/release/lr-solver solve 19 <p> <steps> --threads 18 --max-survivors 1
```

---

## 2. Prime Lists & Smallest-Level-First Floor Schedule (`baseLcm`)

### Target bounds (plan on **`baseLcm = 232,792,560`**, NOT `D_forced`)
- `D_forced` (`2^5, 3^3, 5^2`) is 100% obstructed through `M = 256 / 81 / 125` (both pure `q`-adic and mixed-modulus) and is likely unprovable. **Plan unconditionally on `baseLcm` (`ln(baseLcm) = 19.2657`)**.
- Current Lean `W`-sliced bounds on `baseLcm` (`StagedCellsW20.lean`, `StagedCellsW21.lean`):
  - **`k = 20` (`n = 19`)**: Track P **`710.76`**, Track G **`693.20`**
  - **`k = 21` (`n = 20`)**: Track P **`819.38`**, Track G **`794.07`**
- Floor prime lists (rebuilt via `FLOOR_small_primes_k20_k21.md`):
  - **`k = 20`**: ~**122 primes** in **`[29, 757]`** (excluding `23, 41, 43, 61` at `minE = 9`), max level `ℓ = 140` (`2,2,5,7`).
  - **`k = 21`**: ~**139 primes** in **`[29, 859]`** (excluding `23, 43` at `minE = 10`), max level `ℓ = 147` (`3,7,7`) for `p ≳ 300` and dyadic/`63`-type levels for `p ≲ 300`.
  - Every prime sits below `p = 1025` (`BitSet8` / `BitSet10`).

### Absorption criterion & why ladders survive
- **Absorption Proposition (`FLOOR_small_primes_k20_k21.md` §1):** A level-1 cover `R` of `Z_q^*` (with `h` holes) lifted to `0 mod ℓ` plus a ladder `E` of size `minE(ℓ)` defeating `W`/`few_except` at every `d | ℓ` survives level `ℓq` whenever `mc_h(q) + minE(ℓ) ≤ n`.
- `minE` values:
  - `N = 20`: `20 → 6`, `7, 14, 40 → 7`, `28, 128 → 8`, `49, 140 → 9`.
  - `N = 21`: `48 → 6`, `21 → 8`, `63 → 9`, `147 → 10`.
- **Erratum (`FLOOR_K20_K21.md` `"ℓ48 clean"` for `k=21 p=211` is FALSE):** An explicit `h = 0` absorption survivor (`|R| = 14` covering `Z_211^*` lifted to `0 mod 48` + `E mod 48 = (1,1,2,4,8,16)`) has **0 witnesses on `1/10128`** and passes `few_except` and `W` for every `d | 48`:
  ```text
  v (mod 10128) = [2352, 2160, 5376, 1920, 7200, 2784, 4224, 6384, 4464, 3024, 48, 3216, 5712, 9552, 1, 1057, 1058, 4, 6968, 9712]
  ```

### Smallest-level-first execution protocol
Anything that survives level `ℓ_1 · c` projects into a survivor at `ℓ_1` (witnesses and residue-class obstructions lift downward). Therefore **always try the cheapest sufficient level first** before escalating:

1. **`k = 20` (`n = 19`) cascade**:
   - Try **`ℓ = 20` (`2,2,5`)**, **`ℓ = 28` (`2,2,7`)**, or **`ℓ = 35` (`5,7`)** first (note `20 | ℓ` also kills both standard tight `(1..19)` and `u* = (1..17, 19, 36)` directly; at `ℓ = 35`, `shard 1716/3433` of `p = 211` closes EMPTY in **`0.115s`** vs `1.46s` at `ℓ = 20` and `2.25s` at `ℓ = 140`).
   - Escalate to **`ℓ = 140` (`2,2,5,7`)** only for primes where `mc_2(q) + minE(ℓ_1) ≤ 19` or smaller levels emit non-tight survivors.
   - For high primes (`p ≳ 350`), level-1 covers are sparse so `ℓ = 140` adds `< 1%` overhead (`1.01×` at `p = 757`).
2. **`k = 21` (`n = 20`) cascade**:
   - Try **`ℓ = 21` (`3,7`)** or **`ℓ = 63` (`3,3,7`)** first (`21 | ℓ` kills the standard tight orbit `(1..20)` directly).
   - **Small-prime caveat (`p ≲ 300`):** `ℓ = 147` (`3,7,7`) remains **enumeration-bound** below `p ≈ 300` even with `LR_DOM_MID=1` (thousands of intermediate `×7` survivors per level-1 cover). Use **dyadic (`32 / 64 / 128`) or `63`-type (`3,3,7` / `2,2,2,2,3` where clean)** levels for `p ≲ 300` wherever `mc_2(q) + minE(ℓ) > 20` allows; reserve `ℓ = 147` (`3,7,7`) for `p ≳ 300` (where overhead is `1.005×` at `p = 859`) until a faster intermediate lift enumerator / direct joint `mod-147` SAT lift is built.
3. **Mandatory full-tree validation:** Because patched non-absorption survivors can exist at odd levels, **every scheduled prime must pass a complete sharded tree run** (`LR_SPLIT_DEPTH=4`, `0` TIMEOUTs, every shard EMPTY or tight-only).

### Real Cost Model (`~p^{8.5–10}`, NOT `Σp^6`)
- Measured Knuth ORD4 exponents are `7.6–9.0` plus `~p^{1.1}` per-node bitset cost (`O4 ~ p^{8.5–9.9}`, `O4+DI10 ~ p^{7.7–9}`).
- Lowering the top prime via the floor schedule is **`14×` cheaper for `k = 20`** (`[347..1031] → [29..757]`) and **`31×` cheaper for `k = 21`** (`[401..1193] → [29..859]`), versus only `8.2× / 9.2×` under the outdated `Σp^6` model.
- Estimated search-only totals (`O4 + LR_DUALINH=10`, ±3× band, `BENCH_stacked_k20_k21.md` §5):
  - **`k = 20` new floor `[29..757]`**: `~2.1e7` box-core-h (`~5.7e6` M5-core-h).
  - **`k = 21` new floor `[29..859]`**: `~2.4e8` box-core-h (`~6.4e7` M5-core-h).

---

## 3. Analytic Track (`ANALYTIC_tight_lift_sat.md`, `ANALYTIC_prime_power_gates.md`)

### 3.1 Composite tight-lift hypotheses (`HypTightH 19 Q`, `HypTightH 20 Q`, `u19Base`)
- **Mathematical status: TRUE for all `Q ≥ Q0`.** Single-thread SAT over `interval_model` proves **0 non-diagonal bad lifts** for:
  - `K = 19` std: `d = 4` (`1,461` boxes, `0.2s`), `d = 5` (`2,920` boxes, `0.3s`).
  - `K = 19` `u19Base = (1..17, 19, 36)`: `d = 2 / 4 / 5` (`353 / 1,567 / 3,205` boxes, `≤ 0.3s`).
  - `K = 20` std: `d = 3` (`944` boxes, `0.2s`, `312` greedy leaves), `d = 7` (`5,586` boxes, `22s`).
- **Remaining work is certificate format, NOT raw `by decide`:**
  1. Prove two symmetry lemmas in `CompositeTightOrbit.lean` / `CompositeTightBase.lean`:
     - **Diagonal shift (`witnessFreeLift_diag_shift`):** `m ↦ m + j·u` maps `Box(A, s)` to `Box(A', s)` (`τ ↦ τ + sj/d`), normalizing `m_1 = 0` (`×d` reduction).
     - **Unit scaling (`witnessFreeLift_unit_smul`):** `m ↦ c·m` (`c ∈ Z_d^*`) maps `Box(A, s)` to `Box(A, s·c^{-1})`, normalizing the first nonzero `m_i = 1` (`×(d-1)` reduction).
  2. Together they cut every decision tree by `d(d-1)` (`K = 19 d = 5`: `~3.8M → ~756k → ~1.9e5` greedy leaves, ~few MB).
  3. Check the normalized box-index tree via `native_decide` or external-replay trust axiom (or export CNF + LRAT proof verified by `cake_lpr`) to close `hypTightH_19_of_trees`, `hypTightH_20_of_trees`, and `hypTightH_u19_of_d5Tree`.
  4. Note scope: this closes **non-diagonal lifts**; diagonal lifts of `u19Base` still require `20 | ℓ` (via `W`/`few_except`).

### 3.2 Prime-power gates (`q^2` for `q = 7, 11, 13, 17, 19`, plus `7^3`) — **Conditional**
- **Potential saving:** `+12.68` nats (`q^2` only) to `+14.63` nats (`q^2 + 7^3`), dropping **2–3 top primes** for a **`15–26%` cost reduction** (`1.16–1.34×`) under `p^{8.5–10}` at negligible gate cost (`q^e ≤ 361`).
- **Prerequisites before adopting:**
  1. Formalize a prime-power Rosenfeld Lemma 6 (`PrimePowerGate` glue adding `e · ln q` to `ln D`).
  2. Run the `interval_model` SAT check on the tight family `([n] \ {q}) ∪ {q · m}` at level `q^2` (where the `q | v_i` runner is always good at unit times) to confirm it closes by lifting.

---

## 4. Documented Dead Ends (Do Not Revisit Unless Prerequisites Change)
- **Overlap clique bound (`SPEED_overlap_clique_*.md`):** Requires near-exact LP duals at `3–7 ms/node`; revisit only with a `~10×` faster LP kernel.
- **No-ladder conjecture `W*` (`ANALYTIC_Wstar_conjecture.md`):** Equivalent to a large open piece of LRC (low-height correlations between `E` and `R`); do not rely on it in certificates.

## 5. Follow-up Bottleneck
- With `LR_DOM_MID=1` + `LR_SAT_LIFT=1`, decision lifts are fast, so **intermediate lift enumeration** becomes the bottleneck at small primes (`k=20 p=97/113` at `2,5,7`, `k=21 p < 300` at `3,7,7`). Next engineering target: a faster intermediate lift enumerator or a single joint SAT call over `b_i ∈ Z/ℓ` (e.g., `(mod 3, mod 7, mod 49)` factorisation for `ℓ = 147`) to skip materializing millions of intermediate lifts.
