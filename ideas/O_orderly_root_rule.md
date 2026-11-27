# O: the orderly root rule (unit-orbit dedupe in the level-1 cover DFS). VALIDATED, with the fix0 correction below

> **⚠ Round-8 correction (2026-11-26, Taipei): the round-7 patch was unsound together with fix0.**
>
> **Why.** fix0 normalises a counterexample so that the coordinate scaled to 1 is ≡ 1 mod ℓ_fix·p. That needs the
> coordinate to be a unit mod q^k. The orderly rule instead keeps the copy s⁻¹T with the smallest root rank, and the
> coordinate s it scales to 1 can be even (or divisible by q). So with both on, survivor orbits mod ℓp can be lost.
>
> **Measured with the unsafe combination.** Each figure is missing / total survivor orbits:
> - 6/31/[2,2,2]: 1 / 4
> - 7/37/[2,2]: 8 / 69
> - 8/31/[2,2]: 73 / 401
> - 8/37/[2,2,2]: 2792 / 7063
> - 7/41/[3]: 7 / 195
> - 8/47/[2,2]: 8 / 53
>
> With exact leaf dedupe on, 7/23/[2,2,2] even came back EMPTY, but the right answer is SURVIVOR. The round-7 verdict
> checks passed by luck: some copy of each orbit survived.
>
> **The fix: the orderly rule now forces fix0 off (ℓ_fix = 1).** The patch here does this. With fix0 off, every copy
> s⁻¹T can be normalised: there is a unit mod ℓp that is ≡ s⁻¹ mod p, since gcd(ℓ, p) = 1. That makes the argument
> sound again.
>
> **Re-validation with fix0 off** (survivor orbits mod ℓp equal to the reference, which is fix0 on and no orderly):
> - 7/23/[2,2,2], 7/29/[2,2,2], 6/29/[3,3], 6/31/[2,2,2]: 0 missing, at all levels O1/O3/O4, with and without LEAF;
> - `survey` verdicts at n=7,8 (p ≤ 131, 120 s timeout): identical.
>
> **What it costs.** Turning fix0 off gives 1.7–4.5× more lift checks. But the orderly rule's ≈n× fewer level-1
> covers more than pays for it:
>
> | config | fix0, no orderly | O4 + LEAF, no fix0 | speedup |
> |---|---|---|---|
> | 10/149/[2,2,2] | 832 ms | 144 ms | 5.8× |
> | 11/199/[2,2,2] | 13.1 s | 2.28 s | 5.8× |
> | 12/211/[2,2] | 136 s | 21.0 s | 6.5× |
>
> Full survivor enumeration, A + L + M on. At small p (10/101) it is only 1.6×.

Source: Toner, "k=17 assuming k=16", Zenodo 10.5281/zenodo.23552885 (22 Oct 2026), Appendix B. The preprint is
unrefereed. I implemented the rule independently and validated it on the project solver (Grok Bot side agent, round 7).
Nothing is in `tools/solver` yet. **Next solver land for k=18/19:** apply `ideas/ALL_k18_k19.patch` (O round 8 + sharding + knuth) on the current tree, which already has A/L/M. Never set `LR_ORDERLY` on Lean `cert`/`verify` until the canonical-copy lemma exists. See `PLAN_k18_k19.md`.

## The rule
`cover_dfs` fixes acc[0] = 1. The root then branches on the MRV time t0 (`pick_mrv_time(masks[1], ∅)`), whose coverers
are R = (r_0, r_1, …) in iteration order. The sibling rule means that subtree ρ (acc[1] = r_ρ) forbids r_0..r_{ρ−1}.
Define root_rank(v) as the index of v in R, or ∞ if v ∉ R.

**Cut:** a partial selection acc[0..d] in subtree ρ can be cut if, for some pair i ≠ j,
root_rank(±acc[i]·acc[j]⁻¹ mod p) < ρ.

**Soundness.** Let S be any completion. Multiplying S by the unit u = acc[j]⁻¹ gives the tuple uS:
- uS is in the same unit-orbit (±, mod p) as S;
- uS contains 1 (from acc[j]) and r_i = u·acc[i] with i < ρ;
- a cover stays a cover under scaling, and every later check is orbit-invariant. The solver already relies on this:
  fix0 sets acc[0] = 1.

So uS (or a permutation of it) is enumerated in root subtree i, which also starts from 1 and r_i. Every unit-orbit of
level-1 covers is still visited at least once. The argument also works for multisets. When no cut fires it costs
O(d) lookups per node: one inverse table and one rank table.

## Implementation
`O_orderly_root_rule.patch`: a 103-line unified diff of `tools/solver/src/solver.rs` against the unpatched tree. Apply
it on a scratch copy with `patch -p1` from the solver dir, or adapt it by hand after A/L/M (the hunks are independent).
The rule is off unless you set env `LR_ORDERLY=1`. It adds three things:
1. `ChainContext.{orderly, root_rank, inv}`, built in `new()`;
2. `fold_mod` and `orderly_cut(ctx, acc, depth, full)`;
3. two call sites:
   - at `cover_dfs` entry, checking only the pairs that involve the newest element;
   - before each split-region work item, checking all pairs.

## Validation
1. **Unit-orbits of level-1 covers are identical with the rule off and on.** Each run used steps `1` with
   LR_PRINT_SURV, and each cover was canonicalised as min over u of sorted(min(ux, p−ux)). Script: `O_orb_check.py`.
   Box solver = project solver + A + L + M.

   | n | p | orbits | missing / extra | nodes off → on |
   |---|---|---|---|---|
   | 6 | 29 | 94 | 0 / 0 | 134 → 67 |
   | 6 | 37 | 74 | 0 / 0 | 283 → 170 |
   | 7 | 43 | 234 | 0 / 0 | 930 → 406 |
   | 7 | 53 | 310 | 0 / 0 | 1751 → 730 |
   | 8 | 47 | 1279 | 0 / 0 | 3185 → 1243 |
   | 8 | 61 | 1023 | 0 / 0 | 6306 → 2326 |
   | 9 | 53 | 4651 | 0 / 0 | 10525 → 4191 |
   | 9 | 71 | 16776 | 0 / 0 | 66416 → 21882 |
   | 10 | 61 | 11688 | 0 / 0 | 33296 → 13117 |
   | 10 | 79 | 65302 | 0 / 0 | 283444 → 85434 |

2. **Full-chain verdicts are identical** (round-7 claim). *Superseded: the verdicts matched, but survivor-orbit sets did not while fix0 was on; see the correction at the top.* I ran `survey` at n=6,7,8 for p ≤ 151 (box solver) and n=7,8 for p ≤ 131
   (unpatched + O): EMPTY/NONE and the chain agree for every prime.
   - At n=9 the unpatched solver timed out at 20 s on 9 primes where the O build reports EMPTY.
   - I re-ran 9/41/[5,2] with no timeout: **both builds report EMPTY**. The difference was only the timeout.
   - Hand checks on 6/41/2,2,2,7 and 8/53/3,3 gave the same verdicts.

## Speed (level-1 step `1`)
On top of A, box solver, 4 threads:

| n | p | nodes off → on | wall off → on | speedup |
|---|---|---|---|---|
| 10 | 251 | 1.93e7 → 6.13e6 | 3.90 s → 0.97 s | 4.0× |
| 11 | 251 | 9.91e7 → 2.72e7 | 18.2 s → 4.2 s | 4.3× |
| 11 | 307 | 3.36e8 → 9.08e7 | 79.5 s → 18.9 s | 4.2× |
| 12 | 251 | 9.78e8 → 2.10e8 | 201 s → 43.8 s | 4.6× |
| 12 | 307 | 1.79e9 → 4.16e8 | 539 s → 108 s | 5.0× |

The unpatched solver plus O alone (no A), 2 threads, gives 10/251: 1.93e9 → 4.47e8 nodes, 54.6 s → 16.7 s (3.3×).
Level-1 leaves drop 5–8× (for example 310610 → 50663), so the lift stage gets cheaper too.

The speedup grows with n. For n=15 (k=16) I assume **≈5× conservatively** on level-1 cost; that is an extrapolation and
has not been measured. It multiplies with A, which had already been applied in these runs.

## Effect at k=16
- Level-1 cost is about 90% of the k=16 estimate.
- Project bound with A: ≈4.6e4 → ≈1.0e4 core-hours.
- With Allikvere's relation-rank bound and extras (2.27e4): → **≈5e3 core-hours**.

This also accounts for most of our ≈4× efficiency gap to Allikvere's 5.6-CPU-year search.

## Lean
The rule needs no new certificate logic beyond what fix0 already uses. The certificate enumerates one representative
per unit-orbit, and the checker needs a lemma: "every cover is unit-equivalent to one that is lexicographically
minimal under root_rank". Alternatively, keep the Lean side as-is and use O only for search and exploration.


## Round 8 improvements: `O_orderly_round8.patch` (supersedes the round-7 patch; against the unpatched `tools/solver`)
Env settings:
* `LR_ORDERLY=1`: O1 (pairs).
* `LR_ORDERLY=3`: adds forbid propagation.
* `LR_ORDERLY=4`: adds the second-level tie-break.
* `LR_ORDERLY_LEAF=1`: exact leaf dedupe.

The orderly rule always forces fix0 off. Recommended setting: `LR_ORDERLY=4 LR_ORDERLY_LEAF=1`.

* **O3, forbid propagation.** The canonical cover T avoids F_s = s·R<ρ ∪ s·R<ρ⁻¹ for each s ∈ T, so choosing s adds F_s
  to its child's forbidden set. Siblings are untouched. This feeds MRV and the capacity cuts.
* **O4, second-level key.** The key is (ρ, σ), where σ = min rank among the coverers of τ1(ρ). τ1(ρ) is the fixed
  depth-2 MRV time of root subtree ρ; that depth-2 state depends only on ρ. Cut when a copy U = s⁻¹T provably ties at
  the root (fold(s·r_ρ) is in the prefix) and has a prefix element a with rank1(a/s) < rank1(acc[2]). It needs split
  depth ≥ 2 (the default); otherwise it switches itself off.
* **LEAF.** Keep a full cover only if its key (ρ, σ, sorted tuple) is minimal among its copies. This gives exactly one
  leaf per unit-orbit.
* **ratio table.** `ratio[a][b] = fold(a·b⁻¹)`, a (half+1)² u16 table, removes `%` from the hot path.

### Validation
* **Level-1 orbits are identical** at all levels, and with LEAF the leaf count equals the orbit count exactly. Checked
  on 7 configs at n=6–10 on the box solver, and with the unpatched solver + patch:

  | n/p | orbits | leaves at O1 / O3 / O4 |
  |---|---|---|
  | 9/71 | 16776 | 16776 / 16776 / 16776 |
  | 10/61 | 11688 | 11688 / 11688 / 11688 |
  | 8/47 | 1279 | 1279 / 1279 / 1279 |
  | 6/29 | 94 | 94 / 94 / 94 |

* **Survivor orbits mod ℓp** (A + L + M, full chains [2,2], [2,2,2], [3,3], [4], [9], [25], [5,2], [3]; n=6–10;
  p=29–97): identical to the fix0 reference on **77/77 configurations so far** (`battery.py`). The sweep is still
  running on the box.
* **`survey` verdicts** at n=7,8, p ≤ 131: identical.

### Speed
* **Wall, level-1, on top of A:**
  - O4 + LEAF is **5.5–5.9×** faster than A alone at n=11–12, p=251–307. O1 alone is 4.2–4.5×.
  - Without A (unpatched solver), 10/251 goes 31.5 s → 7.1 s.
* **Full chains:** 4.5–6.5× at n=11–12, p ≥ 150.
* **Knuth node ratios vs A:** 7.9× (n=12), 8.8× (n=15), 9.7× (n=17), 11.1× (n=18).
* **Per-node cost** is about 1.45× higher, so expect about 7× wall at n=17/18.

### Dead ends
* O2 (forced-coverer cut): < 1%.
* A max-degree or median root instead of MRV: 3–35% slower.
* Deeper tie-breaks: by the O3 → O4 trend, at most about 1.2×.

### Lean
See IDEAS.md §8.5:
1. **A canonical-copy existence lemma** without fix0 (about 150–250 lines).
2. **A `hcanon` invariant** threaded through the cover-search soundness proof, with one short contradiction per cut
   type (about 300–500 lines).
3. **An optional `OP_ORDERLY_CUT` opcode** in LRC1.

The `cert` command does not apply orderly cuts.
