# R22 — Reduced-cost fixing (RCF) in `cover_dfs` (branch-and-bound / LP-duality idea)

**Status: VALIDATED (sound) but INCREMENTAL.** In the Python model it gives 1.4–2.1× fewer nodes, and the gain grows with n. The Rust prototype (`ideas/R22_rcf.patch`, MRV-RCF behind `LR_RCF=1`, applied to the r17 scratch solver) has identical covers everywhere. **With orderly on, it cuts nodes 1.4–1.75× but wall time only 1.0–1.1×.** With orderly off, it gives 1.5–2.8× wall. Full RCF (`LR_RCF=2`) is not built in Rust yet.
Prototype: `ideas/R22_rcf_proto.py` (subtree test on node dumps), `ideas/R22_rcf_root_check.py` (whole-tree check).

## The idea in one line
Branch-and-bound ILP solvers use **reduced-cost fixing**: an LP dual bound tells you that some variables can never be 1 in any
solution within budget. Our capacity cut `LR_CAP=2` already computes a dual-feasible `y` at every node. Reusing it to *fix*
classes, not only to prune the node, is nearly free.

## Math (weak duality, at most 5 lines)
At a DFS node, U is the set of uncovered folded times, `rem` speeds are left, and the allowed classes are those not in `forb`.
- Let `y_t ≥ 0` (for t in U) be dual-feasible: `y(A_v ∩ U) ≤ 1` for every allowed v.
- The cap2 weights `y_t = 1 / max_{allowed v ∋ t} c_v`, with `c_v = |A_v ∩ U|`, are dual-feasible.
- Define `rc_v = 1 − y(A_v ∩ U) ≥ 0`.
- For any completion W (`|W| ≤ rem`) covering U:
  `|W| = Σ_{w∈W} (rc_w + y(A_w∩U)) ≥ Σ_{w∈W} rc_w + y(U)`.

So **`Σ_{w∈W} rc_w ≤ slack := rem − y(U)`**. Two consequences:
- Any class with `rc_v > slack` lies in **no** completion from this node. Skip it as a child and add it to `forb` for the
  subtree.
- When `slack < 0`, this is exactly the existing cap2 prune.

This holds for any dual-feasible y, and it never removes a cover.

## Measured (Python DFS with cap1 + cap2 + the solver's child look-ahead as the baseline; `fix0`-style root, no orderly)
| test | baseline nodes | MRV-RCF (children of the MRV time only; ~free) | full RCF (all allowed classes, then re-tighten twice) |
|---|---:|---:|---:|
| n=10 p=307, 60 random rem=5 subtrees (old dumps) | 14,470 | 10,463 (**1.38×**) | 8,516 (**1.70×**) |
| n=10 p=307, 12 rem=6 subtrees | 50,073 | 35,567 (**1.41×**) | – |
| n=11 p=251, 40 rem=5 subtrees | 5,255 | 3,403 (**1.54×**) | 2,504 (**2.10×**) |
| n=8 p=101 whole tree (class 1 fixed) | 73,305 | 53,517 (1.37×) | 41,098 (1.78×) |
| n=9 p=131 whole tree | 904,663 | 633,436 (1.43×) | 469,942 (1.93×) |

**Soundness:** cover counts are identical in every mode (n=8 p=101: 10,188; n=9 p=131: 74,913; 0 = 0 on all dumps).
The gain grows with n (n=10 → 11: 1.70× → 2.10× for full RCF), so expect more at n=17/18. **This is not measured yet.**

For comparison, one exact HiGHS LP per rem=5 node used for RCF gave 1.67× (cap1 baseline, `r22/rcf.py`). At rem=6 the LP
slack is about 1.0, so it gave 1.01×. The cheap cap2 dual is as good as the exact LP for fixing, and it costs no LP solve.

## Rust prototype numbers (box, 1 thread, `LR_SKIP_TIGHT=1`, level 1 only, shared/loaded box)
| config | nodes rcf0 → rcf1 | wall rcf0 → rcf1 | covers |
|---|---|---|---|
| n=9 p=251, plain | 7.11M → 4.19M | 40.4 → 27.7 s | 117 = 117 |
| n=9 p=251, orderly O4+LEAF | 1.118M → 0.704M (1.59×) | 7.43 → 7.17 s | 13 = 13 |
| n=8 p=307, plain | 2.46M → 1.32M | 18.9 → 6.8 s | 48 = 48 |
| n=8 p=307, orderly | 415k → 238k (1.75×) | 3.32 → 3.29 s | 6 = 6 |
| n=10 p=307, orderly | 7.37M → 5.17M (1.43×) | 63.9 → 58.6 s (1.09×) | 3 = 3 |

With orderly on, the nodes that RCF removes are cheap, because orderly's per-node checks dominate. The wall gain is
therefore small today. It could grow at n=17/18 (the node ratio rises with n) or with `LR_RCF=2`. Benchmark both before
landing.

## How to implement (Rust, `tools/solver/src/solver.rs::cover_dfs`; do it on a scratch copy, behind `LR_RCF=1|2`)
1. In the `cap >= 2 && rem >= 3` block (also enable it at `rem == 2`), store `y[t] = 1.0 / mx` in a `[f32; 512]` (or f64)
   array while computing `lb`. Keep `slack = rem as f64 − lb`.
2. **MRV-RCF (`LR_RCF=1`)**, in the child loop over `ct.coverers[t]`, after the existing look-ahead:
   ```rust
   if have_y {
       let mut load = 0f64;                       // y(A_v ∩ U)
       for w in 0..ct.nw { let mut b = ct.masks[v].w[w] & uncov.w[w];
           while b != 0 { let i = b.trailing_zeros() as usize; b &= b - 1; load += y[(w << 6) + i]; } }
       if 1.0 - load > slack + 1e-9 { stats.cap_prunes += 1; cur_forb.set(v); continue; }
   }
   ```
   The extra cost is about `c_v` float adds per child, which is small next to the child's own `half × nw` popcount pass.
3. **Full RCF (`LR_RCF=2`)**: before picking the MRV time, run the same test over all allowed v. Put the fixed classes in
   the node's `forb`, then recompute `cv`/`top`/cut 1/cut 2 once or twice. This is about 2× the node work, so benchmark
   wall time and not just nodes.
4. Floats: the `y` values are `1/integer`, and skipping only when `rc > slack + 1e-9` is conservative. For a Lean
   certificate, the check is `Σ_{t∈U} y_t + rc_v > rem` with rational `y_t = 1/mx_t`. That is a `capOK`-style lemma
   (`CapPrune`) with one more term. `generate_cert` should keep ignoring RCF until the lemma lands (same policy as orderly).
5. Orderly: RCF only forbids classes that can't appear in any completion of this node, so it is independent of O1/O3/O4/LEAF.
   Still, re-run the 201-config orderly soundness sweep (`ideas/O_orb_check.py`) with `LR_RCF=1/2`.

## Validation plan (box or M5, about 1 h)
- Survivor and cover-orbit identity on the standard sweep (n=6..13, all chains), `LR_RCF=0/1/2` × `LR_ORDERLY=0/4`.
- Nodes and wall time: n=12/13 at p=251..401 full trees; n=17/18 `knuth`/shard samples at p=600..800 (compare item timings,
  not the knuth estimate).
- **Expected:** 1.3–1.5× wall from `LR_RCF=1` at almost no risk. `LR_RCF=2` might reach 2–3× nodes at n=17/18, but its wall
  gain depends on the node overhead.
