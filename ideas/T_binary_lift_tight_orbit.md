# T — Close the k = 19 tight orbit at small primes by a binary lift first (Toner Prop. C.2)

**Status (Round 17, 2026-12-01): computationally validated for every prime 163 ≤ p ≤ 317 at K = 19
(seconds per prime). The Lean pieces already exist except a short CRT glue lemma.**

## Problem it solves
`ideas/LISTS_k14_k19.md` says the k = 19 tight orbit `(1..18)` can only be closed at p ≥ 331
(`linPatterns p 19` fails below), so the list would need p_max ≈ 1097 > 1025. The alternative was the
exact criterion C(18,p) (`B_tightgen.c`): about 3e3 to 2.5e5 core-h per prime, no Lean theorem.

The RR budget makes this worse than it looks. Primes 331..821 give only 479.2 of the 761.85 nats
needed, and even every prime up to 1021 gives 683.9. **k = 19 cannot be done without small primes.**

## The fix (Toner, "Seventeen Lonely Runners", Zenodo 23552885, Appendix C)
- **Lemma C.1.** Lemma 4.3 holds for any modulus M with 19 ∤ M and M > K(K−1) = 342. M does not need to be prime.
- **Prop C.2.** Let M = 2^j p > 342. Suppose every improper lift of (1..n) to level 2^j is ≡ b·(1..n) (mod M)
  for a unit b. Then every lift of (1..n) to level 19·2^j is ext-proper. The proof is CRT plus a unit rescale
  of the time t = s/19 + a·b⁻¹/M.

### Lean: nearly all of it is already there
- `TightOrbit.tight_lifts_extProper` needs only `0 < p` and `linPatterns p K`. It never uses primality of p,
  so instantiate it with p := M = 2^j·p.
- `LinPatternsBound.linPatterns_of_mul_lt` needs only (K−1)K < p, with no primality.
  So `linPatterns (2^j*p) 19 = true` for 2^j p > 342.
- **New:** `tight_orbit_extProper_binary`, the CRT and unit glue of Prop C.2 (Toner's proof is 8 lines), plus a
  Bool `binaryTightCheck n p j`. That Bool enumerates the lifts `u_i = i + p·t_i`, `t_i < 2^j`, that are
  improper at level `2^j p`, and checks each one is `b·(1..n) mod 2^j p` with b odd. Use `native_decide`, or a
  `rustTightCLog` entry under the same trust model as `rustTightLog_sound`.
- **Drop-in:** a chain beginning `[2]*j` (e.g. `[2,2,2,2]`) whose survivors are tight-only, then closure at
  level `19·2^j` instead of `19`.

## Validation (`T_c2check.c`)
`gcc -O3 -march=native -o c2check T_c2check.c && ./c2check <n> <p> <j>`

The DFS covers all 2^{jn} lifts with union pruning. It excludes the gcd condition (≤ 1 odd coordinate) and the
Toner C.3 weighted shift (d = 4, 8, ..).

Reproduces Toner's k = 17 table exactly:
- p = 149: j = 1 fails, j = 2 holds.
- p = 191: j = 1 holds.
- p = 197: j = 1 fails, j = 2 holds.

**k = 19 (n = 18) results** (1e3 to 1.5e7 nodes, under 10 s each):

| p | minimal j | M |
|---|---|---|
| 317, 313, 311, 307, 293, 283, 281, 271, 269, 263, 233, 227, 199, 193 | **1** | 386..634 |
| 277, 257, 251, 241, 239, 229, 223, 211, 197, 191*, 181, 179, 173 | **2** | 692..1108 |
| 167, 163 | **2** (2p < 342) | 652, 668 |
| 157 | j = 2 FAILS (8 non-unit lifts); j = 3 was still running when this was written | |
| < 157 | j ≥ 3 (8^18 lifts) or j = 4; this DFS times out, so it needs a smarter enumerator | |

\* At p = 191, j = 2, 8 of the improper lifts are removed only by the C.3 weighted shift. Without C.3 in Lean,
use j = 3 there or port C.3 (see `W_weighted_shift.patch`).

Gain: 29 primes (163..317, 158.3 nats) no longer need C(18,p), which cost about 1e5 core-h in total and
had no Lean theorem. They now cost seconds plus an already-proved lemma.

## What still blocks small primes: non-tight survivors
The solver ran with tight-orbit lifting skipped (screening hack `LR_SKIP_TIGHT`) plus C.3. Results:
- **p ≤ 199:** non-tight survivors flood at ℓ = 8 and 16 (20,000 collected in seconds at
  61, 79, 101, 127, 139, 149, 157, 167, 173, 181, 191, 199).
  Example at p = 127, ℓ = 16: 13 coordinates ≡ 0 (mod 16) and 5 free. C.3 spoils 4–18 ≥ d.
  These are Toner's "cover + free speeds" families, which are worse at n = 18.
- **p = 211, 233:** random shard samples (16 single-item shards at split depth 5, about 2.5M level-1 covers
  per row; 15 s timeout per shard, 3–4 shards per row timed out):
  - ℓ = 8: 3,160 and 2,844 non-tight survivors.
  - **ℓ = 16 and 32: 0 non-tight survivors** with C.3 on. That is consistent with Toner closing everything
    ≤ 317 at d ≤ 16.
- **Practical k = 19 floor:** roughly p ≥ 211 (Toner's floor at K = 17 was 149).
  Primes 211..821 give 590.6 nats against 761.85 needed, so **about 171 nats are still short**. Even 163..821 gives only 637.5 (125 short).
  Options:
  - close 163..199 with longer binary chains plus C.3 at d = 32/64;
  - the RR Tier B bound (−20..−30 nats);
  - raise the solver cap above 1025 (each extra top prime costs about 1e7 core-h).

## Steps
1. Add `binaryTightCheck` (Bool) and `tight_orbit_extProper_binary` (CRT glue) next to `tight_orbit_extProper`.
2. Port `T_c2check.c` into `lr-solver` as `lr-solver c2 <n> <p> <j>` and log `(n, j, p)` triples.
3. Screen every k = 19 prime in 163..330 with chains `[2,2,2,2]` / `[2,2,2,2,2]` plus C.3 (`W_weighted_shift.patch`).
   Keep the primes whose non-tight survivor count is 0.
4. Recompute the k = 19 list with the RR bound. A floor near 211 means the budget does not close yet,
   so report the shortfall honestly.


> **Round 18 update:** C.2 now holds at all primes 61..317 (j ≤ 5) using `T_c2inc.py`; p = 59 is dead. See `R18_tight_orbit_and_floor.md` §2. The budget numbers above are superseded (cap 1025: no nat gap, only cost).
