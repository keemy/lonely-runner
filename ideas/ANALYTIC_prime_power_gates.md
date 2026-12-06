# ANALYTIC: prime-power gates q² (q ≤ 19) and 7³ (conditional lever, ~1.2–1.3×)

**Idea.** baseLcm = lcm(2..20) contains each q ≤ 19 only to the first power (2^4 and 3^2 aside).
A gate certifying q² | ∏v ("no improper tuple mod ℓq²") adds ln q nats on top of baseLcm:
- q = 7, 11, 13, 17, 19 together add 12.68 nats;
- 7³ adds another 1.95, for 14.63 in total.

Each gate searches a modulus of size q^e ≤ 361, which is negligible under any p^6–p^10 cost.

**Value under the benchmark cost model (cost ∝ p^8.5–10).**
Dropping the top primes of the floor schedules ([29,757] for k20, [29,859] for k21) to match the added nats:

| track | gates | top primes dropped | saving |
|---|---|---|---|
| k20 | q² only | 2 | 15–18% (×1.18–1.22) |
| k20 | q² + 7³ | 3 | 22–26% (×1.29–1.34) |
| k21 | q² only | 2 | 14–16% (×1.16–1.19) |
| k21 | q² + 7³ | 3 | 21–24% (×1.26–1.31) |

23², 29² and 31² are not worth it: 23 is below the floor, and 29² and 31² are larger than the top prime.

**What is missing (why this is conditional).**
1. A prime-power version of Rosenfeld Lemma 6: if there is no improper tuple mod ℓq^2, then q² | ∏v.
   The q-adic part works like the existing D_forced / q-adic LiftTree arguments.
2. For q ≤ n there is a structural obstruction. At level q² the "special runner" with q | v_i is always good at unit times,
   and Dirichlet gives covers ([n]\{q})·c at every level. So the tight family ([n]\{q}) ∪ {q·m} must be killed by a lift.
   That is the same kind of ×5 / ×7 composite lift that was thought to be a wall.
   ANALYTIC_tight_lift_sat.md shows that wall is only a certificate-format problem, so the natural next step is
   running the box-cover SAT check (`tight_sat.py`, base = ([19]\{q}) ∪ {qm}) for these families.
   I have NOT done that.
3. The repo claims the pure q-adic LiftTrees for D_forced are obstructed through M = 256/81/125.
   The q² gates for q ≥ 7 are a different question (q ∤ N), but this needs to be checked before anyone relies on them.

**Implementation.** Solver: run the gate at modulus ℓ·q² with the standard prime-gate pipeline, keeping the q-adic digit
as an extra coordinate constraint. Lean: a `PrimePowerGate` glue lemma that adds e·ln q to log D.
