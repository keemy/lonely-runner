# Learn weighted-shift cost clauses, not full SAT assignments

**This is a SAT-path improvement with a tested whole-subtree application.** On the archived hard k=18, p=37 precursor, an exact SAT replay with valuation clauses took **11 arithmetic models vs 6,561** for identical grid CNF with full-assignment blocking, with both CaDiCaL and Glucose returning UNSAT. This is not an A/B against the fastest production solver. Stock DOM already closes this particular ×3 branch quickly; keep it. The payoff to look for is fewer expensive SAT checks on hard branches and spending the cheap mixed lift *before* building the next dyadic frontier.

## The clause

In a lift formula, let one-hot x[i,a] choose a lift of runner i. Suppose the model has no grid witness but is rejected by the real weighted-shift rule at divisor d of the new modulus. For each digit compute

`cost(i,a) = 0 if d | speed(i,a), else gcd(speed(i,a),d) * ceil(2*(d/gcd(speed(i,a),d))/k)`.

Let b_i be the cost of the chosen digit. The rejection proves sum b_i < d. Add the single clause

`OR { x[i,a] : cost(i,a) > b_i }`.

If none of these literals is true, the **whole Cartesian box** of choices has sum at most sum b_i, so every point in it is excluded by the same d. This is sound even when costs as functions of valuation are not monotone. Use the integer cost, not an assumed order on gcd. For a positive primitive speed tuple, all-divisible d is ruled out by primitivity; if no speed is divisible by d, total cost is at least 2d*(k−1)/k ≥ d. Thus there is no missing induction case at sum < d. For the mixed side test below the other constraints are just the exact grid cover and this arithmetic rule.

A simple further cut when the sum is far below d: raise selected b_i to the next distinct domain cost while keeping their sum ≤d−1. It makes the clause shorter. That optional strengthening was not used in the numbers below. For small d, an upfront PB encoding is another baseline, not required for the first implementation.

## Replay on real inputs

The two tuples come from [probe_adaptive_lift.py](../scripts/probe_adaptive_lift.py) and the corresponding [adaptive-lift archive](RESULTS_adaptive_lift_probe.md), not random grid blockers. Same exact grid CNF and one-hot clauses in each pair; only how rejected models are blocked changes. The run times include constraint construction. They are illustrative of this reference implementation only.

| Parent | SAT backend | Full-assignment blocks | Cost-box blocks | Reference time, full → cost-box |
|---|---|---:|---:|---:|
| k=18, p=37, multiplier 32, ×3 | CaDiCaL 1.9.5 | 6,561 | 11 | 495 → 9 ms |
| Same | Glucose 4 | 6,561 | 11 | 422 → 8 ms |
| k=18, p=41, multiplier 64, ×3 | CaDiCaL 1.9.5 | 2,187 | 33 | 148 → 15 ms |
| Same | Glucose 4 | 2,187 | 22 | 140 → 15 ms |

For p=37, project the archived multiplier-64 tuple back to multiplier 32. Exact binary lift enumeration on this parent found **128 distinct unit/sign/permutation orbits** at multiplier 64 after grid and ordinary dyadic W checks. A single ×3 closure at multiplier 32 excludes **every** integer extension of that parent, so it bypasses all 128 candidate child orbits. The ×3 check needs no tight-orbit exception and need not be imposed on other branches. The archived late-lift approach already mixed at multiplier 64; the change here is the earlier certificate on the parent and the arithmetic learning rule. Stock `satlift` also confirms the early closure using DOM (1.43 ms on the local spot check), which makes it a cheap side probe. A separate p=41 probe found a survivor at multiplier 32 ×3; do not apply the earlier switch unconditionally.

The projection argument is simple: any real counterexample congruent to the parent modulo M also has a lift mod 3M. A grid witness for that lift is a real witness, and each tail arithmetic cut is sound for all integer vectors in its residue class. If every lift mod 3M closes, no counterexample projects to the parent, regardless of any future dyadic digits. If that side test is SAT, times out or exhausts its budget, fall back to the original tree. Do not report those outcomes as empty.

## Handoff

1. Return the rejecting d from [check_div_obstruction](../tools/solver/src/math.rs#L506) to the last-lift SAT loop in [sat_lift.rs](../tools/solver/src/sat_lift.rs). For a weighted rejection derive the cost clause in-place over the existing exact digit domains (including fixed anchor normalization). Retain exact model blocking for other rejection types until they have separate sound clauses. In particular, a true witness-free survivor must be handled as before. Compare against stock on the *same* hard SAT fallback, including clause construction, conflicts, wall time, survivor hashes and timeouts. Keep DOM as first choice where it wins.
2. Add a bounded non-dyadic side probe for full tuples immediately before the 32→64 fanout in [lr_tree_pure](../tools/solver/src/bin/lr_tree_pure.rs). Start with the p=37 archive branch, then actual heavily branching work items. Try ×3 with DOM; use improved SAT only if there is budget and it outperforms the existing fallback. Use the same cache/canonicalization and audit exact archived base hashes. Never use the full-tuple result on a partial tuple with runner slots outstanding.
3. For certificates, log d and the bound vector; a verifier recomputes the sum and the set of literals from the digit domains. Log the parent modulus and side modulus on a closure and verify the divisibility/projection wrapper. Neither a Python UNSAT nor an unknown backend result is a new Lean proof by itself.
4. Both results are scoped to actual branches. **Zero new proved nats** and **no timed whole-shard or full-gate win** yet. If mixed probing eats more than it saves on matched hard parents, keep only the SAT clause change.

## Reproduce the SAT A/B

The block below needs `numpy` and `python-sat`, as used by [the split-SAT replay](k18_p625_split_sat.py). Run from any directory. It asserts both solvers close both branches; timings vary.

```python
from collections import Counter
from math import gcd
import numpy as np, time, itertools
from pysat.solvers import Solver
fixtures=[
(37,[1,3,4,13,25,28,45,59,128,320,384,512,832,896,960,1088,1152],5),
(41,[1,28,128,211,269,298,312,320,384,496,512,576,896,960,1088,1216,1280],6)]
def refute(p,v,e,solver,proj):
 k=18; m=p<<e; q=3*m
 a=np.array(v)[:,None]%m+m*np.arange(3)[None,:]
 flat=a.ravel()
 z=(np.arange(1,q//2+1)[:,None]*flat)%q
 y=k*np.minimum(z,q-z)<q
 y=y[~y.reshape(-1,len(v),3).all(axis=2).any(axis=1)]
 clauses={tuple(map(int,np.flatnonzero(row)+1)) for row in y}
 cuts=Counter()
 selected=0
 def expense(d,x):
  g=gcd(d,x)
  return 0 if g==d else g*((2*(d//g)+k-1)//k)
 with Solver(name=solver) as s:
  for i in range(len(v)):
   row=list(range(i*3+1,i*3+4));s.add_clause(row)
   for b,c in itertools.combinations(row,2):s.add_clause([-b,-c])
  for row in sorted(clauses,key=lambda x:(len(x),x)):s.add_clause(row)
  # count allowed representatives directly; use only arithmetic obstacles, not tight rejection
  while s.solve():
   chosen=set(x for x in s.get_model() if x>0)
   js=[next(j for j in range(3*i+1,3*i+4) if j in chosen) for i in range(len(v))]
   w=[int(flat[j-1]) for j in js]
   d=next((d for d in range(2,3*m+1) if q%d==0 and sum(expense(d,x) for x in w)<d),None)
   if d is None:
    print('SURVIVOR',p,e,w,flush=True); return None
   assert (3*(1<<e))%d==0  # both fixtures only need lift-multiplier divisors
   # Preserve the rejection whenever no per-coordinate weight increases.
   clause=[j for i,x in enumerate(w) for j in range(3*i+1,3*i+4) if expense(d,int(flat[j-1]))>expense(d,x)]
   s.add_clause(clause if proj else [-j for j in js])
   cuts[d]+=1;selected+=1
  return len(clauses),selected,dict(cuts),s.accum_stats()

for p,v,e in fixtures:
 for solver in ['cadical195','glucose4']:
  for proj in [True,False]:
   t=time.monotonic()
   r=refute(p,v,e,solver,proj)
   assert r is not None
   print(p,e,solver,proj,r,round((time.monotonic()-t)*1000,2),flush=True)
```

## Reproduce the p=37 dyadic frontier count

Run the following block separately. The arithmetic filter uses exactly the divisors of the dyadic multiplier. The independent canonical key explicitly scans every signed unit, so the count is of distinct orbits, not merely labelled lifts.

```python
import itertools, math, time, numpy as np
from pysat.solvers import Solver
from collections import Counter
fixtures=[
(37,[1,3,4,13,25,28,45,59,128,320,384,512,832,896,960,1088,1152]),
(41,[1,28,128,211,269,298,312,320,384,496,512,576,896,960,1088,1216,1280])]
def ext(v,Q,K,p):
 for d in range(2,min(Q,640)+1):
  if (Q//p)%d: continue
  weights=[]
  for x in v:
   g=math.gcd(x,d)
   weights.append(0 if g==d else g*((2*(d//g)+K-1)//K))
  if sum(weights)<d:return False
 return True
def ds(v,M,lim,p):
 Q=M*2; n=len(v)
 base=np.array(v)
 R=(np.arange(1,M+1,2)[:,None]*base)%Q
 D=np.minimum(R,Q-R)
 N=D*18<Q; P=(M-D)*18<Q
 cls=np.tile(np.arange(1,n+1),len(D)).reshape(N.shape)*(P.astype(int)-N.astype(int))
 with Solver(name='cadical195') as s:
  for c in {tuple(map(int,row[row!=0])) for row in cls}:s.add_clause(c)
  j=next(i for i,b in enumerate(v,1) if b%2)
  s.add_clause([-j])
  nums=Counter()
  while s.solve():
   model=s.get_model()[:n]
   a=tuple(int(x)+(M if m>0 else 0) for x,m in zip(v,model))
   nums['grid']+=1
   if ext(a,Q,18,p):yield a
   s.add_clause([-i for i in model])
   if nums['grid']>=lim: raise OverflowError()

def key(a,q):
 reps=(np.array([x for x in range(1,(q+1)//2) if math.gcd(x,q)==1])[:,None]*a)%q
 reps=np.sort(np.minimum(reps,q-reps),axis=1)
 return min(map(tuple,reps.tolist()))
for q,v in fixtures[:1]:
 for e in [5]:
  M=q<<e
  kids=list(ds([x%M for x in v],M,200000,q))
  ts=time.monotonic()
  orbs={key(k,M*2):k for k in kids}
  assert len(kids)==len(orbs)==128
  print(q,e,len(kids),len(orbs),time.monotonic()-ts,flush=True)
  if e>=5:
   gc=0;hist=Counter()
   for kid in orbs.values():
    k2=sum(1 for _ in ds(kid,M*2,200000,q))
    gc+=k2; hist[k2]+=1
   print('next',gc,hist,flush=True)
```
