# Coset shape certificates for weighted shift

**Use first on the k=20, p=127 mixed-lift tail.** This certifies real-time closure for **1,704 of 2,000 archived survivor rows** at multiplier 48, even though none passes the stock weighted-shift bound. It also closes 128 rows at multiplier 32. These are archived rows, not complete sets of shards or a speed benchmark. No prime credit or change in log B is certified.

## Replace the sum of sizes with a cyclic covering test

Let k be the runner count including the stationary runner. Fix d and let D be the nonempty, proper subset of speeds divisible by d. By induction there is a real time t at which every member of D is good at gap 1/k. These runners stay good at each t+j/d, j in Z/dZ.

For a remaining runner of speed v set g=gcd(v,d), h=d/g, s=(v/g) mod h and L=ceil(2h/k). On this orbit it is bad at shifts satisfying

`dist(v*t + j*s/h, Z) < 1/k`.

After multiplication by h, the possible residues of j*s mod h are consecutive in a circular open interval of length 2h/k. There are at most L. Thus the bad j's are contained in the preimage of some translate of {0,...,L−1} under j ↦ j*s mod h. A mask for translate a consists of 
`((a+i)*inv(s) mod h) + b*h`, over 0≤i<L and 0≤b<g.

The old rule throws away the mask and retains only its cardinality gL. Instead check that **no choice of one translated mask per exception covers Z/dZ**. If that check succeeds, some shift is good for everyone. The phases are allowed to move independently, so the test is a relaxation and an UNSAT result is enough; a covering result proves nothing about the actual phases. Use exact masks, not a floating test of angles. The all-divisible case belongs to primitive reduction, not this certificate.

For d dividing the current node modulus, this proves closure of **all integer lifts of the residue tuple**, not just absence of a grid witness. In particular the d=24 rows can be closed at `24*127`, before the final dyadic digit of `48*127`. Real-time induction is the same dependency as [WeightedShiftC2](../LonelyRunner/Sieve/WeightedShiftC2.lean); no assumption on the unobserved quotient of a speed is needed. General finite cyclic tiling background: [Łaba–Londner](https://link.springer.com/article/10.1007/s00222-022-01169-y). The rule here needs a direct small cover check, not a tiling classification theorem.

## What actually moved

| Archived source | Closure not found by old W | First successful d |
|---|---:|---|
| [k20_c.txt](floor/k20_c.txt), p=127, multiplier 48 | 1,704 / 2,000 rows | 404 at 24; another 1,300 at 48 |
| [k20_b.txt](floor/k20_b.txt), p=127, multiplier 32 | 128 / 2,000 rows | 128 at 32 |
| Other tested rows in [floor](floor/) | 0 certified by this bounded checker | May include unresolved checks; not a no-go theorem |

A concrete d=24 row has exception residues up to signs (1,4,6,8,9), stock capacity **24**. At d=48 a different real row has (4,8,9,10,16,23), capacity **49**, so the idea works even with one unit of overlap slack. Neither can cover its shift group. A second exact implementation built each mask by testing each j directly, then enumerated reachable unions in another order. It independently confirmed **all 144 distinct closing signatures**.

These archives are sampled and can repeat classes or contain tight rows. They must not be used to estimate a full-gate pass rate. This does not close p=127, prove a lower analytic bound, or improve any prime budget today. The stock dyadic ladders were not generically solved. The strongest observed application is to the mixed chain.

## Handoff

1. In [math.rs](../tools/solver/src/math.rs) keep the old O(n) test first. On old-test failure with 0≤capacity−d≤4 and at most nine exceptions, consult a memo indexed by (k,d,sorted signed-folded v_i mod d). Start with d=24,32,48. Keep repetitions. Stock symmetry and speed permutations remain valid. Fix one translate using global time translation; for a cache miss, branch on an uncovered j with the fewest placements. Unknown, time budget or a covering assignment means **no prune**.
2. Verify a tiny Lean mask recurrence: for each exception, choose one translate, OR into covered, demand that full cannot be reached. A checked list of reachable masks per level suffices; cardinality pruning with the remaining capacities is optional. Use the same proper-subset induction as the old W leaf. Do not silently emit an old `weightedShift` certificate for a new shape leaf.
3. Run matched hard `k=20 p=127` shards with mixed chain 3,2,2,2,2; compare lift nodes and CPU seconds, plus full verdict and base cover hash. Also use a dyadic control where these data predict little benefit. Measure the value of pruning at level 24 versus checking level 48 only. Do not change the prime budget until full shard replay and the proof wrapper accept the new leaf.
4. Only if those pass, extend to partial covers: allow every possible residue of an unknown runner in the same finite relaxation. A branch is prunable only if *every* completion fails. The archive result did not use partial covers.

## Exact replay from repository root

Extract the Python block, e.g. `awk '/^```python$/{p=1;next} /^```$/{if(p)exit} p' ideas/COSET_SHAPE_WSHIFT.md | python3 -B`. It is stdlib-only and checks the archived data in place.

```python
def bc(x):return bin(x).count('1')
from pathlib import Path
from functools import lru_cache
from math import gcd
from collections import Counter
@lru_cache(None)
def shifts(k,d,v):
 g=gcd(d,v); h=d//g; l=(2*h+k-1)//k
 inv=pow(v//g,-1,h)
 return tuple(sum(1<<(x+h*j) for i in range(l) for j in range(g) for x in [((a+i)*inv)%h]) for a in range(h))
@lru_cache(None)
def pack(k,d,slopes):
 # True means a covering exists even with independent phases
 full=(1<<d)-1
 opts=[shifts(k,d,x) for x in slopes]
 lens=[bc(x[0]) for x in opts]
 slack=sum(lens)-d
 if slack<0:return False
 if len(opts)>9 or d>70 or slack>4:return None
 ix=[[tuple(o for o in os if o>>j&1) for j in range(d)] for os in opts]
 nodes=0
 @lru_cache(None)
 def rec(left,u):
  nonlocal nodes
  nodes+=1
  if nodes>3500:raise OverflowError
  if not u:return True
  miss=bc(u)
  ids=[i for i in range(len(opts)) if left>>i&1]
  if not ids:return False
  waste=sum(lens[i] for i in ids)-miss
  if waste<0:return False
  best=None; js=u
  while js:
   bit=js&-js; j=bit.bit_length()-1; js-=bit
   seen=set(); cand=[]
   for i in ids:
    if opts[i] in seen:continue
    seen.add(opts[i])
    for c in ix[i][j]:
     if bc((c&u))>=lens[i]-waste:cand.append((i,c))
   if not cand:return False
   if best is None or len(cand)<len(best):best=cand
  return any(rec(left^(1<<i),u&~c) for i,c in best)
 # fix translation of first shape, global shifts preserve cover existence
 try:return rec(((1<<len(opts))-1)^1,full&~opts[0][0])
 except OverflowError:return None
stats=Counter()
win={}
breakdowns=Counter()
proofs=set()
for file in sorted(Path('ideas/floor').glob('*.txt')):
 for ln in file.read_text().splitlines():
  tok=ln.split()
  if len(tok)!=4:continue
  try:n,p,m=map(int,tok[:3]);a=list(map(int,tok[3].split(',')))
  except ValueError:continue
  if len(a)!=n:continue
  ds=[d for d in range(2,min(m,70)+1) if m%d==0]
  pat=[(d,tuple(sorted(min(v%d,(-v)%d) for v in a if v%d))) for d in ds]
  if any(z and sum(bc(shifts(n+1,d,t)[0]) for t in z)<d for d,z in pat):continue
  stats[file.name,'stock passes']+=1
  for d,z in pat:
   if not z:continue
   if not any(v%d==0 for v in a):continue
   r=pack(n+1,d,z)
   if r is None:stats[file.name,'unknown']+=1
   if r is False:
    stats[file.name,'new closes']+=1
    breakdowns[file.name,n,p,m,d]+=1
    proofs.add((n+1,d,z))
    win.setdefault((n,p,m,d),(a,z))
    break

def independent(k,d,z):
    opts=[]
    for v in z:
        # Build masks by testing each original residue j, no inverse arithmetic.
        g=gcd(d,v); h=d//g
        limit=(2*h+k-1)//k
        os={sum(1<<j for j in range(d) if ((j*(v//g)-a)%h)<limit) for a in range(h)}
        opts.append(tuple(sorted(os)))
    opts.sort(key=lambda os:(-bc(os[0]),len(os)))
    # Fix the first shape by time-translation; each individual shape can be translated to it.
    states={opts[0][0]}
    rem=sum(bc(os[0]) for os in opts[1:])
    for os in opts[1:]:
        rem-=bc(os[0])
        states={a|b for a in states for b in os if bc(a|b)+rem>=d}
    return ((1<<d)-1) in states
for k,d,z in sorted(proofs):
    assert not independent(k,d,z),(k,d,z)
assert len(proofs)==144 and stats['k20_c.txt','new closes']==1704
assert stats['k20_b.txt','new closes']==128
print('confirmed independent certificates',len(proofs))
print('closing rows by divisor',sorted(breakdowns.items()))
for key,val in sorted(win.items()):print(key,val[1], 'cap',sum(bc(shifts(key[0]+1,key[3],u)[0]) for u in val[1]))
```
