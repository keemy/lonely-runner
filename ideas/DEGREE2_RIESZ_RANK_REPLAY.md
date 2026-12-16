# Degree-two Riesz rank promotion: a 5.728-nat drop in one live k=18 cell

**Status (2026-12-16):** demonstrated on the k=18 N2 **rank-5,
support-7** cell. Exact rational replay of all 45 archived Genum
orbits at or below the current Gram cap of 272, across all 35 final
proof strata:

| Scope | Existing replay | With rank promotion | Change |
| --- | ---: | ---: | ---: |
| Complete archived (5,7) cell, all W/tail strata | 466.284603 | 460.556190 | **−5.728413 nats** |
| Hardest original orbit (Gram 272) | 466.284603 | 460.037182 | −6.247421 |
| Real orbit (Gram 259) | 465.868324 | 456.964918 | −8.903406 |
| Whole k=18 bound | 466.50 target | 466.50 target | **no change** |

This is a fixed-chain arithmetic replay on the current certificates,
not a new Lean build or a smaller prime list. All old PDD premises
and prefix-floor proofs are retained. Other cells still bind. No
modular solver speedup is claimed.

The [block shortcut](DEGREE2_RIESZ_BLOCKS.md) is not the useful part.
An exact orthogonal-projector check found that **none of the 285
archived Genum entries** from n=17..20 have the block hypothesis
(the largest connected component is always 6 or 7). The criterion
below instead works on the exact frequency set *inside a given
archived row space*, and forces an extra relation when that set
cannot explain the full orbit.

## How it is used

Let U be the row space of the known integer relations in an orbit
representative A. For t in [0,1), set y_i(t)=sin²(π v_i t) and let
w=tan²(π/(n+1)). Take exponents d_i in {1,2}, assigning degree two
only on a selected subset T of the seven supported coordinates.
Use

    F(t) = prod_i y_i^d_i
           - w sum_i (1-y_i)y_i^(d_i-1) prod_(j!=i) y_j^d_j.

F is nonpositive whenever any runner is at distance <=1/(n+1);
factor the product away from its zeros, and extend by continuity.
After multiplying each coordinate by 4^d_i, the Fourier arrays are:

| degree | base y^d | correction (1-y)y^(d-1) |
| --- | --- | --- |
| 1 | (−1, 2, −1) | (1, 2, 1) |
| 2 | (1, −4, 6, −4, 1) | (−1, 0, 2, 0, −1) |

The mean along the integer speed orbit sums just frequencies m with
m·v=0. Restrict this sum to the frequencies in U. If the restricted
mean is strictly positive but there is no strict witness, then an
omitted negative Fourier term exists, giving an extra integer row
m outside U, with |m_i|<=d_i. In these dimensions the correction
bracket is positive at every frequency (each correction/base ratio
is <=1 and nw<1), so such a row is odd. If the odd-ternary rank is
already exactly r, the new row has a ±2 somewhere. The rank-promotion
calculation does not require that last fact.

### The step that makes it pay

Do **not** bound the new row by its full Euclidean norm while independently
assigning it the old support size. Split by the number e of nonzeros
on previously unsupported coordinates. Their coefficients are ±1.

1. For each allowed mask T compute the restricted Fourier mean
   exactly. Only 5^r possible pivot-coordinate tuples need testing;
   RREF reconstructs the candidate frequencies in U.
2. Bound the squared residual of the **supported** part by
   C=max(z^T P z) on the box |z_i|<=d_i, where P projects onto the
   kernel of A on its supported columns. It suffices to check the
   box corners by convexity. Choose the positive-mean mask with
   smallest C.
3. For each e=0,...,10, the augmented basis has rank 6, support
   **7+e**, and Gram determinant at most **g(C+e)**. The determinant
   identity follows from a Schur complement; the e new coordinates
   are already orthogonal to U. This couples support to determinant.
4. For each existing final W/tail stratum, pick any rank-6 chain whose
   determinant cap is >=g(C+e) and whose sMax covers n-(7+e). If
   none works, retain the old rank-5 bound for that branch. When a
   chain is valid, keep its old Stage-2 witnesses and prefix floors,
   and use the smaller Gram in the final covolume estimate. The
   resulting log adjustment is (n/2) log(g(C+e)/dCell); for the old
   chain it is (n/2) log(g/dCell). Take the maximum over e and strata.
   The generic cell-soundness theorem in `QuarticN2Kernel.lean`
   uses independent integer relations with Gram and support bounds;
   do not use an odd-ternary cap to bound the new rank-6 Gram.

For example, on the real g=272 orbit: doubling support indices
(2,3,6) (one-based) gives restricted score H/Z=2129/67 and positive
mean by an exact rational comparison. The core residual maximum is
163/17, so each branch can use D<=272(163/17+e) with support 7+e.
Existing rank-6 chains then cap that orbit at 460.037182 across all
35 strata, not merely at a favorable W value. The new worst orbit
in the cell is g=216 at 460.556190.

## Replay and integration bar

Run from the repo root:

    awk '/^~~~python$/{on=1;next} /^~~~$/{on=0} on' ideas/DEGREE2_RIESZ_RANK_REPLAY.md | python3 -B

The checker uses only Python's standard library, archived Genum
basis rows and the generated k=18 N2 chain constants. It certifies
the final log comparisons by rational series bounds. It does not
take any Theorem-K refutation flag in the archived JSON as an
assumption. A fresh pure native Genum enumeration returned 10
profiles, 157 orbits, and max Gram 963 before the live cap of 272.
The fresh signed-permutation orbit signatures matched the archive
exactly: 157/157 overall and 45/45 under the live cap, zero extras
or missing signatures. The comparison did not run any Theorem-K refuter.

If this is considered for Lean, start with this one cell: prove the
degree-one/two Fourier identity and the Schur/support inequality,
export a small exact mask/Gram table by orbit, and keep the existing
fixed-prefix witnesses. Only extend it to other frontier cells
when a replay on their actual surviving orbits moves the *whole*
bound or removes a gate. The 5.728 nats above are not interchangeable
with 5.728 nats of prime credit.

## Self-contained replay

~~~python
#!/usr/bin/env python3
"""Exact replay of two archived rank-five, support-seven Genum entries.
Run from the lonely-runner root (stdlib only). No Lean build or writes.
"""
from fractions import Fraction as F
from itertools import product, permutations
from pathlib import Path
from math import prod
import json
import re

N=17
SCALE=10**8

from itertools import combinations
from math import lcm
from functools import lru_cache
from time import monotonic

def rref(rows):
    a=[list(map(F,row)) for row in rows]; piv=[]
    for j in range(len(a[0])):
        r=len(piv)
        s=next((i for i in range(r,len(a)) if a[i][j]),None)
        if s is None: continue
        a[r],a[s]=a[s],a[r]
        c=a[r][j]; a[r]=[x/c for x in a[r]]
        for k in range(len(a)):
            if k!=r:
                c=a[k][j]
                a[k]=[x-c*y for x,y in zip(a[k],a[r])]
        piv.append(j)
        if len(piv)==len(a): break
    return a

def determinant(g):
    return sum((-1)**sum(p[i]>p[j] for i in range(len(g)) for j in range(i+1,len(g)))
        *prod(g[i][p[i]] for i in range(len(g))) for p in permutations(range(len(g))))

def relations(rows):
    a=rref(rows)
    D=lcm(*(x.denominator for row in a for x in row))
    a=[[int(D*x) for x in row] for row in a]
    for m in product(range(-2,3), repeat=len(a)):
        v=tuple(sum(x*row[j] for x,row in zip(m,a)) for j in range(len(a[0])))
        if any(abs(x)>2*D or x%D for x in v):continue
        yield tuple(abs(x)//D for x in v)

def kernel(rows):
    r=len(rows); a=len(rows[0])
    gram=[[sum(x*y for x,y in zip(u,v)) for v in rows] for u in rows]
    B=rref([row+[int(i==j) for j in range(r)] for i,row in enumerate(gram)])
    P=[[F(i==j)-sum(rows[u][i]*B[u][r+v]*rows[v][j] for u in range(r) for v in range(r))
          for j in range(a)] for i in range(a)]
    D=lcm(*(x.denominator for row in P for x in row))
    return [[int(D*x) for x in row] for row in P],D

@lru_cache(None)
def weights(a,mask):
    ds=[1+(mask>>j&1) for j in range(a)]
    pairs=list(combinations(range(a),2))
    vectors=[(ds[0],)+tuple(s*d for s,d in zip(signs,ds[1:]))
        for signs in product((-1,1),repeat=a-1)]
    return ds,pairs,[[2*v[i]*v[j] for i,j in pairs] for v in vectors]

def residual(P,D,mask):
    ds,pairs,coeffs=weights(len(P),mask)
    pp=[P[i][j] for i,j in pairs]
    diag=sum(P[i][i]*x*x for i,x in enumerate(ds))
    return F(diag+max(sum(x*y for x,y in zip(row,pp)) for row in coeffs),D)

def scores(n,a,rel):
    # 3*D/C is integer in the two one-coordinate frequency dictionaries.
    C={1:[2,-1],2:[6,-4,1]}
    R={1:[3,-3],2:[1,0,-3]}
    rel=[(v,sum(1<<i for i,x in enumerate(v) if x==2)) for v in rel]
    for mask in range(1<<a):
        ds,_,_=weights(a,mask)
        z=h=0
        for v,needed in rel:
            if needed&~mask:continue
            term=prod(C[t][s] for t,s in zip(ds,v))
            z+=term
            h+=term*(3*(n-a)+sum(R[t][s] for t,s in zip(ds,v)))
        assert z>0
        yield mask,F(h,3*z)
def qrat(s):
    return F(s.replace(": ℚ","").replace("(","").replace(")","").replace(" ",""))

stage=re.compile(r"⟨(\d+), (\d+), (\d+), ([^,]+), \[([^\]]+)\], \[[^\]]+\], \[([^\]]+)\], ([^,]+), ⟨")
cell=re.compile(r"def (\S+) : QuarticCellChainN2Cert := ⟨\.(\w+), (\d+), (\d+), (\d+), (\d+),")
root=Path("LonelyRunner/Sieve")
rounds=re.findall(r"^def round_n2_17_(\d+) : N2ShardedRound", (root/"StagedCellsN2Delta18.lean").read_text(),re.M)
rd=int(rounds[-1])
groups={}
for p in root.glob("StagedCellsN2Delta18_Shard*_C*.lean"):
    for l in p.open():
        c=cell.match(l)
        if not c or not c[1].startswith(f"cell_r{rd}_"): continue
        row=list(stage.finditer(l))[-1]
        r,m=map(int,row.group(1,2)); D=int(c[5]); s=int(c[6])
        X=qrat(row[4]); P=F(int(row[6].split(",")[-1]),SCALE**m)
        groups.setdefault(c[1].rsplit("_c",1)[0],[]).append((r,D,s,X/(4*N*N*P),c[1]))

def choices(rows,r,a,g):
    return [(ratio*F(g,D),name) for R,D,s,ratio,name in rows if R==r and D>=g and s>=N-a]

def log_unit(x, terms=22):  # x in [1,2]; exact enclosure
    y=(x-1)/(x+1)
    v=2*sum(y**(2*k+1)/F(2*k+1) for k in range(terms))
    return v,v+2*y**(2*terms+1)/((2*terms+1)*(1-y*y))

def log_interval(x):
    k=x.numerator.bit_length()-x.denominator.bit_length()
    y=x/F(2)**k
    if y<1: k-=1; y*=2
    assert 1<=y<2 and k>=0
    l,u=log_unit(y)
    a,b=log_unit(F(2))
    return F(N,2)*(l+k*a),F(N,2)*(u+k*b)

data=json.loads(Path("tools/genum/genum_caps_k18_k21.json").read_text())
archive=next(c["surviving_orbits"] for c in data["n17"]["cells"] if c["r"]==5 and c["a"]==7)
x=F(355,113*(N+1)); w=((x-x**3/6+x**5/120)/(1-x*x/2+x**4/24-x**6/720))**2
assert len(groups)==35

D0=272
raw=[o for o in archive if 0<o["g_sat"]<=D0]
assert len(raw)==45
actual=[]
x=F(355,113*(N+1))
w=((x-x**3/6+x**5/120)/(1-x*x/2+x**4/24-x**6/720))**2
assert N*w<1
for o in raw:
    g=o["g_sat"]; A=o["sample_basis"]; a=7; r=5
    gram=[[sum(x*y for x,y in zip(u,v)) for v in A] for u in A]
    assert determinant(gram)==g
    z=dict(scores(N,a,relations(A))); P,D=kernel(A)
    options=[(residual(P,D,mask),mask,score) for mask,score in z.items() if score*w<1]
    p,mask,score=min(options,default=(None,None,None))
    assert p is not None
    old=[]; new=[];
    for key,C in groups.items():
        ref=min(choices(C,r,a,g))
        if p is not None:
            by_s=[]
            for s in range(N-a+1):
                # Actual norm of residual off the old row space couples to support.
                dnew=g*(p+s)
                by_s.append(min([ref]+choices(C,r+1,a+s,dnew)))
            via_core=max(by_s)
        else:
            via_core=ref
        old.append((ref[0],key));new.append((via_core[0],key))
    actual.append((max(old),max(new),g,mask,score,p))
worst0=max(t[0] for t in actual); worst1=max(t[1] for t in actual)
L,U=log_interval(worst0[0]); l,u=log_interval(worst1[0])
assert F("466.28460")<L<=U<F("466.28461")
assert F("460.55618")<l<=u<F("460.55620")
assert L-u>F("5.7284")
assert sum(t[0][0]>t[1][0] for t in actual)==45
print("45/45 admitted archive entries improved across 35 proof strata")
print("conditional cell maxima:",float(L),float(u))
print("before",worst0[1],"after",worst1[1])
for g in (154,216,259,272):
 for O,V,G,m,sc,p in actual:
  if G==g:print(g,m,str(sc),p,float(log_interval(O[0])[0]),float(log_interval(V[0])[1]))
~~~
