#!/usr/bin/env python3
"""Replay ten archived k=18, p=625 lift obligations using two SAT stages.

Requirements: Python 3, numpy, python-sat. Examples:
  python k18_p625_split_sat.py all cadical195
  python k18_p625_split_sat.py all glucose4
  python k18_p625_split_sat.py 1 cadical195

The ten level-1 covers, in their archived order, replay hash
6ccfe2623126f79cb11ea652e0a291f4 under the repository's additive L1 hash.
This script completes the *lifting* obligations for that recorded set, not
a proof of completeness of the base-cover search. It does not modify the
repository or fleet. It is not a Lean proof.

Soundness of the split: a tuple with no witness on Q=56250 has a projection
with no witness on M=11250, since t/M is 5t/Q. Exactly one master Boolean
choice per speed specifies this projection. Adding a blocking clause for a
complete projected assignment is sound only after an exact last-digit
subproblem closes. The subproblem searches all remaining digits, not a
sample. It may stop early on UNSAT using only a subset of time constraints
(a relaxation); otherwise it inserts every needed time constraint.

Anchor symmetry: first speed is a unit mod 3125 and is 1 mod 625. Using CRT,
multiply all speeds by a unit congruent to 1 mod 625 that makes the first
speed 1 mod 3125 and gcd(first speed,18) mod 18. Every possible unit orbit
still has a representative, including nonunits mod 18. The master includes
all six gcd classes; the last-digit check fixes the unique direct lift with
that normalization.

The master also imposes the project's necessary prime few-exception limits
for d=2,3,5, using its usual d-shifts. This verifier uses no composite
weighted-shift cuts; an actual SAT assignment is verified on the full grid
and reported as a survivor rather than silently discarded.
"""
import itertools, math, os, sys, time
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
ROOT_TEXT = """1,125,126,87,288,287,251,263,212,88,38,213,37,163,62,162,249
1,125,126,87,288,287,251,163,38,37,212,88,162,213,124,249,1
1,125,126,87,288,287,251,163,38,37,212,88,162,213,124,249,13
1,125,126,87,288,287,251,163,38,37,212,88,162,213,124,249,28
1,125,126,87,288,287,251,163,38,37,212,88,162,213,124,249,32
1,125,126,87,288,287,251,163,38,37,212,88,162,213,124,249,37
1,125,126,87,288,287,251,163,38,37,212,88,162,213,124,249,38
1,125,126,87,288,287,251,163,38,37,212,88,162,213,62,249,218
1,125,126,87,288,287,251,163,38,37,212,88,162,213,62,249,238
1,125,126,87,288,287,251,163,38,37,212,88,162,213,62,249,278"""
roots = [list(map(int,line.split(","))) for line in ROOT_TEXT.splitlines()]
k=18;p=625;M=18*p;Q=5*M
solver = sys.argv[2] if len(sys.argv) > 2 else "cadical195"
MASK64 = (1 << 64) - 1
ARCHIVED = "6ccfe2623126f79cb11ea652e0a291f4"
def mix(x):
    x = ((x ^ (x >> 30)) * 0xbf58476d1ce4e5b9) & MASK64
    x = ((x ^ (x >> 27)) * 0x94d049bb133111eb) & MASK64
    return x ^ (x >> 31)

def orbit_hash(root):
    a, b = 0x243f6a8885a308d3 ^ ((k-1) << 32) ^ p, 0x13198a2e03707344 ^ (p << 32) ^ (k-1)
    for v in sorted(root):
        a = mix(a ^ ((v * 0x9e3779b97f4a7c15) & MASK64))
        b = mix(b ^ ((v * 0xd1b54a32d192ed03 + 0x517cc1b727220a95) & MASK64))
    return (mix(b ^ 0xa0761d6478bd642f) << 64) | mix(a ^ 0xe7037ed1a0b428db)

def check_roots():
    assert len(roots)==10
    actual = f"{sum(map(orbit_hash,roots)) % (1 << 128):032x}"
    assert actual==ARCHIVED,(actual,ARCHIVED)
    for v in roots:
        assert v[0]==1 and len(v)==k-1 and all(0<x<p for x in v)
        assert math.prod(v)%p
        assert mask(np.arange(1,p//2+1),np.array(v,dtype=np.int64),p).any(axis=1).all()
    print("L1 HASH",actual,flush=True)
def mask(times,speeds,q,threshold=k):
    rr=times[:,None]*speeds[None,:]%q
    return threshold*np.minimum(rr,q-rr) < q

def keys(pool,A):
    X=[np.array([pool.id((i,j)) for j in range(len(row))],dtype=int) for i,row in enumerate(A)]
    off=np.r_[0,np.cumsum(list(map(len,A)))]
    return X,np.concatenate(X),off

def exactly(sol,pool,X):
    for row in X:
        sol.add_clause(row.tolist())
        sol.append_formula(CardEnc.atmost(row.tolist(),bound=1,vpool=pool,encoding=EncType.seqcounter).clauses)

def masks_encode(A, TV, modulus):
    return mask(TV,np.array(list(itertools.chain.from_iterable(A)),dtype=np.int64)%modulus,modulus)
def nontrivial(B,off):
    return ~np.logical_or.reduce([B[:,i:j].all(axis=1) for i,j in zip(off,off[1:])])
def prep_lift(base):
    A=[list(range(int(v),Q,M)) for v in base]
    A[0]=[v for v in A[0] if v%3125==1]
    assert len(A[0])==1 and all(A)
    pool=IDPool(); XX,J,O=keys(pool,A); return A,pool,XX,J,O

def check_lift(base, max_loop=14):
    A,pool,XX,J,O=prep_lift(base)
    T=np.arange(1,Q//2+1); T=T[T%5!=0]
    Y=masks_encode(A,T,Q); Y=Y[nontrivial(Y,O)]
    width=Y.sum(axis=1); order=np.argsort(width,kind="stable")
    used=set()
    for d in (2,3,5):assert sum(x%d!=0 for x in base)>=(d-1)//((2*d-1)//k+1)+1
    t0=time.monotonic()
    with Solver(name=solver) as sat:
        exactly(sat,pool,XX)
        def add(Ts):
            for i0 in Ts:
                if i0 not in used:
                    sat.add_clause(J[Y[i0]].tolist()); used.add(i0)
        add(order[:512])
        for _ in range(max_loop):
            if not sat.solve():return False,len(used),time.monotonic()-t0
            mod=set(i for i in sat.get_model() if i>0)
            options=[next(j for j,i in enumerate(row) if i in mod) for row in XX]
            sel=[int(O[j])+v for j,v in enumerate(options)]
            uncovered=np.flatnonzero(~Y[:,sel].any(axis=1))
            if len(uncovered)==0:
                vals=[a[j] for a,j in zip(A,options)]
                return vals,len(used),time.monotonic()-t0
            else:
                add(uncovered[np.argsort(width[uncovered],kind="stable")[:96]])
        # Completeness fallback: add every remaining time.
        add(order)
        if sat.solve():
            mod=set(i for i in sat.get_model() if i>0)
            options=[next(j for j,i in enumerate(row) if i in mod) for row in XX]
            vals=[a[j] for a,j in zip(A,options)]
            return vals,len(used),time.monotonic()-t0
        return False,len(used),time.monotonic()-t0

def solve(key):
    started=time.monotonic()
    V=roots[key]
    A=[list(range(v,M,p)) for v in V]
    # Preserve the root mod 625. Choose the anchor mod 18 up to units; its 5-adic part can be fixed last.
    A[0]=[v for v in A[0] if v%18==math.gcd(v,18)%18]
    pool=IDPool(); XX,J,O=keys(pool,A)
    Tv=np.arange(1,M//2+1)
    Y=masks_encode(A,Tv,M)
    Y=Y[nontrivial(Y,O)]
    attempts=0
    with Solver(name=solver) as sat:
        exactly(sat,pool,XX)
        for b in Y:
            sat.add_clause(J[b].tolist())
        for d in (2,3,5):
            mc=(d-1)//((2*d-1)//k+1)+1
            L=[v for v in range(k-1) if any(x%d for x in A[v])]
            if len(L)==k-1 and all(all(x%d for x in A[j]) for j in L):continue
            for Js in itertools.combinations(range(k-1),mc-1):
                sat.add_clause([int(y) for j in L if j not in Js for a,y in zip(A[j],XX[j]) if a%d])
        while sat.solve():
            attempts+=1
            mod=set(i for i in sat.get_model() if i>0)
            choices=[next(j for j,i in enumerate(row) if i in mod) for row in XX]
            base=[int(a[j]) for a,j in zip(A,choices)]
            lift,_,_=check_lift(base)
            if lift:
                t=np.arange(1,Q//2+1)
                assert mask(t,np.array(lift,dtype=np.int64),Q).any(axis=1).all()
                print("SURVIVOR",key,lift,flush=True);return 1
            sat.add_clause([-int(row[j]) for row,j in zip(XX,choices)])
        print("UNSAT",key,solver,"last_digit_subproblems",attempts,"sec",round(time.monotonic()-started,3),flush=True)
        return 0
if __name__=="__main__":
    check_roots()
    S0=time.monotonic()
    target=range(10) if len(sys.argv)<2 or sys.argv[1]=="all" else [int(sys.argv[1])]
    failed=sum(solve(i) for i in target)
    print("TOTAL",len(target)-failed,"/",len(target),"sec",round(time.monotonic()-S0,3),flush=True)
    sys.exit(int(failed>0))


