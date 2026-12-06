# Stage-1 counting filter for the x c lift: a parent time j whose "moving" near set has < c-1 coordinates
# can only be satisfied by an R-type coordinate (a_i = 0) in K0(j). Few-except allows <= n-c R-type coords.
# If the thin K0 sets need > n-c hitters (lower bound by greedy disjoint packing / exact via SAT card) -> UNSAT.
from oddlift_sat import kalign
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
def thin_sets(v,Q,c,N):
    n=len(v); S=set()
    for j in range(1,Q//2+1):
        k0=[]; mv=0
        for i in range(n):
            k=kalign(v[i]*j%Q,Q,c,N)
            if k is None: continue
            if k==0: k0.append(i)
            else: mv+=1
        if mv < c-1: S.add(tuple(k0))
    return S
def min_hit_exceeds(S,n,b):
    cl=[[i+1 for i in s] for s in S]
    if any(len(x)==0 for x in cl): return True
    enc=CardEnc.atmost(list(range(1,n+1)),bound=b,top_id=n,encoding=EncType.seqcounter)
    with Cadical153(bootstrap_with=cl+enc.clauses) as s: return not s.solve()
