# Improved SAT encoding for the final x c lift: j<=Q/2 (sign symmetry), dedupe identical clauses,
# drop clauses subsumed by a (j,s) clause with fewer literals is skipped (cheap version: exact dup only),
# and break the a -> lam*a symmetry: the first coordinate with a_i != 0 (in index order) takes value 1.
from oddlift_sat import kalign
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
def build2(v,Q,c,N,symbreak=True):
    n=len(v); var=lambda i,a: i*c+a+1
    cl=[]
    for i in range(n): cl+=CardEnc.equals([var(i,a) for a in range(c)],1,encoding=EncType.pairwise).clauses
    seen=set()
    for j in range(1,Q//2+1):
        ks=[kalign(v[i]*j%Q,Q,c,N) for i in range(n)]
        for s in range(1,c):
            sinv=pow(s,-1,c)
            lits=tuple(sorted(var(i,(-k*sinv)%c) for i,k in enumerate(ks) if k is not None))
            if lits in seen: continue
            seen.add(lits); cl.append(list(lits))
    top=n*c
    enc=CardEnc.atmost([var(i,0) for i in range(n)],bound=n-c,top_id=top,encoding=EncType.seqcounter)
    cl+=enc.clauses; top=max(top,enc.nv)
    if symbreak:
        # z_i = "all coords < i are zero". first nonzero coord must be 1: for each i: z_i & a_i!=0 -> a_i==1
        z=[top+1+i for i in range(n)]; top+=n
        cl.append([z[0]])
        for i in range(n):
            for a in range(2,c): cl.append([-z[i],-var(i,a)])
            if i+1<n:
                cl.append([-z[i],-var(i,0),z[i+1]])   # z_i & a_i==0 -> z_{i+1}
    return cl
def solve2(v,Q,c,N,symbreak=True):
    cl=build2(v,Q,c,N,symbreak)
    if any(len(x)==0 for x in cl): return False
    with Cadical153(bootstrap_with=cl) as S: return S.solve()
