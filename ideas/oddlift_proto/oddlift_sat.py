# Exact SAT test: does a parent survivor v (witness-free mod Q=ell*q on the 1/Q grid) have a witness-free
# x c lift (c prime, gcd(c,Q)=1, c < N/2) that also passes few-except at c (>= c coords not divisible by c)?
# Structure: a_i = v_i mod c. Point (s,j) of the new grid (time s/c + j/Q) is blocked by i iff
#   ||a_i s/c + theta_ij|| < 1/N, theta_ij = v_i j / Q. Since 1/c > 2/N, at most one s per (i,j).
import sys, random, math
from fractions import Fraction
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def near(x, Q, N):           # ||x/Q|| < 1/N  (x int mod Q)
    x%=Q; return min(x,Q-x)*N < Q
def kalign(t, Q, c, N):      # k in Z_c with ||t/Q - k/c|| < 1/N, else None   (t = v*j mod Q)
    # compare c*t vs k*Q on common scale cQ: ||(c t - k Q)/(cQ)|| < 1/N
    for k in range(c):
        d=(c*t - k*Q)%(c*Q); d=min(d,c*Q-d)
        if d*N < c*Q: return k
    return None
def build(v, Q, c, N, few=True):
    n=len(v); var=lambda i,a: i*c+a+1
    cl=[]
    for i in range(n): cl+= CardEnc.equals([var(i,a) for a in range(c)],1,encoding=EncType.pairwise).clauses
    top=n*c
    for j in range(Q):
        ks=[kalign(v[i]*j%Q,Q,c,N) for i in range(n)]
        for s in range(1,c):
            sinv=pow(s,-1,c); lits=[]
            for i,k in enumerate(ks):
                if k is not None: lits.append(var(i,(-k*sinv)%c))
            cl.append(lits)   # empty clause => UNSAT immediately
    if few:
        enc=CardEnc.atmost([var(i,0) for i in range(n)], bound=n-c, top_id=top, encoding=EncType.seqcounter)
        cl+=enc.clauses
    return cl
def solve(v,Q,c,N,few=True):
    cl=build(v,Q,c,N,few)
    if any(len(x)==0 for x in cl): return False,None
    with Cadical153(bootstrap_with=cl) as S:
        ok=S.solve()
        if not ok: return False,None
        m=set(l for l in S.get_model() if l>0); n=len(v)
        a=[next(a_ for a_ in range(c) if i*c+a_+1 in m) for i in range(n)]
        return True,a
def lift(v,Q,c,a):           # CRT: w = v mod Q, w = a mod c
    return [(vi + Q*(((ai-vi)*pow(Q,-1,c))%c))%(Q*c) for vi,ai in zip(v,a)]
def witness_free(w,M,N):
    return all(any(near(x*j,M,N) for x in w) for j in range(1,M))
if __name__=="__main__":
    f=sys.argv[1]; c=int(sys.argv[2]); lim=int(sys.argv[3]) if len(sys.argv)>3 else 10**9
    seen=0; sat=0
    for line in open(f):
        n,p,ell,vs=line.split(); n=int(n); p=int(p); ell=int(ell); v=list(map(int,vs.split(','))); Q=ell*p; N=n+1
        ok,a=solve(v,Q,c,N)
        seen+=1
        if ok:
            sat+=1; w=lift(v,Q,c,a); assert witness_free(w,Q*c,N), "encoding bug"
            if sat<=3: print("SAT example a=",a)
        if seen>=lim: break
    print(f"{f} x{c}: parents={seen} with surviving x{c} lift={sat}")
