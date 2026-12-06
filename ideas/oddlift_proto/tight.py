# Test: add all-different binaries for "tight" parent times j (exactly c-1 aligned coords, none with k=0)
import sys, time, io, contextlib
sys.argv=['x']
exec(open('absorb_check.py').read().split('for (n,p,ell) in')[0])
import sat2
from oddlift_sat import kalign
from pysat.solvers import Cadical153
def extra(v,Q,c,N,slack):
    n=len(v); var=lambda i,a: i*c+a+1; cl=set(); nt=0
    for j in range(1,Q//2+1):
        ks=[(i,kalign(v[i]*j%Q,Q,c,N)) for i in range(n)]
        al=[(i,k) for i,k in ks if k is not None]
        if len(al)>c-1+slack: continue
        nt+=1
        # coordinate i with value a blocks shift s = -k*a^{-1}; a=0 blocks nothing unless k==0
        # if slack==0 and no k==0: each aligned coord must block a distinct shift -> forbid collisions and a=0
        if slack==0 and all(k!=0 for _,k in al):
            for (i,k) in al: cl.add((-var(i,0),))
            for x in range(len(al)):
                for y in range(x+1,len(al)):
                    (i,ki),(i2,k2)=al[x],al[y]
                    for a in range(1,c):
                        s=(-ki*pow(a,-1,c))%c
                        a2=(-k2*pow(s,-1,c))%c
                        cl.add(tuple(sorted((-var(i,a),-var(i2,a2)))))
    return [list(x) for x in cl], nt
for (n,p,ell) in [(20,167,8),(19,127,32),(20,211,32)]:
    with contextlib.redirect_stdout(io.StringIO()): v=build(n,p,ell,n+1)
    Q=ell*p
    for c in (5,7):
        if Q%c==0: continue
        base=sat2.build2(v,Q,c,n+1)
        ex,nt=extra(v,Q,c,n+1,0)
        for name,cl in (("base",base),("tight",base+ex)):
            t=time.time()
            with Cadical153(bootstrap_with=cl) as S: r=S.solve(); st=S.accum_stats()
            print(n,p,ell,c,name,"sat=",r,"tightj=",nt,"extra=",len(ex),f"t={time.time()-t:.3f}","confl=",st.get('conflicts'),flush=True)
