import sys, time, io, contextlib
sys.argv=['x']
exec(open('absorb_check.py').read().split('for (n,p,ell) in')[0])
import sat2
from pysat.solvers import Cadical153
for (n,p,ell) in [(19,127,32),(19,139,32),(20,211,32),(20,167,8)]:
    with contextlib.redirect_stdout(io.StringIO()): v=build(n,p,ell,n+1)
    if v is None: continue
    Q=ell*p
    for c in (3,5,7):
        if Q%c==0: continue
        t=time.time(); cl=sat2.build2(v,Q,c,n+1); te=time.time()-t
        t=time.time()
        with Cadical153(bootstrap_with=cl) as S: r=S.solve(); st=S.accum_stats()
        ts=time.time()-t
        print(f"n={n} p={p} l={ell} x{c} sat={r} clauses={len(cl)} enc={te:.3f}s solve={ts:.3f}s conflicts={st.get('conflicts')}",flush=True)
