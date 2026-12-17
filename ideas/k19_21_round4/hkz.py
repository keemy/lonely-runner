"""Does any failed HKZ lift survive if we delete every branch using a tail or adjacent constant of length at least four?
This is a sensitivity test only. No output here may be used as a certificate."""
from screen import *
from collections import Counter
from functools import lru_cache
def init():
    tune(10)
    def wrap(d,fn):
        @lru_cache(maxsize=20000)
        def limited(j,c,a,pf,f):
            if d==1:
                return all(e.lift_aniso1_branch_q(j,x,c,a,pf)>=f for x in range(j-1,max(j-4,-1),-1))
            return all(e.lift_aniso2_pair_q(j,x,y,c,a,pf)>=f for x in range(j-2,max(j-7,-1),-1) for y in range(x+1,j) if (j-x<=3 or (y-x in (2,3) and j-y<=3)))
        def traced(j,c,a,pf,f):
            ok=fn(j,c,a,pf,f)
            if not ok and j>=4:
                counts['rejected'+str(d)]+=1
                if limited(j,c,a,tuple(pf),f):
                    counts['survive'+str(d)]+=1
            return ok
        return traced
    e._lift_aniso1_ge=wrap(1,e._lift_aniso1_ge)
    e._lift_aniso2_ge=wrap(2,e._lift_aniso2_ge)
def trial(job):
    global counts
    k,i,sm,ge=job
    counts=Counter()
    lo,hi=e.build_w_grid_for_round(k-1,False)[i]
    calc((k,f'{lo},{hi}',sm,10,4,ge))
    return dict(k=k,i=i,sm=sm,cut=bool(ge),**counts)
if __name__=='__main__':
    jobs=[(k,i,sm,ge) for k in [19,20,21] for i in [6,12,17,19] for sm in [0,k-10,k-12] for ge in ([[],[(3,F(1,200))]] if i!=19 else [[]])]
    with ProcessPoolExecutor(max_workers=2,initializer=init) as ex:
        for row in ex.map(trial,jobs):print(json.dumps(row),flush=True)
