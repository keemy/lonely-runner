"""Cover every N2 cell in Stage 1, including the overflow obligation.
Uses the current emitter to construct rational witnesses. No Stage 2 assumed."""
from screen import *
import os,csv
from functools import lru_cache
def target(k):return {19:535.9,20:621.5,21:715.5}[k]
def cover(job):
    k,i,steps,prec,s,wcut=job
    n=k-1
    rh=e.K_CONFIGS[k]['r_hi']
    lo,hi=e.build_w_grid_for_round(n,False)[i]
    lim=F(s,2)+wcut
    specs=ew.pareto_dedup_cells(n,cells(k))+[(rh,n-1-rh,ew.max_odd_le(n)**rh)]
    ranks=sorted({r for r,sm,d in specs})
    ct=e.e0.synthesize_calc_table_for_n(n)
    optimum={}
    W={}; sc={}
    @lru_cache(None)
    def f(upper,ge,j,sm):
        if not j:return ()
        prev=f(upper,ge,j-1,min(sm,j-2))
        pf=tuple(e.rat_floor_sig(x,sig=prec) for x in prev)
        fy,ent=e.synthesize_rpp_n2_entry(n,j,sm,lo,upper,ge,pf,sub_cache=sc)
        assert e._check_rpp_n2_entry_fj_bound_q(ent,fy,prev)
        return prev+(fy,)
    def branch(upper,ge=(),le=None):
        h=ew.compute_best_hw_all_ranks(n,ranks,lo,upper,ct,tail_le=le)
        # Per rank and sMax, a witness for a larger sMax may cover smaller sMax cells.
        out={}
        for r in ranks:
            best=None
            for rr,sm,d in sorted((z for z in specs if z[0]==r),key=lambda x:-x[1]):
                m=n-1-r
                if best is None or stage(n,h[r]['H_val'],r,d,best[1])>target(k)-0.1:
                    v=f(upper,ge,m,min(m-1,sm))
                    if best is None or stage(n,h[r]['H_val'],r,d,v)<stage(n,h[r]['H_val'],r,d,best[1]):
                        best=(sm,v)
                out[r,sm,d]=(stage(n,h[r]['H_val'],r,d,best[1]),best[0])
        return out
    raw=branch(hi)
    split=s>0 and lo<=lim
    if split:
        le=branch(min(hi,lim),le=(s,wcut))
        ge=branch(hi,((s,wcut),))
    else:le=ge=raw
    def top(x):
        key=max(x,key=lambda a:x[a][0])
        r,sm,d=key
        return [round(x[key][0],6),r,n-sm,d,x[key][1]]
    def failures(x):
        return [(r,n-sm,d,round(b,4)) for (r,sm,d),(b,_) in x.items() if b>target(k)-.01]
    return dict(k=k,i=i,lo=str(lo),hi=str(hi),count=len(raw),raw=top(raw),le=top(le),ge=top(ge),best=min(top(raw)[0],max(top(le)[0],top(ge)[0])),miss=failures(raw),cutmiss=failures(le)+failures(ge) if split else [])
if __name__=='__main__':
    steps,prec,s=map(int,sys.argv[1:4]);wc=F(sys.argv[4])
    jobs=[(k,i,steps,prec,s,wc) for i in range(28) for k in (19,20,21)]
    with ProcessPoolExecutor(max_workers=int(os.getenv('JOBS','2')),initializer=tune,initargs=(steps,)) as ex:
        for row in ex.map(cover,jobs):print(json.dumps(row),flush=True)
