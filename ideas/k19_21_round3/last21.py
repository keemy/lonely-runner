"""Trial extra N2 round after 720 at the reduced NQ floor."""
from boost_retry import e, F
from concurrent.futures import ProcessPoolExecutor
import time,sys
def solve(i):
    b=F('718.75')
    cfg=e.K_CONFIGS[21]
    d=cfg['D']
    nq=e.compute_nq_floor(d,b)[0]
    lo,hi=e.build_w_grid_for_round(20,False)[i]
    active=e.build_n2_caps(20,14)[1]
    args=(20,14,active,lo,hi,F(720),b-F('0.01'),b,nq,cfg['facs'],cfg['subset_dmax'],
          e.e0.synthesize_calc_table_for_n(20),{s:e.ps.pdd_loss_log(d,s) for s in range(2,21)},True,d)
    return e._solve_region_worker(args)
def probe(i):
    start=time.monotonic()
    try:r=solve(i)
    except RuntimeError as exc:
        print(i,'failed',str(exc),flush=True)
        return
    print(i,r['lo'],r['hi'],'layers',len(r['layers']),'seconds',round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=3) as ex:
        list(ex.map(probe,map(int,sys.argv[1:])))
