"""Repack adjacent W chains inside one genuine N2 region at the reduced NQ."""
from replay import *
def part(x):
    lo,hi=x
    cfg=e.K_CONFIGS[21]
    n=20
    b=F('715.5')
    ew.BASE_LCM_D=D
    nq=e.compute_nq_floor(D,b)[0]
    args=(n,14,cells(21),lo,hi,F('718.75'),b-F('.01'),b,nq,cfg['facs'],None,[],cfg['subset_dmax'],e.e0.synthesize_calc_table_for_n(n),{s:e.ps.pdd_loss_log(D,s) for s in range(2,n+1)})
    v=e.solve_interval_n2(*args)
    print(lo,hi,'pass' if v else 'failed',flush=True)
    assert v is not None
    return v
if __name__=='__main__':
    os.environ.update(DIGITS='1',STEPS='10',TRACE='1')
    t=list(map(F,['1.75','1.80','1.85','1.925','2.10']))
    with ProcessPoolExecutor(max_workers=3,initializer=config) as ex:
        chains=list(ex.map(part,zip(t,t[1:])))
    region={'lo':t[0],'hi':t[-1],'layers':[dict(s_cut=0,w_cut=F(0),closeTailLe=False,chains=chains)]}
    with tempfile.TemporaryDirectory() as tmp:
        check((21,F('715.5'),F('718.75'),F('715.5'),19),region,Path(tmp))
