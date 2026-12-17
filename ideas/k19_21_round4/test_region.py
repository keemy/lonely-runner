"""Isolated N2 requests at a reduced floor. --trace shows the first failed group."""
from screen import *
import os, pickle
from contextlib import redirect_stdout
def config():
    if os.getenv('DIGITS'):
        src=inspect.getsource(e.solve_interval_n2)
        assert 'rat_floor_sig(x, sig=2)' in src
        src=src.replace('rat_floor_sig(x, sig=2)', 'rat_floor_sig(x, sig=4)')
        e.__dict__['newsrc']=src
    else:e.__dict__['newsrc']=inspect.getsource(e.solve_interval_n2)
    src=e.newsrc
    if os.getenv('TRACE'):
        src=src.replace('if ci is None:\n                    return None','if ci is None:\n                    print("block",w_lo,w_hi,r,n-sm_i,dc_i,tail_le_ctx,ge_list,flush=True)\n                    return None').replace('        else:\n            return None\n    ov_cell','        else:\n            print("block",w_lo,w_hi,r,n-sm_m,dc_m,tail_le_ctx,ge_list,flush=True)\n            return None\n    ov_cell')
    exec(compile(src,'region','exec'),e.__dict__)
    tune(int(os.getenv('STEPS','5')))
    if os.getenv('GE'): e.STAGE1_TAIL_CUTS=[(int(x.split(',')[0]),F(x.split(',')[1])) for x in os.getenv('GE').split()]
def run(case):
    k,floor,bp,b,i=case
    cfg=e.K_CONFIGS[k];n=k-1
    nq=e.compute_nq_floor(D,floor)[0]
    lo,hi=e.build_w_grid_for_round(n,False)[i]
    active=cells(k)
    args=(n,cfg['r_hi'],active,lo,hi,bp,b-F('0.01'),b,nq,cfg['facs'],cfg['subset_dmax'],e.e0.synthesize_calc_table_for_n(n),{s:e.ps.pdd_loss_log(D,s) for s in range(2,n+1)},True,D)
    try:reg=e._solve_region_worker(args)
    except RuntimeError as exc:
        print('FAIL',case,exc,flush=True)
        return
    print('PASS',k,floor,bp,b,i,[(z['s_cut'],str(z['w_cut']),len(z['chains'])) for z in reg['layers']],flush=True)
    if os.getenv('SAVE'):
        (Path(os.environ['SAVE'])/f'{k}_{i}.pkl').write_bytes(pickle.dumps((case,reg)))
    return reg
if __name__=='__main__':
    k=int(sys.argv[1])
    jobs=[(k,*map(F,sys.argv[2:5]),int(i)) for i in sys.argv[5:]]
    with ProcessPoolExecutor(max_workers=int(os.getenv('JOBS','2')),initializer=config) as ex:
        list(ex.map(run,jobs))
