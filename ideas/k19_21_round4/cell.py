from screen import *
import os
def cell(k,bf,bp,b,lo,hi,r,a,d,show=False,ge=(),tail=None):
    n=k-1
    cfg=e.K_CONFIGS[k]
    ew.BASE_LCM_D=D
    nq=e.compute_nq_floor(D,bf)[0]
    src=inspect.getsource(e.solve_interval_n2)
    if os.getenv("DIGITS"):src=src.replace('rat_floor_sig(x, sig=2)','rat_floor_sig(x, sig=4)')
    src=src.split('    # Greedy same-rank')[0]
    if show:
        src=src.replace('s2_res, k_fail, use_idx = _try_fj(f_full)','s2_res, k_fail, use_idx = _try_fj(f_full)\n                        if k_fail: print(j,k_fail,round(float(f_prev)*1e6),round(float(f_full)*1e6),end=" | ")')
        src=src.replace('                if not progressed:', '                print("B",float(curr["B_stage"]), "goal",float(b_goal_in),flush=True)\n                if not progressed:')
    src+=f'    return solve_cell_n2({r},{a},{d},{n-a})\n'
    gl=e.__dict__.copy()
    exec(src,gl)
    t=time.monotonic()
    z=gl['solve_interval_n2'](n,cfg['r_hi'],[(r,a,d)],lo,hi,bp,b-F('.01'),b,nq,cfg['facs'],tail,ge,cfg['subset_dmax'],e.e0.synthesize_calc_table_for_n(n),{s:e.ps.pdd_loss_log(D,s) for s in range(2,n+1)},True)
    print(k,bf,bp,b,lo,hi,r,a,d,'tail',tail,'ge',ge,'sec',round(time.monotonic()-t,2),'FAIL' if z is None else ('PASS',len(z['rounds']),len(z['steps'])),flush=True)
    return z
if __name__=='__main__':
    tune(int(os.getenv('STEPS','5')))
    for x in sys.argv[1:]:
        k,bf,bp,b,lo,hi,r,a,d=x.split(',')
        cell(int(k),*map(F,[bf,bp,b,lo,hi]),*map(int,[r,a,d]),show=bool(os.getenv('TRACE')))
