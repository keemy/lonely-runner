"""Recompute Stage 1 ceilings with the project's rational N2 routines, before Stage 2."""
from pathlib import Path
import sys,math,time,json,inspect
from fractions import Fraction as F
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0,str(Path('scripts').resolve()))
import emit_n2_delta_k18_21 as e
ew=e.ew
D=232792560
e.GENUM_N2_OVERRIDES[19].update({(5,a):779 for a in range(12,20)})
def cells(k):
    n=k-1
    return e.build_n2_caps(n,e.K_CONFIGS[k]['r_hi'])[1]
def stage(n,h,r,d,fs):
    x=e.rat_ceil_sig(F(4*n*n*d)/h,sig=7)
    st=ew.build_stage_row('hkz3',n,r,d,x,list(fs))
    return float(st['B_stage'])
_base=e.synthesize_rpp_n2_entry
def tune(steps):
    if steps==5:return
    src=inspect.getsource(_base)
    assert src.count('for _ in range(5):')==1
    exec(src.replace('for _ in range(5):',f'for _ in range({steps}):'),e.__dict__)
def calc(job):
    k,w,sm,steps,prec,ge=job
    n=k-1
    e.ew.BASE_LCM_D=D
    active=cells(k)
    ranks=[4,5,6,7,8,9]
    lo,hi=map(F,w.split(','))
    hw=ew.compute_best_hw_all_ranks(n,ranks,lo,hi,e.e0.synthesize_calc_table_for_n(n))
    levels=[]
    cache={}
    for j in range(1,n-1-min(ranks)+1):
        prev=tuple(e.rat_floor_sig(x,sig=prec) for x in levels)
        v,ent=e.synthesize_rpp_n2_entry(n,j,min(sm,j-1),lo,hi,ge,prev,sub_cache=cache)
        assert e._check_rpp_n2_entry_fj_bound_q(ent,v,prev)
        levels.append(v)
    rows=[]
    for r in ranks:
        a=n-sm
        d=max([z for b,c,z in active if b==r and c==a] or [0])
        if d: rows.append((r,d,stage(n,hw[r]['H_val'],r,d,levels[:n-1-r]),str(hw[r]['H_val'])))
    return dict(k=k,w=w,sm=sm,steps=steps,prec=prec,ge=[(s,str(v)) for s,v in ge],levels=list(map(str,levels)),rows=rows)
if __name__=='__main__':
    import os
    s=int(os.getenv('STEPS','5'))
    prec=int(os.getenv('PREC','2'))
    ge=list(reversed(e.STAGE1_TAIL_CUTS)) if os.getenv('GE') else []
    jobs=[(int(k),w,int(sm),s,prec,ge) for w in sys.argv[3:] for k in sys.argv[1].split(',') for sm in sys.argv[2].split(',')]
    with ProcessPoolExecutor(max_workers=int(os.getenv('JOBS','3')),initializer=tune,initargs=(s,)) as ex:
        for z in ex.map(calc,jobs):
            print(json.dumps(z),flush=True)
