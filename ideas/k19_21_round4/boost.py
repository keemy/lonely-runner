"""Replay early boost requests at the reduced NQ. Full current caps with optional rank-5 candidate."""
from screen import *
import os
sys.path.insert(0,str(Path('ideas/k20_round2').resolve()))
# Load by file path to avoid any similarly named local module.
import runpy
def job(t):
    k,b,bp,end,i,cap=t
    if cap:
        if k==21:e.GENUM_N2_OVERRIDES[20][5,10]=494
        e.GENUM_N2_OVERRIDES[k-1].update({(5,a):cap for a in range(11,k)})
    return runpy.run_path('ideas/k20_round2/boost.py')['run']((k,(),b,bp,end,True,i,1))
if __name__=='__main__':
    k=int(sys.argv[1]);b=F(sys.argv[2]);cap=int(sys.argv[3])
    schedule=[F(x) if x!='-' else None for x in sys.argv[4].split(',')]
    ids=list(map(int,sys.argv[5:])) or list(range(17))
    with ProcessPoolExecutor(max_workers=3) as pool:
        for bp,end in zip(schedule,schedule[1:]):
            out=list(pool.map(job,[(k,b,bp,end,i,cap) for i in ids]))
            print('SUMMARY',k,cap,str(bp),str(end),sum(out),len(ids),[i for i,ok in zip(ids,out) if not ok],flush=True)
