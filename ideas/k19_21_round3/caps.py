"""One-off cap substitutions in the emitter for the three failed boost regions."""
from boost_retry import e, run, F
from concurrent.futures import ProcessPoolExecutor
import sys

def attempt(job,save=None):
    cap,i=job
    old=e.build_n2_caps
    worker=e._solve_region_worker
    def patched(n,r):
        caps,active=old(n,r)
        assert n==19 and caps[5,12]==849
        caps[5,12]=cap
        return caps,[(x,y,caps[x,y]) for x,y,z in active]
    def keep(args):
        reg=worker(args)
        save.append(reg)
        return reg
    try:
        e.build_n2_caps=patched
        if save is not None:e._solve_region_worker=keep
        return run((20,(),F('624.75'),F(775),F(745),True,i,1))
    finally:
        e.build_n2_caps=old
        e._solve_region_worker=worker
if __name__=='__main__':
    cap=int(sys.argv[1])
    with ProcessPoolExecutor(max_workers=3) as ex:
        vals=list(ex.map(attempt,[(cap,int(i)) for i in sys.argv[2:]]))
    print('cap',cap,sum(vals),'of',len(vals),'closed')
