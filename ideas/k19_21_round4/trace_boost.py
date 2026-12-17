"""Which cell actually blocks the low NQ boost? Candidate caps only when explicitly set."""
from test_region import *
import runpy
def trial(job):
    k,cap,i=job
    if cap:
        for a in range(11,k):
            e.GENUM_N2_OVERRIDES[k-1][5,a]=cap
    print('probe',k,cap,i,flush=True)
    bp,end,b=(775,745,'621.5') if k==20 else (920,860,'715.5')
    fun=runpy.run_path('ideas/k20_round2/boost.py')['run']
    fun((k,(),F(b),F(bp),F(end),True,i,1))
if __name__=='__main__':
    os.environ['TRACE']='1'
    with ProcessPoolExecutor(max_workers=2,initializer=config) as ex:
        list(ex.map(trial,[(int(sys.argv[1]),int(sys.argv[2]),int(x)) for x in sys.argv[3:]]))
