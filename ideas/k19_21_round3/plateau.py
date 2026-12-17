"""Test the full rank-5 plateau at the same NQ as the failed 624.75 run."""
from concurrent.futures import ProcessPoolExecutor
from diagnose import config,run,F
import sys
def trial(job):
    cap,i=job
    return run((20,(),F('624.75'),F(775),F(745),True,i,1))
def init(cap):
    config({(5,a):cap for a in range(12,20)})
if __name__=='__main__':
    cap=int(sys.argv[1])
    with ProcessPoolExecutor(max_workers=3,initializer=init,initargs=(cap,)) as ex:
        vals=list(ex.map(trial,[(cap,int(i)) for i in sys.argv[2:]]))
    print('cap',cap,sum(vals),'of',len(vals),'closed')
