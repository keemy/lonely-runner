from fractions import Fraction as F
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import math,sys,time,os
sys.path.insert(0,str(Path('scripts').resolve()))
import emit_n2_delta_k18_21 as e
def run(job):
 k,pps,b,bp,goal,coarse,i,split=job
 cfg=e.K_CONFIGS[k]
 n=k-1
 fs=dict(cfg['facs'])
 for t in pps:
  p=next(x for x in range(2,t+1) if t%x==0)
  v=0
  while t%p==0:t//=p;v+=1
  assert t==1
  fs[p]=max(fs.get(p,0),v)
 d=math.prod(p**v for p,v in fs.items())
 nq=e.compute_nq_floor(d,b)[0]
 a=e.build_n2_caps(n,cfg['r_hi'])[1]
 lo,hi=e.build_w_grid_for_round(n,coarse)[i]
 e.ew._PDD_LOG_CERT_CACHE.clear()
 e.ew.BASE_LCM_D=d
 t=time.monotonic()
 cause=''
 for j in range(split):
  x=lo+(hi-lo)*j/split
  y=lo+(hi-lo)*(j+1)/split
  args=(n,cfg['r_hi'],a,x,y,bp,goal-F('0.1'),goal,nq,sorted(fs.items()),cfg['subset_dmax'],e.e0.synthesize_calc_table_for_n(n),{s:e.ps.pdd_loss_log(d,s) for s in range(2,n+1)},False,d)
  try:r=e._solve_region_worker(args)
  except RuntimeError as er:
   cause='fail '+str(er)
   break
 print(k,pps,float(b),bp,goal,'C' if coarse else 'F',i,split,round(time.monotonic()-t,2),cause or 'ok',flush=True)
 return int(not cause)
if __name__=='__main__':
 k=int(sys.argv[1]);pps=tuple(map(int,sys.argv[2].split(','))) if sys.argv[2]!='-' else ()
 b=F(sys.argv[3]);times=sys.argv[4].split(',')
 idx=sys.argv[5] if len(sys.argv)>5 else 'all'
 split=int(sys.argv[6]) if len(sys.argv)>6 else 1
 with ProcessPoolExecutor(max_workers=int(os.environ.get("JOBS","5"))) as ex:
  for tt,gg in zip(times,times[1:]):
   bp=F(tt.strip('cf')) if tt!='-' else None
   coarse=gg.startswith('c')
   goal=F(gg.strip('cf'))
   ids=range(len(e.build_w_grid_for_round(k-1,coarse))) if idx=='all' else list(map(int,idx.split(',')))
   res=list(ex.map(run,[(k,pps,b,bp,goal,coarse,i,split) for i in ids]))
   print('SUMMARY',goal,sum(res),len(res),flush=True)
   if not all(res) and 'ALL' not in os.environ:break
