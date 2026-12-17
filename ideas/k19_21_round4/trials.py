from screen import *
import os
def compare(pair):
    job,idx=pair
    k,w,sm,_,_,_=job
    if idx in (1,3,5):tune(10)
    if idx in (2,3):ge=list(reversed(e.STAGE1_TAIL_CUTS))
    elif idx>=4:ge=[(int(os.getenv('S','4')),F(os.getenv('CUT','0.03')))]
    else:ge=[]
    z=calc((k,w,sm,10 if idx in (1,3,5) else 5,4 if idx in (1,3,5) else 2,ge))
    z['idx']=idx
    return z
if __name__=='__main__':
    jobs=[]
    for i in map(int,sys.argv[2:]):
        for k in (19,20,21):
            u,v=e.build_w_grid_for_round(k-1,False)[i]
            for sm in (k-1-9,k-1-11,0):
                jobs.append((k,f'{u},{v}',sm,5,2,[]))
    for idx in map(int,sys.argv[1]):
        with ProcessPoolExecutor(max_workers=3) as ex:
            for z in ex.map(compare,[(j,idx) for j in jobs]):
                print(json.dumps(z),flush=True)
