from screen import *
import os
if __name__=='__main__':
    steps=int(os.getenv('STEPS','5'))
    prec=int(os.getenv('PREC','2'))
    ge=list(reversed(e.STAGE1_TAIL_CUTS)) if os.getenv('GE') else []
    jobs=[]
    for i in range(28):
        for k in (19,20,21):
            u,v=e.build_w_grid_for_round(k-1,False)[i]
            if os.getenv('POINT'):u=(u+v)/2;v=u
            for sm in map(int,sys.argv[1:]):
                jobs.append((k,f'{u},{v}',sm,steps,prec,ge))
    with ProcessPoolExecutor(max_workers=3,initializer=tune,initargs=(steps,)) as ex:
        for z in ex.map(calc,jobs):
            print(json.dumps(z),flush=True)
