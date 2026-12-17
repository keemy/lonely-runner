"""Keep the first cut, add a second on its GE branch. Cover ALL Pareto cells."""
from cover import *
def repair(i):
    import inspect
    body=inspect.getsource(cover)
    assert 'le=branch(min(hi,lim),le=' in body
    # TailGe(4,1/100) also gives the weaker TailGe(3,1/200) via subset monotonicity.
    body=body.replace('le=branch(min(hi,lim),le=', 'le=branch(min(hi,lim),ge=((3,F(1,200)),),le=')
    gl=cover.__globals__.copy()
    exec(body,gl)
    z=gl['cover']((19,i,10,4,4,F(1,100)))
    z.pop('miss');z.pop('raw');z['best']=max(z['le'][0],z['ge'][0])
    return z
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=2,initializer=tune,initargs=(10,)) as ex:
        for row in ex.map(repair,range(5,19)):print(json.dumps(row),flush=True)
