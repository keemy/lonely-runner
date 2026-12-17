"""Isolate the stronger HKZ3 tail recurrence. Candidate search uses floats and rechecks accepted lift inequalities rationally."""
from screen import *
import os
from functools import lru_cache
@lru_cache(None)
def tail(l):
    if l<=3:return [F(0),F(1),F(7,4),F(29,12)][l]
    return max(1+F(3,4)*tail(l-1),1+F(102,125)+F(153,250)*tail(l-2))
@lru_cache(None)
def adj(l):
    if l<=3:return [F(0),F(0),F(1),F(4,3)][l]
    return 1+F(3,7)*(tail(l-1)-1)
def init():
    tune(10)
    e.hkz3_tail_const=tail
    e.hkz3_adj_const=adj
    e._HKZ3_TAIL_F=list(map(float,map(tail,range(26))))
    e._HKZ3_ADJ_F=list(map(float,map(adj,range(26))))
    def wrap(d):
        @lru_cache(maxsize=40000)
        def test(j,c,a,pf,f):
            if d==1:
                if e._lift_aniso1_f(j,float(c),float(a),list(map(float,pf)))<float(f)-1e-13:return False
                return all(e.lift_aniso1_branch_q(j,x,c,a,pf)>=f for x in range(j))
            if e._lift_aniso2_f(j,float(c),float(a),list(map(float,pf)))<float(f)-1e-13:return False
            return all(e.lift_aniso2_pair_q(j,x,y,c,a,pf)>=f for x in range(j) for y in range(x+1,j))
        return lambda j,c,a,pf,f:test(j,c,a,tuple(pf),f)
    e._lift_aniso1_ge=wrap(1)
    e._lift_aniso2_ge=wrap(2)
def screen(z):
    v=calc((z['k'],z['w'],z['sm'],10,4,[(s,F(c)) for s,c in z['ge']]))
    get=lambda t:next(b for r,d,b,h in t['rows'] if r==6)
    return z['k'],z['w'],z['sm'],z['idx'],round(get(z),6),round(get(v),6),round(get(z)-get(v),6)
if __name__=='__main__':
    tests=[z for z in map(json.loads,Path(__file__).with_name('variants.jsonl').open()) if z['idx'] in (1,3) and z['w'] in ('4/5,21/25','1,41/40','32/25,29/20')]
    with ProcessPoolExecutor(max_workers=2,initializer=init) as ex:
        for z in ex.map(screen,tests):print(*z,flush=True)
