"""Audit the extra-row term with and without the positive-part relaxation."""
from fractions import Fraction as Q
import csv,json,sys
from pathlib import Path
r=Path(__file__).parent
for arg in sys.argv[1:]:
    d=Path(arg)
    for rec in csv.reader(open(d/'margins.csv')):
        n,a,g,b,u=map(int,rec[:5])
        js=json.load(open(r/'low'/f'g{n}-{a}.json'))
        t=next(x['sample_basis'][-1]for x in js['surviving_orbits'] if x['g_sat']==g)
        w=iter(map(int,(d/f'core-{n}-{a}-{g}.txt').read_text().split()))
        arr=lambda j:[next(w) for _ in range(j)]
        k=next(w);assert next(w)==b
        ker=[arr(b) for _ in range(k)]
        arr(k+k*k+1+4)
        tv=Q(next(w),next(w))
        loss=signed=Q(0)
        for i in range(next(w)):
            h=arr(b)
            f=Q(next(w),next(w));c=Q(next(w),next(w))
            for l in [1,-1]:
                if any(sum(x*(y-l*z) for x,y,z in zip(v,h,t))for v in ker):continue
                charge=(1 if not any(h)else 2)*(c+(n-b-tv-2*u)*f)*Q(-1,2)**u
                signed+=charge
                if (sum(map(abs,h))+u)%2==1:
                    loss+=max(charge,0)
                else:
                    assert charge<=0
        assert loss==Q(rec[-2])
        print(n,a,g,loss,signed,Q(rec[-3])+signed,sep=',')
