"""All run lists and estimates here are conditional. No fleet connection needed."""
import csv, sys, itertools
from pathlib import Path
from math import prod, log, lcm
from fractions import Fraction as F
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'k20_validation'))
from check import min_modulus, primes, choose, D, CHERRIES
with (here.parent/'k20_validation'/'tail.csv').open() as f:
    rows=[r for r in csv.DictReader(f) if r['n']=='19' and int(r['p'])>=641]
ps=[int(r['p']) for r in rows]
assert ps==primes(641,859)
ch=[29,*CHERRIES]
def compare(lo,extra,goal='626.20',skip=()):
    fixed=D*prod(ch)*prod(extra)*prod(p for p in primes(lo,640) if p not in skip)
    limit=min_modulus(F(goal))
    target=(limit+fixed-1)//fixed
    prefix=next(ps[:i] for i in range(1,len(ps)+1) if prod(ps[:i])>=target)
    print('floor',lo,'extra',extra,'omit',skip,'B',goal,'prefix',prefix[-1], 'log',round(log(fixed*prod(prefix)),5))
    for speed in (73,72,77):
        # 100 for nw12 and relative throughput for nw14. Compare integral scaled costs.
        seeds=[{int(r['p']):int(float(r[key]))*(speed if int(r['p'])<=768 else 100) for r in rows}
               for key in ('seed79','seed373')]
        costs={p:sum(s[p] for s in seeds) for p in ps}
        picked=choose(costs,target)
        assert fixed*prod(picked)>=limit
        def cost(z,weights):return sum(weights[p] for p in z)
        savings=[round(100*(1-cost(picked,w)/cost(prefix,w)),2) for w in [costs,*seeds]]
        print(speed,'drop',sorted(set(prefix)-set(picked)),'add',sorted(set(picked)-set(prefix)),
              'log',round(log(fixed*prod(picked)),5),'% saved',savings,
              'seed-optima agree', [choose(w,target)==picked for w in seeds],
              'adjusted nodes',round(cost(picked,costs)/(2*speed*10**15),3),'e15')
def fallback():
    d=12252240
    used=[29,31,53,67,71,179,197,211,227,233,251]+primes(257,607)+[641,643,647,661,677,683]
    assert len(used)==74
    threshold=min_modulus(F('466.50'))
    print('k18 base/first 23/all powers',*[round(log(dd*prod(used)),6) for dd in
                                             (d,23*d,lcm(d,289,512,529,625))])
    more=[p for p in primes(613,719) if p not in used]
    for mult,limit in [(d*23,threshold),(lcm(d,289,512,529,625),min_modulus(F(478))),(d,threshold)]:
        print('k18',mult,'product needed', (limit-1)//(mult*prod(used))+1)
        for i in range(1,4):
            pairs=[x for x in itertools.combinations(more,i) if prod(x)*mult*prod(used)>=limit]
            if pairs:
                best=min(pairs,key=lambda x:(max(x),prod(x)))
                print('lowest endpoint',best,round(log(prod(best)*mult*prod(used)),6),'passing',len(pairs))
                print('smallest products', sorted(pairs,key=prod)[:5])
                break
if __name__=='__main__':
    for end in (719,727,733):
        v=D*prod(ch)*prod(primes(127,end))
        print('through',end,'alone, +31, +23, both',*[round(log(v*a),6) for a in (1,31,23,713)])
    for extra in ([],[31],[23],[23,31]):compare(127,extra)
    compare(127,[],'625.60')
    compare(127,[],'626.20',(173,197))
    for lo in (179,211):
        for extra in ([],[31]):compare(lo,extra)
    fallback()

def metal_swap():
    # Reported Metal M/s, GPU then wall, from RESULTS_k20_p29_e8_pilot.md.
    rates={701:(6.56,10.71),727:(7.08,11.57),739:(6.67,10.30),757:(7.18,9.16)}
    costs={int(r['p']):(float(r['seed79'])+float(r['seed373']))/2 for r in rows}
    for i,label in enumerate(('GPU','wall')):
        def estimate(primes):
            return sum(costs[p]/rates[p][i] for p in primes)
        print('Metal',label,'cost reduction on changed pair, %',
              round(100*(1-estimate([739,757])/estimate([701,727])),2))

if __name__=='__main__':
    metal_swap()
