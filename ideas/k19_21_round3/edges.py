"""Exact alternatives for small prime disjunction graphs, with witness sets."""
from queue19 import opt,plan,value,D,F
from math import prod,gcd
from functools import lru_cache
from itertools import combinations
@lru_cache(None)
def cover(edges):
    if not edges:return ()
    # Branch on a required endpoint of an uncovered edge.
    def take(x):
        rest=tuple(e for e in edges if x not in e)
        return tuple(sorted((x,)+cover(rest)))
    return min(map(take,edges[0]),key=prod)
def guaranteed(fixed,edges):
    assert len(fixed)==len(set(fixed))
    assert all(opt.is_prime(v) and gcd(v,D)==1 for e in edges for v in e)
    assert all(p!=q for p,q in edges)
    edges=tuple(sorted(set(tuple(sorted(e)) for e in edges if set(e).isdisjoint(fixed))))
    return cover(edges)

def test():
    # All 1024 simple graphs on five vertices, with and without a pinned vertex.
    verts=(23,29,31,37,41)
    pairs=list(combinations(verts,2))
    subsets=[set(s) for i in range(6) for s in combinations(verts,i)]
    for mask in range(1<<len(pairs)):
        es=[e for j,e in enumerate(pairs) if mask>>j&1]
        for fixed in ([],[31]):
            added=guaranteed(fixed,es)
            assert all(set(e)&(set(fixed)|set(added)) for e in es)
            brute=min(prod(t-set(fixed)) for t in subsets if all(set(e)&(set(fixed)|t) for e in es))
            assert prod(added)==brute
    print('matched 2048 brute-force graph cases')

def solve(k,target,edges=(),pinned=()):
    gate=lambda fixed:guaranteed(tuple(fixed),edges)
    limit=F(target)
    cfg=opt.DEFAULTS[k]
    wmin,wmax=cfg['window']
    fixed=sorted(set([p for p in plan(k) if p<wmin]+list(pinned)))
    pool=opt.primes_between(wmin,wmax)
    costs=opt.load_knuth_costs(k)
    assert set(pool).isdisjoint({p for e in edges for p in e})
    raw=opt.optimize_window('old',k,D,limit,fixed,pool,costs,semiprime_min_factors=[min(e) for e in edges])
    assert raw.cert_ok
    add=gate(fixed)
    true=opt.optimize_window('safe',k,D,limit,sorted(fixed+list(add)),pool,costs)
    old_actual=sorted(fixed+list(add)+raw.picked)
    assert true.cert_ok
    diff=lambda p: (sorted(set(plan(k))-set(p)),sorted(set(p)-set(plan(k))))
    print(k,target,edges,'pinned',pinned,'old reported',round(raw.log_picked,6),
          'worst branch',add,round(value(old_actual),6),'passes?',opt.verify_check_prime_cert(D,limit,old_actual))
    print('correct drop,add',diff(true.full_primes),'log',round(value(true.full_primes),6),'seeds',true.seed_agree)
    return true
if __name__=='__main__':
    test()
    for k,b,es,pp in [(21,720,[(23,29),(29,43)],[]),(21,720,[(23,29)],[23]),
                      (20,'624.75',[(23,31)],[]),(20,'624.75',[],[23]),
                      (21,720,[(23,29)],[]),(21,'718.75',[(23,29)],[]),
                      (21,719,[],[29]),(21,720,[],[23,29])]:
        solve(k,b,es,pp)
