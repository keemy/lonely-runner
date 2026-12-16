"""Integer-only grid and prime-power probes on explicitly named seed families."""
from math import gcd,prod,isqrt

def factors(m):
    return [p for p in range(2,m+1) if m%p==0 and all(p%i for i in range(2,isqrt(p)+1))]
def passes(v,m,power):
    n=len(v)
    return (max(v)<m and prod(v)%power!=0 and
            all(gcd(m,*(v[:i]+v[i+1:]))==1 for i in range(n)) and
            all(not(1<=count<n and count*((2*p-1)//(n+1)+1)<p)
                for p in factors(m) for count in [sum(x%p!=0 for x in v)]))
def hit(x,t,m,k):
    r=x*t%m
    return k*min(r,m-r)<m
def grid(v,m):
    return all(any(hit(x,t,m,len(v)+1) for x in v) for t in range(m))
def signature(v,m):
    return sorted(min(x%m,(-x)%m) for x in v)
def tight(v,m,base):
    # The image of 1 must be one of these entries up to sign.
    sig=signature(v,m)
    return any(gcd(m,b)==1 and signature([b*x for x in base],m)==sig for b in v)

std=tuple(range(1,20))
u=tuple(range(1,18))+(19,36)
full=(1<<(1<<19))-1
ones=[full//((1<<(1<<i))+1)<<(1<<i) for i in range(19)]
def lifts(v,m,power):
    # Even times descend. Under t -> 2m-t it suffices to check odd t <= m.
    assert grid(v,m)
    alive=full
    for t in range(1,m+1,2):
        mask=0
        for i,x in enumerate(v):
            if hit(x,t,2*m,20):mask|=full^ones[i]
            if hit(x+m,t,2*m,20):mask|=ones[i]
        alive &= mask
        if not alive: return
    while alive:
        a=(alive&-alive).bit_length()-1
        alive&=alive-1
        w=tuple(x+m*((a>>i)&1) for i,x in enumerate(v))
        if passes(w,2*m,power):
            assert grid(w,2*m)
            yield w
if __name__=='__main__':
    for power,ell in [(529,2),(625,5)]:
        v=tuple(range(1,19))
        m=power*ell
        assert passes(v,m,power) and grid(v,m)
        print(19,power,m,'18! residue',prod(v)%power,'covered times',m)
    for power,depth in [(529,2),(361,3),(343,3)]:
        for name,seed in [('standard',std),('U',u)]:
            assert passes(seed,power,power) and grid(seed,power)
            parents=[seed]
            m=power
            for i in range(depth):
                children=[w for v in parents for w in lifts(v,m,power)]
                m*=2
                counts=[sum(tight(v,m,z) for v in children) for z in [std,u]]
                print(20,power,name,m,len(parents),'parents',len(children),'passing',counts,'std/U',flush=True)
                parents=children
