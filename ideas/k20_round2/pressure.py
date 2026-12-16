"""Re-evaluate just the strict integer comparison of every exported log row."""
import sys
from collections import Counter
from functools import lru_cache
from math import lcm
from pdd import read, D, bonus, suites, minbonus
from boost import e, F

@lru_cache(None)
def ratio(m,u,c,d):
    return 13591409143**m * d**u, 5000000000**m * (c+d)**u

@lru_cache(None)
def factor(d,s):
    return bonus(d,s)

@lru_cache(None)
def stronger(d,s,g):
    return minbonus(d,s,g)[0]

def check(rows,d,b):
    nq=e.compute_nq_floor(d,F(b))[0]
    fail=Counter()
    sizes=Counter()
    recovered=Counter()
    for (ch,s,g,m,u,c,f),cnt in rows.items():
        left,right=ratio(m,u,c,f)
        if left>=right*nq*factor(d,s)*g**(s-1):
            fail[ch]+=cnt
            sizes[s]+=cnt
            if left<right*nq*stronger(d,s,g):
                recovered[s]+=cnt
    print('multiplier',d//D,'B',b,'failures',sum(fail.values()),'in',len(fail),'chunks')
    print('B failures',sum(n for ch,n in fail.items() if ch.startswith('B')),'largest',fail.most_common(4))
    print('by size',sorted(sizes.items()))
    print('recovered by valuation',sum(recovered.values()),sorted(recovered.items()))
    if d==D and b=='626.20': assert not fail

def valuation_check():
    cases=0
    for d in (D,lcm(D,*suites[20])):
        for s in range(2,18):
            for G in (2,3,5,10,19,30,64):
                lower,h=minbonus(d,s,G)
                assert lower>=bonus(d,s)*G**(s-1)
                for g in range(G,1001):
                    value=lcm(d,g**s)
                    assert value>=lower
                    cases+=1
    print('valuation controls',cases)
if __name__=='__main__':
    valuation_check()
    rows=read(sys.argv[1])
    for d,b in [(D,'626.20'),(D,'625.60'),(32*D,'626.20'),(lcm(D,*suites[20]),'626.20')]:
        check(rows,d,b)
