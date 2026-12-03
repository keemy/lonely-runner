# Round 19: T_c2inc.py with optional NOWS=1 (disable Toner C.3 weighted-shift exclusion), to see which primes need W in Lean.
# Incremental Toner C.2 check: improper lifts at level 2^j are lifts of improper (non-excluded) lifts at level 2^(j-1)
# (a witness at level 2^(j-1) p stays a witness for every lift; gcd/C.3 exclusions with d | 2^(j-1) are inherited).
import sys, math, os
NOWS=os.environ.get("NOWS")=="1"
from itertools import product
n=int(sys.argv[1]); p=int(sys.argv[2]); J=int(sys.argv[3]); K=n+1
def improper(u,M):
    # no time a/M with K*||a u_i/M|| >= ... i.e. all a in 1..M-1 have some bad coordinate
    for a in range(1,M):
        if all(K*min(a*x%M, M-a*x%M) >= M for x in u): return False
    return True
def excluded(u,L):
    if sum(x%2 for x in u)<=1: return 'gcd'
    d=4
    if NOWS: return None
    while d<=L:
        e=0;sp=0
        for x in u:
            r=x%d
            if r: e+=1; g=math.gcd(r,d); sp+=g*(-(-2*d//(K*g)))
        if e>=2 and sp<d: return 'ws'
        d*=2
    return None
def unitmult(u,L):
    return any(all((x-b*(i+1))%L==0 for i,x in enumerate(u)) for b in range(1,L,2))
# level 1 (j=0): the tight pattern itself
cur=[tuple(range(1,n+1))]
for j in range(1,J+1):
    L=2**j; M=L*p; nxt=[]; nonunit=0; unit=0; exc=0
    import numpy as np
    for base in cur:
        # lifts: x_i + (M//2)*b_i , b_i in {0,1}  (base given mod M/2)
        half=M//2
        # DFS with pruning: build coordinate by coordinate, track uncovered times via numpy bool array
        A=np.arange(1,M,dtype=np.int64)
        def bad(x): y=(A*x)%M; return K*np.minimum(y,M-y)<M
        opts=[(bad(base[i]),bad(base[i]+half)) for i in range(n)]
        anyb=[o[0]|o[1] for o in opts]
        suffix=[None]*(n+1); suffix[n]=np.zeros(M-1,bool)
        for i in range(n-1,-1,-1): suffix[i]=suffix[i+1]|anyb[i]
        def dfs(i,cov,acc):
            if not np.all(cov|suffix[i]): return
            if i==n:
                u=tuple(acc); ex=excluded(u,L)
                if ex: nonlocal_c['exc']+=1
                else: nxt.append(u)
                return
            for b in (0,1):
                acc.append(base[i]+half*b); dfs(i+1,cov|opts[i][b],acc); acc.pop()
        nonlocal_c={'exc':0}
        dfs(0,np.zeros(M-1,bool),[])
        exc+=nonlocal_c['exc']
    unit=sum(1 for u in nxt if unitmult(u,L)); nonunit=len(nxt)-unit
    print(f"n={n} p={p} j={j} M={M}: improper non-excluded={len(nxt)} unitmult={unit} NONUNIT={nonunit} excluded={exc}", flush=True)
    cur=nxt
    if nonunit==0: print("C.2 HOLDS at j=",j); break
