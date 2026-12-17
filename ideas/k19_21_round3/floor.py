"""Find the first even dyadic level with an uninterrupted chain to the generic theorem."""
from trees import path
def scan(k,p,u):
    limit=7141 if k==21 else 2081 if u else 1901
    q=2*p
    while q<limit:
        ok,steps=path(k,p,q,limit,u)
        if ok:return q
        q*=2
    return q
if __name__=='__main__':
    print('p,k20_standard,k20_U,k21_standard')
    for p in (127,131,137,139,149,151,157,163,167,173,179):
        print(p,scan(20,p,False),scan(20,p,True),scan(21,p,False),sep=',')
