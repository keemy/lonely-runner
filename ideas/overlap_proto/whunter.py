import sys, numpy as np, random
from hunter import cl, minimum_spanning_tree
from scipy.optimize import linprog
def hun(W,l,S):
    sub=W[np.ix_(S,S)]; big=sub.max()+1
    T=minimum_spanning_tree(np.where(np.eye(len(S))>0,0,big-sub+1e-12))
    return l[S].sum()-((big+1e-12)*(len(S)-1)-T.sum())
inst=cl.load('/workspace/lr-ideas/work/r29-bench/runs/didump_20_1193_53.txt'); random.seed(3)
for k,(rem,z,A) in enumerate(inst[:int(sys.argv[1])]):
    nu,nv=A.shape
    r=linprog(np.ones(nv),A_ub=-A,b_ub=-np.ones(nu),bounds=(0,1),method='highs'); y=-r.ineqlin.marginals
    for lab,yy in (("lpdual",y),("uniform",np.ones(nu)*y.sum()/nu)):
        W=(A*yy[:,None]).T@A; l=np.diag(W).copy(); Y=yy.sum(); best=-1e9
        for rep in range(15):
            S=random.sample(range(nv),rem); f=hun(W,l,S); imp=True
            while imp:
                imp=False
                for i in range(rem):
                    for w in random.sample(range(nv),50):
                        if w in S: continue
                        T=S[:]; T[i]=w; g=hun(W,l,T)
                        if g>f+1e-12: S,f=T,g; imp=True
            best=max(best,f)
        print(f"#{k} {lab}: Y={Y:.3f} heurMax weighted-Hunter={best:.3f} -> {'cannot prune' if best>=Y else 'maybe'}",flush=True)
