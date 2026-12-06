import sys, numpy as np, random
import importlib.util
spec=importlib.util.spec_from_file_location('cl','/workspace/lr-ideas/work/r29-bench/scripts/cutlab.py'); cl=importlib.util.module_from_spec(spec)
try: spec.loader.exec_module(cl)
except SystemExit: pass
from scipy.sparse.csgraph import minimum_spanning_tree
def hunter(O,s,S):
    sub=O[np.ix_(S,S)].astype(float)
    big=sub.max()+1
    T=minimum_spanning_tree(np.where(np.eye(len(S))>0,0,big-sub+1e-9))  # max spanning tree via transform
    w=(big+1e-9)*(len(S)-1)-T.sum()
    return s[S].sum()-w
def q2(O,s,S,M):
    sub=O[np.ix_(S,S)]; return s[S].sum()-(2.0/M)*sub[np.triu_indices(len(S),1)].sum()
inst=cl.load('/workspace/lr-ideas/work/r29-bench/runs/didump_20_1193_53.txt'); random.seed(2)
for k,(rem,z,A) in enumerate(inst[:int(sys.argv[1])]):
    A=A.astype(np.int64); nu,nv=A.shape; O=A.T@A; s=np.diag(O).copy()
    res={}
    for name,fn in (("hunter",lambda S:hunter(O,s,S)),("q2_M9",lambda S:q2(O,s,S,rem))):
        best=-1e9
        for rep in range(20):
            S=random.sample(range(nv),rem); f=fn(S); imp=True
            while imp:
                imp=False
                for i in range(rem):
                    for w in random.sample(range(nv),50):
                        if w in S: continue
                        T=S[:]; T[i]=w; g=fn(T)
                        if g>f+1e-9: S,f=T,g; imp=True
            best=max(best,f)
        res[name]=round(best,1)
    print(f"#{k} |U|={nu} heurMax {res}",flush=True)
