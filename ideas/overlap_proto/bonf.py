# Heuristic max over r-subsets of F(S)=S1-S2+S3 (Bonferroni-3 upper bound of union) vs |U|. If heuristic max >= |U|, no bound of this type can prune.
import sys, numpy as np, random, itertools
import importlib.util
spec=importlib.util.spec_from_file_location('cl','/workspace/lr-ideas/work/r29-bench/scripts/cutlab.py'); cl=importlib.util.module_from_spec(spec)
try: spec.loader.exec_module(cl)
except SystemExit: pass
def F(A,S):
    m=A[:,S].sum(1); return int((m - m*(m-1)//2 + m*(m-1)*(m-2)//6).sum()), int((m>0).sum())
inst=cl.load('/workspace/lr-ideas/work/r29-bench/runs/didump_20_1193_53.txt')
random.seed(1)
for k,(rem,z,A) in enumerate(inst[:int(sys.argv[1])]):
    A=A.astype(np.int64); nu,nv=A.shape; best=(-1,0,None)
    for rep in range(30):
        S=random.sample(range(nv),rem); f,u=F(A,S); improved=True
        while improved:
            improved=False
            for i in range(rem):
                cand=random.sample(range(nv),60)
                for w in cand:
                    if w in S: continue
                    T=S[:]; T[i]=w; g,ug=F(A,T)
                    if g>f: S,f,u=T,g,ug; improved=True
        if f>best[0]: best=(f,u,S)
    m=A[:,best[2]].sum(1)
    print(f"#{k} |U|={nu} heurMax(S1-S2+S3)={best[0]} union_of_that={best[1]} maxmult={m.max()}",flush=True)
