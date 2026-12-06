# Validate on r29-bench rem-9 borderline nodes: (1) exact child LP verdicts for MRV children,
# (2) batched child bounds from the PARENT's LP dual y via the pairwise y-overlap row W_v.,
# (3) star/Hunter second-order parent bound = max over v ∋ t0 of child bound.
import sys, numpy as np, math, time
sys.path.insert(0,'/workspace/lr-ideas/work/r29-bench/scripts')
import importlib.util
spec=importlib.util.spec_from_file_location('cl','/workspace/lr-ideas/work/r29-bench/scripts/cutlab.py'); cl=importlib.util.module_from_spec(spec)
try: spec.loader.exec_module(cl)
except SystemExit: pass
from scipy.optimize import linprog
def lpdual(A):
    nu,nv=A.shape
    r=linprog(np.ones(nv),A_ub=-A,b_ub=-np.ones(nu),bounds=(0,1),method='highs')
    return r.fun, -r.ineqlin.marginals
inst=cl.load('/workspace/lr-ideas/work/r29-bench/runs/didump_20_1193_53.txt')
K=int(sys.argv[1]) if len(sys.argv)>1 else 20
tot=dict(ch=0,lpkill=0,A=0,B=0,BA=0); par=dict(n=0,lpdead=0,allch=0,starA=0,starB=0)
for k,(rem,z,A) in enumerate(inst[:K]):
    nu,nv=A.shape
    zp,y=lpdual(A); Y=y.sum(); load=A.T@y
    W=(A*y[:,None]).T@A      # W[v,w] = y(A_v ∩ A_w)
    deg=A.sum(1); t0=int(np.argmin(deg))
    ch=[v for v in range(nv) if A[t0,v]>0]
    ch.sort(key=lambda v:-A[:,v].sum())
    excl=set(); kills=0; alldie=True; sA=True; sB=True
    for v in ch:
        allowed=[w for w in range(nv) if w!=v and w not in excl]
        U2=A[:,v]==0
        A2=A[U2][:,allowed]
        # exact child LP (rem-1 = 8): dies if z > 8 (+eps)
        if A2.shape[0]==0: zc=0
        else:
            cov=A2.sum(1)
            zc=math.inf if (cov==0).any() else lpdual(A2[:, A2.sum(0)>0])[0]
        dead_lp = zc>rem-1+1e-6
        lw=load[allowed]-W[v,allowed]
        top=np.sort(lw)[::-1][:rem-1].sum()
        dA = (Y-load[v]) > top+1e-9                     # Lagrangian top-rem with parent y
        mx=lw.max() if len(lw) else 0
        dB = mx>0 and (Y-load[v])/mx > rem-1+1e-9         # dual-feasible rescale
        tot['ch']+=1; tot['lpkill']+=dead_lp; tot['A']+=dA; tot['B']+=dB; tot['BA']+=(dA or dB)
        alldie &= dead_lp; sA &= dA; sB &= (dA or dB)
        excl.add(v)
    par['n']+=1; par['lpdead']+= zp>rem+1e-6; par['allch']+=alldie; par['starA']+=sA; par['starB']+=sB
    print(f"#{k} nu={nu} nv={nv} zp={zp:.3f} t0deg={int(deg[t0])} children={len(ch)} childLPdead={tot['lpkill']} A={tot['A']} AorB={tot['BA']} | parent: allChildrenDead={alldie} starA={sA} starAB={sB}",flush=True)
print(tot,par)
