# Robustness of the weighted-overlap clique bound to the choice of y (any y>=0 is sound).
import sys, numpy as np, networkx as nx, math
import importlib.util
spec=importlib.util.spec_from_file_location('cl','/workspace/lr-ideas/work/r29-bench/scripts/cutlab.py'); cl=importlib.util.module_from_spec(spec)
try: spec.loader.exec_module(cl)
except SystemExit: pass
from scipy.optimize import linprog
rng=np.random.default_rng(0)
def test(A,y,rem):
    W=(A*y[:,None]).T@A; l=np.diag(W).copy(); np.fill_diagonal(W,0); Y=y.sum()
    lb=math.ceil(Y/l.max()-1e-9)
    if lb>rem: return True,lb,0
    ls=np.sort(l)[::-1]; Tr1=ls[:rem-1].sum(); Tr2=ls[:rem-2].sum()
    nodes=np.where(l+Tr1-Y>=-1e-12)[0]
    if len(nodes)<lb: return True,lb,0
    sub=W[np.ix_(nodes,nodes)]; ok=sub <= (l[nodes][:,None]+l[nodes][None,:]+Tr2-Y+1e-12); np.fill_diagonal(ok,False)
    G=nx.from_numpy_array(ok.astype(int))
    core=max(nx.core_number(G).values())+1 if G.number_of_edges() else 1
    if core<lb: return True,lb,core
    w=1; cnt=0
    for c in nx.find_cliques(G):
        w=max(w,len(c)); cnt+=1
        if w>=lb or cnt>200000: break
    if cnt>200000 and w<lb: return False,lb,-1
    return w<lb, lb, w
inst=cl.load('/workspace/lr-ideas/work/r29-bench/runs/didump_20_1193_53.txt')
K=int(sys.argv[1]); res={}
for k,(rem,z,A) in enumerate(inst[:K]):
    nu,nv=A.shape
    r=linprog(np.ones(nv),A_ub=-A,b_ub=-np.ones(nu),bounds=(0,1),method='highs'); ys=-r.ineqlin.marginals
    deg=A.sum(1); u=np.ones(nu)*ys.mean()
    variants={"lp":ys,"lp_noise30":ys*rng.uniform(0.7,1.3,nu),"lp_noise60":ys*rng.uniform(0.4,1.6,nu),
              "lp_half_uniform":0.5*ys+0.5*u,"invdeg":1.0/deg,"uniform":u}
    line=[]
    for name,y in variants.items():
        d,lb,w=test(A,np.maximum(y,0),rem); res.setdefault(name,0); res[name]+=d; line.append(f"{name}:{'P' if d else '-'}({lb},{w})")
    print(f"#{k} z*={r.fun:.3f} "+" ".join(line),flush=True)
print({k:f"{v}/{K}" for k,v in res.items()})
