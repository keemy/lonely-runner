import sys, numpy as np, networkx as nx, time
import importlib.util
spec=importlib.util.spec_from_file_location('cl','/workspace/lr-ideas/work/r29-bench/scripts/cutlab.py'); cl=importlib.util.module_from_spec(spec)
try: spec.loader.exec_module(cl)
except SystemExit: pass
from scipy.optimize import linprog
inst=cl.load('/workspace/lr-ideas/work/r29-bench/runs/didump_20_1193_53.txt')
K=int(sys.argv[1]); scale=float(sys.argv[2]) if len(sys.argv)>2 else 1.0
pr=0
for k,(rem,z,A) in enumerate(inst[:K]):
    nu,nv=A.shape
    r=linprog(np.ones(nv),A_ub=-A,b_ub=-np.ones(nu),bounds=(0,1),method='highs'); y=-r.ineqlin.marginals*scale
    W=(A*y[:,None]).T@A; l=np.diag(W).copy(); np.fill_diagonal(W,0); Y=y.sum()
    ls=np.sort(l)[::-1]
    Tr1=ls[:rem-1].sum(); Tr2=ls[:rem-2].sum()
    nodes=[i for i in range(nv) if l[i]+Tr1-Y>=-1e-12]   # node fixing (DI-style)
    G=nx.Graph(); G.add_nodes_from(nodes)
    for a in range(len(nodes)):
        i=nodes[a]
        for b in range(a+1,len(nodes)):
            j=nodes[b]
            if W[i,j] <= l[i]+l[j]+Tr2-Y+1e-12: G.add_edge(i,j)
    t=time.time()
    # greedy coloring upper bound on clique number, then exact if needed
    col=nx.coloring.greedy_color(G,strategy='largest_first'); ncol=max(col.values())+1 if col else 0
    core=max(nx.core_number(G).values())+1 if G.number_of_edges() else 1
    w=None
    if ncol>=rem and core>=rem:
        w=max((len(c) for c in nx.find_cliques(G)),default=0)
    dead = (ncol<rem) or (core<rem) or (w is not None and w<rem)
    pr+=dead
    print(f"#{k} z*={r.fun:.3f} Y={Y:.3f} nodes={len(nodes)}/{nv} edges={G.number_of_edges()} density={2*G.number_of_edges()/max(1,len(nodes)*(len(nodes)-1)):.3f} colors={ncol} degeneracy+1={core} maxclique={w} PRUNE={dead} ({time.time()-t:.2f}s)",flush=True)
print("pruned",pr,"of",K)
