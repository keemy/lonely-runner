# Orbit-equality check used for O. Needs a solver build that prints level-1 covers as "SURV [..]" lines when LR_PRINT_SURV=1 (box build bin_solver9); set B to your binary.
import subprocess,os,sys
B='/workspace/lr-ideas/bin_solver9/release/lr-solver'
def canon(w,p):
    best=None
    for u in range(1,p):
        c=tuple(sorted(min(u*x%p,p-u*x%p) for x in w))
        if best is None or c<best: best=c
    return best
def run(n,p,orderly):
    env=dict(os.environ,LR_PRINT_SURV='1',LR_ORDERLY=str(orderly),LR_LIFT_PRUNE='1')
    o=subprocess.run([B,'solve',str(n),str(p),'1','--threads','4','--max-survivors','20000000'],env=env,capture_output=True,text=True).stdout.splitlines()
    S=[eval(l[5:]) for l in o if l.startswith('SURV ')]
    return o[0], S
for spec in sys.argv[1:]:
    n,p=map(int,spec.split(':'))
    h0,S0=run(n,p,0); h1,S1=run(n,p,1)
    O0=set(canon(w,p) for w in S0); O1=set(canon(w,p) for w in S1)
    g=lambda h,k: h.split(k+'=')[1].split()[0]
    print(f"n={n} p={p}: nodes {g(h0,'cover_nodes')} -> {g(h1,'cover_nodes')}; l1 {len(S0)} -> {len(S1)}; orbits {len(O0)} vs {len(O1)}; missing {len(O0-O1)} extra {len(O1-O0)}",flush=True)
