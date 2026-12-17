"""Resample tied candidates using the same settings as the original 60k probes."""
from queue19 import plan, opt, D, F, value
from pathlib import Path
import csv, os, subprocess, re, sys
path=Path(__file__).with_name('seeds.csv')
SEEDS=(107,223,509,997)
cases={19:[613,659,683],20:[661,683,709,739,757],21:[809,827,829,859]}
def measure():
    env=dict(os.environ,LR_ORDERLY='4',LR_SPLIT_DEPTH='3')
    with path.open('w') as out:
        w=csv.writer(out,lineterminator='\n')
        w.writerow(['k','p','seed','nodes','rel_se'])
        for seed in SEEDS:
            for k,ps in cases.items():
                for p in ps:
                    raw=subprocess.check_output(['tools/solver/target/release/lr-solver','knuth',str(k-1),str(p),'60000','4',str(seed)],env=env,stderr=subprocess.STDOUT,text=True)
                    w.writerow([k,p,seed,re.search(r'nodes=(\S+)',raw)[1],re.search(r'rel_se=(\S+)',raw)[1]])
                    out.flush()
def report():
    rows=list(csv.DictReader(path.open()))
    for k,ps in cases.items():
        costs=opt.load_knuth_costs(k)
        for p in ps:
            extra=[a for a in rows if int(a['k'])==k and int(a['p'])==p]
            assert [int(a['seed']) for a in extra]==list(SEEDS)
            costs[p]=[*costs[p],*[float(a['nodes']) for a in extra]]
        fixed={19:[233],20:[23],21:[23]}[k]
        bound=F({19:'542',20:'624.75',21:'718.75'}[k])
        winners=[]
        for p in ps:
            new=sorted((set(plan(k))|set(fixed))-{p})
            passes=opt.verify_check_prime_cert(D,bound,new)
            print(k,p,'mean',format(sum(costs[p])/6,'.6g'),'log',round(value(new),6),'passes',passes)
            if passes:winners.append(p)
        print('largest removable estimate per seed',[max(winners,key=lambda p:costs[p][i]) for i in range(6)])
if __name__=='__main__':
    if '--measure' in sys.argv:measure()
    report()
