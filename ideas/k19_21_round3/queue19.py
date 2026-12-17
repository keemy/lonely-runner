"""Compare the saved plan to a reproducible snapshot, optionally checking current queue membership."""
import ast, math, re, sqlite3, sys, subprocess, tempfile
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0,str(Path('scripts').resolve()))
import optimize_tail_portfolio as opt
import check_fleet_plan_lean as guard
D=232792560
def plan(k):
    name='base' if k==21 else 'planned'
    text=Path('LonelyRunner/Sieve/PlannedCerts.lean').read_text()
    return ast.literal_eval(re.search(fr'def k{k}_{name}_primes : List ℕ := (.+)',text)[1])
def value(xs):
    assert len(set(xs))==len(xs)
    return math.log(D*math.prod(xs))
def lean(k,ps):
    with tempfile.TemporaryDirectory() as tmp:
        f=Path(tmp)/'Test.lean'
        f.write_text(guard.emit_lean_check(k,sorted(ps)))
        subprocess.run(['lake','env','lean',str(f)],check=True)
if __name__=='__main__':
    saved=plan(19)
    actual=sorted(saved+[233])
    if '--db' in sys.argv:
        con=sqlite3.connect('file:tools/fleet/fleet.db?mode=ro',uri=True)
        jobs=con.execute("SELECT DISTINCT p FROM tasks WHERE run_id in ('k19_fs_hyb','k19_fs_tail') ORDER BY p")
        assert sorted([31,37,53,71,73]+[p for p, in jobs])==actual
        con.close()
    for team in (saved,actual):
        print('count,log',len(team),round(value(team),7))
        print('singleton drops',[p for p in team if opt.verify_check_prime_cert(D,F(542),[x for x in team if x!=p])])
    assert not opt.verify_check_prime_cert(D,F(542),actual[2:])
    costs=opt.load_knuth_costs(19)
    for s in (0,1):
        best=max((p for p in actual if p in costs),key=lambda p:costs[p][s])
        print('seed',s,'largest estimated removable cost',best, costs[best][s], 'fraction',
              round(costs[best][s]/sum(costs[p][s] for p in actual if p in costs),5))
    for p in (613,239,233,683):
        ps=[x for x in actual if x!=p]
        print('omit',p,'log',round(value(ps),7),'margin',round(value(ps)-542,7),flush=True)
        if '--lean' in sys.argv:lean(19,ps)
