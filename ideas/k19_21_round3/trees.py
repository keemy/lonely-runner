"""Generate and check parity decision trees for a tight orbit. Run from the repository root."""
from pathlib import Path
from functools import lru_cache
from math import isqrt
import sys, tempfile, subprocess
HERE=Path(__file__).resolve().parent
def base(k,u):
    if u:
        assert k==20
        return (*range(1,18),19,36)
    return tuple(range(1,k))
def clauses(k,q,u):
    assert q%2==0
    xs=base(k,u)
    hits={}
    for t in range(1,q,2):
        bad=tuple((i,b) for i,x in enumerate(xs) for b in range(2)
                  if k*min((t*x+b*q)%(2*q),(-t*x-b*q)%(2*q))<2*q)
        hits[bad]=t
    return sorted(hits.items(),key=lambda row:len(row[0]))
@lru_cache(None)
def tree(k,q,u=False):
    xs=base(k,u)
    rows=clauses(k,q,u)
    leaves=[]
    counts=[0,0]
    def rec(a):
        free=None
        for hits,t in rows:
            if any(a.get(i)==b for i,b in hits):continue
            unfixed=[i for i,b in hits if i not in a]
            if not unfixed:
                counts[0]+=1
                return f'(.time {t})'
            if len(unfixed)==1:
                free=unfixed[0]
                break
        if len(a)==k-1:
            bits=tuple(a[i] for i in range(k-1))
            leaves.append(bits)
            return f'(.diag {bits[0]})'
        if free is None:free=next(i for i in range(k-1) if i not in a)
        counts[1]+=1
        return f'(.split {free} {rec({**a,free:0})} {rec({**a,free:1})})'
    cert=rec({})
    diag=all(all(b==(bits[0]*x)%2 for b,x in zip(bits,xs)) for bits in leaves)
    return diag,len(leaves),counts[0],cert
def path(k,p,q,goal,u=False):
    chain=[]
    while q<goal:
        valid,n,count,_=tree(k,q,u)
        chain.append((q,n,count))
        if not valid:return False,chain
        q*=2
    return True,chain
def emit(k,q,u,prior):
    ok,num,cnt,tr=tree(k,q,u)
    assert ok
    n=k-1
    kind='U' if u else 'S'
    tag=f'{kind}{k}_{q}'
    base_str='u19Base' if u else f'(stdBase {n})'
    prop=f'IsTightLiftBase {n} {q} u19Base' if u else f'IsTightLift {n} {q}'
    upgrade='upgrade' if u else 'standard'
    return f"""
private def tree{tag} : Tree {n} := {tr}
private theorem checked{tag} : check {q} {base_str} (fun _ => 2) tree{tag} = true := by decide +kernel
theorem close{tag} {{v : Fin {n} → ℕ}} (hg : speedGcd v = 1)
    (h : {prop} (fun i => (v i : ℤ))) : HasLR v := by
  rcases {upgrade} (by decide : 0 < {q}) (by decide) tree{tag} checked{tag} h with good | nextLift
  · exact good
  · exact {prior} hg nextLift
#print axioms close{tag}
"""
def lean(k,q,u=False):
    target=7141 if k==21 else 2081 if u else 1901
    ok,chain=path(k,0,q,target,u)
    assert ok,chain
    prior=('hasLR_tightLift20_ge7141' if k==21 else 'hasLR_u19Lift_ge2081' if u else 'hasLR_tightLift19_ge1901')+f' (by decide : {target} ≤ {2*chain[-1][0]})'
    out=''
    for m,_,_ in reversed(chain):
        out+=emit(k,m,u,prior)
        prior=f"close{'U' if u else 'S'}{k}_{m}"
    return out
if __name__=='__main__':
    if len(sys.argv)==1:
        for k,p,q,u in [(21,31,3968,False),(21,29,3712,False),(21,37,2368,False),(21,41,2624,False),(21,667,2668,False),(20,127,254,False),(20,127,254,True)]:
            print(k,p,u,path(k,p,q,7141 if k==21 else 2081 if u else 1901,u))
    else:
        text=(HERE/'Doubling.lean').read_text().split('-- Generated example')[0]
        text+='\nnamespace LonelyRunner.RoundThree\nopen CompositeTight\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
        for spec in sys.argv[1:]:
            k,q,u=map(int,spec.split(','))
            text+=lean(k,q,bool(u))
        text+='\nend LonelyRunner.RoundThree\n'
        with tempfile.TemporaryDirectory() as tmp:
            f=Path(tmp)/'Verify.lean'
            f.write_text(text)
            subprocess.run(['lake','env','lean',str(f)],check=True)
