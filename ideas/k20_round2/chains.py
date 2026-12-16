"""Screen the configured k=18..21 chains without importing the fleet service."""
import ast
from pathlib import Path
from math import prod
from lifts import grid, passes
mod=ast.parse(Path('tools/fleet/server.py').read_text())
def table(name):
    return ast.literal_eval(next(t.value for t in mod.body if isinstance(t,ast.AnnAssign)
                                 and isinstance(t.target,ast.Name) and t.target.id==name))
chains=table('PP_GATE_SAFE_CHAINS')
obstructions=[]
for k in range(18,22):
    v=tuple(range(1,k))
    for power,chain in sorted(chains[k].items()):
        m=prod(map(int,chain.split(',')))*power
        if prod(v)%power==0:
            status='excluded by product'
        elif not passes(v,m,power):
            status='other filter'
        elif not grid(v,m):
            status='grid witness'
        else:
            status='needs tight exception'
            obstructions.append((k,power))
        print(k,power,chain,m,status)
assert obstructions==[(19,529),(19,625)]
