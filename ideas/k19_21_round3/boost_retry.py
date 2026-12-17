"""Use exact search even when a floating simulation rules out the cell."""
from pathlib import Path
import inspect, sys
sys.path.insert(0,str(Path('ideas/k20_round2').resolve()))
from boost import run, e, F

def override(mode):
    src = inspect.getsource(e.solve_interval_n2)
    assert src.count('if not sim_ok:')==1
    if mode=='exact':
        src=src.replace('if not sim_ok:', 'if False:')
    if mode=='fine':
        src=src.replace('if not sim_ok:', 'if False:').replace('0.005 if extended_budget','0.0002 if extended_budget').replace('11 if extended_budget','15 if extended_budget').replace('65 if extended_budget','90 if extended_budget')
    exec(compile(src,'probe','exec'),e.__dict__)
if __name__=='__main__':
    override(sys.argv[1])
    for i in sys.argv[2:]:
        run((20,(),F('624.75'),F(775),F(745),True,int(i),1))
