"""One candidate Q at a time, following scripts/emit_concrete_q_certs.compute_k20_schedule."""
import tempfile, subprocess, sys
from pathlib import Path
sys.path.insert(0,str(Path('scripts').resolve()))
import emit_concrete_q_certs as e
base=list(range(1,20))
ivs=e.sq0.get_intervals_base(19,base)
with tempfile.TemporaryDirectory() as td:
    exe=str(Path(td)/'cdcl')
    subprocess.run(['cc','-O3','scripts/cdcl_sat.c','-lm','-o',exe],check=True)
    for q in (248,496,992,736,1058,1444,1372,464):
        for d in (4,5):
            clauses=e.build_onehot_dimacs(19,d)
            for j in range(d):
                clauses.append([-(i*d+(j*x)%d+1) for i,x in enumerate(base)])
            _,boxes=e.build_concrete_box_list(19,base,d,q,ivs,alls0=False)
            clauses.extend(boxes)
            status,_,_=e.sq0.run_cdcl(exe,19*d,clauses,19,d,timeout_s=15.)
            print(q,d,len(clauses),status,flush=True)
