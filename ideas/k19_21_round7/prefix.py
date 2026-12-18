import json,sys
from pathlib import Path
r=Path(__file__).parent
d=Path(sys.argv[1])
dest=d/'prefix.rs'
src=Path('tools/genum/src').resolve()
s=''.join(f'#[path="{src}/{m}.rs"] mod {m};\n' for m in ['riesz','lattice','thmk','thmk_deg2','thmk_deg3','thmk_mout'])
cmp=(src/"thmk.rs").read_text().replace("self.num * rhs.den <= rhs.num * self.den","!ratio_cmp(self,rhs).is_gt()").replace("self.num * rhs.den < rhs.num * self.den","ratio_cmp(self,rhs).is_lt()")
(d/"thmk.rs").write_text(cmp+"\n"+(r/"order.inc").read_text())
s=s.replace(str(src/"thmk.rs"),str((d/"thmk.rs").resolve()))
s+=(r/'prefix.inc').read_text()+'\nfn main(){\n'
for path in sys.argv[2:]:
    n=int(Path(path).stem[1:3])
    j=json.load(open(path))
    for o in j['surviving_orbits']:
        a=j['a']
        b=str(o['sample_basis']).replace('[','vec![')
        s+=f'assess({n},{a},{o["g_sat"]},{b});\n'
dest.write_text(s+'}\n')
