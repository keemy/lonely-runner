import csv,sys,json,hashlib
from pathlib import Path
r=Path(__file__).parent
d=Path(sys.argv[1])
s=(r/'Charge.lean').read_text()
seen={}
data={}
for p in sys.argv[3:]:
    j=json.load(open(p))
    for o in j['surviving_orbits']:
        k=(int(Path(p).stem[1:3]),j['a'],o['g_sat'])
        assert k not in data
        data[k]=o['sample_basis']
for row in csv.reader(open(sys.argv[2])):
    n,a,g=map(int,row[:3])
    assert int(row[3])==6
    fname=f'core-{n}-{a}-{g}.txt'
    dig=hashlib.sha256((d/fname).read_bytes()).hexdigest()
    if dig not in seen:
        seen[dig]='raw'+str(len(seen))
        s+='\nprivate def '+seen[dig]+' : String := include_str "'+fname+'"\n'
    mat=str(data.pop((n,a,g))).replace('[','#[')
    x,y=row[-1].split('/')
    s+=f'example : TestPrefix.check {n} {a} {mat} {seen[dig]} ⟨{x},{y}⟩ = true := by native_decide\n'
assert not data
print('distinct cores',len(seen),'checks',s.count('example :'))
(d/'Cores.lean').write_text(s)
