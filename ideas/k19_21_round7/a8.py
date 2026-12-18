import json,hashlib,sys
from pathlib import Path
p=Path(sys.argv[1])
d=Path(sys.argv[2]);d.mkdir(parents=True,exist_ok=True)
j=json.load(open(p));n=int(p.stem[1:3])
s='import FastGenum\nopen LonelyRunner.FastGenum\nset_option maxHeartbeats 0\n'
for i,o in enumerate(j['surviving_orbits']):
    raw=o['thmk_cert_mout'].pop('encoded')
    name='core'+str(i)+'.txt'
    o['sha256_encoded']=hashlib.sha256(raw.encode()).hexdigest()
    (d/name).write_text(raw)
    s+=f'private def core{i} : String := include_str "{name}"\n'
    s+=f'example : ((decodeSOSCert core{i}).map (checkTernaryRieszSOSCert {n} 5 8)).getD false = true := by native_decide\n'
(d/'Direct.lean').write_text(s)
print(json.dumps(j,indent=1))
