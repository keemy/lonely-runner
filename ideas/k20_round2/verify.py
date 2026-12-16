"""Fast consistency checks on saved evidence. Run from the repository root."""
import csv, json, re, statistics, subprocess, sys
from pathlib import Path
from math import isclose

here=Path(__file__).resolve().parent
def read(name):
    return (here/name).read_text()
def records(name):
    return list(csv.DictReader(read(name).splitlines()))
if not __debug__:
    sys.exit("Run without -O")
a,b=records('roots.csv'),records('retry.csv')
assert len(a)==50 and len(b)==3
assert all(x['verdict']=='TIGHT' and x['tight']=='1' and x['other']=='0' for x in a[:2])
rows={int(x['start']):x for x in a[2:]}
assert sorted(rows)==list(range(2,3074,64))
assert [int(x['start']) for x in b]==[i for i,r in rows.items() if r['verdict']=='TIMEOUT']
for x in b:
    i=int(x['start'])
    assert rows[i]['l1hash']==x['l1hash']
    rows[i]=x
assert all(x['verdict']=='EMPTY' and x['width']=='64' and x['other']=='0' for x in rows.values())
ms=sorted(float(x['ms']) for x in rows.values())
assert round(sum(ms),1)==213720.6 and round(statistics.median(ms),1)==1838.2
assert isclose(sum(ms[-3:])/sum(ms),.532,abs_tol=.0001)
assert sum(int(x['nodes']) for x in rows.values())==490459259
assert sum(int(x['wshift']) for x in rows.values())==95
control=list(map(json.loads,read('control.jsonl').splitlines()))
assert len(control)==len(records('control.csv'))==2
for x,y in zip(control,records('control.csv')):
    for key,alt in [('nodes','nodes'),('l1_hash','l1hash'),('work_items','width'),
                    ('verdict','verdict'),('closed_tight','tight'),('closed_wshift','wshift'),
                    ('survivors','other')]:
        assert str(x[key])==y[alt]
for name,expect in [('t625.log',[17,17,12]),('mid.log',[17,12]),('split.log',[4]),('fullpp.log',[17,3]),('next.log',[17,17])]:
    assert [int(l.split()[2]) for l in read(name).splitlines() if l.startswith('SUMMARY')]==expect
assert 'Lean accepted' in read('replay.log')
assert read('leaf.log').count('[propext, Classical.choice, Quot.sound]')==3
for stem in ['portfolio','lifts','cache','concrete','chains']:
    actual=subprocess.check_output([sys.executable,str(here/(stem+'.py'))],text=True)
    assert actual==read(stem+'.txt'),stem
report=read('../K20_VALIDATED_ROADMAP_ROUND_2.md')
assert list(map(int,re.findall(r'^## (\d+)\.',report,re.M)))==list(range(1,11))
paths=re.findall(r'\]\(([^)]*)\)',report)
for name in paths:
    assert (here.parent/name.split('#')[0]).exists(),name
print('Passed sample, parity, synthesis log, list, lift, cache, SAT and report checks.',len(paths),'links.')
