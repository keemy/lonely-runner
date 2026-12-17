"""Check report arithmetic, coverage of the saved screens, and final outcomes of retries."""
import csv,json,re
from fractions import Fraction as F
from pathlib import Path
p=Path(__file__).parent
def load(file):return (p/file).read_text()
def data(file):return list(map(json.loads,load(file).splitlines()))
rows=data('cover.jsonl')
repair={t['i']:t for t in data('repair19.jsonl')}
assert len(rows)==84 and set(repair)==set(range(5,19))
for k,goal,count in [(19,535.90,62),(20,621.50,68),(21,715.50,73)]:
    peak=[]
    subset=[t for t in rows if t['k']==k]
    assert [t['i'] for t in subset]==list(range(28))
    end=F(1,2)
    for t in subset:
        assert t['count']==count and end==F(t['lo'])
        end=F(t['hi'])
        if k==19 and t['i'] in repair:
            z=repair[t['i']]
            assert (z['lo'],z['hi'],z['count'])==(t['lo'],t['hi'],count)
            assert len(t['cutmiss'])==1 and t['cutmiss'][0][:3]==[6,9,11699]
            assert not z['cutmiss']
            peak.append(max(t['le'][0],z['le'][0],z['ge'][0]))
        elif t['miss']:
            assert not t['cutmiss'] and F(t['lo'])<=F('1.505')
            peak.append(max(t['le'][0],t['ge'][0]))
        else:peak.append(t['raw'][0])
    assert end==F(k-1,2) and max(peak)<goal-.01
    print(k,count*28,'Stage 1 obligations before splits, largest selected row',max(peak))
def ok(files,k,bp,b):
    hits=set()
    for file in files:
        for line in load(file).splitlines():
            if line.startswith(str(k)+' ()') and line.endswith(' ok'):
                row=line.split()
                if row[3:5]==[str(bp),str(b)]:hits.add(int(row[6]))
    return hits
for k,bp,b,files in [(20,775,745,['early20.txt','trace20hyp.txt','rerun20.txt']),
                     (21,920,860,['early21.txt','rerun21.txt']),
                     (21,860,800,['early21.txt','rerun21.txt','boost_split.txt'])]:
    before=ok(files[:1],k,bp,b)
    after=ok(files,k,bp,b)
    assert after==set(range(17))
    print(k,bp,b,len(before),'original,',len(after),'with successful retries')
for files,n,stop in [(['enum20.txt'],19,11),(['enum21.txt','enum10.txt'],20,10)]:
    text='\n'.join(load(file) for file in files)
    cells=re.findall(r'cell \(5, (\d+)\) n=(\d+) gmin=(\d+): profiles=(\d+), leaves=(\d+), admitted_bases=0, distinct_lattices=0, orbits=0, maxg=0, time=([0-9.]+)s',text)
    assert sorted(int(t[0]) for t in cells)==list(range(stop,n+1))
    assert all(int(t[1])==n and int(t[2])==(590 if n==19 else 495 if t[0]=='10' else 540) for t in cells)
    print(n+1,'profiles',sum(int(t[3]) for t in cells),'leaves',sum(int(t[4]) for t in cells),'seconds',round(sum(float(t[5]) for t in cells),3))
with (p/'packed.csv').open() as f:
    assets=list(csv.DictReader(f))
assert len({(a['corpus'],a['chunk']) for a in assets})==178
print('compression totals',*[sum(int(a[t]) for a in assets) for t in ('original','packed')])
assert len(data('variants.jsonl'))==468
tail=load('tail.txt').splitlines()
assert len(tail)==54 and all(float(t.split()[-1])==0 for t in tail)
for log in ['lean19','lean20','lean21','split21','boost_lean20','boost_lean21']:
    assert 'Lean accepted' in load(log+'.txt')
assert load('compressed.txt').count('passed Lean')==2
print('Saved outcomes consistent')
