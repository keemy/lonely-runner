import csv, json
from collections import defaultdict
from pathlib import Path
r=Path(__file__).parent
s=defaultdict(list)
for line in (r/'shards.txt').read_text().splitlines():
    spec,v,j=line.split()
    s[spec].append((v,json.loads(j)))
assert len(s)==12
for tag,m in s.items():
    assert [kind for kind,j in m]==['stock','live','live','stock']
    for f in ('verdict','cover_nodes','l1_covers','l1_hash','census_covers','tree_covers','work_items','survivors'):
        assert len({j[f] for _,j in m})==1,(tag,f)
    assert m[0][1]['verdict']=='EMPTY'
for p in ('239','229','233',''):
    a=[m for tag,m in s.items() if tag.startswith(p)]
    vals=[sum(j[t] for m in a for kind,j in m if kind==v)/2 for t in ('phase2_ms','wall_ms') for v in ('stock','live')]
    print(p or 'total',len(a),sum(m[0][1]['tree_covers'] for m in a),*[round(x,2) for x in vals+[vals[0]/vals[1],vals[2]/vals[3]]])
pairs=list(csv.DictReader((r/'pairs.csv').open()))
assert len(pairs)==18
for p in ('239','229','233'):
    z=[q for q in pairs if q['p']==p]
    for a,b in zip(z[:3],z[3:]):
        assert all(a[k]==b[k] for k in ('roots','total','hash','verdict','item'))
    x,y=[sum(int(a['us']) for a in h) for h in (z[:3],z[3:])]
    print(p,x,y,round(x/y,3))
for file in ('nodes.csv','plain.csv'):
    z=list(csv.DictReader((r/file).open()))
    assert len(z)==180 and all(x['frontiers']=='1' and x['status']=='EMPTY' for x in z)
    for p in ('701','823'):
        cases=defaultdict(dict)
        for x in z:
            if x['p']==p: cases[x['task']][x['it']]=int(x['nodes'])
        assert len(cases)==30
        a,b,c=[sum(q[t] for q in cases.values()) for t in ('0','24','64')]
        print(file,p,a,b,c,round(a/c,3),sum(q['0']>q['64'] for q in cases.values()),
              *(round(sum(float(x['time_ms']) for x in z if x['p']==p and x['it']==t),2) for t in ('0','24','64')))
port=[json.loads(x) for x in (r/'port.txt').read_text().splitlines() if x.startswith('{')]
assert len(port)==4
for tag,x in zip(('239-286','239-352','229-341','233-385'),port):
    for key in ('verdict','cover_nodes','l1_covers','l1_hash','census_covers','tree_covers','survivors'):
        assert x[key]==s[tag][0][1][key]
lean=(r/'lean.txt').read_text().splitlines()
assert len(lean)==32
for z in (lean[:16],lean[16:]):
    assert [v.split()[0] for v in z[::4]]==['default','split','split','default']
    for i in (1,2):
        ts=[float(v.split()[1]) for v in z[i::4]]
        a=(ts[0]+ts[3])/2
        b=(ts[1]+ts[2])/2
        print(z[0],z[i].split()[0],a,b,100*(1-b/a))
threads=defaultdict(list)
for line in (r/'threads.txt').read_text().splitlines():
    tag,v,j=line.split()
    x=json.loads(j)
    for key in ('verdict','cover_nodes','l1_covers','l1_hash','census_covers','tree_covers','survivors'):
        assert x[key]==s[tag][0][1][key]
    threads[v].append(x)
assert len(threads['stock'])==len(threads['port'])==4
for t in ('phase2_ms','wall_ms'):
    a,b=(sum(x[t] for x in threads[v]) for v in ('stock','port'))
    print(t,a,b,a/b)
