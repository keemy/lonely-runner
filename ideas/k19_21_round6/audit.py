import csv,sys
from pathlib import Path
from collections import defaultdict
rows=list(csv.DictReader(open(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("times.csv"))))
cases=defaultdict(list)
for x in rows: cases[x['p'],x['item'],x['len']].append(x)
def seconds(z,t): return sum(int(x['us']) for x in z if x['variant']==t)/2000000
for (p,item,k),runs in cases.items():
    assert len({tuple(v for l,v in x.items() if l not in ('us','variant')) for x in runs})==1
    assert all(x['verdict']=='Closed' for x in runs)
    assert [x['variant'] for x in runs]==(['ref','col','single','single','col','ref'] if k=='17' else ['ref','all','all','ref'])
print("len p items roots multi base_s column_s final_s speedup min_item_speedup")
for k in ('17','16','0'):
    for p in ('239','229','233','191','251','293'):
        batches=[z for (pp,_,kk),z in cases.items() if pp==p and kk==k]
        if not batches: continue
        z=sum(batches,[])
        a,b,c=[seconds(z,t) for t in ('ref','col','single' if k=='17' else 'all')]
        worst=min(seconds(q,'ref')/seconds(q,'single' if k=='17' else 'all') for q in batches)
        print(k,p,len(batches),sum(int(q[0]['roots']) for q in batches),sum(int(q[0]['multi']) for q in batches),*(round(v,5) for v in [a,b,c,a/c,worst]))
print(len(rows),len(cases))
assert len(rows)==160 and len(cases)==31
for (p,item,k),batch in cases.items():
    selected=(Path(__file__).parent/'inputs'/item).read_text().splitlines()
    if k=='0': selected=selected[:512]
    else: selected=[v for v in selected if v.count(',')+1==int(k)][:(300 if k=='17' else 2)]
    assert len(set(selected))==int(batch[0]['roots']),item
    assert sum(v.count(',')<16 for v in selected)==int(batch[0]['multi']),item
