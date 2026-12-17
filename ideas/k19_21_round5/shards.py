import sys,json,csv
from collections import Counter
from pathlib import Path
ls=Path(sys.argv[1]).read_text().splitlines()
assert len(ls)==160
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['k','p','shard','stock','both','old_ms','both_ms','matched_covers','hash'])
for l,r in zip(ls[::2],ls[1::2]):
    a,b=l.split(),r.split()
    assert a[:3]==b[:3] and (a[3],b[3])==('stock','both')
    x,y=map(json.loads,[a[4],b[4]])
    ok='TIMEOUT' not in (x['verdict'],y['verdict'])
    if ok:
        for f in ['verdict','l1_covers','l1_hash','census_covers','tree_covers','cover_nodes','survivors']:assert x[f]==y[f],(a[:3],f)
    out.writerow([int(a[0])+1,a[1],a[2],x['verdict'],y['verdict'],x['wall_ms'],y['wall_ms'],x['l1_covers'] if ok else '',x['l1_hash'] if ok else ''])
