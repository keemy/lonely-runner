from collections import defaultdict
from statistics import mean
import json,sys
data=defaultdict(lambda:defaultdict(list))
seen={}
for row in open(sys.argv[1]):
    key,kind,payload=row.split(maxsplit=2)
    x=json.loads(payload)
    test={k:v for k,v in x.items() if k not in ('phase1_ms','phase2_ms','gpu_ms','wall_ms')}
    assert test==seen.setdefault(key,test) and x['verdict']=='EMPTY',key
    data[kind][key].append(x)
for k,v in data.items():
    assert set(v)==set(seen)
    for p in ['all','239','229','233']:
        print(k,p,*[round(sum(mean(x[f] for x in g) for key,g in v.items() if p=='all' or key.startswith(p)),2) for f in ['phase1_ms','phase2_ms','wall_ms']])
