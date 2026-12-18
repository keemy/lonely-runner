from collections import defaultdict
from statistics import mean
import sys,csv
data=defaultdict(lambda:defaultdict(lambda:defaultdict(list)))
checks={}
for x in csv.reader(open(sys.argv[1])):
    key=x[2]
    assert x[7:]==checks.setdefault(key,x[7:]),(key,x[7:],checks[key])
    data[key.rsplit('-',1)[0]][x[0]][key].append(int(x[6]))
for group,t in data.items():
    print(group,*[(k,len(d),round(sum(mean(l) for l in d.values())/1000,2)) for k,d in t.items()])
    assert all(set(d)==set(next(iter(t.values()))) for d in t.values())
