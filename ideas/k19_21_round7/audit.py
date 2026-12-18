"""Check totals, the orbit-to-charge join, exact margin arithmetic and solver controls."""
from collections import Counter,defaultdict
from pathlib import Path
import csv,json
from fractions import Fraction as Q
from statistics import mean
r=Path(__file__).resolve().parent
def records(name):
    with (r/name).open() as f:return list(csv.reader(f))
def cells(sub,n,lo,hi):
    ret=[]
    for a in range(lo,hi+1):
        j=json.loads((r/sub/f'g{n}-{a}.json').read_text())
        assert (j['r'],j['a'])==(5,a)
        ret.append(j)
    return ret
for n,start,total in [(20,10,(280,1099999774)),(19,9,(285,1586513113))]:
    j=cells('enum',n,start,n)
    assert all(x['g_min']==330 and x['maxg']==329 and x['admitted_bases']==x['num_orbits']==0 for x in j)
    assert tuple(sum(x[k]for x in j)for k in ('profiles_count','leaves'))==total
def join(groups,names):
    need=[]
    for n,items in groups:
        for j in items:
            assert len(j['surviving_orbits'])==j['num_orbits']
            for z in j['surviving_orbits']:
                need.append((n,j['a'],z['g_sat']))
    got=[]
    for name in names:
        for row in records(name):
            n,a,g,b,u,h=map(int,row[:6])
            assert b==6 and u==a-b and n>=a
            assert Q(row[6])+Q(row[7])==Q(row[8])<0 and Q(row[7])>=0
            got.append((n,a,g))
    assert Counter(got)==Counter(need)
    print('margin checks',len(got),'closest to zero',max(Q(row[-1])for name in names for row in records(name)))
join([(18,cells('orbits',18,9,18)),(19,cells('orbits',19,9,9))],['charges.csv'])
join([(18,cells('low',18,9,18))],['try9.csv','low10.csv','low11-13.csv','low14-18.csv'])
for name in ['held.log','static.log']:
    pairs=Counter()
    seen={}
    for line in (r/name).read_text().splitlines():
        shard,v,s=line.split(maxsplit=2)
        j=json.loads(s)
        core={k:x for k,x in j.items() if not k.endswith('_ms')}
        assert core==seen.setdefault(shard,core) and j['verdict']=='EMPTY'
        pairs[shard,v]+=1
    assert set(pairs.values())=={2} and len(seen)==15 and len(pairs)==(60 if name=='held.log' else 45)
for name in ['flat.csv','transfer.csv','full3.csv']:
    sets=defaultdict(set);timing=defaultdict(lambda:defaultdict(list))
    for row in records(name):
        i=3 if name=='full3.csv' else 6
        v=row[0];key=tuple(row[1:3])
        sets[key].add(tuple(row[i+1:]))
        timing[key][v].append(int(row[i]))
    assert all(len(x)==1 for x in sets.values())
    for x in timing.values():
        assert len(x)==2 and all(len(a)==2 for a in x.values())
    print(name,'matched groups',len(sets))
for p in ('19-701','20-823'):
    for name in ['hold','depth','pilot']:
        rows=records(f'{name}-{p}.csv')[1:]
        assert len(rows)==(48 if name=='depth' else 204)
        assert all(int(row[-2])>0 and int(row[-1])>0 for row in rows)
join([(18,cells('low350',18,10,11))],['low350/charges.csv'])
ss=records('signed.csv')
assert len(ss)==89 and all(Q(x[4])<=Q(x[3]) and Q(x[5])<0 for x in ss)
assert sum(Q(x[4])<Q(x[3]) for x in ss)==55
join([(18,cells("joint",18,9,9))],["joint/charges.csv"])
print('Checks passed')
