"""Small checks on the saved Round 5 data."""
import csv, math,statistics
from pathlib import Path
root=Path(__file__).parent
def data(f):return list(csv.DictReader((root/f).open()))
def pair(f):
    lines=(root/f).read_text().splitlines()
    for i in range(0,len(lines),16):
        z=lines[i:i+16]
        assert [s.split()[0] for s in z[::4]]==['orig','wide','wide','orig']
        t=[float(v.split()[1]) for v in z[1::4]]
        a,b=(t[0]+t[3])/2,(t[1]+t[2])/2
        print(z[0].split()[1],z[0].split()[-1],z[4].split()[-1],round(a,3),round(b,3),round(100*(1-b/a),2))
for f in ['time22.txt','time11_boost.txt']:pair(f)
allrows=data('prefix.csv')
assert len(allrows)==60
print('k p stock hash both ratio')
g=[]
for i in range(0,len(allrows),6):
    z=allrows[i:i+6]
    assert len({(v['hash'],v['nodes'],v['census'],v['tree'],v['n'],v['p']) for v in z})==1
    assert all(int(v['census'])+int(v['tree'])==100000 for v in z)
    assert [v['kind'] for v in z]==['stock','hash','both','both','hash','stock']
    a,b,c=[statistics.mean(int(v['microseconds'])/1000 for v in [z[j],z[5-j]]) for j in range(3)]
    print(int(z[0]['n'])+1,z[0]['p'],round(a,2),round(b,2),round(c,2),round(a/c,3))
    g.append(a/c)
print('geomean',statistics.geometric_mean(g))
lean=(root/'two.txt').read_text().splitlines()
assert len(lean)==36 and all(x.endswith('[propext, Classical.choice, Quot.sound]') for x in lean)
assert len(data('roots.csv'))==42
census=data('census.csv')
assert len(census)==32 and all(v['outcome']=='TightOnly' for v in census)
shards=data('shards.csv')
complete=[v for v in shards if 'TIMEOUT' not in (v['stock'],v['both'])]
assert len(shards)==80 and len(complete)==36
assert all(v['stock']==v['both'] and v['hash'] for v in complete)
assert sum(int(v['matched_covers'])>0 for v in complete)==26
print('completed shard totals (ms)',*[round(sum(float(v[key]) for v in complete),2) for key in ('old_ms','both_ms')])
