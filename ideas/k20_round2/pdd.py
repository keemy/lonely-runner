import sys,math,collections,itertools,functools,re
from pathlib import Path
from math import log,prod,ceil
D=232792560
suites={20:[512,361,529,625,243,343],18:[289,512,529,625],19:[243,361,512,529,625],21:[343,512,529,625,729,841]}
def facts(d):
 f={}
 for p in [2,3,5,7,11,13,17,19,23,29]:
  while d%p==0:
   f[p]=f.get(p,0)+1; d//=p
 assert d==1
 return f
def bonus(d,k):return prod(p**ceil(v/k) for p,v in facts(d).items())
@functools.lru_cache(None)
def runset(d,k):
 f=facts(d)
 vals=[]
 for ii in itertools.product(*[range(ceil(v/k)+1) for v in f.values() if v>=2]):
  h=1;b=d
  for (p,v),i in zip([(p,v) for p,v in f.items() if v>=2],ii):
   h*=p**i;b//=p**(min(i*k,v)-i)
  vals.append((h,b))
 return vals
def minbonus(d,k,g):
 return min((b*((g+h-1)//h*h)**(k-1),h) for h,b in runset(d,k))
def read(path):
 rows=collections.Counter()
 for l in open(path):
  if l.startswith('chunk'):ch=l.split()[1].split('.')[0];continue
  if not l.endswith('\n'):break
  k,g,m,u,c,e=map(int,l.split())
  rows[ch,k,g,m,u,c,e]+=1
 return rows
def summarize(k,path):
 rows=read(path)
 print('k',k,'rows',sum(rows.values()),len(rows),len(set(a[0] for a in rows)),len(set((a[1],a[2]) for a in rows)))
 base=math.lcm(*range(1,k)) if k!=19 else D
 base=D if k==20 else base
 for mods in ([],suites[k][:1],suites[k]):
  d=math.lcm(base,*mods)
  groups=collections.defaultdict(list)
  for (ch,s,g,m,u,c,e),cnt in rows.items():
   v=m*log(13591409143/5000000000)-u*log(1+c/e)+log(d)
   last=v-log(bonus(d,s))-(s-1)*log(g)
   groups[s].append((last,g,ch,cnt))
  print(mods,'threshold')
  for s,t in sorted(groups.items()):
   peak=max(t)
   if not mods or len(mods)==1:
    print(s,round(peak[0],4),end='; ')
    continue
   bt=(-1000,)
   for approx,g,ch,cnt in sorted(t,reverse=True):
    if approx<=bt[0]:break
    best,h=minbonus(d,s,g)
    bt=max(bt,(approx-log(best/(g**(s-1)*bonus(d,s))),g,h,ch))
   print('s',s,round(peak[0],4),peak[1:3],round(bt[0],4),bt[1:])
  print()
if __name__=='__main__':summarize(int(sys.argv[1]),sys.argv[2])
