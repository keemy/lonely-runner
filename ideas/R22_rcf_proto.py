# Free RCF using the cap2 dual y_t = 1/max_{allowed v ∋ t} c_v (already computed by LR_CAP=2 at every node).
# Child v (or any class) with rc_v = 1 - y(A_v ∩ U) > rem - y(U) cannot be in any completion -> skip & forbid.
import sys,random
fn=sys.argv[1]; MODE=int(sys.argv[6]) if len(sys.argv)>6 else 1; n,p,rem0,ns=int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
half=(p-1)//2; K=n+1
def bad(t,v): r=(t*v)%p; d=min(r,p-r); return K*d<p
A=[0]*(half+1); AL={}
for v in range(1,half+1):
    AL[v]=[t for t in range(half) if bad(t+1,v)]
    for t in AL[v]: A[v]|=1<<t
COV=[[v for v in range(1,half+1) if (A[v]>>t)&1] for t in range(half)]
FULL=(1<<half)-1; pc=int.bit_count
def dfs(rem,cov,forb,st,use):
    st[0]+=1
    U=FULL&~cov
    if rem==0: return
    allowed=[v for v in range(1,half+1) if v not in forb]
    if rem==1:
        for v in allowed:
            if U&~A[v]==0: st[1]+=1
        return
    need=pc(U); c={v:pc(A[v]&U) for v in allowed}
    cs=sorted(c.values(),reverse=True)
    if sum(cs[:rem])<need: return
    Ul=[t for t in range(half) if (U>>t)&1]
    y={}
    for t in Ul:
        mx=max((c[v] for v in COV[t] if v not in forb),default=0)
        if mx==0: return
        y[t]=1.0/mx
    lb=sum(y.values())
    if lb>rem+1e-9: return            # cap2
    slack=rem-lb
    if use==2:
      for it in range(2):
        newf=[v for v in allowed if v not in forb and 1.0-sum(y[t] for t in AL[v] if t in y)>slack+1e-9]
        if not newf: break
        forb=set(forb)|set(newf); st[2]+=len(newf)
        allowed=[v for v in allowed if v not in forb]
        c={v:pc(A[v]&U) for v in allowed}; cs=sorted(c.values(),reverse=True)
        if sum(cs[:rem])<need: return
        y={}
        for t in Ul:
            mx=max((c[v] for v in COV[t] if v not in forb),default=0)
            if mx==0: return
            y[t]=1.0/mx
        lb=sum(y.values())
        if lb>rem+1e-9: return
        slack=rem-lb
    best=min(Ul,key=lambda t: sum(1 for v in COV[t] if v not in forb))
    f=set(forb); top=sum(cs[:rem-1])
    for v in COV[best]:
        if v in f: continue
        if need-c[v]>top: f.add(v); continue   # solver look-ahead (cut 1 for the child)
        if use:
            rc=1.0-sum(y[t] for t in AL[v] if t in y)
            if rc>slack+1e-9: st[2]+=1; f.add(v); continue
        dfs(rem-1,cov|A[v],f,st,use); f.add(v)
lines=[l for l in open(fn) if l.startswith('NODE')]
random.seed(7); lines=random.sample(lines,min(ns,len(lines)))
t0=t1=c0=c1=sk=0
for line in lines:
    parts=line[5:].split('|'); U=eval(parts[0]); F=set(eval(parts[1]))
    cov=FULL
    for t in U: cov&=~(1<<t)
    s0=[0,0,0]; dfs(rem0,cov,F,s0,False); s1=[0,0,0]; dfs(rem0,cov,F,s1,MODE)
    t0+=s0[0]; t1+=s1[0]; c0+=s0[1]; c1+=s1[1]; sk+=s1[2]
print(f"RCF-cap2dual {fn} rem={rem0} samples={len(lines)} nodes cap2={t0} cap2+RCF={t1} ratio={t0/max(1,t1):.2f}x skips={sk} covers {c0}/{c1}")
