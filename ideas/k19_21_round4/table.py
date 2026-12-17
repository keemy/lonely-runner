import json,sys,collections,math
from fractions import Fraction as F
def read(f):
    return [json.loads(l) for l in open(f)]
def peaks(zs):
    top={}
    for z in zs:
        for r,d,b,h in z['rows']:
            a=z['k']-1-z['sm']
            key=z['k'],r,a
            if key not in top or b>top[key][0]:top[key]=(b,z['w'],d)
    return top
if __name__=='__main__':
    for f in sys.argv[1:]:
        zs=read(f)
        print(f,len(zs))
        t=peaks(zs)
        for k in (19,20,21):
            print(k,' '.join(f'{r}/{a} {b:.2f}@{float(F(w.split(",")[0])):.2f}' for (kk,r,a),(b,w,d) in sorted(((i,v) for i,v in t.items() if i[0]==k),key=lambda x:-x[1][0])[:8]))
