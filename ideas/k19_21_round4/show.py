from table import *
for f in sys.argv[1:]:
    zs=read(f)
    for i in sorted(set(z['idx'] for z in zs)):
        xs=[z for z in zs if z['idx']==i]
        t=peaks(xs)
        print(i,len(xs))
        for k in [19,20,21]:
            print(k,' '.join(f'{r}/{a} {b:.2f}@{float(F(w.split(",")[0])):.2f}' for (kk,r,a),(b,w,d) in sorted(((i,v) for i,v in t.items() if i[0]==k),key=lambda x:-x[1][0])[:5]))
        for z in xs:
            if z['k']==20 and z['sm']==10 and z['w']=='1,41/40':print('fs:',[round(float(F(y))*1e6) for y in z['levels']])
