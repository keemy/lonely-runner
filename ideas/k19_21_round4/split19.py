from screen import *
def trial(job):
    i,s,cut=job
    n=18;r=6;d=11699
    lo,hi=e.build_w_grid_for_round(n,False)[i]
    assert lo<=s*F(1,2)+cut
    lehi=min(hi,s*F(1,2)+cut)
    ct=e.e0.synthesize_calc_table_for_n(n)
    def bound(le):
        up=lehi if le else hi
        h=ew.compute_best_hw_all_ranks(n,[r],lo,up,ct,tail_le=(s,cut) if le else None)[r]['H_val']
        levels=[]
        for j in range(1,n-r):
            pf=tuple(e.rat_floor_sig(x,sig=4) for x in levels)
            v,ent=e.synthesize_rpp_n2_entry(n,j,min(j-1,n-9),lo,up,[] if le else [(s,cut)],pf)
            assert e._check_rpp_n2_entry_fj_bound_q(ent,v,levels)
            levels.append(v)
        return round(stage(n,h,r,d,levels),6)
    return i,s,str(cut),bound(True),bound(False)
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=2,initializer=tune,initargs=(10,)) as ex:
        jobs=[(int(i),s,F(c)) for i in sys.argv[1:] for s,c in [(3,'.005'),(3,'.0075'),(3,'.010'),(3,'.015'),(3,'.020'),(4,'.003'),(4,'.005'),(4,'.0075'),(4,'.010'),(5,'.001'),(5,'.002')]]
        for z in ex.map(trial,jobs):
            print(*z,flush=True)
