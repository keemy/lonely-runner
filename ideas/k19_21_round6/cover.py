from pathlib import Path
import sys
d=Path(sys.argv[1])/'solver'
d.mkdir(exist_ok=True,parents=True)
for src in Path("tools/solver/src").glob("*.rs"):
    s=src.read_text().replace("macos","no_metal")
    if src.name=='solver.rs':
        where=s.index('fn cover_dfs_fast_pattab_body')
        p=s.index('    // Save parent gains',where)
        s=s[:p]+'''    // Compare only below a fixed prefix, recording matching cut frontiers.
    static CFG: std::sync::OnceLock<(usize,usize,usize)>=std::sync::OnceLock::new();
    let &(limit,rounds,width)=CFG.get_or_init(|| {
        let x=|v|std::env::var(v).unwrap().parse().unwrap();
        (x("R6_LIMIT"),x("R6_IT"),x("R6_WIDTH"))
    });
    if rem<=limit && rounds>0 && wg_gains_valid && rem>=3 && extra_dual(ct,rem,&uncov,&forb,&ctx.allowed_full,wgain_scr.weights_u16(),rounds) {stats.cap_prunes+=1;return true;}
''' + s[p:]
        p=s.index('        let next_cov = covered.or_bitset(&ct.masks[v]);',p)
        s=s[:p]+'''        if rem>limit && width>0 {
            let h=acc[..depth].iter().fold(7usize,|h,&x|h.wrapping_mul(6364136223846793005usize).wrapping_add(x as usize));
            let offset=(h>>22)%m;
            if (ci+m-offset)%m>=width {cur_forb.set(v); continue;}
        }
''' + s[p:]
        p=s.index('            if !cover_dfs_fast_pattab::<NW>(',p)
        s=s[:p]+'''            if rem==limit+1 && width>0 {eprintln!("frontier {:?} {:?} {:?}",&acc[..depth+1],next_cov.w,child_forb.w);}
''' +s[p:]
        s+=Path(__file__).with_name("dual.inc").read_text()
    (d/src.name).write_text(s)
