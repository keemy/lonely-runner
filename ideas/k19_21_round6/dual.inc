// Fixed-size integer certificate. No cut depends on floating-point accuracy.
fn extra_dual<const NW:usize>(ct:&CoverTables, rem:usize, uncov:&SmallBitSet<NW>, forb:&SmallBitSet<NW>, allowed:&BitSet, seed:&[u16], rounds:usize)->bool {
    let mut w=[0i32;640];
    let mut velocity=[0i32;640];
    let mut times=Vec::new();
    let mut cand=Vec::new();
    for b in 0..NW{
        let mut t=uncov.w[b];
        while t!=0 {
            let i=64*b+t.trailing_zeros() as usize;t&=t-1;
            times.push(i); w[i]=i32::from(seed[i].max(1))*64;
        }
        let mut live=allowed.w[b]&!forb.w[b];
        while live!=0{
            let v=64*b+live.trailing_zeros() as usize;live&=live-1;
            cand.push((0i64,v));
        }
    }
    if cand.len()<rem{return false}
    for _ in 0..rounds{
        let sum:i64=times.iter().map(|&i|i64::from(w[i])).sum();
        for (g,v) in &mut cand {
            *g=0;
            for b in 0..NW {
                let mut u=ct.masks[*v].w[b]&uncov.w[b];
                while u!=0 { *g+=i64::from(w[64*b+u.trailing_zeros() as usize]);u&=u-1;}
            }
        }
        cand.select_nth_unstable_by(rem-1,|a,b|b.cmp(a));
        let excess=cand[..rem].iter().map(|x|x.0).sum::<i64>()-sum;
        if excess<0{return true}
        let mut hits=[0i32;640];
        for &(_,v) in &cand[..rem] {
            for b in 0..NW {
                let mut u=ct.masks[v].w[b]&uncov.w[b];
                while u!=0 {hits[64*b+u.trailing_zeros() as usize]+=1;u&=u-1;}
            }
        }
        let mut norm=0i64;
        for &i in &times {
            let delta=1-hits[i];
            norm+=i64::from(delta*delta);
            velocity[i]=velocity[i]*3/4+delta*16;
        }
        if norm==0{return false}
        let step=((excess+sum/400)/norm).max(1);
        for &i in &times {w[i]=(i64::from(w[i])+step*i64::from(velocity[i])/16).clamp(0,1_000_000) as i32;}
    }
    false
}
