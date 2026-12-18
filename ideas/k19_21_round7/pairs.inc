// Emit all singleton and inclusion-minimal unordered two-element completions.
// A pair that hits the first row twice appears in both orientations; keep the smaller first.
fn pair_covers<const W:usize>(ft:&LevelFreeTable, us:&[usize], cb:&mut impl FnMut(&[u32])->bool)->bool {
    fn emit<const W:usize>(ft:&LevelFreeTable, rows:&[usize], first:&[u64], mut a:[u64;W], mut b:[u64;W], cb:&mut impl FnMut(&[u32])->bool)->bool {
        for (i,&t) in rows.iter().enumerate() {
            let row=&ft.time_cands[t].words;
            let mut yes=[0;W];
            let mut no=[0;W];
            let mut bp=[0;W];
            let (mut ya,mut na,mut yb)=(0,0,0);
            for (j,&v) in row.iter().enumerate(){
                yes[j]=a[j]&v; no[j]=a[j]&!v; bp[j]=b[j]&v;
                ya|=yes[j];na|=no[j];yb|=bp[j];
            }
            if na==0 || bp==b {continue}
            if ya!=0 && yb!=0 && !emit(ft,&rows[i+1..],first,yes,b,cb){return false}
            if yb==0 {if ya==0{return true} a=yes;}
            else {a=no;b=bp;}
        }
        for (i,&av) in a.iter().enumerate(){
            let mut v=av;
            while v!=0 {
                let x=64*i+v.trailing_zeros() as usize;
                v&=v-1;
                for (j,&bv) in b.iter().enumerate(){
                    let mut w=bv;
                    while w!=0{
                        let y=64*j+w.trailing_zeros() as usize;
                        w&=w-1;
                        if y<=x && first[j]>>(y%64)&1!=0 {continue}
                        if !cb(&[ft.cands[x],ft.cands[y]]) {return false}
                    }
                }
            }
        }
        true
    }
    if us.is_empty(){return cb(&[])}
    let first=&ft.time_cands[us[0]].words;
    let mut a=[0;W];
    let mut b=[0;W];
    for (j,&v) in first.iter().enumerate(){
        let mut single=v;
        for &t in &us[1..] {
            single &= ft.time_cands[t].words[j];
            if single==0 {break}
        }
        a[j]=v&!single;
        b[j]=!single & (u64::MAX >> (64usize.saturating_sub(ft.cands.len()-64*j)));
        while single!=0 {
            let i=64*j+single.trailing_zeros() as usize;
            if !cb(&[ft.cands[i]]){return false}
            single&=single-1;
        }
    }
    if a.iter().all(|&v|v==0){return true}
    emit(ft,&us[1..],first,a,b,cb)
}
