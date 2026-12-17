// Exact two-candidate feasibility for a prefix of the mandatory odd times.
fn two_ok<const W:usize>(ft:&LevelFreeTable,us:&[usize])->bool {
    fn go<const W:usize>(ft:&LevelFreeTable,left:&[usize],mut a:[u64;W],mut b:[u64;W])->bool{
        for (j,&ti) in left.iter().enumerate(){
            let mut aa=[0;W]; let mut bb=[0;W];
            let mut sa=0; let mut sb=0;
            for (k,&v) in ft.time_cands[ti].words.iter().enumerate(){
                aa[k]=a[k]&v; bb[k]=b[k]&v;
                sa|=aa[k];sb|=bb[k];
            }
            if sa==0&&sb==0{return false}
            if sa==0{b=bb;}
            else if sb==0{a=aa;}
            else if aa!=a&&bb!=b{
                if go(ft,&left[j+1..],aa,b){return true}
                b=bb;
            }
        }
        true
    }
    let mut a=[0;W];
    let first=&ft.time_cands[us[0]].words;
    a[..first.len()].copy_from_slice(first);
    go(ft,&us[1..us.len().min(14)],a,[!0;W])
}
