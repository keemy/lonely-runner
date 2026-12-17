// Transpose odd-time clauses. Each time is charged exactly when its last variable is assigned.
#[derive(Default,Copy,Clone)]
struct Row<const T:usize> where [u64;T]:Default {
    last:[u64;T], cov:[[u64;T];2], bit:u32
}
fn lift_one<const T:usize,const F:usize>(ft:&LevelFreeTable,m:u32,x:&[u32],p:&[u32],q:&[u32],
    free:&DynBits,cb:&mut impl FnMut(&[u32])->bool)->bool where [u64;T]: Default {
    let mut order=[Row::<T>::default();MAX_N];
    let mut rem=(1u32<<x.len())-1;
    for row in &mut order[..x.len()] {
        let mut score=[0u16;MAX_N];
        for i in 0..p.len(){
            let r=(p[i]|q[i])&rem;
            if r.is_power_of_two(){score[r.trailing_zeros() as usize]+=1;}
        }
        let j=(0..x.len()).filter(|j|rem>>j&1!=0).max_by_key(|&j|score[j]).unwrap();
        row.bit=1<<j;
        for i in 0..p.len(){
            let bit=1u64<<(i%64);
            if (p[i]|q[i])&rem==row.bit {row.last[i/64]|=bit;}
            if p[i]&row.bit!=0{row.cov[1][i/64]|=bit;}
            if q[i]&row.bit!=0{row.cov[0][i/64]|=bit;}
        }
        rem^=row.bit;
    }
    fn dfs<const T:usize,const F:usize>(ft:&LevelFreeTable,m:u32,x:&[u32],rows:&[Row<T>],miss:[u64;T],pool:[u64;F],val:u32,need:bool,cb:&mut impl FnMut(&[u32])->bool)->bool where [u64;T]:Default {
        if rows.is_empty() {
            let mut out=[0;MAX_N];
            for (i,&v) in x.iter().enumerate(){out[i]=if val>>i&1==0{v}else{m-v};}
            if !need{return cb(&out[..x.len()])}
            for (b,&set) in pool.iter().enumerate(){
                let mut y=set;
                while y!=0{
                    out[x.len()]=ft.cands[b*64+y.trailing_zeros() as usize];
                    if !cb(&out[..x.len()+1]){return false}
                    y&=y-1;
                }
            }
            return true
        }
        let row=&rows[0];
        'branch: for k in 0..2 {
            let mut left=miss;
            let mut valid=pool;
            let mut charge=need;
            for b in 0..T{
                left[b]&=!row.cov[k][b];
                let mut expired=left[b]&row.last[b];
                while expired!=0 {
                    let list=&ft.time_cands[b*64+expired.trailing_zeros() as usize].words;
                    let mut any=0;
                    for (dst,&v) in valid.iter_mut().zip(list){*dst&=v; any|=*dst;}
                    if any==0{continue 'branch}
                    charge=true; expired&=expired-1;
                }
            }
            if !dfs(ft,m,x,&rows[1..],left,valid,val|if k==1{row.bit}else{0},charge,cb){return false}
        }
        true
    }
    let mut pool=[0;F];
    pool[..free.words.len()].copy_from_slice(&free.words);
    dfs(ft,m,x,&order[..x.len()],[!0;T],pool,0,p.iter().zip(q).any(|(x,y)|x|y==0),cb)
}
