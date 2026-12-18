// Run the existing exact SOS checker on the four-row restriction, then price the omitted row.
use thmk::Ratio as Q;
fn assess(n:usize,a:usize,g:i128,rows:Vec<Vec<i8>>) {
    let b=rows[0..4].iter().map(|r|r.iter().rposition(|&x|x!=0).unwrap()+1).max().unwrap();
    assert!(rows[4][b..].iter().all(|&x|x.abs()==1));
    let u=a-b;
    let core:Vec<_>=rows[..4].iter().map(|z|z[..b].to_vec()).collect();
    let sat=lattice::saturate_basis(&core,b);
    assert_eq!(lattice::saturate_basis(&rows,a).g_sat,g);
    let res=thmk_deg3::find_thmk_deep_putinar_cert(n,4,b,&sat.ker_basis);
    let (_,c,obj)=match res {
        Ok(q)=>q,
        Err(e)=>{eprintln!("miss n={n} a={a} g={g} core={b} {e}");return}
    };
    assert_eq!(thmk_mout::verify_thm_k_mout_cert(n,4,b,&c).unwrap(),obj);
    for z in &core { for k in &c.ker {assert_eq!(z.iter().zip(k).map(|(&x,&y)|x as i64*y).sum::<i64>(),0)} }
    let mut extra=Q::ZERO;
    let mut hits=0;
    for (h,f,t) in &c.fg_tern {
        if (h.iter().filter(|&&x|x!=0).count()+u)%2==0 {continue}
        for sign in [-1i64,1] {
            if c.ker.iter().all(|k| (0..b).map(|j|k[j]*(h[j] as i64-sign*rows[4][j] as i64)).sum::<i64>()==0){
                hits+=1;
                let mult=if h.iter().all(|&v|v==0){1}else{2};
                let z=t.add(Q::new((n-b) as i128-2*u as i128,1).sub(c.t_val).mul(*f));
                let term=Q::new(if u%2==0 {mult}else{-mult},1i128<<u).mul(z);
                if term.num>0 {extra=extra.add(term)}
            }
        }
    }
    let val=obj.add(extra);
    let filename=format!("core-{n}-{a}-{g}.txt");
    std::fs::write(filename,thmk_mout::encode_sos_cert_str(&c)).unwrap();
    println!("{n},{a},{g},{b},{u},{hits},{}/{},{}/{},{}/{}",obj.num,obj.den,extra.num,extra.den,val.num,val.den);
}
