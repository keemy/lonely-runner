fn main(){
 let mut seed=503u64;
 let mut draw=|m:u32|{
    seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);
    (seed>>32) as u32%m
 };
 let mut nfull=0;
 let mut nhit=0;
 let mut np=[0;2];
 let mut nout=[0;2];
 let mut nb=0;
 for (n,p) in [(6,17u32),(7,23),(8,29),(18,191),(18,229),(18,239),(18,293),(19,529),(20,667)] {
    for e in 1..=3 {
        let m=p<<(e-1);
        let ft=LevelFreeTable::new(n,p,e);
        let cfg=LiftCfg{n,p,q0:default_q0(n,p),max_e:6,strict_parity:false};
        let cols=Columns::new(n,2*m);
        for it in 0..300 {
            let mut x=vec![1;n];
            for v in &mut x{*v=1+draw(2*m-1);}
            if it%3==0 {for (j,v) in x.iter_mut().enumerate(){*v=j as u32+1;}}
            let mut a=vec![];let mut b=vec![];let mut buf=vec![];
            generate_full_lifts_ge2(n,2*m,&x,&mut buf,|z|{a.push(z.to_vec());true});
            cols.run(&x,&mut buf,|z|{b.push(z.to_vec());true});
            a.sort_unstable();b.sort_unstable();assert_eq!(a,b);
            nfull+=1;nhit+=a.len();
            if ft.cands.len()<=1024 {
                let u=(0..(5+draw(10))).map(|_|draw(ft.odd_times.len() as u32) as usize).collect::<Vec<_>>();
                let by_pair=(0..ft.cands.len()).any(|i|{
                    let mut s=DynBits::all_ones(ft.cands.len());
                    for &t in &u{
                        let pool=&ft.time_cands[t];
                        if pool.words[i/64]>>(i%64)&1==0 {s.and_assign(pool);}
                        if s.is_zero(){return false}
                    }
                    true
                });
                assert_eq!(by_pair,two_ok::<16>(&ft,&u));nb+=1;
            }
            if n<=8 || it<4 && e==1 && n==18 && p>=229 {
              for f in 1..=2 {
                if n>8 && f>1 {continue}
                let y=x[..n-f].iter().map(|v|1+(v-1)%(m-1)).collect::<Vec<_>>();
                let flag=AtomicBool::new(false);
                let mut a=vec![];let mut b=vec![];
                original_partial(&cfg,&ft,e,&y,None,&flag,&mut |z|{a.push(z.to_vec());true});
                lift_partial_node(&cfg,&ft,e,&y,None,&flag,&mut |z|{b.push(z.to_vec());true});
                a.sort_unstable();b.sort_unstable();assert_eq!(a,b);
                np[f-1]+=1;nout[f-1]+=a.len();
              }
            }
        }
    }
 }
 println!("full cases {nfull} outputs {nhit} partial cases {np:?} outputs {nout:?} pair checks {nb}");
}
static LEVELS:std::sync::atomic::AtomicU64=std::sync::atomic::AtomicU64::new(0);
