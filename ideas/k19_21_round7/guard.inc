#[test]
fn forbidden_pair_tail() {
    let mut rng=7361u64;
    let mut draw=|max:usize|{
        rng=rng.wrapping_mul(6364136223846793005).wrapping_add(1);
        (rng>>19) as usize%max
    };
    let (mut checks,mut children)=(0,0);
    for (n,p,e) in [(6,17,1),(8,29,2),(18,229,1),(20,211,1)] {
        let ft=LevelFreeTable::new(n,p,e);
        for i in 0..120 {
            let mut u:Vec<_>=(0..(1+draw(14))).map(|_|draw(ft.odd_times.len())).collect();
            u.sort();u.dedup();
            let mut forb:Vec<_>=(0..ft.cands.len()).map(|_|draw(4)==1).collect();
            let initial=forb.clone();
            let mut chosen=vec![p+1];
            let f=if i%3==1{3}else{2};
            let mut a=vec![];let mut b=vec![];
            assert!(stock_times(&ft,&u,f,&mut chosen,&mut forb,&mut |v|{
                let mut x=v.to_vec();x.sort();a.push(x);true
            }));
            assert_eq!(forb,initial);assert_eq!(chosen,[p+1]);
            assert!(cover_uncov_times(&ft,&u,f,&mut chosen,&mut forb,&mut |v|{
                let mut x=v.to_vec();x.sort();b.push(x);true
            }));
            assert_eq!(forb,initial);assert_eq!(chosen,[p+1]);
            a.sort();b.sort();
            assert!(a==b,"mismatch n={n} p={p} f={f} {u:?}");
            checks+=1;children+=a.len();
            let done=cover_uncov_times(&ft,&u,f,&mut chosen,&mut forb,&mut |_|false);
            assert_eq!(done,a.is_empty());
            assert_eq!(forb,initial);assert_eq!(chosen,[p+1]);
        }
    }
    println!("forbidden cases={checks} children={children}");
}
