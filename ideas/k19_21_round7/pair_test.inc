#[test]
fn pair_ab() {
    let mut rng=37317u64;
    let mut draw=|max:usize|{
        rng=rng.wrapping_mul(6364136223846793005).wrapping_add(1);
        (rng>>20) as usize%max
    };
    let mut tally=[0usize;3];
    let mut empty=0;
    let mut cases=0;
    for (n,p,e) in [(6,17,1),(8,29,2),(18,229,1),(18,233,1),(18,239,1),(18,239,2),(18,239,3),(19,271,1),(20,281,1),(20,509,2)] {
        let ft=LevelFreeTable::new(n,p,e);
        for i in 0..300 {
            let len=if i==0 {0}else{1+draw(23)};
            let mut u:Vec<_>=(0..len).map(|_|draw(ft.odd_times.len())).collect();
            let mut seen=std::collections::HashSet::new();u.retain(|t|seen.insert(*t));
            let mut a=vec![];let mut b=vec![];
            assert!(cover_uncov_times(&ft,&u,2,&mut vec![],&mut vec![false;ft.cands.len()],&mut |v|{
                let mut x=v.to_vec();x.sort();a.push(x);true
            }));
            let mut emit=|v:&[u32]|{let mut x=v.to_vec();x.sort();b.push(x);true};
            let ok=match ft.cands.len(){
                0..=256=>pair_covers::<4>(&ft,&u,&mut emit),
                257..=512=>pair_covers::<8>(&ft,&u,&mut emit),
                _=>pair_covers::<16>(&ft,&u,&mut emit),
            };
            a.sort();b.sort();
            assert!(ok && a==b && a.windows(2).all(|z|z[0]!=z[1]),"{n} {p} {e} {u:?} {} {}",a.len(),b.len());
            if p<60 && !u.is_empty() {
                let hit=|j:usize,t:usize| (ft.time_cands[t].words[j/64]>>(j%64))&1==1;
                let single=|j|u.iter().all(|&t|hit(j,t));
                let mut brute=vec![];
                for j in 0..ft.cands.len(){
                    if single(j){brute.push(vec![ft.cands[j]]);continue}
                    for k in j+1..ft.cands.len(){
                        if !single(k) && u.iter().all(|&t|hit(j,t)||hit(k,t)){brute.push(vec![ft.cands[j],ft.cands[k]])}
                    }
                }
                brute.sort();assert_eq!(brute,a);
            }
            for v in &a {tally[v.len()]+=1;}
            if a.is_empty(){empty+=1;}
            cases+=1;
            let mut visits=0;
            let complete=pair_covers::<16>(&ft,&u,&mut |_|{visits+=1;false});
            assert_eq!(complete,a.is_empty());assert_eq!(visits,(!complete) as usize);
        }
    }
    println!("cases={cases} infeasible={empty} tally={tally:?}");
}
