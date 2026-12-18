    if f==2 && ft.cands.len()<=1024 {
        let mut visit=|v:&[u32]|{
            if v.iter().any(|&y| forbidden[ft.cands.binary_search(&y).unwrap()]){return true}
            let before=chosen.len();
            chosen.extend_from_slice(v);
            let cont=on_cover(chosen);
            chosen.truncate(before);
            cont
        };
        return match ft.cands.len(){
            0..=256=>pair_covers::<4>(ft,uncov,&mut visit),
            257..=512=>pair_covers::<8>(ft,uncov,&mut visit),
            _=>pair_covers::<16>(ft,uncov,&mut visit)
        }
    }
