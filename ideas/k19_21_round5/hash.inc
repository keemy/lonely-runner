    // Distinct folded units only. Maximize membership at 2,3,... to minimize sorted image.
    #[inline]
    fn canon_lex_min_hash(&self, c:&[u32])->u128 {
        let h=self.h;
        if c.len()<2 || h>640 {return self.reference_hash(c)}
        let mut present=[0u8;641];
        for &x in c {present[x as usize]=1;}
        let mut live=(1u32<<c.len())-1;
        for r in 1..h {
            let mut yes=0;
            let mut left=live;
            let row=&self.prod[r*h..][..h];
            while left!=0 {
                let i=left.trailing_zeros();
                left&=left-1;
                let v=row[(c[i as usize]-1) as usize];
                yes|=(present[v as usize] as u32)<<i;
            }
            if yes!=0 {
                live=yes;
                if live.is_power_of_two(){break}
            }
        }
        let x=c[live.trailing_zeros() as usize];
        let row=&self.ratio[((x-1) as usize)*h..][..h];
        let mut tmp=[0u32;MAX_N];
        for (t,&y) in tmp.iter_mut().zip(c) {*t=row[(y-1) as usize] as u32;}
        tmp[..c.len()].sort_unstable();
        l1_tuple_hash128(self.p,&tmp[..c.len()])
    }

