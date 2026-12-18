# Reuse the fixed ordering, deadline checks and bit-sliced hit matrix from lift_one.
def specialize(s):
    start=s.index('fn lift_one<const')
    last=s.index('/// Lifts a partial node',start)
    t=s[start:last].replace('fn lift_one<','fn lift_two<')
    t=t.replace('free: &DynBits,','uncov: &mut Vec<usize>,').replace('pool: [u64; F],','uncov: &mut Vec<usize>,').replace('        need: bool,','')
    t=t[:t.index('            if !need {')]+'''            return pair_covers::<F>(ft,uncov,&mut |ys| {
                out[x.len()..x.len()+ys.len()].copy_from_slice(ys);
                cb(&out[..x.len()+ys.len()])
            })
        }
        let base=uncov.len();
        let row=&rows[0];
        for k in 0..2 {
            let mut left=miss;
            for b in 0..T {
                left[b] &= !row.cov[k][b];
                let mut bits=left[b] & row.last[b];
                while bits!=0{
                    uncov.push(b*64+bits.trailing_zeros() as usize);
                    bits&=bits-1;
                }
            }
            if uncov.len()<=2*ft.max_odd_cov &&
                (uncov.len()==base || uncov.len()<=2 || two_ok::<F>(ft,uncov)) &&
                !dfs::<T,F>(ft,m,x,&rows[1..],left,uncov,val | if k==1 {row.bit} else {0},ticks,deadline,timed_out,cb) {
                return false;
            }
            uncov.truncate(base);
        }
        true
    }
    if uncov.len()>2 && !two_ok::<F>(ft,uncov){return true}
    dfs::<T,F>(ft,m,x,&order[..x.len()],[!0u64;T],uncov,0,&mut 0,deadline,timed_out,cb)
}
'''
    q=s.index('    if let Some(pool) = &init_free {',last)
    entry='    if f==2 {\n'
    for a,b in [(2,4),(4,8),(8,16)]:
        entry+=f'        if n_times<={64*a} && ft.cands.len()<={64*b} {{return lift_two::<{a},{b}>(ft,m,x,&t_pos,&t_neg,&mut init_uncov,deadline,timed_out,on_node);}}\n'
    return s[:q]+entry+'    }\n'+s[q:]+t
