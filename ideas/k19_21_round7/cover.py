"""Build an isolated instrumented copy. Sampling invalidates the full-shard verdict."""
from pathlib import Path
import sys
dest=Path(sys.argv[1])/'cover'
dest.mkdir(parents=True,exist_ok=True)
for src in Path('tools/solver/src').glob('*.rs'):
    s=src.read_text().replace('macos','metal_off')
    if src.name=='solver.rs':
        p=s.index('fn cover_dfs_fast_pattab_body')
        q=s.index('    let orig_depth',p)
        s=s[:q]+'''    let (limit,arm,order)=super::experiment();
    let mode=if rem<=limit {order} else {0};
'''+s[q:]
        q=s.index('    let mut best_t = usize::MAX;',p)
        e=s.index('    if ctx.branch_mode == 7',q)
        s=s[:e]+'''    if mode>0 && wg_ran && can_smart_branch && (1..=7).contains(&mode) {
        let weights=wgain_scr.weights_u16();
        let mut high=0;
        for wi in 0..NW {
            let mut u=uncov.w[wi];
            while u!=0 {
                let t=64*wi+u.trailing_zeros() as usize;
                u&=u-1;
                let d=deg_local[t] as u32;
                let w=weights[t] as u32;
                let score=match mode {
                    1=>w+((d==min_deg) as u32)*65536,
                    2=>w*128/d.max(1),
                    3=>w*128/d.max(1).pow(2),
                    4=>w,
                    5=>w+((d<=min_deg+2) as u32)*65536,
                    6=>w.saturating_sub((d-min_deg)*8),
                    _=>65535-w+((d==min_deg) as u32)*65536
                };
                if best_t==usize::MAX || score>high {best_t=t;high=score;}
            }
        }
    } else '''+s[e:]
        j=s.index('    // Save parent gains',e)
        s=s[:j]+'''    if mode==8 {cand[..m].reverse();}
    if mode>=9 && wg_gains_valid {
        let gs=wgain_scr.gains_u16();
        cand[..m].sort_unstable_by_key(|&(c,v)| match mode {
            9=>-(gs[v as usize] as i32),
            10=>(gs[v as usize] as i32),
            11=>-((c as i32)*64+gs[v as usize] as i32),
            _=>-(c as i32)*64+gs[v as usize] as i32
        });
    }
'''+s[j:]
        q=s.index('        let next_cov = covered.or_bitset(&ct.masks[v]);',j)
        s=s[:q]+'''        if rem>limit {
            let h=acc[..depth].iter().fold(7usize,|h,&x|h.wrapping_mul(6364136223846793005usize).wrapping_add(x as usize));
            if ci!=(h>>22)%m {cur_forb.set(v);continue;}
        }
'''+s[q:]
        q=s.index('            if !cover_dfs_fast_pattab::<NW>(',q)
        s=s[:q]+'''            let measurement=if rem==limit+1{
                eprintln!("frontier {:?} {:?} {:?}", &acc[..depth+1],next_cov.w,child_forb.w);
                Some((Instant::now(),stats.cover_nodes))
            }else{None};
'''+s[q:]
        j=s.index('        }\n        cur_forb.set(v);',q)
        s=s[:j]+'''            if let Some((t,before))=measurement {eprintln!("sample {} {}",stats.cover_nodes-before,t.elapsed().as_nanos());}
'''+s[j:]
    if src.name=='wgain.rs':
        q=s.index('    let base_max_rounds =',s.index('pub fn wgain_finish_pattab'))
        s=s[:q]+'''    let (limit,exp,_)=crate::experiment();
    let arm=if rem<=limit {exp} else {0};
    let max_rounds=if arm>=100 {arm as u32%100} else {max_rounds};
'''+s[q:]
        q=s.index("    while round < cur_max_rounds {",q)
        s=s[:q]+"""
    let mut last_up=[0u64;NW];
    let mut last_dn=[0u64;NW];
    let hold=if arm>=100 {arm/100-1} else {arm};
"""+s[q:]
        q=s.index('            let base_sh =',q)
        s=s[:q]+"""
            if (21..=50).contains(&hold){
                for j in 0..NW {
                    let u=!once[j];let d=multi[j];
                    let neither=once[j]&!d;
                    let a=last_up[j];let b=last_dn[j];
                    let (up,dn,tri)=match hold%10 {
                        1=>(u|(neither&a),d|(neither&b),ge3[j]),
                        2=>(u|(neither&a),d,ge3[j]),
                        3=>(u,d|(neither&b),ge3[j]),
                        4=>(u&!b,d&!a,ge3[j]&!a),
                        5=>(u&!b|(neither&a),d&!a|(neither&b),ge3[j]&!a),
                        6=>(u|(neither&a),d|(neither&b),ge3[j]|(b&d)),
                        7=>(u,d,ge3[j]|(b&d)),
                        8=>(u,d,d),
                        9=>(u&!b,d,ge3[j]),
                        _=>(u,d&!a,ge3[j]&!a)
                    };
                    once[j]=!up;multi[j]=dn;ge3[j]=tri;
                    let stick=hold>40 && round%3!=0;
                    last_up[j]=if stick {up}else{u};
                    last_dn[j]=if stick {dn}else{d};
                }
            }
"""+s[q:]
        q=s.index('            #[cfg(all(target_arch = "aarch64"',s.index('            let base_sh =',q))
        s=s[:q]+'''            let sh=match if arm>=100 {arm/100-1} else {arm} {
                k @ 1..=6=>k as u32,
                7=>if round<=2 {2}else{4},
                8=>if round<=2 {3}else{5},
                9=>if round<=2 {4}else{6},
                10=>if best_gap<80 {5}else{3},
                11=>if best_gap<80 {4}else{2},
                12=>if best_gap<120 {4}else{3},
                13=>if used_warm_r0 {4}else{sh},
                14=>if used_warm_r0 {5}else{sh},
                15=>if used_warm_r0 {3}else{sh},
                16=>(2+(round>>2)).min(5),
                17=>(3+(round>>2)).min(6),
                18=>(4+(round>>2)).min(6),
                19=>if round<5 {sh}else{5},
                20=>if round<5 {sh}else{6},
                31..=40=>(2+(round>>2)).min(5),
                41..=50=>(2+(round>>1)).min(5),
                _=>sh,
            }.min(if u8_mode{3}else{6});
'''+s[q:]
    if src.name=='main.rs':
        s+='''
fn experiment()->(usize,usize,usize){
    static X:std::sync::OnceLock<(usize,usize,usize)>=std::sync::OnceLock::new();
    *X.get_or_init(||{
        let f=|s|std::env::var(s).unwrap().parse().unwrap();
        (f("LIMIT"),f("ARM"),f("ORDER"))
    })
}
'''
    (dest/src.name).write_text(s)
