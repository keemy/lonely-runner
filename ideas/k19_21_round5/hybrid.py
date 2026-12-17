"""Source splicing only. Run from the repository root. No changes to the solver."""
from pathlib import Path
import sys
r=Path(__file__).parent
d=Path(sys.argv[1])
s=Path('tools/solver/src/bin/lr_hybrid.rs').read_text()
s=s.replace("macos","no-metal")
(d/'stock.rs').write_text(s)
p=s.index('    /// Computes the orbit-invariant')
s=s[:p]+(r/'hash.inc').read_text()+s[p:].replace('fn canon_lex_min_hash(','fn reference_hash(',1)
(d/'hash.rs').write_text(s)
s=s.replace('    prod: Vec<u16>,','    prod: Vec<u16>,\n    pre: Vec<(u32,u32)>,')
p=s.index('            wshift: WShiftTable::new(n as u32),')
s=s[:p]+'''            pre: (0..=h).map(|x|{
                let mut both=(0u32,0u32);
                for z in 1..=n {
                    let y=fold_mod((x*z) as u64,p as u64) as usize;
                    if y>=1 && y<=n {both.0|=1<<(z-1);}
                }
                if n==19 {
                    let r36=fold_mod(36,p as u64) as usize;
                    for (i,z) in (1..=17).chain([19,r36]).enumerate(){
                        let y=fold_mod((x*z) as u64,p as u64) as usize;
                        if (1..=17).contains(&y)||y==19||y==r36 {both.1|=1<<i;}
                    }
                }
                both
            }).collect(),
'''+s[p:]
s=s.replace('    let may_be_std = tbl.is_tight_mod_p(c);\n    let may_be_u19 = tbl.is_u19_tight_mod_p(c);','''    let (mut a,mut b)=(!0u32,if n==19{!0u32}else{0});
    if c.first()==Some(&1) && n==c.len(){
        for &x in c.iter().rev(){
            let (l,r)=tbl.pre[x as usize];
            a&=l; b&=r;
            if (a|b)==0 {break}
        }
    }
    let may_be_std = a!=0 && tbl.is_tight_mod_p(c);
    let may_be_u19 = b!=0 && tbl.is_u19_tight_mod_p(c);''')
(d/'both.rs').write_text(s)
for variant in ('stock','hash','both'):
    v=(d/f'{variant}.rs').read_text()
    v=v.replace('fn main() {','static START: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();\nfn main() {\n    START.set(Instant::now()).unwrap();')
    before='self.stats.l1_covers += 1;'
    assert v.count(before)==4
    v=v.replace(before,'''if self.stats.l1_covers == 100000 {
      println!("{},{},{:032x},{},{}",START.get().unwrap().elapsed().as_micros(),self.stats.cover_nodes,self.stats.l1_hash,self.stats.census_covers,self.stats.tree_covers);
      std::process::exit(0);
    }
    '''+before)
    (d/f'prefix_{variant}.rs').write_text(v)
