from pathlib import Path
import sys
r=Path(__file__).parent
d=Path(sys.argv[1])
d.mkdir(exist_ok=True,parents=True)
m=sys.argv[3:]
base=Path("tools/solver/src/bin/lr_hybrid.rs").read_text().replace('macos','metal_off')
s=base
def sub(old,new,count=1):
    global s
    assert s.count(old)==count, (old[:50],s.count(old))
    s=s.replace(old,new)
if 'pair' in m:
    sub('                chosen_y.clear();','''                if f==2 && ft.cands.len()<=1024 {
                    let mut accept=|y:&[u32]|{
                        z_buf[s..s+y.len()].copy_from_slice(y);
                        on_node(&z_buf[..s+y.len()])
                    };
                    let cont=match ft.cands.len(){
                        0..=256=>pair_covers::<4>(ft,uncov,&mut accept),
                        257..=512=>pair_covers::<8>(ft,uncov,&mut accept),
                        _=>pair_covers::<16>(ft,uncov,&mut accept)
                    };
                    uncov.truncate(saved_uncov_len);
                    return cont
                }
                chosen_y.clear();''')
    s+='\n'+(r/'pairs.inc').read_text()
if 'sym' in m:
    sub('    let mut rem = (1u32 << x.len()) - 1;','''    let pivot=if m&1==0 {x.iter().position(|&v|v&1!=0)}else{None};
    let mut rem = (1u32 << x.len()) - 1;''')
    sub('        row.bit = 1u32 << j;', '''        let j=if rem==(1<<x.len())-1 {pivot.unwrap_or(j)}else{j};
        row.bit = 1u32 << j;''')
    sub("        'branch: for k in 0..2 {","""        let stop=if m&1==0 && rows.len()==x.len() && x[row.bit.trailing_zeros() as usize]&1==1 {1}else{2};
        'branch: for k in 0..stop {""")
    sub('        &active_times,\n        0,\n        0,','''        &active_times,
        if e>1 && (1..=2).contains(&f) {x.iter().position(|&v|v%2==1).map_or(0,|i|1<<i)}else{0},
        0,''')
if 'look' in m:
    sub('        let n_nodes = cur_nodes.len();','''        let future=if e>=2 && e<cfg.max_e && m_next<=2048 {Some(OddTimeColumns::new(cfg.n,m_next))}else{None};
        let n_nodes = cur_nodes.len();''')
    sub('                let nodes_ref = &cur_nodes;','''                let nodes_ref = &cur_nodes;
                let future=future.as_ref();''')
    sub('                                if e == 1 {\n                                    let mut has_child = false;\n                                    cols_ref.unwrap().run(','''                                if let Some(checker)=if e==1 {cols_ref}else{future} {
                                    let mut has_child = false;
                                    checker.run(''')
    sub('!wshift.closes(cfg.n, 2, w2)','!wshift.closes(cfg.n, e+1, w2)')
if 'tail' in m:
    q=s.index('    if f == 1 {',s.index('fn cover_uncov_times('))
    s=s[:q]+(r/'tail.inc').read_text()+s[q:]
if 'static' in m:
    from static import specialize
    s=specialize(s)
if 'three' in m:
    sub('fn main() {','fn old_main() {')
    s+=(r/'three.inc').read_text()
if 'bench' in m:
    sub('        level_counts.push(cur_nodes.len());','''        for z in &cur_nodes {
            LEVELS.fetch_add(l1_tuple_hash128(m_next,z.as_slice()) as u64,Ordering::Relaxed);
        }
        level_counts.push(cur_nodes.len());''')
    sub('fn main() {','fn old_main() {')
    s+=Path("ideas/k19_21_round6/bench.inc").read_text().replace("let n=18;", "let n=19;" if "n19" in m else "let n=20;" if "n20" in m else "let n=18;")
(d/(sys.argv[2]+'.rs')).write_text(s)
