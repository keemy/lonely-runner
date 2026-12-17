import sys
from pathlib import Path
r=Path(__file__).parent
d=Path(sys.argv[1])
d.mkdir(exist_ok=True,parents=True)
s=Path('tools/solver/src/bin/lr_hybrid.rs').read_text().replace('macos','metal_off').split('fn main() {')[0]
s=s.replace('        level_counts.push(cur_nodes.len());','''        for z in &cur_nodes {
            LEVELS.fetch_add(l1_tuple_hash128(m_next,z.as_slice()) as u64,Ordering::Relaxed);
        }
        level_counts.push(cur_nodes.len());''')
if 'col' in sys.argv:
    s+=(r/'columns.inc').read_text()
    s=s.replace('        let m_next = m_prev << 1;', '''        let m_next = m_prev << 1;
        let cols=Columns::new(cfg.n, if e==1{m_next}else{m_prev});''').replace('let nodes_ref = &cur_nodes;', 'let nodes_ref = &cur_nodes; let cols=&cols;')
    for arg in ('m_next','m_prev'):
        import re
        s=re.sub(r'generate_full_lifts_ge2\(\s*cfg.n,\s*'+arg+',','cols.run(',s)
if 'one' in sys.argv:
    s+=(r/'one.inc').read_text()
    s=s.replace('    // Active times: those with', '''    if let Some(pool)=&init_free {
        if n_times<=128 && pool.words.len()<=4 {return lift_one::<2,4>(ft,m,x,&t_pos,&t_neg,pool,on_node);}
        if n_times<=256 && pool.words.len()<=8 {return lift_one::<4,8>(ft,m,x,&t_pos,&t_neg,pool,on_node);}
        if n_times<=512 && pool.words.len()<=16 {return lift_one::<8,16>(ft,m,x,&t_pos,&t_neg,pool,on_node);}
    }
    // Active times: those with''')
if 'two' in sys.argv:
    s+=(r/'two.inc').read_text()
    s=s.replace('        // Quick pairwise-disjointness', '''        if f==2 && uncov.len()>=5 && (uncov.len()>saved_uncov_len || assigned==0) {
            let ok=match ft.cands.len(){
                0..=256=>two_ok::<4>(ft,uncov),
                257..=512=>two_ok::<8>(ft,uncov),
                513..=1024=>two_ok::<16>(ft,uncov),
                _=>true,
            };
            if !ok{uncov.truncate(saved_uncov_len); return true;}
        }
        // Quick pairwise-disjointness''')
base=Path('tools/solver/src/bin/lr_hybrid.rs').read_text().replace('macos','metal_off')
if 'controls' in sys.argv:
    orig=base[base.index('fn lift_partial_node('):base.index('/// Runs the level-by-level')]
    s+=orig.replace('fn lift_partial_node(','fn original_partial(')+(r/'controls.inc').read_text()
elif 'live' in sys.argv:
    s+=base[base.index('fn main() {'):]
    s=s[:s.index('        for z in &cur_nodes {')]+s[s.index('        level_counts.push(cur_nodes.len());'):]
else:
    s+=(r/'bench.inc').read_text()
if 'port' in sys.argv:
    assert 'one' in sys.argv and 'live' in sys.argv
    s=s.replace('pool,on_node);','pool,deadline,timed_out,on_node);')
    s=s.replace('free:&DynBits,cb:', 'free:&DynBits,deadline:Option<Instant>,timed_out:&AtomicBool,cb:')
    s=s.replace('need:bool,cb:', 'need:bool,ticks:&mut u64,deadline:Option<Instant>,timed_out:&AtomicBool,cb:')
    s=s.replace('        if rows.is_empty() {','''        *ticks+=1;
        if *ticks&4095==0 {
            if timed_out.load(Ordering::Relaxed){return false}
            if deadline.is_some_and(|d|Instant::now()>=d){timed_out.store(true,Ordering::Relaxed);return false}
        }
        if rows.is_empty() {''')
    s=s.replace(',charge,cb){return false}',',charge,ticks,deadline,timed_out,cb){return false}')
    s=s.replace('any(|(x,y)|x|y==0),cb)','any(|(x,y)|x|y==0),&mut 0,deadline,timed_out,cb)')
    assert s.count('pool,deadline,timed_out,on_node);')==3 and s.count('*ticks&4095')==1
(d/(sys.argv[2]+".rs")).write_text(s)
