"""Compile a temporary Band-1 sampler from the production solver. No solver files changed."""
from pathlib import Path
import subprocess,sys,tempfile

src=Path('tools/solver/src/bin/lr_tree_pure.rs').read_text().split('fn main() {')[0]
a=src.index('        let horn = band1_dyadic_horn(n, q, &ctx.inv_tbl, threads);')
b=src.index('        let shard_len = shard_orbits.len();',a)
src=src[:a]+'''        let horn = ROOTS.get().unwrap();
        let total_items = horn.orbits_2q.len();
        let targets = IDS.get().unwrap();
        let shard_orbits = targets[shard_idx..shard_total].iter()
            .map(|&idx| horn.orbits_2q[idx]).collect::<Vec<_>>();
'''+src[b:]
src+='''
static ROOTS: std::sync::OnceLock<Band1HornResult> = std::sync::OnceLock::new();
static IDS: std::sync::OnceLock<Vec<usize>> = std::sync::OnceLock::new();
fn main(){
 let a=std::env::args().skip(1).map(|s|s.parse::<usize>().unwrap()).collect::<Vec<_>>();
 let (n,p,depth,q0,batches,width,threads,limit,seed)=(a[0],a[1] as u32,a[2],a[3] as u32,a[4],a[5],a[6],a[7] as u64,a[8]);
 let t=Instant::now();
 let inv=InvTables::new(p,depth);
 let horn=ROOTS.get_or_init(||band1_dyadic_horn(n,p,&inv,threads));
 let total=horn.orbits_2q.len();
 let hash=horn.orbits_2q.iter().fold(0u128,|h,x| h.wrapping_add(l1_tuple_hash128(p,x.as_slice())));
 eprintln!("roots {total} fullhash {hash:032x} build_ms {}",t.elapsed().as_millis());
 let mut ids=Vec::new();
 for key in tight_canon_keys(n,p,1,&inv,true,n==19){
   let ix=horn.orbits_2q.binary_search_by(|x| x.as_slice().cmp(key.as_slice())).unwrap();
   eprintln!("tight index {}",ix);
   ids.push(ix);
 }
 let cnt=ids.len();
 let stride=std::env::var("STRIDE").ok().map(|n|n.parse::<usize>().unwrap());
 let mut seen=HashSet::new();
 let mut x=seed as u64;
 while ids.len()<cnt+width*batches{
    x=x.wrapping_add(0x9e3779b97f4a7c15);
    let i=if let Some(step)=stride {
       let j=ids.len()-cnt;
       (j%width)*step+seed+j/width*1024
    } else {(splitmix64_mix(x) as usize)%total};
    assert!(i<total);
    if seen.insert(i){ids.push(i);}
 }
 IDS.set(ids).unwrap();
 println!("start,width,verdict,ms,nodes,l1hash,tight,other,wshift");
 for (start,end) in (0..cnt).map(|i|(i,i+1)).chain((0..batches).map(|i|(cnt+i*width,cnt+(i+1)*width))){
    if a.len()>9 && !a[9..].contains(&start) {continue;}
    let r=solve_tree_pure_full_ex_sub(n,p,threads,limit,Some(depth),Some(q0),(start,end),(0,1),true,SplitLevel::Level1);
    println!("{},{},{},{:.1},{},{:032x},{},{},{}",start,end-start,r.verdict,r.wall_ms,r.nodes,r.l1_hash,r.closed_tight,r.survivors,r.closed_wshift);
    if r.survivors>0 {for (e,w) in r.survivor_samples {eprintln!("surv {} {:?}",e,w.as_slice());}}
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)/'probe.rs'
    path.write_text(src)
    exe=path.with_suffix('')
    subprocess.run(['rustc','-O','-Awarnings','--edition','2024',str(path),'-o',str(exe)],check=True)
    subprocess.run([str(exe),*sys.argv[1:]],check=True)
