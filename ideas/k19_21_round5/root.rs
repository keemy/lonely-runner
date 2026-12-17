// Compile with build.sh after copying the project Knuth sampler into a temporary build directory.
#![allow(dead_code)]
mod math; mod bitset; mod knuth;
use math::CoverTables;
fn overlap(ct:&CoverTables,v:u16)->u32{
 (0..ct.nw).map(|i|(ct.masks[1].w[i]&ct.masks[v as usize].w[i]).count_ones()).sum()
}
fn permute(ct:&mut CoverTables,kind:usize)->usize{
 let lo=(ct.p as usize-1)/(ct.n+1);
 let t=match kind{
  3|4 =>(lo..ct.half).max_by_key(|&t|ct.coverers[t].iter().map(|&v|overlap(ct,v)).sum::<u32>()).unwrap(),
  5|6 =>(lo..ct.half).min_by_key(|&t|ct.coverers[t].iter().map(|&v|overlap(ct,v)).sum::<u32>()).unwrap(),
  _=>lo
 };
 let mut root=ct.coverers[t].clone();
 if kind>0{root.sort_by_key(|&v|if kind%2==1{1000-overlap(ct,v)}else{overlap(ct,v)});}
 ct.coverers[t]=root;
 if t!=lo{
   ct.coverers.swap(lo,t);ct.coverer_bits.swap(lo,t);
   for mask in &mut ct.masks{if mask.test(lo)!=mask.test(t){
      for i in [lo,t]{mask.w[i>>6]^=1u64<<(i&63);}
   }}
 }
 t+1
}
fn sample(n:usize,p:u32,kind:usize,seed:u64,it:u64) {
 let mut ct=CoverTables::new(n,p);
 let pivot=permute(&mut ct,kind);
 let o=knuth::Ord::new(&ct,4);
 let (mut sum,mut sq)=(0.,0.);
 for i in 0..it {
   let out=knuth::probe_o(&ct,n,3,seed.wrapping_mul(0x9E3779B97F4A7C15)^i.wrapping_mul(0xD1B54A32D192ED03),Some(&o));
   let x=out.nodes.iter().sum::<f64>();sum+=x;sq+=x*x;
 }
 println!("{},{},{},{},{},{},{:.6e},{:.4}",n+1,p,kind,pivot,seed,it,sum/it as f64,(sq/sum.powi(2)-1./it as f64).sqrt());
}
fn main(){
 let args:Vec<_>=std::env::args().collect();
 let it=args[1].parse().unwrap();
 let mut jobs=vec![];
 for entry in &args[3..]{let (k,p)=entry.split_once(',').unwrap(); for kind in args[2].split(','){for seed in [137,503]{jobs.push((k.parse::<usize>().unwrap()-1,p.parse().unwrap(),kind.parse().unwrap(),seed));}}}
 println!("k,p,kind,pivot,seed,probes,estimated_nodes,rel_se");
 std::thread::scope(|s|{for i in 0..3{let work=&jobs;s.spawn(move||{for &(n,p,kind,seed) in work.iter().skip(i).step_by(3){sample(n,p,kind,seed,it)}});}});
}
