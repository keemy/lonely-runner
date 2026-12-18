// Benchmark all first-lift completions for one real three-free root.
// A running count and two commutative checksums catch order-independent differences.
fn main(){
 let a:Vec<_>=env::args().collect();
 let n:usize=a[1].parse().unwrap();
 let p:u32=a[2].parse().unwrap();
 let x:Vec<u32>=a[3].split(',').map(|q|q.parse().unwrap()).collect();
 let cfg=LiftCfg{n,p,max_e:6,q0:default_q0(n,p),strict_parity:false};
 let ft=LevelFreeTable::new(n,p,1);
 let mut out=[0u64;3];
 let t=Instant::now();
 let mut hist=[0u64;4];
 assert!(lift_partial_node(&cfg,&ft,1,&x,None,&AtomicBool::new(false),&mut |z|{
    let mut tmp=[0u32;MAX_N];tmp[..z.len()].copy_from_slice(z);tmp[..z.len()].sort_unstable();
    let h=l1_tuple_hash128(2*p,&tmp[..z.len()]);
    out[0]+=1;out[1]=out[1].wrapping_add(h as u64);out[2]=out[2].wrapping_add((h>>64) as u64);hist[z.len()-x.len()]+=1;true
 }));
 println!("{},{},{},{},{},{},{},{},{},{}",n,p,t.elapsed().as_micros(),out[0],out[1],out[2],hist[0],hist[1],hist[2],hist[3]);
}
