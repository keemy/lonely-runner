fn main(){
 let args:Vec<String>=env::args().collect();
 let p=args[1].parse().unwrap();
 let n=18;
 let take:usize=args[2].parse().unwrap();
 let len:usize=args[3].parse().unwrap();
 let cfg=LiftCfg{n,p,max_e:if p<=256{6}else{5},q0:default_q0(n,p),strict_parity:false};
 let w=WShiftTable::new(n as u32);
 for path in &args[4..]{
   let mut count=0;
   let nodes:Vec<NodeKey>=std::fs::read_to_string(path).unwrap().lines().filter_map(|s|{
       let x:Vec<u32>=s[1..s.len()-1].split(", ").map(|a|a.parse().unwrap()).collect();
       if len!=0 && x.len()!=len{return None}
       if x.len()<n-1{count+=1;}
       Some(NodeKey::from_slice(&x))
   }).take(take).collect();
   if nodes.is_empty(){continue}
   let mut levels=vec![];
   let t=Instant::now();
   let (out,ex)=run_tree_half(&cfg,&w,nodes,1,None,&AtomicBool::new(false),&AtomicBool::new(false),&mut levels);
   let us=t.elapsed().as_micros();
   println!("{},{},{},{},{},{},{},{},{:?},{:?}",p,path.split('/').last().unwrap(),len,levels[0],count,us,LEVELS.swap(0,Ordering::Relaxed),levels.iter().sum::<usize>(),out,ex);
 }
}
static LEVELS:std::sync::atomic::AtomicU64=std::sync::atomic::AtomicU64::new(0);
