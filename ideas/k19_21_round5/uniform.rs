include!("scan.inc");
const D:usize=100000;
fn main(){
 let path=std::env::args().nth(1).unwrap();
 println!("family,q0,leaves,non_diag");
 for (k,u) in [(21,false),(20,false),(20,true),(19,false)] {
 let mut xs=(1..k).collect::<Vec<_>>(); if u {xs[17]=19;xs[18]=36;}
 let parity=xs.iter().enumerate().map(|(i,x)|(x%2)<<i).sum::<usize>() as u32;
 let mut test=|q0:usize|{
   let mut rows=vec![];
   for t in 1..=D/2 {
     let mut a=0u32;let mut b=0u32;
     for (i,&x) in xs.iter().enumerate(){
       let v=2*t*x%(2*D);let min=2*D*q0+k*x*D;
       if k*q0*v.min(2*D-v)<min{a|=1<<i;}
       if k*q0*v.abs_diff(D)<min{b|=1<<i;}
     }
     rows.push((a,b,t))
   }
   rows.sort_unstable_by_key(|&(a,b,t)|((a|b).count_ones(),a,b,t));
   rows.dedup_by_key(|r|(r.0,r.1));
   let mut z=Results::default();
   visit(&xs,&rows,0,0,&mut z);
   let name=format!("{}{k}",if u{"U"}else{"S"});
   println!("{name},{q0},{},{}",z.time,z.surv.len()-2);
   assert!(z.surv.contains(&0)&&z.surv.contains(&parity));
   if z.surv.len()==2{
     let term=z.term.replace("@0@","(.diag 0)").replace(&format!("@{parity}@"),"(.diag 1)");
     std::fs::write(format!("{path}/{name}.txt"),format!("{q0}\n{term}")).unwrap();
     true
   }else{false}
 };
 let (mut lo,mut hi)=(100,3000);
 assert!(test(hi));while lo+1<hi{let m=(lo+hi)/2;if test(m){hi=m}else{lo=m}}
 }
}
