// Exhaustive signed-base dyadic search. Output Lean terms at the named exceptional moduli.
use std::fmt::Write;
type Row=(u32,u32,usize);
fn rows(xs:&[usize],q:usize)->Vec<Row>{
 let k=xs.len()+1;
 let mut r:Vec<Row>=vec![];
 for t in (1..=q).step_by(2){
   let mut lo=0;let mut hi=0;
   for (i,&x) in xs.iter().enumerate(){
     let a=t*x%(2*q);
     if k*a.min(2*q-a)<2*q{lo|=1<<i;}
     if k*a.abs_diff(q)<2*q{hi|=1<<i;}
   }
   r.push((lo,hi,t));
 }
 r.sort_by_key(|&(x,y,t)|((x|y).count_ones(),t));
 r
}
#[derive(Default)]
struct Results{time:usize,surv:Vec<u32>,term:String}
fn visit(xs:&[usize],r:&[Row],a:u32,b:u32,z:&mut Results){
 let mut open=0u32;
 for &(lo,hi,t) in r{
   if (lo&a)|(hi&b)!=0{continue}
   let free=(lo|hi)&!(a|b);
   if free==0{z.time+=1;write!(z.term,"(.time {t})").unwrap();return}
   if open==0||free.count_ones()<open.count_ones(){open=free;}
 }
 let n=xs.len();let all=(1<<n)-1;
 if (a|b)==all{z.surv.push(b);write!(z.term,"@{b}@").unwrap();return}
 let i=if open!=0{open}else{all&!(a|b)}.trailing_zeros();
 write!(z.term,"(.split {i} ").unwrap();
 visit(xs,r,a|1<<i,b,z);
 z.term.push(' ');
 visit(xs,r,a,b|1<<i,z);
 z.term.push(')');
}
fn run(xs:&[usize],q:usize)->Results{
 let mut z=Results::default();
 visit(xs,&rows(xs,q),0,0,&mut z);
 z
}
fn main(){
 let folder=std::env::args().nth(1).unwrap();
 println!("family,q,leaves,diag,even,other,next_survivors");
 for (k,u) in [(19,false),(20,false),(20,true),(21,false)]{
  let mut xs=(1..k).collect::<Vec<_>>();
  if u{xs[17]=19;xs[18]=36;}
  let name=format!("{}{k}",if u{"U"}else{"S"});
  let parity=xs.iter().enumerate().map(|(i,x)|(x%2)<<i).sum::<usize>() as u32;
  for q in [127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,254,262,274,278,298,302,314,326,334,346,358,362,529,1058,667,1334,1856,1984,992,928,496,464,248,232,2368,2624]{
    let mut z=run(&xs,q);let mut rest=0;let mut kids=0;let mut even=0;
    for &b in &z.surv{
     let replace=if b==0||b==parity{
       if b!=0 && q%2==1{even+=1}
       format!("(.diag {})",b&1)
     }else{
       rest+=1;
       let new:Vec<_>=xs.iter().enumerate().map(|(i,&x)|x+q*((b>>i)&1) as usize).collect();
       let y=run(&new,2*q);kids+=y.surv.len();
       format!("(.next {})",y.term)
     };
     z.term=z.term.replace(&format!("@{b}@"),&replace);
    }
    println!("{name},{q},{},{},{even},{rest},{kids}",z.time,z.surv.len()-rest-even);
    if kids==0{std::fs::write(format!("{folder}/{name}_{q}.txt"),z.term).unwrap();}
  }
 }
}
