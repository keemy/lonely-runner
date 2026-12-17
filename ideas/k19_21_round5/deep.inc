fn refine(xs:&[usize],q:usize,budget:usize,first:bool,stats:&mut [usize])->Option<String>{
 let mut z=run(xs,q);
 let parity=xs.iter().enumerate().map(|(i,x)|(x%2)<<i).sum::<usize>() as u32;
 for b in z.surv{
   let sub=if first&&(b==0||b==parity){
       format!("(.diag {})",b&1)
   }else{
       stats[budget]+=1;
       if budget==0{return None}
       let next:Vec<_>=xs.iter().enumerate().map(|(i,&x)|x+q*((b>>i)&1) as usize).collect();
       let y=refine(&next,2*q,budget-1,false,stats)?;
       format!("(.next {y})")
   };
   z.term=z.term.replace(&format!("@{b}@"),&sub);
 }
 Some(z.term)
}
fn main(){
 let folder=std::env::args().nth(1).unwrap();
 for q in [139,278,229,233,127,131,149,151,157,314,163,167,173,179]{
    let mut stats=[0;6];
    let term=refine(&(1..19).collect::<Vec<_>>(),q,5,true,&mut stats);
    println!("{q} {:?} {stats:?}",term.as_ref().map(|x|x.len()));
    if let Some(t)=term {std::fs::write(format!("{folder}/S19_{q}.txt"),t).unwrap();}
 }
}
