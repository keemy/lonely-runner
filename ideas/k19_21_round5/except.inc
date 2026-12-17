fn main(){
 let folder=std::env::args().nth(1).unwrap();
 let xs=(1..19).collect::<Vec<_>>();
 let parity=0x15555;
 for q in [139,157,173,179,229,233] {
    let mut z=run(&xs,q);
    let mut thin=0;
    let mut extra=0;
    for &b in &z.surv{
       let odd=b^parity;
       let text=if b==0||b==parity {format!("(.diag {})",b&1)}
       else if odd.is_power_of_two(){
          thin+=1;
          format!("(.thin {})",odd.trailing_zeros())
       }else{
          let ys:Vec<_>=xs.iter().enumerate().map(|(i,&x)|x+q*((b>>i)&1) as usize).collect();
          let y=run(&ys,2*q);
          extra+=y.surv.len();
          format!("(.next {})",y.term)
       };
       z.term=z.term.replace(&format!("@{b}@"),&text);
    }
    println!("{q} {} {thin} {extra}",z.surv.len());
    if extra==0{std::fs::write(format!("{folder}/R19_{q}.txt"),z.term).unwrap();}
 }
}
