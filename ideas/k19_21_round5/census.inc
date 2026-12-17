fn main(){
 println!("k,p,q0,repeat,nanos,outcome");
 for (n,p,q0) in [(18,127,127),(19,137,274),(19,137,137),(19,173,173),(20,137,274),(20,163,326),(20,167,167),(20,229,457)] {
    let tbl=PrimeTables::<u128>::new_with_mode(n,p,false);
    let c:Vec<_>=(1..=n as u32).collect();
    let mut cl=vec![]; let mut stack=vec![Vec::with_capacity(512);8];
    let mut pa=[0;640];let mut na=[0;640];let timeout=AtomicBool::new(false);
    let old=default_q0(n,p);
    for (idx,th) in [old,q0,q0,old].into_iter().enumerate(){
       let cfg=LiftCfg{n,p,max_e:6,q0:th,strict_parity:false};
       let start=Instant::now();
       for _ in 0..1000 {
         let mut saw=false;let mut ex=None;
         let o=close_census_cover(&tbl,&cfg,std::hint::black_box(&c),&mut cl,&mut stack,&mut pa,&mut na,&mut saw,&mut ex,None,&timeout);
         assert_eq!(o,LiftOutcome::TightOnly);
         assert!(saw && ex.is_none());
       }
       println!("{},{p},{th},{idx},{},TightOnly",n+1,start.elapsed().as_nanos()/1000);
    }
 }
}
