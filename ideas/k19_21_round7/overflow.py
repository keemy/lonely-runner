# Capture an actual release-mode comparison where the old predicate disagrees.
import sys
from pathlib import Path
d=Path(sys.argv[1]); p=d/'thmk.rs'
s=p.read_text().replace('!ratio_cmp(self,rhs).is_gt()','audit_cmp(self,rhs,true)').replace('ratio_cmp(self,rhs).is_lt()','audit_cmp(self,rhs,false)')
s+="""
fn audit_cmp(x:Ratio,y:Ratio,weak:bool)->bool{
    let a=x.num.wrapping_mul(y.den);
    let b=y.num.wrapping_mul(x.den);
    let order=ratio_cmp(x,y);
    let result=if weak{!order.is_gt()}else{order.is_lt()};
    if (if weak{a<=b}else{a<b})!=result {
        static FIRST:std::sync::atomic::AtomicBool=std::sync::atomic::AtomicBool::new(true);
        if FIRST.swap(false,std::sync::atomic::Ordering::Relaxed) {
            eprintln!("{} {} {} {} {} {} {} {}",x.num,x.den,y.num,y.den,weak,a,b,result)
        }
    }
    result
}
"""
p.write_text(s)
