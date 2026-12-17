// Odd times for a full lift m -> 2m. Cache the two disjoint literal columns.
// A single missing time or two incompatible private times suffice to reject.
struct Columns {
    m: u32,
    n: usize,
    pairs: Vec<Vec<[u64;2]>>,
}
impl Columns {
    fn new(n: usize, m: u32) -> Self {
        let len=(m/2) as usize;
        let mut pairs=Vec::new();
        if m<=2048 {
            for start in (0..len).step_by(64) {
                let mut block=vec![[0u64;2]; m as usize+1];
                for x in 1..=m {
                    let mut r=(2*start as u32+1)*x % (2*m);
                    let th=(2*m-1)/(n as u32+1);
                    for j in 0..64.min(len-start) {
                        let d=r.min(2*m-r);
                        if d<=th {block[x as usize][0]|=1<<j;}
                        if d>=m-th {block[x as usize][1]|=1<<j;}
                        r+=2*x;
                        if r>=2*m {r-=2*m;}
                    }
                }
                pairs.push(block);
            }
        }
        Self{m,n,pairs}
    }
    fn run(&self, w:&[u32], buf:&mut Vec<Clause>,mut cb:impl FnMut(&[u32])->bool)->bool {
        let n=self.n;
        let m=self.m;
        if self.pairs.is_empty(){return generate_full_lifts_ge2(n,m,w,buf,cb)}
        let mut assigned=0u32;
        let mut val=0u32;
        if let Some(i)=w.iter().position(|v|v&1==1){assigned=1<<i;}
        let mask=|b:usize|u64::MAX>>64usize.saturating_sub(m as usize/2-64*b);
        for (b,col) in self.pairs.iter().enumerate() {
            let (mut seen,mut twice)=(0u64,0u64);
            for &x in w {
                let [a,c]=col[x as usize];
                twice|=seen&(a|c);
                seen|=a|c;
            }
            if seen!=mask(b){return true}
            let unique=seen&!twice;
            if unique==0 {continue}
            for (i,&x) in w.iter().enumerate(){
                let [a,c]=col[x as usize];
                let bit=1<<i;
                if a&unique!=0 {
                    if c&unique!=0 || val&bit!=0{return true}
                    assigned|=bit;
                } else if c&unique!=0 {
                    if (assigned & !val)&bit!=0{return true}
                    assigned|=bit;
                    val|=bit;
                }
            }
        }
        buf.clear();
        // Keep only times that are not already hit. Compress to one clause per such time.
        for (b,col) in self.pairs.iter().enumerate() {
            let mut todo=mask(b);
            for (i,&x) in w.iter().enumerate(){
                if (assigned>>i)&1!=0 { todo &= !col[x as usize][((val>>i)&1) as usize]; }
            }
            if todo==0 {continue}
            let mut tmp=[Clause{pos:0,neg:0};64];
            for (i,&x) in w.iter().enumerate(){
                if (assigned>>i)&1!=0 {continue}
                let [mut a,mut c]=col[x as usize];
                a&=todo; c&=todo;
                while a!=0 {tmp[a.trailing_zeros() as usize].neg|=1<<i;a&=a-1;}
                while c!=0 {tmp[c.trailing_zeros() as usize].pos|=1<<i;c&=c-1;}
            }
            while todo!=0{
                let t=tmp[todo.trailing_zeros() as usize];
                if t.pos|t.neg==0{return true}
                buf.push(t); todo&=todo-1;
            }
        }
        let l=buf.len();
        let mut z=[0;MAX_N];
        sat_enumerate(n,buf,l,assigned,val,false,0,&mut |v|{
            for (i,&x) in w.iter().enumerate(){z[i]=if v>>i&1==0{x}else{m-x};}
            cb(&z[..n])
        })
    }
}
