// Reversible outer layer for the project's ASCII QCert1 payloads.
// A back-reference is '~', four base64 distance digits and two length digits.
use std::{env,fs,path::Path};
fn pack(x:&[u8])->Vec<u8>{
    assert!(x.iter().all(|&v| (32..112).contains(&v)));
    let mut tab=vec![u32::MAX;1<<20];
    let mut y=Vec::with_capacity(x.len()/2);
    let mut i=0;
    while i+8<=x.len(){
        let key=u64::from_le_bytes(x[i..i+8].try_into().unwrap());
        let h=(key.wrapping_mul(0x9e3779b97f4a7c15)>>44) as usize;
        let j=tab[h] as usize;
        tab[h]=i as u32;
        let mut l=0usize;
        if j<i && i-j < (1<<24) {
            while i+l<x.len() && l<4095 && x[j+l]==x[i+l]{l+=1;}
        }
        if l>=8{
            y.push(b'~');
            let fields=(((i-j) as u64)<<12)+l as u64;
            for t in (0..6).rev(){y.push(48+((fields>>(6*t))&63) as u8);}
            i+=l;
        }else{y.push(x[i]);i+=1;}
    }
    y.extend_from_slice(&x[i..]);
    y
}
fn unpack(x:&[u8])->Vec<u8>{
    let mut y=Vec::new();let mut i=0;
    while i<x.len(){
        if x[i]!=126 {y.push(x[i]);i+=1;continue;}
        let mut v=0usize;
        for &d in &x[i+1..i+7]{assert!((48..112).contains(&d));v=64*v+(d-48) as usize;}
        let d=v>>12;
        for _ in 0..v%4096{y.push(y[y.len()-d]);}
        i+=7;
    }
    y
}
fn main(){
    let mut args=env::args().skip(1);
    let dest=args.next().expect("supply a scratch directory or - for verification only");
    println!("corpus,chunk,original,packed");
    for name in args{
        let p=Path::new(&name);
        let x=fs::read(p).unwrap();
        let y=pack(&x);
        assert_eq!(unpack(&y),x);
        if dest!="-"{fs::write(Path::new(&dest).join(p.file_name().unwrap()),&y).unwrap();}
        println!("{},{},{},{}",p.parent().unwrap().file_name().unwrap().to_string_lossy(),p.file_name().unwrap().to_string_lossy(),x.len(),y.len());
    }
}
