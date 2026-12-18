fn ratio_cmp(x:Ratio,y:Ratio)->std::cmp::Ordering {
    assert!(x.den>0 && y.den>0);
    let (mut a,mut b,mut c,mut d)=(x.num,x.den,y.num,y.den);
    let mut flip=false;
    loop {
        let sign=a.div_euclid(b).cmp(&c.div_euclid(d));
        if sign!=std::cmp::Ordering::Equal {return if flip {sign.reverse()} else {sign}}
        let (i,j)=(a.rem_euclid(b),c.rem_euclid(d));
        if i==0 || j==0 {return if flip {j.cmp(&i)}else{i.cmp(&j)}}
        (a,b,c,d)=(b,i,d,j);
        flip=!flip;
    }
}
