// Fast Rust profile enumerator & SpecCone V1/V3/V5 pre-filter for r=6 and r=7.
// Compile: rustc -O ideas/n3_speccone/scan_profiles.rs -o ideas/n3_speccone/scan_profiles

fn r6_eig_ok(j: usize, prod_all: u128, t: u128, l: u128) -> bool {
    if l > 1000 { return false; }
    if j <= 1 { return true; }
    // Use f64 precheck then exact u128/log? For j <= 7, (1000*7)^6 = 1.17e23, prod_all <= 1e9 -> 1e32 < u128::MAX (3.4e38)!
    // Check overflow carefully: for j <= 6, (1000*j)^(j-1) * 1000 * prod_all <= 6e3^5 * 1e3 * 1e9 = 7.7e30 < 3.4e38!
    // For j == 7, (7000)^6 = 1.176e23, * 1000 * 1e9 = 1.176e35 < 3.4e38!
    // And rhs: T * 1000^7 * 6^6 = 1e6 * 1e21 * 46656 = 4.6e31 < 3.4e38!
    // Safe in u128 for all j <= 7, prod_all <= 1e10!
    let mut lhs = l;
    let base = 1000 * (j as u128) - l;
    for _ in 0..(j - 1) {
        lhs = match lhs.checked_mul(base) { Some(v) => v, None => return false };
    }
    lhs = match lhs.checked_mul(prod_all) { Some(v) => v, None => return false };
    let mut rhs = t;
    for _ in 0..j {
        rhs = match rhs.checked_mul(1000) { Some(v) => v, None => return true };
    }
    let jm1 = (j - 1) as u128;
    for _ in 0..(j - 1) {
        rhs = match rhs.checked_mul(jm1) { Some(v) => v, None => return true };
    }
    lhs <= rhs
}

fn r6_eig_l(j: usize, prod_all: u128, t: u128) -> u128 {
    if j <= 1 { return 1000; }
    let mut lo = 0u128;
    let mut hi = 1000u128;
    while lo < hi {
        let mid = (lo + hi + 1) / 2;
        if r6_eig_ok(j, prod_all, t, mid) { lo = mid; } else { hi = mid - 1; }
    }
    lo
}

fn count_odd_spec_cone_aux(s: &[usize], idx: usize, l: u128, rem: u128, par: usize) -> u128 {
    if idx == s.len() {
        return if par == 1 { 1 } else { 0 };
    }
    let w = s[idx] as u128;
    let step = l * w;
    if step == 0 { return 1 << 20; }
    let mut tot = count_odd_spec_cone_aux(s, idx + 1, l, rem, par);
    let mut c = 1u128;
    while c * c * step <= rem {
        tot += 2 * count_odd_spec_cone_aux(s, idx + 1, l, rem - c * c * step, par ^ ((c as usize) & 1));
        c += 1;
    }
    tot
}

fn count_odd_spec_cone(s_sub: &[usize], l: u128, w: usize) -> u128 {
    if l == 0 { return 1 << 20; }
    let rem = 1000u128 * (w as u128);
    count_odd_spec_cone_aux(s_sub, 0, l, rem, 0)
}

fn cum_k_bound(s: &[usize], w: usize) -> u128 {
    let jw = s.iter().filter(|&&x| x <= w).count();
    if jw == 0 { 0 } else { 1u128 << jw }
}

fn abel_sum_int(n_odd: usize, dn: u128, dd: u128, m_vals: &[u128]) -> u128 {
    // m_vals[k] corresponds to w = 3 + 2*k, up to n_odd
    let mut acc = 0u128;
    let num_w = (n_odd - 1) / 2;
    for k in 0..num_w {
        let w = (3 + 2 * k) as u128;
        let m = m_vals[k];
        if k + 1 < num_w {
            let coef = (3 * dn + (3 * w - 2) * dd) << (n_odd - (w as usize) - 2);
            acc += m * coef;
        } else {
            let coef = dn + w * dd;
            acc += m * coef;
        }
    }
    acc
}

fn check_basic_v1(a: usize, s: &[usize], t: u128, dn: u128, dd: u128) -> bool {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let rhs = dn << n_odd;
    let num_w = (n_odd - 1) / 2;
    let p: u128 = s.iter().map(|&x| x as u128).product();
    let mut cu = vec![0u128; num_w];
    for k in 0..num_w {
        cu[k] = cum_k_bound(s, 3 + 2 * k);
    }
    if abel_sum_int(n_odd, dn, dd, &cu) <= rhs { return true; }
    // SpecCone V1
    let mut m_sc = vec![0u128; num_w];
    for k in 0..num_w {
        let w = 3 + 2 * k;
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 {
            m_sc[k] = 0;
        } else {
            let l = r6_eig_l(jw, p, t);
            let sc = if l > 0 { count_odd_spec_cone(&s[..jw], l, w) } else { cu[k] };
            m_sc[k] = cu[k].min(sc);
        }
    }
    abel_sum_int(n_odd, dn, dd, &m_sc) <= rhs
}

fn gen_profiles(r: usize, a: usize, t: u128, dn: u128, dd: u128) -> Vec<Vec<usize>> {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let mut out = Vec::new();
    fn dfs(
        r: usize, a: usize, t: u128, dn: u128, dd: u128,
        rem: usize, max_w: usize, sum_sf: usize, prod_sf: u128,
        acc: &mut Vec<usize>, out: &mut Vec<Vec<usize>>,
    ) {
        if rem == 0 {
            if sum_sf < a || prod_sf <= t { return; }
            if a % 2 == 1 && r >= 2 && acc[1] == a { return; } // acc is reversed: acc[0]=largest, acc[1]=second largest
            let mut s = acc.clone();
            s.reverse();
            if !check_basic_v1(a, &s, t, dn, dd) {
                out.push(s);
            }
            return;
        }
        let max_p = prod_sf.saturating_mul((max_w as u128).pow(rem as u32));
        if max_p <= t || sum_sf + rem * max_w < a { return; }
        let mut w = max_w;
        while w >= 3 {
            acc.push(w);
            dfs(r, a, t, dn, dd, rem - 1, w, sum_sf + w, prod_sf * (w as u128), acc, out);
            acc.pop();
            if w == 3 { break; }
            w -= 2;
        }
    }
    let mut acc = Vec::new();
    dfs(r, a, t, dn, dd, r, n_odd, 0, 1, &mut acc, &mut out);
    out
}

fn main() {
    let tests = [
        ("n=20 r=6 a=19 T=21500", 6, 19, 21500u128, 12008u128),
        ("n=20 r=6 a=20 T=21500", 6, 20, 21500, 12008),
        ("n=20 r=6 a=17 T=20800", 6, 17, 20800, 12008),
        ("n=20 r=6 a=15 T=19200", 6, 15, 19200, 12008),
        ("n=19 r=6 a=19 T=25200", 6, 19, 25200, 10431),
        ("n=19 r=6 a=17 T=22500", 6, 17, 22500, 10431),
        ("n=18 r=6 a=17 T=27600", 6, 17, 27600, 8956),
        ("n=18 r=6 a=15 T=24400", 6, 15, 24400, 8956),
        ("n=18 r=7 a=10 T=220000", 7, 10, 220000, 8956),
        ("n=18 r=7 a=14 T=320000", 7, 14, 320000, 8956),
        ("n=18 r=7 a=17 T=450000", 7, 17, 450000, 8956),
        ("n=18 r=7 a=18 T=531000", 7, 18, 531000, 8956),
        ("n=19 r=7 a=18 T=420000", 7, 18, 420000, 10431),
        ("n=20 r=7 a=19 T=440000", 7, 19, 440000, 12008),
        ("n=20 r=7 a=20 T=440000", 7, 20, 440000, 12008),
    ];
    for &(label, r, a, t, dn) in &tests {
        let surv = gen_profiles(r, a, t, dn, 1000);
        let p4_fail = surv.iter().filter(|s| {
            let p: u128 = s.iter().map(|&x| x as u128).product();
            4 * t < p
        }).count();
        println!("=== {} : {} survive V1 ({} have 4T<p) ===", label, surv.len(), p4_fail);
        for s in surv.iter().take(15) {
            let p: u128 = s.iter().map(|&x| x as u128).product();
            let flag = if 4 * t < p { "4T<p" } else { "ok4" };
            println!("  {:?}  prod={} p/4={} [{}]", s, p, p / 4, flag);
        }
    }
}
