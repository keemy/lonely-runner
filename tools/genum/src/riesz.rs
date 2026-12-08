//! Exact `rieszDelta(n)` thresholds and RelationRank DP profile filters
//! (replicating `LonelyRunner/Sieve/RelationRank.lean` `checkSeq333` / `checkSeqGen`).

pub fn riesz_delta_thresh(n: usize) -> Option<(i128, i128)> {
    match n {
        11 => Some((1464, 1000)),
        12 => Some((2230, 1000)),
        13 => Some((3097, 1000)),
        14 => Some((4066, 1000)),
        15 => Some((5137, 1000)),
        16 => Some((6308, 1000)),
        17 => Some((7581, 1000)),
        18 => Some((8956, 1000)),
        19 => Some((10431, 1000)),
        20 => Some((12008, 1000)),
        _ => None,
    }
}

const DP_SHIFT: u32 = 22;
const DP_SCALE: i128 = 1i128 << DP_SHIFT;

#[inline]
fn w_scaled_a(s: usize) -> i128 {
    if (3..=DP_SHIFT as usize).contains(&s) {
        1i128 << (DP_SHIFT + 1 - s as u32)
    } else {
        0
    }
}

#[inline]
fn w_scaled_b(s: usize) -> i128 {
    (s as i128) * w_scaled_a(s)
}

#[inline]
fn lf_le_dlo(a1: i128, b1: i128, a2: i128, b2: i128, d_num: i128, d_den: i128) -> bool {
    a1 <= a2 && (a1 * d_num + b1 * d_den <= a2 * d_num + b2 * d_den)
}

#[inline]
fn lf_passes(a: i128, b: i128, d_num: i128, d_den: i128) -> bool {
    a <= DP_SCALE && (a * d_num + b * d_den <= DP_SCALE * d_num)
}

#[inline]
fn count_le(seq: &[usize], w: usize) -> usize {
    seq.iter().filter(|&&x| x <= w).count()
}

fn build_n_odd(seq: &[usize], n: usize) -> Vec<(usize, usize)> {
    let mut acc: Vec<(usize, usize)> = Vec::new();
    for w in (3..=n).step_by(2) {
        let kw = count_le(seq, w);
        let nw = if kw == 0 {
            0
        } else if w <= 5 {
            1usize << (kw - 1)
        } else {
            let s_prev: usize = acc
                .iter()
                .filter(|&&(k, _)| k <= w - 4)
                .map(|&(_, v)| v)
                .sum();
            let mw = (1 + s_prev).min(1usize << (kw - 1));
            (1usize << (kw - 1)) * mw
        };
        acc.push((w, nw));
    }
    acc
}

fn get_n_odd(acc: &[(usize, usize)], key: usize) -> usize {
    acc.iter()
        .find(|&&(k, _)| k == key)
        .map(|&(_, v)| v)
        .unwrap_or(0)
}

fn sum_layers_go(seq: &[usize], k_lo: usize, base_a: i128, base_b: i128) -> (i128, i128) {
    let mut aa = base_a;
    let mut ab = base_b;
    for (idx, &sk) in seq.iter().enumerate() {
        let k = idx + 1;
        if k >= k_lo + 1 {
            let num_new = if k == 1 { 1i128 } else { 1i128 << (k - 2) };
            aa += num_new * w_scaled_a(sk);
            ab += num_new * w_scaled_b(sk);
        }
    }
    (aa, ab)
}

fn a_coeff_gen(seq: &[usize], n: usize, j: usize) -> (i128, i128) {
    let s1 = seq[0];
    let thresh = j + s1;
    let k_lo = count_le(seq, thresh);
    let (base_a, base_b) = if 1 <= k_lo && thresh <= n {
        let m35 = seq[..k_lo].iter().filter(|&&x| x <= 5).count();
        let avail_lo = ((1usize << (k_lo - 1)) - m35) as i128;
        (avail_lo * w_scaled_a(thresh), avail_lo * w_scaled_b(thresh))
    } else {
        (0, 0)
    };
    sum_layers_go(seq, k_lo, base_a, base_b)
}

fn a_coeff_333(seq: &[usize], n: usize, j: usize) -> (i128, i128) {
    let thresh = j + 3;
    let k_lo = 3.max(count_le(seq, thresh));
    let (base_a, base_b) = if thresh <= n {
        let avail_lo = ((1usize << (k_lo - 1)) - 4) as i128;
        (avail_lo * w_scaled_a(thresh), avail_lo * w_scaled_b(thresh))
    } else {
        (0, 0)
    };
    sum_layers_go(seq, k_lo, base_a, base_b)
}

pub fn check_seq_333(a_lim: usize, seq: &[usize], d_num: i128, d_den: i128) -> bool {
    let r = seq.len();
    let scale58 = 5i128 * (1i128 << (DP_SHIFT - 3));
    let scale74 = 7i128 * (1i128 << (DP_SHIFT - 2));
    if r == 3 {
        return lf_passes(scale58, scale74, d_num, d_den);
    }
    if seq[3] <= 9 {
        return false;
    }
    let n_odd = build_n_odd(seq, a_lim);
    let mut g_set: Vec<usize> = Vec::new();
    if a_lim >= 7 {
        for j in (4..=a_lim - 3).step_by(2) {
            let (aa, ab) = a_coeff_333(seq, a_lim, j);
            if lf_le_dlo(aa, ab, w_scaled_a(j), w_scaled_b(j), d_num, d_den) {
                g_set.push(j);
            }
        }
    }
    let mut tbl: Vec<(usize, i128, i128)> = Vec::new();
    for s in (3..=a_lim).step_by(2) {
        let kw = count_le(seq, s);
        if kw == 0 {
            tbl.push((s, 0, 0));
        } else {
            let non_g: usize = if s >= 7 {
                (4..=s - 3)
                    .step_by(2)
                    .filter(|j| !g_set.contains(j))
                    .map(|j| get_n_odd(&n_odd, s - j))
                    .sum()
            } else {
                0
            };
            let mk = (1 + non_g).min(1usize << (kw - 1)) as i128;
            tbl.push((s, mk * w_scaled_a(s), mk * w_scaled_b(s)));
        }
    }
    let mut tot_a = scale58;
    let mut tot_b = scale74;
    for &(j, cap) in &[(4usize, 3i128), (6, 12), (8, 12)] {
        if g_set.contains(&j) {
            let (aa, ab) = a_coeff_333(seq, a_lim, j);
            tot_a += cap * aa;
            tot_b += cap * ab;
        }
    }
    for (k_idx, &sk) in seq.iter().enumerate() {
        let k = k_idx + 1;
        if k >= 4 {
            let num_new = 1i128 << (k - 2);
            let ba = tbl
                .iter()
                .filter(|&&(s, _, _)| s >= sk)
                .map(|&(_, a, _)| a)
                .max()
                .unwrap_or(0);
            let bb = tbl
                .iter()
                .filter(|&&(s, _, _)| s >= sk)
                .map(|&(_, _, b)| b)
                .max()
                .unwrap_or(0);
            tot_a += num_new * ba;
            tot_b += num_new * bb;
        }
    }
    lf_passes(tot_a, tot_b, d_num, d_den)
}

fn schur_kills(
    seq: &[usize],
    t_cap: u128,
    s1: usize,
    w0: usize,
    k: usize,
    t: usize,
    kw0: usize,
) -> bool {
    let r = seq.len();
    let lo_r = k.max(kw0).max(3);
    if lo_r > r {
        return false;
    }
    let lhs_pow = match (s1 as u128)
        .checked_mul(w0 as u128)
        .and_then(|v| v.checked_sub(1))
        .and_then(|v| v.checked_pow(t as u32))
    {
        Some(v) => v,
        None => return false,
    };
    let rhs = match (s1 as u128)
        .checked_pow((t - 1) as u32)
        .and_then(|p| t_cap.checked_mul(p))
    {
        Some(v) => v,
        None => return false,
    };
    let mut lhs = lhs_pow;
    for &w in &seq[(t + 1).min(r)..r] {
        match lhs.checked_mul(w as u128) {
            Some(v) => lhs = v,
            None => return false,
        }
    }
    lhs <= rhs
}

fn schur_cap_k(
    seq: &[usize],
    t_cap: Option<u128>,
    s1: usize,
    w0: usize,
    k: usize,
    kw0: usize,
) -> i128 {
    let max_cap = (1i128 << (k - 1)) - 1;
    let q_max = if k >= 2 {
        if let Some(tc) = t_cap {
            let mut found_t = None;
            for t in 1..k {
                if schur_kills(seq, tc, s1, w0, k, t, kw0) {
                    found_t = Some(t);
                    break;
                }
            }
            match found_t {
                Some(t) => (1i128 << (t - 1)) - 1,
                None => max_cap,
            }
        } else {
            max_cap
        }
    } else {
        max_cap
    };
    max_cap.min((1i128 << (k - 2)) + q_max)
}

pub fn check_seq_gen(
    a_lim: usize,
    seq: &[usize],
    d_num: i128,
    d_den: i128,
    t_cap: Option<u128>,
) -> bool {
    if seq.is_empty() {
        return true;
    }
    let s1 = seq[0];
    let n_odd = build_n_odd(seq, a_lim);
    let mut g_set: Vec<usize> = Vec::new();
    if a_lim >= s1 + 4 {
        for j in (4..=a_lim - s1).step_by(2) {
            let (aa, ab) = a_coeff_gen(seq, a_lim, j);
            if lf_le_dlo(aa, ab, w_scaled_a(j), w_scaled_b(j), d_num, d_den) {
                g_set.push(j);
            }
        }
    }
    let mut tbl: Vec<(usize, i128, i128)> = Vec::new();
    for s in (3..=a_lim).step_by(2) {
        let kw = count_le(seq, s);
        if kw == 0 {
            tbl.push((s, 0, 0));
        } else {
            let non_g: usize = if s >= s1 + 4 {
                (4..=s - s1)
                    .step_by(2)
                    .filter(|j| !g_set.contains(j))
                    .map(|j| get_n_odd(&n_odd, s - j))
                    .sum()
            } else {
                0
            };
            let mk = (1 + non_g).min(1usize << (kw - 1)) as i128;
            tbl.push((s, mk * w_scaled_a(s), mk * w_scaled_b(s)));
        }
    }
    let v_lo: Vec<(i128, i128)> = seq
        .iter()
        .map(|&sk| {
            let ba = tbl
                .iter()
                .filter(|&&(s, _, _)| s >= sk)
                .map(|&(_, a, _)| a)
                .max()
                .unwrap_or(0);
            let bb = tbl
                .iter()
                .filter(|&&(s, _, _)| s >= sk)
                .map(|&(_, _, b)| b)
                .max()
                .unwrap_or(0);
            (ba, bb)
        })
        .collect();
    let mut tot_a_base = 0i128;
    let mut tot_b_base = 0i128;
    for (idx, &(ba, bb)) in v_lo.iter().enumerate() {
        let k = idx + 1;
        let num_new = if k == 1 { 1i128 } else { 1i128 << (k - 2) };
        tot_a_base += num_new * ba;
        tot_b_base += num_new * bb;
    }
    if lf_passes(tot_a_base, tot_b_base, d_num, d_den) {
        return true;
    }
    if seq.len() <= 1 {
        return false;
    }
    let mut w0 = s1;
    while w0 + 1 <= a_lim {
        let kw0 = count_le(seq, w0);
        let mut hi_a = 0i128;
        let mut hi_b = 0i128;
        let mut caps: Vec<i128> = Vec::with_capacity(seq.len() - 1);
        let mut d_as: Vec<i128> = Vec::with_capacity(seq.len() - 1);
        let mut d_bs: Vec<i128> = Vec::with_capacity(seq.len() - 1);
        for idx in 1..seq.len() {
            let k = idx + 1;
            let sk = seq[idx];
            let (la, lb) = v_lo[idx];
            let num_new = 1i128 << (k - 2);
            let forced_s = sk.max(w0 + 2);
            let ha = tbl
                .iter()
                .filter(|&&(s, _, _)| s >= forced_s)
                .map(|&(_, a, _)| a)
                .max()
                .unwrap_or(0);
            let hb = tbl
                .iter()
                .filter(|&&(s, _, _)| s >= forced_s)
                .map(|&(_, _, b)| b)
                .max()
                .unwrap_or(0);
            hi_a += num_new * ha;
            hi_b += num_new * hb;
            d_as.push(0.max(la - ha));
            d_bs.push(0.max(lb - hb));
            caps.push(schur_cap_k(seq, t_cap, s1, w0, k, kw0));
        }
        let abel = |caps_l: &[i128], diffs_l: &[i128]| -> i128 {
            let mut smax = vec![0i128; diffs_l.len()];
            let mut cur = 0i128;
            for i in (0..diffs_l.len()).rev() {
                cur = cur.max(diffs_l[i]);
                smax[i] = cur;
            }
            let mut tot = 0i128;
            for i in 0..caps_l.len() {
                let nxt = if i + 1 < smax.len() { smax[i + 1] } else { 0 };
                tot += caps_l[i] * (smax[i] - nxt);
            }
            tot
        };
        if lf_passes(
            v_lo[0].0 + hi_a + abel(&caps, &d_as),
            v_lo[0].1 + hi_b + abel(&caps, &d_bs),
            d_num,
            d_den,
        ) {
            return true;
        }
        w0 += 2;
    }
    false
}

fn comb_u128(n: usize, k: usize) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut num = 1u128;
    for i in 0..k {
        num = num * ((n - i) as u128) / ((i + 1) as u128);
    }
    num
}

fn max_wt_codim1(a: usize, w: usize) -> u128 {
    if w > a || a <= 1 {
        return 0;
    }
    let mut best = 0u128;
    for k in 1..a {
        let mut s = 0u128;
        let lim = k.min(w);
        let mut t = 0usize;
        while t <= lim {
            if w - t <= a - k {
                s += comb_u128(k, t) * comb_u128(a - k, w - t);
            }
            t += 2;
        }
        if s > best {
            best = s;
        }
    }
    best
}

fn max_wt_codim2(a: usize, w: usize) -> u128 {
    if w > a || a <= 2 {
        return 0;
    }
    let mut ctab = [[0u128; 25]; 25];
    for n in 0..=a {
        for k in 0..=n {
            ctab[n][k] = comb_u128(n, k);
        }
    }
    let mut best = 0u128;
    for c00 in 0..=a {
        for c01 in 0..=(a - c00) {
            for c10 in 0..=(a - c00 - c01) {
                let c11 = a - c00 - c01 - c10;
                let nz = (c00 > 0) as usize
                    + (c01 > 0) as usize
                    + (c10 > 0) as usize
                    + (c11 > 0) as usize;
                if nz < 3 {
                    continue;
                }
                let mut tot = 0u128;
                for par in 0..=1 {
                    let mut t01 = par;
                    while t01 <= c01.min(w) {
                        let w1 = w - t01;
                        let mut t10 = par;
                        while t10 <= c10.min(w1) {
                            let w2 = w1 - t10;
                            let mut t11 = par;
                            while t11 <= c11.min(w2) {
                                let t00 = w2 - t11;
                                if t00 <= c00 {
                                    tot += ctab[c00][t00]
                                        * ctab[c01][t01]
                                        * ctab[c10][t10]
                                        * ctab[c11][t11];
                                }
                                t11 += 2;
                            }
                            t10 += 2;
                        }
                        t01 += 2;
                    }
                }
                if tot > best {
                    best = tot;
                }
            }
        }
    }
    best
}

fn aff_rank_f2_3(mask8: u8) -> usize {
    let mut basis = [0u8; 4];
    let mut nb = 0usize;
    for p in 0..8u8 {
        if (mask8 & (1u8 << p)) == 0 {
            continue;
        }
        let mut v = (p << 1) | 1;
        for i in 0..nb {
            let b = basis[i];
            if (v ^ b) < v {
                v ^= b;
            }
        }
        if v != 0 {
            basis[nb] = v;
            nb += 1;
            // keep descending
            let mut j = nb - 1;
            while j > 0 && basis[j] > basis[j - 1] {
                basis.swap(j, j - 1);
                j -= 1;
            }
        }
    }
    nb
}

fn max_wt_codim3(a: usize, w: usize) -> u128 {
    if w > a || a <= 3 {
        return 0;
    }
    if a > 10 {
        return max_wt_codim2(a, w);
    }
    let mut ctab = [[0u128; 11]; 11];
    for n in 0..=a {
        for k in 0..=n {
            ctab[n][k] = comb_u128(n, k);
        }
    }
    let mut best = 0u128;
    let mut cs = [0usize; 8];
    fn rec(
        idx: usize,
        rem: usize,
        mask: u8,
        w: usize,
        cs: &mut [usize; 8],
        ctab: &[[u128; 11]; 11],
        best: &mut u128,
    ) {
        if idx == 7 {
            cs[7] = rem;
            let m = mask | if rem > 0 { 1u8 << 7 } else { 0 };
            if aff_rank_f2_3(m) < 4 {
                return;
            }
            let mut dp = [[0u128; 11]; 8];
            dp[0][0] = 1;
            for p in 0..8 {
                let cp = cs[p];
                if cp == 0 {
                    continue;
                }
                let mut ndp = [[0u128; 11]; 8];
                for x in 0..8 {
                    let xp = x ^ p;
                    for u in 0..=w {
                        let val = dp[x][u];
                        if val == 0 {
                            continue;
                        }
                        let lim = cp.min(w - u);
                        let mut t = 0;
                        while t <= lim {
                            ndp[x][u + t] += val * ctab[cp][t];
                            t += 2;
                        }
                        let mut t = 1;
                        while t <= lim {
                            ndp[xp][u + t] += val * ctab[cp][t];
                            t += 2;
                        }
                    }
                }
                dp = ndp;
            }
            if dp[0][w] > *best {
                *best = dp[0][w];
            }
            return;
        }
        for c in 0..=rem {
            cs[idx] = c;
            let nm = mask | if c > 0 { 1u8 << idx } else { 0 };
            rec(idx + 1, rem - c, nm, w, cs, ctab, best);
        }
    }
    rec(0, a, 0, w, &mut cs, &ctab, &mut best);
    best
}

/// Exact upper bound on `#{x in S : popcount(x) = w}` for any F2-subspace `S <= F2^a`
/// of codimension `codim` (`dim(S^perp) >= codim`) containing an odd-weight vector (`1 not in S^perp`).
pub fn subspace_odd_wt_cap(a: usize, codim: usize, w: usize) -> u128 {
    use std::sync::OnceLock;
    static CACHE: OnceLock<Vec<u128>> = OnceLock::new();
    let table = CACHE.get_or_init(|| {
        // Indexed by ((a * 4 + c) * 25 + w) for a <= 24, c in 0..=3, w <= 24
        let mut t = vec![0u128; 25 * 4 * 25];
        for aa in 1..=24 {
            for ww in (1..=aa).step_by(2) {
                let b0 = comb_u128(aa, ww);
                let b1 = if aa >= 2 { max_wt_codim1(aa, ww).min(b0) } else { 0 };
                let b2 = if aa >= 3 && aa <= 20 { max_wt_codim2(aa, ww).min(b1) } else { b1 };
                let b3 = if aa >= 4 && aa <= 10 { max_wt_codim3(aa, ww).min(b2) } else { b2 };
                t[(aa * 4 + 0) * 25 + ww] = b0;
                t[(aa * 4 + 1) * 25 + ww] = b1;
                t[(aa * 4 + 2) * 25 + ww] = b2;
                t[(aa * 4 + 3) * 25 + ww] = b3;
            }
        }
        t
    });
    if a <= 24 && w <= a && w % 2 == 1 {
        let c = codim.min(3);
        table[(a * 4 + c) * 25 + w]
    } else {
        comb_u128(a, w)
    }
}

fn r6_eig_ok(j: usize, prod_all: u128, t_cap: u128, l_val: u128) -> bool {
    if l_val > 1000 {
        return false;
    }
    if j <= 1 {
        return true;
    }
    let jm1 = (j - 1) as u32;
    let lhs = match (1000 * (j as u128) - l_val)
        .checked_pow(jm1)
        .and_then(|p| l_val.checked_mul(p))
        .and_then(|p| p.checked_mul(prod_all))
    {
        Some(v) => v,
        None => return false,
    };
    let rhs = match 1000u128
        .checked_pow(j as u32)
        .and_then(|p| t_cap.checked_mul(p))
        .and_then(|p| (j as u128 - 1).checked_pow(jm1).and_then(|q| p.checked_mul(q)))
    {
        Some(v) => v,
        None => return false,
    };
    lhs <= rhs
}

fn r6_eig_l(j: usize, prod_all: u128, t_cap: u128) -> u128 {
    if j <= 1 {
        return 1000;
    }
    let mut lo = 0u128;
    let mut hi = 1000u128;
    for _ in 0..11 {
        if lo < hi {
            let mid = (lo + hi + 1) / 2;
            if r6_eig_ok(j, prod_all, t_cap, mid) {
                lo = mid;
            } else {
                hi = mid - 1;
            }
        }
    }
    lo
}

fn r6_count_odd_aux(
    s: &[usize],
    l_val: u128,
    rem: u128,
    b_val: u128,
    t_cap: u128,
    prod_all: u128,
    par: bool,
) -> u128 {
    if s.is_empty() {
        return if par { 1 } else { 0 };
    }
    let si = s[0] as u128;
    let rest = &s[1..];
    let mut acc = r6_count_odd_aux(rest, l_val, rem, b_val, t_cap, prod_all, par);
    let mut c = 1u128;
    loop {
        let term = l_val * si * c * c;
        if term <= rem && c * c * t_cap * si <= b_val * prod_all {
            acc += 2 * r6_count_odd_aux(
                rest,
                l_val,
                rem - term,
                b_val,
                t_cap,
                prod_all,
                par ^ (c % 2 == 1),
            );
            c += 1;
        } else {
            break;
        }
    }
    acc
}

fn r6_abel_sum(n_odd: usize, d_num: i128, d_den: i128, m_vals: &[u128]) -> i128 {
    let mut acc = 0i128;
    for (idx, w) in (3..=n_odd).step_by(2).enumerate() {
        let mw = m_vals[idx] as i128;
        let wi = w as i128;
        if w < n_odd {
            acc += mw * (3 * d_num + (3 * wi - 2) * d_den) * (1i128 << ((n_odd - w - 2) as u32));
        } else {
            acc += mw * (d_num + wi * d_den);
        }
    }
    acc
}

fn cum_k_bounds(a: usize, s: &[usize]) -> Vec<u128> {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let mut out = Vec::new();
    let mut sup_acc = 0u128;
    for w in (3..=n_odd).step_by(2) {
        let jw = count_le(s, w);
        if jw == 0 {
            out.push(0);
            continue;
        }
        let pow2 = 1u128 << (jw as u32);
        let codim = a.saturating_sub(jw);
        let c_u = pow2.min(2 * subspace_odd_wt_cap(a, codim, w));
        sup_acc += c_u;
        out.push(pow2.min(sup_acc));
    }
    out
}

pub fn check_seq_scp(n: usize, a: usize, s: &[usize], t_cap: u128) -> bool {
    let mut p = 1u128;
    for &x in s {
        p *= x as u128;
    }
    if p <= t_cap {
        return true;
    }
    let (d_num, d_den) = riesz_delta_thresh(n).expect("unsupported n");
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    if n_odd < 3 {
        return true;
    }
    let rhs = d_num * (1i128 << (n_odd as u32));
    let cu_list = cum_k_bounds(a, s);
    if r6_abel_sum(n_odd, d_num, d_den, &cu_list) <= rhs {
        return true;
    }
    if 4 * t_cap < p {
        return false;
    }
    let r = s.len();
    let mut ls = vec![0u128; r + 1];
    for j in 1..=r {
        ls[j] = r6_eig_l(j, p, t_cap);
    }
    let mut md1 = Vec::with_capacity(cu_list.len());
    for (idx, w) in (3..=n_odd).step_by(2).enumerate() {
        let jw = count_le(s, w);
        let cu = cu_list[idx];
        if jw == 0 {
            md1.push(0);
        } else {
            let l_val = ls[jw];
            if l_val == 0 {
                md1.push(cu);
            } else {
                let cnt = r6_count_odd_aux(&s[..jw], l_val, 1000 * (w as u128), w as u128, t_cap, p, false);
                md1.push(cu.min(cnt));
            }
        }
    }
    r6_abel_sum(n_odd, d_num, d_den, &md1) <= rhs
}

const DP30_SHIFT: u32 = 30;
const DP30_SCALE: i128 = 1i128 << (DP30_SHIFT - 1);

#[inline]
fn w30_a(s: usize) -> i128 {
    if s <= DP30_SHIFT as usize {
        1i128 << (DP30_SHIFT - s as u32)
    } else {
        0
    }
}

#[inline]
fn w30_b(s: usize) -> i128 {
    (s as i128) * w30_a(s)
}

#[inline]
fn lf30_passes(a: i128, b: i128, dn: i128, dd: i128) -> bool {
    a <= DP30_SCALE && a * dn + b * dd <= DP30_SCALE * dn
}

pub fn check_seq_333_dedup(seq: &[usize], dn: i128, dd: i128) -> bool {
    if seq.len() < 4 || seq[0] != 3 || seq[1] != 3 || seq[2] != 3 || seq[3] < 9 {
        return false;
    }
    let mut ta_a = 5i128 << 26;
    let mut tb_a = 7i128 << 27;
    for (idx, &sk) in seq.iter().enumerate().skip(3) {
        let cnt = 1i128 << (idx - 1);
        ta_a += cnt * w30_a(sk);
        tb_a += cnt * w30_b(sk);
        for &(we, ecap) in &[(4usize, 3i128), (6, 12), (8, 12)] {
            ta_a += ecap * cnt * w30_a(we + sk);
            tb_a += ecap * cnt * w30_b(we + sk);
        }
    }
    if !lf30_passes(ta_a, tb_a, dn, dd) {
        return false;
    }
    if seq[3] >= 11 {
        return true;
    }
    let mut ta_b = 37i128 << 23;
    let mut tb_b = 87i128 << 23;
    ta_b += w30_a(9) + 6 * w30_a(15);
    tb_b += w30_b(9) + 6 * w30_b(15);
    for (idx, &sk) in seq.iter().enumerate().skip(3) {
        let cnt = 1i128 << (idx - 1);
        ta_b += cnt * w30_a(sk) + 6 * cnt * w30_a(6 + sk);
        tb_b += cnt * w30_b(sk) + 6 * cnt * w30_b(6 + sk);
    }
    lf30_passes(ta_b, tb_b, dn, dd)
}

pub fn check_seq_335_dedup(seq: &[usize], dn: i128, dd: i128) -> bool {
    if seq.len() < 4 || seq[0] != 3 || seq[1] != 3 || seq[2] != 5 || seq[3] < 13 {
        return false;
    }
    let mut ta = 37i128 << 23;
    let mut tb = 125i128 << 23;
    for (idx, &sk) in seq.iter().enumerate().skip(3) {
        let cnt = 1i128 << (idx - 1);
        ta += cnt * (w30_a(sk) + w30_a(4 + sk));
        tb += cnt * (w30_b(sk) + w30_b(4 + sk));
    }
    lf30_passes(ta, tb, dn, dd)
}

/// Returns true if the weight profile `seq` is killed purely by `RelationRank` DP
/// or `RelationCaps` SCP/SC profile check (for `D_sat >= g_min`).
pub fn is_profile_killed(n: usize, a: usize, seq: &[usize], g_min: u64) -> bool {
    let r = seq.len();
    if a % 2 == 1 && r >= 2 && seq[r - 2] == a {
        return true;
    }
    let t_cap = (g_min as u128).saturating_sub(1);
    if check_seq_scp(n, a, seq, t_cap) {
        return true;
    }
    let (d_num, d_den) = riesz_delta_thresh(n).expect("unsupported n");
    let t_opt = if t_cap > 0 { Some(t_cap) } else { None };
    if r >= 3 && seq[0] == 3 && seq[1] == 3 && seq[2] == 3 {
        check_seq_333(a, seq, d_num, d_den) || check_seq_333_dedup(seq, d_num, d_den)
    } else if r >= 3 && seq[0] == 3 && seq[1] == 3 && seq[2] == 5 && a >= 7 {
        check_seq_335(a, seq, d_num, d_den)
            || check_seq_335_dedup(seq, d_num, d_den)
            || check_seq_gen(a, seq, d_num, d_den, t_opt)
    } else {
        check_seq_gen(a, seq, d_num, d_den, t_opt)
    }
}

pub fn check_seq_335(a_lim: usize, seq: &[usize], d_num: i128, d_den: i128) -> bool {
    let base_a = 37 * w_scaled_a(7);
    let base_b = 125 * w_scaled_a(7);
    if seq.len() == 3 {
        return lf_passes(base_a, base_b, d_num, d_den);
    }
    if seq[3] <= 11 {
        return false;
    }
    let n_odd = build_n_odd(seq, a_lim);
    let mut g_set = Vec::new();
    if a_lim >= 7 {
        for j in (4..=a_lim - 3).step_by(2) {
            let (aa, ab) = a_coeff_333(seq, a_lim, j);
            if lf_le_dlo(aa, ab, w_scaled_a(j), w_scaled_b(j), d_num, d_den) {
                g_set.push(j);
            }
        }
    }
    if !g_set.contains(&4) {
        return false;
    }
    let (a4, b4) = a_coeff_333(seq, a_lim, 4);
    if !lf_le_dlo(a4, b4, 5 * w_scaled_a(7), 13 * w_scaled_a(7), d_num, d_den) {
        return false;
    }
    let mut tbl: Vec<(usize, i128, i128)> = Vec::new();
    for s in (3..=a_lim).step_by(2) {
        let kw = count_le(seq, s);
        if kw == 0 {
            tbl.push((s, 0, 0));
        } else {
            let non_g: usize = if s >= 7 {
                (4..=s - 3)
                    .step_by(2)
                    .filter(|j| !g_set.contains(j))
                    .map(|j| get_n_odd(&n_odd, s - j))
                    .sum()
            } else {
                0
            };
            let mk = (1 + non_g).min(1usize << (kw - 1)) as i128;
            tbl.push((s, mk * w_scaled_a(s), mk * w_scaled_b(s)));
        }
    }
    let mut tot_a = base_a;
    let mut tot_b = base_b;
    for (idx, &sk) in seq.iter().enumerate().skip(3) {
        let num_new = 1i128 << (idx - 1);
        let ba = tbl
            .iter()
            .filter(|&&(s, _, _)| s >= sk)
            .map(|&(_, a, _)| a)
            .max()
            .unwrap_or(0);
        let bb = tbl
            .iter()
            .filter(|&&(s, _, _)| s >= sk)
            .map(|&(_, _, b)| b)
            .max()
            .unwrap_or(0);
        tot_a += num_new * ba;
        tot_b += num_new * bb;
    }
    lf_passes(tot_a, tot_b, d_num, d_den)
}

/// Generate all nondecreasing odd weight profiles `(w_0 <= ... <= w_{r-1})`
/// with `3 <= w_l <= a`, `prod w_l >= g_min`, `sum w_l >= a`,
/// not killed by `RelationRank` DP or `RelationCaps` SCP/SC.
pub fn surviving_profiles(n: usize, r: usize, a: usize, g_min: u64) -> Vec<Vec<usize>> {
    let odds: Vec<usize> = (3..=a.min(n)).step_by(2).collect();
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(r);
    fn dfs(
        idx: usize,
        start_i: usize,
        r: usize,
        a: usize,
        n: usize,
        g_min: u128,
        prod: u128,
        sum: usize,
        odds: &[usize],
        cur: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
    ) {
        if idx == r {
            if prod >= g_min && sum >= a && !is_profile_killed(n, a, cur, g_min as u64) {
                out.push(cur.clone());
            }
            return;
        }
        let rem = r - 1 - idx;
        for i in start_i..odds.len() {
            let w = odds[i];
            let max_rem_prod = (odds[odds.len() - 1] as u128).pow(rem as u32);
            if prod * (w as u128) * max_rem_prod < g_min {
                continue;
            }
            if sum + w + rem * odds[odds.len() - 1] < a {
                continue;
            }
            cur.push(w);
            dfs(
                idx + 1,
                i,
                r,
                a,
                n,
                g_min,
                prod * (w as u128),
                sum + w,
                odds,
                cur,
                out,
            );
            cur.pop();
        }
    }
    if !odds.is_empty() {
        dfs(0, 0, r, a, n, g_min as u128, 1, 0, &odds, &mut cur, &mut out);
    }
    out
}
