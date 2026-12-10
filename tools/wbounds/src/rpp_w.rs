//! Exact rational W-sliced Lemma R++ budget table generator & verifier (`RppWSlice` / `BudgetTablesW*`).
//!
//! Adapted with MIT attribution from David H. Silver (`github.com/silverdavi/lonely-runner`,
//! Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io::BufWriter;
use std::path::Path;
use std::thread;
use std::time::Instant;

use crate::bigint::{gcd_u128, BigUint};
use crate::json::{write_json_compact, JsonValue};
use crate::metric::{isqrt_u128, Metric};

#[derive(Clone, Copy, Eq, PartialEq, Hash, Debug)]
pub struct Q128 {
    pub num: i128,
    pub den: i128, // > 0
}

impl Ord for Q128 {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.num * other.den).cmp(&(other.num * self.den))
    }
}

impl PartialOrd for Q128 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Q128 {
    #[inline]
    pub fn new(n: i128, d: i128) -> Self {
        assert!(d != 0);
        if n == 0 {
            return Self { num: 0, den: 1 };
        }
        let (nn, dd) = if d < 0 { (-n, -d) } else { (n, d) };
        let g = gcd_u128(nn.unsigned_abs(), dd.unsigned_abs()) as i128;
        Self {
            num: nn / g,
            den: dd / g,
        }
    }

    #[inline]
    pub fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    #[inline]
    pub fn add(self, o: Self) -> Self {
        let g = gcd_u128(self.den.unsigned_abs(), o.den.unsigned_abs()) as i128;
        let sd = self.den / g;
        let od = o.den / g;
        Self::new(self.num * od + o.num * sd, sd * o.den)
    }

    #[inline]
    pub fn sub(self, o: Self) -> Self {
        self.add(Self {
            num: -o.num,
            den: o.den,
        })
    }

    #[inline]
    pub fn mul(self, o: Self) -> Self {
        let g1 = gcd_u128(self.num.unsigned_abs(), o.den.unsigned_abs()) as i128;
        let g2 = gcd_u128(o.num.unsigned_abs(), self.den.unsigned_abs()) as i128;
        Self {
            num: (self.num / g1) * (o.num / g2),
            den: (self.den / g2) * (o.den / g1),
        }
    }

    #[allow(dead_code)]
    #[inline]
    pub fn div(self, o: Self) -> Self {
        assert!(o.num != 0);
        let (on, od) = if o.num < 0 {
            (-o.den, -o.num)
        } else {
            (o.den, o.num)
        };
        self.mul(Self { num: on, den: od })
    }

    #[allow(dead_code)]
    #[inline]
    pub fn le(self, o: Self) -> bool {
        self.num * o.den <= o.num * self.den
    }

    #[inline]
    pub fn gt(self, o: Self) -> bool {
        self.num * o.den > o.num * self.den
    }

    #[allow(dead_code)]
    #[inline]
    pub fn min(self, o: Self) -> Self {
        if self.le(o) { self } else { o }
    }
}

pub const BASE_W_GRID: &[(i128, i128)] = &[
    (5, 8),
    (3, 4),
    (7, 8),
    (1, 1),
    (9, 8),
    (5, 4),
    (11, 8),
    (3, 2),
    (13, 8),
    (7, 4),
    (15, 8),
    (2, 1),
    (17, 8),
    (9, 4),
    (19, 8),
    (5, 2),
    (21, 8),
    (11, 4),
    (23, 8),
    (3, 1),
    (13, 4),
    (7, 2),
    (15, 4),
    (4, 1),
    (9, 2),
    (5, 1),
    (11, 2),
    (6, 1),
    (7, 1),
    (9, 1),
];

pub fn w_grid_for_n(n: usize) -> Vec<Q128> {
    let cap = Q128::new(n as i128, 2);
    if n >= 17 {
        let mut g: Vec<Q128> = BASE_W_GRID.iter().map(|&(a, b)| Q128::new(a, b)).collect();
        if n == 19 {
            g.push(Q128::new(19, 2));
        } else if n == 20 {
            g.push(Q128::new(19, 2));
            g.push(Q128::new(10, 1));
        }
        // Refine [2.625, 4.125] to 1/16 step around the Stage-2 bottleneck slices.
        for num in 43..=66i128 {
            let q = Q128::new(num, 16);
            if q <= cap {
                g.push(q);
            }
        }
        g.sort();
        g.dedup();
        g
    } else {
        let mut g: Vec<Q128> = BASE_W_GRID
            .iter()
            .map(|&(a, b)| Q128::new(a, b))
            .filter(|q| *q <= cap)
            .collect();
        if g.last().copied() != Some(cap) {
            g.push(cap);
        }
        g
    }
}

pub fn w_grid_for_n_with(n: usize, fine_w: bool) -> Vec<Q128> {
    let mut grid = w_grid_for_n(n);
    if fine_w {
        let cap = Q128::new(n as i128, 2);
        let (lo16, hi16) = if n >= 15 { (24i128, 88i128) } else { (16i128, 72i128) };
        for num in lo16..=hi16 {
            let q = Q128::new(num, 16);
            if q <= cap {
                grid.push(q);
            }
        }
        grid.sort();
        grid.dedup();
    }
    grid
}

#[inline]
pub fn den_q_with(n: usize, j: usize, a: usize, shift_den: usize) -> Q128 {
    Q128::new(((n + 1 - j) * shift_den) as i128 - a as i128, shift_den as i128)
}

#[inline]
pub fn rq_with(n: usize, j: usize, a: usize, shift_den: usize) -> Q128 {
    let d = den_q_with(n, j, a, shift_den);
    Q128::new(d.den, d.num).sub(Q128::new(1, (n + 1) as i128))
}

#[allow(dead_code)]
#[inline]
pub fn speed_weight_q(t: Q128) -> Q128 {
    Q128::from_int(1).add(t.mul(Q128::from_int(2))).sub(t.mul(t))
}

#[allow(dead_code)]
#[inline]
pub fn rpp_gw_q(n: usize, k: usize, w_hi: Q128, t: Q128) -> Q128 {
    if w_hi.num <= 0 {
        return Q128::from_int(0);
    }
    let wf = Q128::from_int(k as i128).mul(t.mul(t)).div(speed_weight_q(t));
    let tail = Q128::new((n - k) as i128, 2);
    let denom = w_hi.min(wf.add(tail));
    wf.div(denom)
}

#[allow(dead_code)]
#[inline]
pub fn phi_cell_w_q(n: usize, j: usize, k: usize, rho: usize, m_grid: usize, w_hi: Q128, m: usize) -> Q128 {
    let a = Q128::new(m as i128, m_grid as i128);
    let b = Q128::new((m + 1) as i128, m_grid as i128);
    let qa = speed_weight_q(a);
    let ka2 = Q128::from_int(k as i128).mul(a).mul(a);
    if ka2.gt(w_hi.mul(qa)) {
        return Q128::from_int(0);
    }
    let gw = rpp_gw_q(n, k, w_hi, a);
    let term = Q128::from_int(rho as i128).sub(gw).min(Q128::from_int(j as i128));
    Q128::from_int(k as i128).mul(speed_weight_q(b)).mul(term)
}

#[allow(dead_code)]
pub fn phi_up_w_q(n: usize, j: usize, k: usize, rho: usize, m_grid: usize, w_hi: Q128) -> Q128 {
    if n <= k {
        return Q128::from_int((2 * k * rho.min(j)) as i128);
    }
    let mut best = Q128::from_int(0);
    for m in 0..m_grid {
        let val = phi_cell_w_q(n, j, k, rho, m_grid, w_hi, m);
        if val.gt(best) {
            best = val;
        }
    }
    best
}

#[allow(dead_code)]
#[inline]
pub fn rpp_rad_w_q(n: usize, j: usize, k: usize, rho: usize, m_grid: usize, w_hi: Q128) -> Q128 {
    let cap = Q128::from_int((2 * k * rho.min(j)) as i128);
    cap.min(phi_up_w_q(n, j, k, rho, m_grid, w_hi))
}

#[inline]
fn frac_gt_u128(n1: u128, d1: u128, n2: u128, d2: u128) -> bool {
    if let (Some(lhs), Some(rhs)) = (n1.checked_mul(d2), n2.checked_mul(d1)) {
        lhs > rhs
    } else {
        let lhs = BigUint::from_u128(n1).mul(&BigUint::from_u128(d2));
        let rhs = BigUint::from_u128(n2).mul(&BigUint::from_u128(d1));
        lhs.cmp_val(&rhs) == std::cmp::Ordering::Greater
    }
}

#[inline]
fn reduce_u128(n: u128, d: u128) -> (u128, u128) {
    if n == 0 {
        return (0, 1);
    }
    let g = gcd_u128(n, d);
    (n / g, d / g)
}

#[derive(Clone, Copy)]
struct CellPre {
    qb: u128,
    gw_num: u128,
    gw_den: u128,
    qb_f: f64,
    gw_f: f64,
}

/// Fast, overflow-safe exact rational precomputation of `rppRadWQ(n, j, k, rho; M, w_hi)`
/// returning reduced `(num, den)` pairs in `(u128, u128)`.
pub fn precompute_rpp_rad_w_exact(
    n: usize,
    m_grid: usize,
    w_hi: Q128,
) -> HashMap<(usize, usize, usize), (u128, u128)> {
    let mut cache = HashMap::new();
    if n < 3 || m_grid == 0 || w_hi.num <= 0 {
        return cache;
    }
    let wp = w_hi.num as u128;
    let wq = w_hi.den as u128;
    let m_u = m_grid as u128;
    let m2 = m_u * m_u;

    // Precompute per-k feasible grid cells once (independent of j and rho).
    // For k == n, rad = 2 * k * min(rho, j).
    let mut phi_by_k_rho: Vec<Vec<(u128, u128)>> = vec![vec![(0, 1); n + 1]; n];
    let mut last_qb_by_k: Vec<u128> = vec![0; n];

    for k in 1..n {
        let k_u = k as u128;
        let nk_u = (n - k) as u128;
        let mut pre: Vec<CellPre> = Vec::with_capacity(m_grid);
        for m in 0..m_grid {
            let mu = m as u128;
            let qa = m2 + 2 * mu * m_u - mu * mu;
            let km2 = k_u * mu * mu;
            // k * (m/M)^2 > (wp/wq) * (qa/M^2) <=> k * m^2 * wq > wp * qa
            // Strictly increasing in m, so all larger m are also infeasible.
            if km2 * wq > wp * qa {
                break;
            }
            let m1 = mu + 1;
            let qb = m2 + 2 * m1 * m_u - m1 * m1;
            let tail_num = 2 * km2 + nk_u * qa;
            let (gw_num, gw_den) = if 2 * wp * qa <= wq * tail_num {
                (km2 * wq, wp * qa)
            } else {
                (2 * km2, tail_num)
            };
            pre.push(CellPre {
                qb,
                gw_num,
                gw_den,
                qb_f: qb as f64,
                gw_f: (gw_num as f64) / (gw_den as f64),
            });
        }
        if pre.is_empty() {
            continue;
        }
        last_qb_by_k[k] = pre.last().unwrap().qb;
        for rho in 2..n {
            let rho_u = rho as u128;
            let rho_f = rho as f64;
            let mut max_f = 0.0f64;
            for c in &pre {
                let v = c.qb_f * (rho_f - c.gw_f);
                if v > max_f {
                    max_f = v;
                }
            }
            let thresh = max_f * (1.0 - 1e-9);
            let mut best_n = 0u128;
            let mut best_d = 1u128;
            for c in &pre {
                let v = c.qb_f * (rho_f - c.gw_f);
                if v >= thresh {
                    let cn = k_u * c.qb * (rho_u * c.gw_den - c.gw_num);
                    let cd = m2 * c.gw_den;
                    if frac_gt_u128(cn, cd, best_n, best_d) {
                        best_n = cn;
                        best_d = cd;
                    }
                }
            }
            phi_by_k_rho[k][rho] = reduce_u128(best_n, best_d);
        }
    }

    for j in 1..(n - 1) {
        let j_u = j as u128;
        for rho in 2..=(j + 1) {
            let cap_factor = 2 * (rho.min(j) as u128);
            for k in 1..=n {
                if !(k + j + 2 <= n + rho || k + j >= n) {
                    continue;
                }
                let cap_n = (k as u128) * cap_factor;
                let rad = if k == n {
                    (cap_n, 1)
                } else if rho == j + 1 {
                    // For all feasible m, gw <= 1 so min(j + 1 - gw, j) = j,
                    // and qb is strictly increasing in m.
                    let (pn, pd) = reduce_u128((k as u128) * last_qb_by_k[k] * j_u, m2);
                    if frac_gt_u128(pn, pd, cap_n, 1) {
                        (cap_n, 1)
                    } else {
                        (pn, pd)
                    }
                } else {
                    // rho <= j, so rho - gw <= j for all feasible m.
                    let (pn, pd) = phi_by_k_rho[k][rho];
                    if frac_gt_u128(pn, pd, cap_n, 1) {
                        (cap_n, 1)
                    } else {
                        (pn, pd)
                    }
                };
                cache.insert((j, k, rho), rad);
            }
        }
    }
    cache
}

#[allow(dead_code)]
pub fn precompute_rpp_rad_w(n: usize, m_grid: usize, w_hi: Q128) -> HashMap<(usize, usize, usize), Q128> {
    precompute_rpp_rad_w_exact(n, m_grid, w_hi)
        .into_iter()
        .map(|(k, (num, den))| (k, Q128 { num: num as i128, den: den as i128 }))
        .collect()
}

pub fn rpp_all_ok_w_exact(
    rho_min: usize,
    n: usize,
    j: usize,
    s: usize,
    a: usize,
    m_grid: usize,
    w_hi: Q128,
    shift_den: usize,
    rad_cache: &HashMap<(usize, usize, usize), (u128, u128)>,
) -> bool {
    let n1 = (n + 1) as u128;
    let q_u = shift_den as u128;
    let r_num = q_u * (j as u128) + (a as u128);
    if m_grid == 0 || r_num + 2 * q_u >= q_u * n1 {
        return false;
    }
    let d_num = q_u * n1 - r_num;
    let four_r2 = 4u128 * r_num * r_num;
    let d2 = d_num * d_num;
    let _ = w_hi;

    let check_kr = |k: usize, rho: usize| -> bool {
        let rho_n1 = (rho as u128) * n1;
        let two_k = 2u128 * (k as u128);
        if two_k > rho_n1 {
            return false;
        }
        let diff = rho_n1 - two_k;
        let &(rad_n, rad_d) = rad_cache
            .get(&(j, k, rho))
            .unwrap_or_else(|| panic!("missing rad_cache ({}, {}, {})", j, k, rho));
        // 4 * r_num^2 * rad_n <= diff^2 * d_num^2 * rad_d
        let rhs_base = diff * diff * d2;
        !frac_gt_u128(four_r2, rhs_base, rad_d, rad_n)
    };

    for rho in rho_min..=(j - s + 1) {
        let k_hi = (n + rho).saturating_sub(j + 2);
        for k in 1..=k_hi {
            if !check_kr(k, rho) {
                return false;
            }
        }
    }
    let rho_e = j - s + 1;
    let k_e = n - s;
    if !check_kr(k_e, rho_e) {
        return false;
    }
    if s >= 1 {
        // 8 * r_num^2 <= (n - 1)^2 * d_num^2
        let nm1 = (n - 1) as u128;
        if 8u128 * r_num * r_num > nm1 * nm1 * d2 {
            return false;
        }
    }
    true
}

#[allow(dead_code)]
pub fn rpp_all_ok_w_with(
    rho_min: usize,
    n: usize,
    j: usize,
    s: usize,
    a: usize,
    m_grid: usize,
    w_hi: Q128,
    shift_den: usize,
    rad_cache: Option<&HashMap<(usize, usize, usize), Q128>>,
) -> bool {
    if m_grid == 0 || !den_q_with(n, j, a, shift_den).gt(Q128::from_int(2)) {
        return false;
    }
    let g = Q128::new(1, (n + 1) as i128);
    let r = rq_with(n, j, a, shift_den);
    let r2_4 = Q128::from_int(4).mul(r).mul(r);

    let get_rad = |k: usize, rho: usize| -> Q128 {
        if let Some(c) = rad_cache {
            if let Some(&v) = c.get(&(j, k, rho)) {
                return v;
            }
        }
        rpp_rad_w_q(n, j, k, rho, m_grid, w_hi)
    };

    for rho in rho_min..=(j - s + 1) {
        let k_hi = (n + rho).saturating_sub(j + 2);
        for k in 1..=k_hi {
            let lhs_k = Q128::from_int((2 * k) as i128).mul(g);
            if lhs_k.gt(Q128::from_int(rho as i128)) {
                return false;
            }
            let diff = Q128::from_int(rho as i128).sub(lhs_k);
            if r2_4.mul(get_rad(k, rho)).gt(diff.mul(diff)) {
                return false;
            }
        }
    }
    let rho_e = j - s + 1;
    let k_e = n - s;
    let lhs_ke = Q128::from_int((2 * k_e) as i128).mul(g);
    if lhs_ke.gt(Q128::from_int(rho_e as i128)) {
        return false;
    }
    let diff_e = Q128::from_int(rho_e as i128).sub(lhs_ke);
    if r2_4.mul(get_rad(k_e, rho_e)).gt(diff_e.mul(diff_e)) {
        return false;
    }
    if s >= 1 {
        let rhs_s = Q128::new(1, 2).sub(g);
        if Q128::from_int(2).mul(r).mul(r).gt(rhs_s.mul(rhs_s)) {
            return false;
        }
    }
    true
}

pub type RppRow = (usize, usize, usize, usize);

pub fn compute_slice_with(
    n: usize,
    rho_min: usize,
    m_grid: usize,
    w_hi: Q128,
    shift_den: usize,
) -> Vec<RppRow> {
    let rad_cache = precompute_rpp_rad_w_exact(n, m_grid, w_hi);
    let mut passing = Vec::new();
    for j in 1..(n - 1) {
        let a_max = shift_den * (n - j) - (shift_den + 1);
        let mut prev_best = a_max;
        for s in 0..j {
            let hi = a_max.min(prev_best);
            let mut best: Option<usize> = None;
            if rpp_all_ok_w_exact(rho_min, n, j, s, hi, m_grid, w_hi, shift_den, &rad_cache) {
                let mut b = hi;
                while b < a_max
                    && rpp_all_ok_w_exact(
                        rho_min,
                        n,
                        j,
                        s,
                        b + 1,
                        m_grid,
                        w_hi,
                        shift_den,
                        &rad_cache,
                    )
                {
                    b += 1;
                }
                best = Some(b);
            } else if hi > 0 {
                let mut lo: usize = 0;
                let mut r: usize = hi - 1;
                while lo <= r {
                    let mid = (lo + r) / 2;
                    if rpp_all_ok_w_exact(
                        rho_min,
                        n,
                        j,
                        s,
                        mid,
                        m_grid,
                        w_hi,
                        shift_den,
                        &rad_cache,
                    ) {
                        best = Some(mid);
                        lo = mid + 1;
                    } else if mid == 0 {
                        break;
                    } else {
                        r = mid - 1;
                    }
                }
            }
            if let Some(b) = best {
                passing.push((n, j, s, b));
                prev_best = b;
            } else {
                break;
            }
        }
    }
    passing
}

pub fn compute_slices_parallel_with(
    ns: &[usize],
    rho_min: usize,
    m_grid: usize,
    shift_den: usize,
    fine_w: bool,
    workers: usize,
) -> Vec<(usize, Q128, Vec<RppRow>)> {
    let mut tasks = Vec::new();
    for &n in ns {
        for w_hi in w_grid_for_n_with(n, fine_w) {
            tasks.push((n, w_hi));
        }
    }
    let w = workers.max(1).min(tasks.len().max(1));
    let mut results: Vec<Option<(usize, Q128, Vec<RppRow>)>> = vec![None; tasks.len()];
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let results_mutex = std::sync::Mutex::new(&mut results);
    thread::scope(|s| {
        for _ in 0..w {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= tasks.len() {
                    break;
                }
                let (n, w_hi) = tasks[idx];
                let rows = compute_slice_with(n, rho_min, m_grid, w_hi, shift_den);
                let mut guard = results_mutex.lock().unwrap();
                guard[idx] = Some((n, w_hi, rows));
            });
        }
    });
    results.into_iter().map(|x| x.unwrap()).collect()
}

fn parse_lean_rpp_tables(lean_text: &str) -> BTreeMap<(usize, i128, i128), Vec<RppRow>> {
    let mut out = BTreeMap::new();
    let mut lines = lean_text.lines().peekable();
    while let Some(line) = lines.next() {
        let trim = line.trim();
        if let Some(rest) = trim.strip_prefix("def tableRppW_") {
            let hdr: Vec<&str> = rest.split_whitespace().next().unwrap().split('_').collect();
            let n: usize = hdr[0].parse().unwrap();
            let wp: i128 = hdr[1].parse().unwrap();
            let wq: i128 = hdr[2].parse().unwrap();
            let mut body = String::new();
            for l2 in lines.by_ref() {
                body.push_str(l2);
                if l2.contains(']') {
                    break;
                }
            }
            let mut rows = Vec::new();
            let mut cur = body.as_str();
            while let Some(p0) = cur.find('(') {
                let p1 = cur[p0 + 1..].find(')').unwrap() + p0 + 1;
                let parts: Vec<usize> = cur[p0 + 1..p1]
                    .split(',')
                    .map(|s| s.trim().parse().unwrap())
                    .collect();
                rows.push((parts[0], parts[1], parts[2], parts[3]));
                cur = &cur[p1 + 1..];
            }
            out.insert((n, wp, wq), rows);
        }
    }
    out
}

fn format_tuples(rows: &[RppRow], indent: &str) -> String {
    let items: Vec<String> = rows
        .iter()
        .map(|&(n, j, s, a)| format!("({}, {}, {}, {})", n, j, s, a))
        .collect();
    let mut lines = Vec::new();
    let mut cur = format!("{}[", indent);
    for (idx, item) in items.iter().enumerate() {
        let sep = if idx > 0 { ", " } else { "" };
        if cur.len() + sep.len() + item.len() > 98 {
            lines.push(format!("{},", cur));
            cur = format!("{} {}", indent, item);
        } else {
            cur.push_str(sep);
            cur.push_str(item);
        }
    }
    cur.push(']');
    lines.push(cur);
    lines.join("\n")
}

fn rat_lit(q: Q128) -> String {
    if q.den == 1 {
        format!("({} : ℚ)", q.num)
    } else {
        format!("({} : ℚ) / {}", q.num, q.den)
    }
}

pub fn emit_budget_tables_w_lean(
    slices: &[(usize, Q128, Vec<RppRow>)],
    m_grid: usize,
    rho_min: usize,
    shift_den: usize,
    module_name: &str,
    ns_desc: &str,
) -> String {
    let use_q = shift_den != 8;
    let pred_head = if use_q {
        format!("RppAllOKWQ {} {}", shift_den, rho_min)
    } else {
        format!("RppAllOKW {}", rho_min)
    };
    let use_dyadic = use_q && m_grid >= 512;
    let fast_checker = if use_dyadic {
        "rppPassTableFastWQD"
    } else if use_q {
        "rppPassTableFastWQ"
    } else {
        "rppPassTableFastW"
    };
    let mut out = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import LonelyRunner.Sieve.RppWSlice".to_string());
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    out.push(format!(
        "# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`{}`, `Q = {}`, `ρmin = {}`, `M = {}`)",
        ns_desc, shift_den, rho_min, m_grid
    ));
    out.push(String::new());
    out.push("Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`".to_string());
    out.push("(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated".to_string());
    out.push("deterministically by `tools/wbounds` (`lr-wbounds rpp-w`).".to_string());
    out.push(String::new());
    out.push(format!(
        "Certifies maximal `{} n j s a {} W_hi` shifts across `{}` and the",
        pred_head, m_grid, ns_desc
    ));
    out.push(format!(
        "adaptive rational `W_hi` grid covering `(1/2, n/2]` via `{}` and `decide +kernel`.",
        fast_checker
    ));
    out.push(String::new());
    out.push("All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,".to_string());
    out.push("zero `sorry`, and zero `native_decide`.".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push(format!("namespace {}", module_name));
    out.push(String::new());
    out.push("open LonelyRunner.RppWSlice".to_string());
    out.push(String::new());

    let mut by_n: BTreeMap<usize, Vec<(Q128, Vec<RppRow>)>> = BTreeMap::new();
    for (n, w_hi, rows) in slices {
        by_n.entry(*n).or_default().push((*w_hi, rows.clone()));
    }

    let mut slice_names: Vec<(usize, Q128, String, String)> = Vec::new();
    for (&n, n_slices) in &by_n {
        let mut max_w_for_row: BTreeMap<RppRow, Q128> = BTreeMap::new();
        for (w_hi, rows) in n_slices {
            for &row in rows {
                max_w_for_row
                    .entry(row)
                    .and_modify(|cur| {
                        if *w_hi > *cur {
                            *cur = *w_hi;
                        }
                    })
                    .or_insert(*w_hi);
            }
        }
        let mut by_wmax: BTreeMap<Q128, Vec<RppRow>> = BTreeMap::new();
        for (row, wmax) in max_w_for_row {
            by_wmax.entry(wmax).or_default().push(row);
        }

        out.push(format!("/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = {}`) -/", n));
        out.push(String::new());

        let mut cert_chunks: Vec<(Q128, String, String)> = Vec::new();
        for (wmax, mut wrows) in by_wmax {
            wrows.sort();
            let wp = wmax.num;
            let wq = wmax.den;
            let mut by_j: BTreeMap<usize, Vec<RppRow>> = BTreeMap::new();
            for row in wrows {
                by_j.entry(row.1).or_default().push(row);
            }
            let mut chunks: Vec<Vec<RppRow>> = Vec::new();
            let mut cur_chunk: Vec<RppRow> = Vec::new();
            let mut cur_j_cnt = 0usize;
            let max_j_per_chunk = if m_grid >= 256 { 1usize } else { 2usize };
            let max_rows_per_chunk = if m_grid >= 256 { 12usize } else { usize::MAX };
            for (_j, jrows) in by_j {
                for sub in jrows.chunks(max_rows_per_chunk) {
                    if (cur_j_cnt >= max_j_per_chunk || cur_chunk.len() + sub.len() > max_rows_per_chunk)
                        && !cur_chunk.is_empty()
                    {
                        chunks.push(cur_chunk);
                        cur_chunk = Vec::new();
                        cur_j_cnt = 0;
                    }
                    cur_chunk.extend_from_slice(sub);
                    cur_j_cnt += 1;
                }
            }
            if !cur_chunk.is_empty() {
                chunks.push(cur_chunk);
            }
            for (cidx, chunk) in chunks.iter().enumerate() {
                let cname = format!("certRowsW_{}_{}_{}_c{}", n, wp, wq, cidx);
                let cthm = format!("{}_pass", cname);
                cert_chunks.push((wmax, cname.clone(), cthm.clone()));
                out.push(format!("def {} : List (ℕ × ℕ × ℕ × ℕ) :=", cname));
                out.push(format_tuples(chunk, "  "));
                out.push(String::new());
                out.push("set_option maxRecDepth 400000 in".to_string());
                out.push("set_option maxHeartbeats 1600000 in".to_string());
                out.push(format!("theorem {} :", cthm));
                out.push(format!(
                    "    ∀ e ∈ {}, {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) := by",
                    cname, pred_head, m_grid, rat_lit(wmax)
                ));
                if use_dyadic {
                    out.push(format!(
                        "  have h := rppPassTableFastWQD_sound {} {} {} {} {} (by norm_num) (by norm_num) (by norm_num) (by norm_num) {} (by decide +kernel)",
                        shift_den, rho_min, m_grid, wp, wq, cname
                    ));
                } else if use_q {
                    out.push(format!(
                        "  have h := rppPassTableFastWQ_sound {} {} {} {} {} (by norm_num) (by norm_num) (by norm_num) (by norm_num) {} (by decide +kernel)",
                        shift_den, rho_min, m_grid, wp, wq, cname
                    ));
                } else {
                    out.push(format!(
                        "  have h := rppPassTableFastW_sound {} {} {} {} (by norm_num) (by norm_num) (by norm_num) {} (by decide +kernel)",
                        rho_min, m_grid, wp, wq, cname
                    ));
                }
                out.push(format!(
                    "  rwa [show ((({} : ℕ) : ℚ) / (({} : ℕ) : ℚ)) = ({}) by norm_num] at h",
                    wp, wq, rat_lit(wmax)
                ));
                out.push(String::new());
            }
        }

        let cert_list_name = format!("certTableW_{}", n);
        let cert_thm_name = format!("{}_pass", cert_list_name);
        if cert_chunks.len() <= 80 {
            out.push(format!(
                "def {} : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [",
                cert_list_name
            ));
            for (idx, (wmax, cname, _)) in cert_chunks.iter().enumerate() {
                let comma = if idx + 1 < cert_chunks.len() { "," } else { "" };
                out.push(format!("  ({}, {}){}", rat_lit(*wmax), cname, comma));
            }
            out.push("]".to_string());
            out.push(String::new());
            out.push("set_option maxRecDepth 400000 in".to_string());
            out.push("set_option maxHeartbeats 1600000 in".to_string());
            out.push(format!("theorem {} :", cert_thm_name));
            out.push(format!(
                "    ∀ p ∈ {}, ∀ e ∈ p.2, {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} p.1 := by",
                cert_list_name, pred_head, m_grid
            ));
            out.push("  intro p hp e he".to_string());
            out.push(format!(
                "  simp only [{}, List.mem_cons, List.not_mem_nil, or_false] at hp",
                cert_list_name
            ));
            let rfls = vec!["rfl"; cert_chunks.len()].join(" | ");
            out.push(format!("  rcases hp with {}", rfls));
            for (_, _, cthm) in &cert_chunks {
                out.push(format!("  · exact {} e he", cthm));
            }
            out.push(String::new());
        } else {
            let mut grp_names = Vec::new();
            let mut grp_thms = Vec::new();
            for (gidx, grp) in cert_chunks.chunks(32).enumerate() {
                let gname = format!("{}_g{}", cert_list_name, gidx);
                let gthm = format!("{}_pass", gname);
                out.push(format!(
                    "def {} : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [",
                    gname
                ));
                for (idx, (wmax, cname, _)) in grp.iter().enumerate() {
                    let comma = if idx + 1 < grp.len() { "," } else { "" };
                    out.push(format!("  ({}, {}){}", rat_lit(*wmax), cname, comma));
                }
                out.push("]".to_string());
                out.push(String::new());
                out.push(format!("theorem {} :", gthm));
                out.push(format!(
                    "    ∀ p ∈ {}, ∀ e ∈ p.2, {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} p.1 := by",
                    gname, pred_head, m_grid
                ));
                out.push("  intro p hp e he".to_string());
                out.push(format!(
                    "  simp only [{}, List.mem_cons, List.not_mem_nil, or_false] at hp",
                    gname
                ));
                let rfls = vec!["rfl"; grp.len()].join(" | ");
                out.push(format!("  rcases hp with {}", rfls));
                for (_, _, cthm) in grp {
                    out.push(format!("  · exact {} e he", cthm));
                }
                out.push(String::new());
                grp_names.push(gname);
                grp_thms.push(gthm);
            }
            out.push(format!(
                "def {} : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) :=",
                cert_list_name
            ));
            let mut rhs = grp_names.last().unwrap().clone();
            for gname in grp_names[..grp_names.len() - 1].iter().rev() {
                rhs = format!("{} ++ ({})", gname, rhs);
            }
            out.push(format!("  {}", rhs));
            out.push(String::new());
            out.push(format!("theorem {} :", cert_thm_name));
            out.push(format!(
                "    ∀ p ∈ {}, ∀ e ∈ p.2, {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} p.1 := by",
                cert_list_name, pred_head, m_grid
            ));
            out.push("  intro p hp e he".to_string());
            out.push(format!("  unfold {} at hp", cert_list_name));
            for (gidx, gthm) in grp_thms.iter().enumerate() {
                if gidx + 1 < grp_thms.len() {
                    out.push("  rcases List.mem_append.mp hp with hp_g | hp".to_string());
                    out.push(format!("  · exact {} p hp_g e he", gthm));
                } else {
                    out.push(format!("  exact {} p hp e he", gthm));
                }
            }
            out.push(String::new());
        }

        out.push(format!("/-! ## Per-Slice Tables (`n = {}`) -/", n));
        out.push(String::new());
        let slice_sound_fn = if use_q {
            "checkSliceFromCert_soundQ"
        } else {
            "checkSliceFromCert_sound"
        };
        for (w_hi, rows) in n_slices {
            let wp = w_hi.num;
            let wq = w_hi.den;
            let tbl_name = format!("tableRppW_{}_{}_{}", n, wp, wq);
            let thm_name = format!("{}_pass", tbl_name);
            slice_names.push((n, *w_hi, tbl_name.clone(), thm_name.clone()));
            out.push(format!(
                "/-- Maximal `{}` shifts `(n, j, s, {}σ_max)` for `n = {}`, `W_hi = {}/{}`, `M = {}`. -/",
                pred_head, shift_den, n, wp, wq, m_grid
            ));
            out.push(format!("def {} : List (ℕ × ℕ × ℕ × ℕ) :=", tbl_name));
            out.push(format_tuples(rows, "  "));
            out.push(String::new());
            out.push(format!("theorem {} :", thm_name));
            out.push(format!(
                "    ∀ e ∈ {}, {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) := by",
                tbl_name, pred_head, m_grid, rat_lit(*w_hi)
            ));
            out.push(format!(
                "  refine {} (by norm_num) {} ?_",
                slice_sound_fn, cert_thm_name
            ));
            out.push("  decide +kernel".to_string());
            out.push(String::new());
        }
    }

    out.push(format!(
        "/-- Master list of all verified `(n, W_hi, rows)` slices (`{}`, `M = {}`). -/",
        ns_desc, m_grid
    ));
    out.push("def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [".to_string());
    for (idx, (n, w_hi, tbl_name, _)) in slice_names.iter().enumerate() {
        let comma = if idx + 1 < slice_names.len() { "," } else { "" };
        out.push(format!("  ({}, {}, {}){}", n, rat_lit(*w_hi), tbl_name, comma));
    }
    out.push("]".to_string());
    out.push(String::new());

    let table_thm = if use_q { "rppAllOKWQ_table_sound" } else { "rppAllOKW_table_sound" };
    let lookup_thm = if use_q { "rppAllOKWQ_of_lookup" } else { "rppAllOKW_of_lookup" };
    let lookup_s0_thm = if use_q { "rppAllOKWQ_s0_of_lookup" } else { "rppAllOKW_s0_of_lookup" };

    out.push(format!("/-- Global soundness of `rppWSliceTables`: every certified row satisfies `{}`. -/", pred_head));
    out.push(format!("theorem {} :", table_thm));
    out.push("    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,".to_string());
    out.push(format!(
        "      {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} entry.2.1 := by",
        pred_head, m_grid
    ));
    out.push("  intro entry hentry e he".to_string());
    if slice_names.len() <= 130 {
        out.push("  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry".to_string());
        let rfls = vec!["rfl"; slice_names.len()].join(" | ");
        out.push(format!("  rcases hentry with {}", rfls));
        for (_, _, _, thm_name) in &slice_names {
            out.push(format!("  · exact {} e he", thm_name));
        }
    } else {
        out.push("  unfold rppWSliceTables at hentry".to_string());
        for (_, _, _, thm_name) in &slice_names {
            out.push("  rcases List.mem_cons.mp hentry with rfl | hentry".to_string());
            out.push(format!("  · exact {} e he", thm_name));
        }
        out.push("  cases hentry".to_string());
    }
    out.push(String::new());

    out.push("/-- Lookup maximal shift `a` for `(n, j, s, W_hi)` in `rppWSliceTables`. -/".to_string());
    out.push("def lookupRppWShift (n j s : ℕ) (W_hi : ℚ) : Option ℕ :=".to_string());
    out.push("  match rppWSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_hi) with".to_string());
    out.push("  | none => none".to_string());
    out.push("  | some entry =>".to_string());
    out.push("    match entry.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with".to_string());
    out.push("    | none => none".to_string());
    out.push("    | some e => some e.2.2.2".to_string());
    out.push(String::new());

    out.push(format!(
        "/-- Soundness of `lookupRppWShift`: any `some a` yields `{} n j s a {} W_hi`. -/",
        pred_head, m_grid
    ));
    out.push(format!("theorem {} {{n j s a : ℕ}} {{W_hi : ℚ}}", lookup_thm));
    out.push("    (h : lookupRppWShift n j s W_hi = some a) :".to_string());
    out.push(format!("    {} n j s a {} W_hi := by", pred_head, m_grid));
    out.push("  unfold lookupRppWShift at h".to_string());
    out.push("  cases hfind1 : rppWSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_hi) with".to_string());
    out.push("  | none => rw [hfind1] at h; dsimp only at h; cases h".to_string());
    out.push("  | some entry =>".to_string());
    out.push("    rw [hfind1] at h".to_string());
    out.push("    dsimp only at h".to_string());
    out.push("    have hentry_mem : entry ∈ rppWSliceTables := List.mem_of_find?_eq_some hfind1".to_string());
    out.push("    have hentry_pred := List.find?_some hfind1".to_string());
    out.push("    simp only [Bool.and_eq_true, beq_iff_eq] at hentry_pred".to_string());
    out.push("    cases hfind2 : entry.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with".to_string());
    out.push("    | none => rw [hfind2] at h; dsimp only at h; cases h".to_string());
    out.push("    | some e =>".to_string());
    out.push("      rw [hfind2] at h".to_string());
    out.push("      dsimp only at h".to_string());
    out.push("      simp only [Option.some.injEq] at h".to_string());
    out.push("      have he_mem : e ∈ entry.2.2 := List.mem_of_find?_eq_some hfind2".to_string());
    out.push("      have he_pred := List.find?_some hfind2".to_string());
    out.push("      simp only [Bool.and_eq_true, beq_iff_eq] at he_pred".to_string());
    out.push(format!("      have hok := {} entry hentry_mem e he_mem", table_thm));
    out.push("      rw [← hentry_pred.2, ← he_pred.1.1, ← he_pred.1.2, ← he_pred.2, ← h]".to_string());
    out.push("      exact hok".to_string());
    out.push(String::new());

    out.push(format!("/-- Specialization of `{}` at `s = 0`. -/", lookup_thm));
    out.push(format!("theorem {} {{n j a : ℕ}} {{W_hi : ℚ}}", lookup_s0_thm));
    out.push("    (h : lookupRppWShift n j 0 W_hi = some a) :".to_string());
    out.push(format!("    {} n j 0 a {} W_hi :=", pred_head, m_grid));
    out.push(format!("  {} h", lookup_thm));
    out.push(String::new());
    out.push(format!("end {}", module_name));
    out.push(String::new());
    out.join("\n")
}

fn load_slices_from_json(path: &str, filter_ns: &[usize]) -> (usize, usize, usize, Vec<(usize, Q128, Vec<RppRow>)>) {
    let txt = fs::read_to_string(Path::new(path)).unwrap();
    let root = crate::json::parse_json(&txt).unwrap();
    let shift_den = root.get_req("shift_den").as_usize().unwrap();
    let m_grid = root.get_req("m_grid").as_usize().unwrap();
    let rho_min = root.get_req("rho_min").as_usize().unwrap();
    let n_filter: Option<BTreeSet<usize>> = if filter_ns.is_empty() {
        None
    } else {
        Some(filter_ns.iter().copied().collect())
    };
    let mut slices = Vec::new();
    if let JsonValue::Object(entries) = root.get_req("slices") {
        let mut by_n: BTreeMap<usize, &JsonValue> = BTreeMap::new();
        for (nk, val) in entries {
            let n: usize = nk.parse().unwrap();
            if let Some(ref nf) = n_filter {
                if !nf.contains(&n) {
                    continue;
                }
            }
            by_n.insert(n, val);
        }
        for (n, val) in by_n {
            for item in val.as_array().unwrap() {
                let w_arr = item.get_req("w_hi").as_array().unwrap();
                let w_hi = Q128::new(w_arr[0].as_i128().unwrap(), w_arr[1].as_i128().unwrap());
                let mut rows = Vec::new();
                for rj in item.get_req("rows").as_array().unwrap() {
                    let ra = rj.as_array().unwrap();
                    rows.push((
                        ra[0].as_usize().unwrap(),
                        ra[1].as_usize().unwrap(),
                        ra[2].as_usize().unwrap(),
                        ra[3].as_usize().unwrap(),
                    ));
                }
                slices.push((n, w_hi, rows));
            }
        }
    } else {
        panic!("Expected slices object in {}", path);
    }
    (shift_den, m_grid, rho_min, slices)
}

fn load_used_w_filter(path: &str) -> BTreeSet<(usize, Q128)> {
    let txt = fs::read_to_string(Path::new(path)).unwrap();
    let root = crate::json::parse_json(&txt).unwrap();
    let mut out = BTreeSet::new();
    if let JsonValue::Object(cases) = root.get_req("cases") {
        for (nk, case_val) in cases {
            let n: usize = nk.parse().unwrap();
            if let JsonValue::Object(tracks) = case_val.get_req("stage2_W") {
                for (_tname, divs_val) in tracks {
                    if let JsonValue::Object(divs) = divs_val {
                        for (_dname, res_val) in divs {
                            for iv in res_val.get_req("intervals").as_array().unwrap() {
                                let w_arr = iv.get_req("W_hi").as_array().unwrap();
                                let w_hi = Q128::new(
                                    w_arr[0].as_i128().unwrap(),
                                    w_arr[1].as_i128().unwrap(),
                                );
                                out.insert((n, w_hi));
                            }
                        }
                    }
                }
            }
        }
    } else {
        panic!("Expected cases object in {}", path);
    }
    out
}

/// Fast, overflow-safe exact rational precomputation of `rppRadWLinQ(n, j, k, rho; M, w_lo, w_hi)`
/// for `Mix70_100` (`q(u) = 1 + (3/7)u`, `Q_max = 10/7`, `w_max = 7/10`) and `Mix70_50`
/// (`q(u) = 1 + (3/7)sqrt(u)`, rigorously integer-bracketed) with the `W_lo`/`u_0 = 1` split.
/// Returns reduced `(num, den)` pairs in `(u128, u128)`.
pub fn precompute_rpp_rad_w_metric(
    metric: Metric,
    n: usize,
    m_grid: usize,
    w_lo: Q128,
    w_hi: Q128,
    use_wlo_u0: bool,
) -> HashMap<(usize, usize, usize), (u128, u128)> {
    if metric == Metric::Allikvere && !use_wlo_u0 {
        return precompute_rpp_rad_w_exact(n, m_grid, w_hi);
    }
    let mut cache = HashMap::new();
    if n < 3 || m_grid == 0 || w_hi.num <= 0 {
        return cache;
    }
    let lp = w_lo.num.max(0) as u128;
    let lq = w_lo.den as u128;
    let hp = w_hi.num as u128;
    let hq = w_hi.den as u128;
    let m_u = m_grid as u128;
    let q_max = metric.q_max_q128();
    let qm_n = q_max.num as u128;
    let qm_d = q_max.den as u128;
    let wm_n = qm_d; // w_max = 1 / Q_max
    let wm_d = qm_n;

    // For each grid endpoint m in 0..=M, precompute sound rational brackets:
    //   q_hi[m] = (qhn, qhd) >= q(m/M)
    //   w_lo_pt[m] = (wln, wld) <= w(m/M)
    //   w_hi_pt[m] = (whn, whd) >= w(m/M)
    // For Mix70_100 and Allikvere these are exact (lo == hi).
    // For Mix70_50 we use exact integer sqrt at scale S = 1_000_000.
    let mut q_hi_pts: Vec<(u128, u128)> = Vec::with_capacity(m_grid + 1);
    let mut w_lo_pts: Vec<(u128, u128)> = Vec::with_capacity(m_grid + 1);
    let mut w_hi_pts: Vec<(u128, u128)> = Vec::with_capacity(m_grid + 1);
    match metric {
        Metric::Allikvere => {
            let m2 = m_u * m_u;
            for m in 0..=m_grid {
                let mu = m as u128;
                let qn = m2 + 2 * mu * m_u - mu * mu;
                q_hi_pts.push(reduce_u128(qn, m2));
                let wr = reduce_u128(mu * mu, qn);
                w_lo_pts.push(wr);
                w_hi_pts.push(wr);
            }
        }
        Metric::Mix70_100 => {
            for m in 0..=m_grid {
                let mu = m as u128;
                let qn = 7 * m_u + 3 * mu;
                let qd = 7 * m_u;
                q_hi_pts.push(reduce_u128(qn, qd));
                // w(m/M) = (m^2 / M^2) / ((7M + 3m) / (7M)) = 7 * m^2 / (M * (7M + 3m))
                let wr = reduce_u128(7 * mu * mu, m_u * qn);
                w_lo_pts.push(wr);
                w_hi_pts.push(wr);
            }
        }
        Metric::Mix70_50 => {
            const S: u128 = 1_000_000;
            let s2 = S * S;
            let m2 = m_u * m_u;
            for m in 0..=m_grid {
                let mu = m as u128;
                let num_s2 = mu * s2;
                let quot = num_s2 / m_u;
                let rem = num_s2 % m_u;
                let s_lo = isqrt_u128(quot);
                let s_hi = if rem == 0 && s_lo * s_lo == quot {
                    s_lo
                } else {
                    s_lo + 1
                };
                // q_lo = (7S + 3 s_lo) / (7S), q_hi = (7S + 3 s_hi) / (7S)
                let qlo_n = 7 * S + 3 * s_lo;
                let qhi_n = 7 * S + 3 * s_hi;
                let qd = 7 * S;
                q_hi_pts.push(reduce_u128(qhi_n, qd));
                // w_lo = (m^2 / M^2) / (qhi_n / qd) = m^2 * qd / (M^2 * qhi_n)
                w_lo_pts.push(reduce_u128(mu * mu * qd, m2 * qhi_n));
                // w_hi = m^2 * qd / (M^2 * qlo_n)
                w_hi_pts.push(reduce_u128(mu * mu * qd, m2 * qlo_n));
            }
        }
    }

    #[derive(Clone, Copy)]
    struct CellPreGen {
        qf_n: u128,
        qf_d: u128,
        gw_n: u128,
        gw_d: u128,
        qf_f: f64,
        gw_f: f64,
    }

    // Helper: add two reduced fractions (n1/d1) + (n2/d2) -> reduced (u128, u128)
    #[inline]
    fn add_frac(n1: u128, d1: u128, n2: u128, d2: u128) -> (u128, u128) {
        let g = gcd_u128(d1, d2);
        let d1g = d1 / g;
        let d2g = d2 / g;
        reduce_u128(n1 * d2g + n2 * d1g, d1g * d2)
    }

    // Helper: compute gw = wF / min(hp/hq, wF + nk * wm_n/wm_d) for reduced wF = (wn, wd)
    #[inline]
    fn compute_gw(wn: u128, wd: u128, nk_u: u128, wm_n: u128, wm_d: u128, hp: u128, hq: u128) -> (u128, u128) {
        let (tn, td) = add_frac(wn, wd, nk_u * wm_n, wm_d);
        // Compare hp/hq vs tn/td
        if !frac_gt_u128(hp, hq, tn, td) {
            // hp/hq <= tn/td => denom = hp/hq => gw = (wn/wd) / (hp/hq) = (wn*hq) / (wd*hp)
            reduce_u128(wn * hq, wd * hp)
        } else {
            // denom = tn/td => gw = (wn/wd) / (tn/td) = (wn*td) / (wd*tn)
            reduce_u128(wn * td, wd * tn)
        }
    }

    let mut phi_by_k_rho: Vec<Vec<(u128, u128)>> = vec![vec![(0, 1); n + 1]; n];
    let mut phi_jplus1_by_k: Vec<(u128, u128)> = vec![(0, 1); n];

    for k in 1..n {
        let k_u = k as u128;
        let nk_u = (n - k) as u128;
        let mut pre: Vec<CellPreGen> = Vec::with_capacity(if use_wlo_u0 { 2 * m_grid + 1 } else { m_grid });

        if !use_wlo_u0 {
            for m in 0..m_grid {
                let (wla_n, wla_d) = reduce_u128(k_u * w_lo_pts[m].0, w_lo_pts[m].1);
                if frac_gt_u128(wla_n, wla_d, hp, hq) {
                    break;
                }
                let (gw_n, gw_d) = compute_gw(wla_n, wla_d, nk_u, wm_n, wm_d, hp, hq);
                let (qf_n, qf_d) = reduce_u128(k_u * q_hi_pts[m + 1].0, q_hi_pts[m + 1].1);
                pre.push(CellPreGen {
                    qf_n,
                    qf_d,
                    gw_n,
                    gw_d,
                    qf_f: qf_n as f64 / qf_d as f64,
                    gw_f: gw_n as f64 / gw_d as f64,
                });
            }
        } else {
            // Case A: k0 in F (w(u_{k0}) = wm_n/wm_d, q(u_{k0}) = qm_n/qm_d)
            if k == 1 {
                // Single point wF = w_max, qF = Q_max
                let (tail_n, tail_d) = reduce_u128((n as u128) * wm_n, wm_d);
                if !frac_gt_u128(wm_n, wm_d, hp, hq) && !frac_gt_u128(lp, lq, tail_n, tail_d) {
                    let (gw_n, gw_d) = compute_gw(wm_n, wm_d, nk_u, wm_n, wm_d, hp, hq);
                    pre.push(CellPreGen {
                        qf_n: qm_n,
                        qf_d: qm_d,
                        gw_n,
                        gw_d,
                        qf_f: qm_n as f64 / qm_d as f64,
                        gw_f: gw_n as f64 / gw_d as f64,
                    });
                }
            } else {
                let k1_u = (k - 1) as u128;
                for m in 0..m_grid {
                    let (wfa_n, wfa_d) = add_frac(wm_n, wm_d, k1_u * w_lo_pts[m].0, w_lo_pts[m].1);
                    if frac_gt_u128(wfa_n, wfa_d, hp, hq) {
                        break;
                    }
                    let (wfb_n, wfb_d) = add_frac(wm_n, wm_d, k1_u * w_hi_pts[m + 1].0, w_hi_pts[m + 1].1);
                    let (tb_n, tb_d) = add_frac(wfb_n, wfb_d, nk_u * wm_n, wm_d);
                    if frac_gt_u128(lp, lq, tb_n, tb_d) {
                        continue;
                    }
                    let (gw_n, gw_d) = compute_gw(wfa_n, wfa_d, nk_u, wm_n, wm_d, hp, hq);
                    let (qf_n, qf_d) = add_frac(qm_n, qm_d, k1_u * q_hi_pts[m + 1].0, q_hi_pts[m + 1].1);
                    pre.push(CellPreGen {
                        qf_n,
                        qf_d,
                        gw_n,
                        gw_d,
                        qf_f: qf_n as f64 / qf_d as f64,
                        gw_f: gw_n as f64 / gw_d as f64,
                    });
                }
            }
            // Case B: k0 not in F (w_F <= W_hi - w_max, w_F + (n-k)*w_max >= W_lo)
            for m in 0..m_grid {
                let (wfa_n, wfa_d) = reduce_u128(k_u * w_lo_pts[m].0, w_lo_pts[m].1);
                let (wfa_plus_w0_n, wfa_plus_w0_d) = add_frac(wfa_n, wfa_d, wm_n, wm_d);
                if frac_gt_u128(wfa_plus_w0_n, wfa_plus_w0_d, hp, hq) {
                    break;
                }
                let (wfb_n, wfb_d) = reduce_u128(k_u * w_hi_pts[m + 1].0, w_hi_pts[m + 1].1);
                let (tb_n, tb_d) = add_frac(wfb_n, wfb_d, nk_u * wm_n, wm_d);
                if frac_gt_u128(lp, lq, tb_n, tb_d) {
                    continue;
                }
                let (gw_n, gw_d) = compute_gw(wfa_n, wfa_d, nk_u, wm_n, wm_d, hp, hq);
                let (qf_n, qf_d) = reduce_u128(k_u * q_hi_pts[m + 1].0, q_hi_pts[m + 1].1);
                pre.push(CellPreGen {
                    qf_n,
                    qf_d,
                    gw_n,
                    gw_d,
                    qf_f: qf_n as f64 / qf_d as f64,
                    gw_f: gw_n as f64 / gw_d as f64,
                });
            }
        }

        if pre.is_empty() {
            continue;
        }
        // Max qf across all feasible cells (for rho == j + 1 where min(j + 1 - gw, j) = j)
        let mut max_qf_n = 0u128;
        let mut max_qf_d = 1u128;
        for c in &pre {
            if frac_gt_u128(c.qf_n, c.qf_d, max_qf_n, max_qf_d) {
                max_qf_n = c.qf_n;
                max_qf_d = c.qf_d;
            }
        }
        phi_jplus1_by_k[k] = (max_qf_n, max_qf_d);

        for rho in 2..n {
            let rho_u = rho as u128;
            let rho_f = rho as f64;
            let mut max_f = 0.0f64;
            for c in &pre {
                let v = c.qf_f * (rho_f - c.gw_f);
                if v > max_f {
                    max_f = v;
                }
            }
            let thresh = max_f * (1.0 - 1e-9);
            let mut best_n = 0u128;
            let mut best_d = 1u128;
            for c in &pre {
                let v = c.qf_f * (rho_f - c.gw_f);
                if v >= thresh {
                    let diff_n = rho_u * c.gw_d - c.gw_n;
                    let g1 = gcd_u128(c.qf_n, c.gw_d);
                    let g2 = gcd_u128(diff_n, c.qf_d);
                    let cn = (c.qf_n / g1) * (diff_n / g2);
                    let cd = (c.qf_d / g2) * (c.gw_d / g1);
                    if frac_gt_u128(cn, cd, best_n, best_d) {
                        best_n = cn;
                        best_d = cd;
                    }
                }
            }
            phi_by_k_rho[k][rho] = reduce_u128(best_n, best_d);
        }
    }

    for j in 1..(n - 1) {
        let j_u = j as u128;
        for rho in 2..=(j + 1) {
            let rmin = rho.min(j) as u128;
            for k in 1..=n {
                if !(k + j + 2 <= n + rho || k + j >= n) {
                    continue;
                }
                let (cap_n, cap_d) = reduce_u128(qm_n * (k as u128) * rmin, qm_d);
                let rad = if k == n {
                    (cap_n, cap_d)
                } else if rho == j + 1 {
                    let (qfn, qfd) = phi_jplus1_by_k[k];
                    let (pn, pd) = reduce_u128(qfn * j_u, qfd);
                    if frac_gt_u128(pn, pd, cap_n, cap_d) {
                        (cap_n, cap_d)
                    } else {
                        (pn, pd)
                    }
                } else {
                    let (pn, pd) = phi_by_k_rho[k][rho];
                    if frac_gt_u128(pn, pd, cap_n, cap_d) {
                        (cap_n, cap_d)
                    } else {
                        (pn, pd)
                    }
                };
                cache.insert((j, k, rho), rad);
            }
        }
    }
    cache
}

pub fn rpp_all_ok_w_metric(
    metric: Metric,
    rho_min: usize,
    n: usize,
    j: usize,
    s: usize,
    a: usize,
    m_grid: usize,
    shift_den: usize,
    rad_cache: &HashMap<(usize, usize, usize), (u128, u128)>,
) -> bool {
    let n1 = (n + 1) as u128;
    let q_u = shift_den as u128;
    let r_num = q_u * (j as u128) + (a as u128);
    if m_grid == 0 || r_num + 2 * q_u >= q_u * n1 {
        return false;
    }
    let d_num = q_u * n1 - r_num;
    let four_r2 = 4u128 * r_num * r_num;
    let d2 = d_num * d_num;

    let check_kr = |k: usize, rho: usize| -> bool {
        let rho_n1 = (rho as u128) * n1;
        let two_k = 2u128 * (k as u128);
        if two_k > rho_n1 {
            return false;
        }
        let diff = rho_n1 - two_k;
        let &(rad_n, rad_d) = rad_cache
            .get(&(j, k, rho))
            .unwrap_or_else(|| panic!("missing rad_cache ({}, {}, {})", j, k, rho));
        let rhs_base = diff * diff * d2;
        !frac_gt_u128(four_r2, rhs_base, rad_d, rad_n)
    };

    for rho in rho_min..=(j - s + 1) {
        let k_hi = (n + rho).saturating_sub(j + 2);
        for k in 1..=k_hi {
            if !check_kr(k, rho) {
                return false;
            }
        }
    }
    let rho_e = j - s + 1;
    let k_e = n - s;
    if !check_kr(k_e, rho_e) {
        return false;
    }
    if s >= 1 {
        // Q_max * R^2 <= (1/2 - 1/(n+1))^2 = (n-1)^2 / (4*(n+1)^2)
        // <=> 4 * qm_n * r_num^2 <= qm_d * (n-1)^2 * d_num^2
        let qm = metric.q_max_q128();
        let nm1 = (n - 1) as u128;
        if 4u128 * (qm.num as u128) * r_num * r_num > (qm.den as u128) * nm1 * nm1 * d2 {
            return false;
        }
    }
    true
}

pub fn compute_slice_metric(
    metric: Metric,
    n: usize,
    rho_min: usize,
    m_grid: usize,
    w_lo: Q128,
    w_hi: Q128,
    shift_den: usize,
    use_wlo_u0: bool,
) -> Vec<RppRow> {
    if metric == Metric::Allikvere && !use_wlo_u0 {
        return compute_slice_with(n, rho_min, m_grid, w_hi, shift_den);
    }
    let rad_cache = precompute_rpp_rad_w_metric(metric, n, m_grid, w_lo, w_hi, use_wlo_u0);
    let mut passing = Vec::new();
    for j in 1..(n - 1) {
        let a_max = shift_den * (n - j) - (shift_den + 1);
        let mut prev_best = a_max;
        for s in 0..j {
            let hi = a_max.min(prev_best);
            let mut best: Option<usize> = None;
            if rpp_all_ok_w_metric(metric, rho_min, n, j, s, hi, m_grid, shift_den, &rad_cache) {
                let mut b = hi;
                while b < a_max
                    && rpp_all_ok_w_metric(
                        metric,
                        rho_min,
                        n,
                        j,
                        s,
                        b + 1,
                        m_grid,
                        shift_den,
                        &rad_cache,
                    )
                {
                    b += 1;
                }
                best = Some(b);
            } else if hi > 0 {
                let mut lo: usize = 0;
                let mut r: usize = hi - 1;
                while lo <= r {
                    let mid = (lo + r) / 2;
                    if rpp_all_ok_w_metric(
                        metric,
                        rho_min,
                        n,
                        j,
                        s,
                        mid,
                        m_grid,
                        shift_den,
                        &rad_cache,
                    ) {
                        best = Some(mid);
                        lo = mid + 1;
                    } else if mid == 0 {
                        break;
                    } else {
                        r = mid - 1;
                    }
                }
            }
            if let Some(b) = best {
                passing.push((n, j, s, b));
                prev_best = b;
            } else {
                break;
            }
        }
    }
    passing
}

/// Compute consecutive `(W_lo, W_hi)` interval slices for a general `Metric`.
pub fn compute_interval_slices_metric(
    metric: Metric,
    ns: &[usize],
    rho_min: usize,
    m_grid: usize,
    shift_den: usize,
    fine_w: bool,
    use_wlo_u0: bool,
    workers: usize,
) -> Vec<(usize, Q128, Q128, Vec<RppRow>)> {
    let mut tasks = Vec::new();
    for &n in ns {
        let grid = metric.w_grid_for_n(n, fine_w);
        for pair in grid.windows(2) {
            tasks.push((n, pair[0], pair[1]));
        }
    }
    let w = workers.max(1).min(tasks.len().max(1));
    let mut results: Vec<Option<(usize, Q128, Q128, Vec<RppRow>)>> = vec![None; tasks.len()];
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let results_mutex = std::sync::Mutex::new(&mut results);
    thread::scope(|s| {
        for _ in 0..w {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= tasks.len() {
                    break;
                }
                let (n, w_lo, w_hi) = tasks[idx];
                let rows = compute_slice_metric(
                    metric, n, rho_min, m_grid, w_lo, w_hi, shift_den, use_wlo_u0,
                );
                let mut guard = results_mutex.lock().unwrap();
                guard[idx] = Some((n, w_lo, w_hi, rows));
            });
        }
    });
    results.into_iter().map(|x| x.unwrap()).collect()
}

pub fn emit_budget_tables_wlin_lean(
    slices: &[(usize, Q128, Q128, Vec<RppRow>)],
    m_grid: usize,
    rho_min: usize,
    shift_den: usize,
    module_name: &str,
    ns_desc: &str,
) -> String {
    let mut out = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import LonelyRunner.Sieve.LinearMetricW".to_string());
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    out.push(format!(
        "# Kernel-Verified Linear-Metric `Mix(.70, 1.0)` W-Sliced Lemma R++ Budget Tables (`{}`, `Q = {}`, `ρmin = {}`, `M = {}`)",
        ns_desc, shift_den, rho_min, m_grid
    ));
    out.push(String::new());
    out.push("Generated deterministically by `tools/wbounds` (`lr-wbounds rpp-w --metric mix70_100`).".to_string());
    out.push("Certifies `RppAllOKWLinQ` (with `W_lo` / `u₀ = 1` split for `q_lin(u) = 1 + (3/7)u`, `Q_max = 10/7`)".to_string());
    out.push("purely in the Lean kernel (`decide +kernel`, zero `sorry`, zero `native_decide`,".to_string());
    out.push("strictly `[propext, Classical.choice, Quot.sound]`).".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push(format!("namespace {}", module_name));
    out.push(String::new());
    out.push("open LonelyRunner.LinearMetricW".to_string());
    out.push(String::new());

    let mut slice_names: Vec<(usize, Q128, Q128, String, String)> = Vec::new();
    for (sidx, (n, w_lo, w_hi, rows)) in slices.iter().enumerate() {
        let lp = w_lo.num;
        let lq = w_lo.den;
        let hp = w_hi.num;
        let hq = w_hi.den;
        let tbl_name = format!("tableRppWLin_{}_s{}", n, sidx);
        let thm_name = format!("{}_pass", tbl_name);
        slice_names.push((*n, *w_lo, *w_hi, tbl_name.clone(), thm_name.clone()));

        // Split rows by `j` (at most 12 rows per chunk) so each `decide +kernel` stays tiny & fast
        let mut by_j: BTreeMap<usize, Vec<RppRow>> = BTreeMap::new();
        for &row in rows {
            by_j.entry(row.1).or_default().push(row);
        }
        let mut chunks: Vec<Vec<RppRow>> = Vec::new();
        for (_j, jrows) in by_j {
            for sub in jrows.chunks(12) {
                chunks.push(sub.to_vec());
            }
        }

        let mut chunk_names = Vec::new();
        let mut chunk_thms = Vec::new();
        for (cidx, chunk) in chunks.iter().enumerate() {
            let cname = format!("{}_c{}", tbl_name, cidx);
            let cthm = format!("{}_pass", cname);
            chunk_names.push(cname.clone());
            chunk_thms.push(cthm.clone());
            out.push(format!("def {} : List (ℕ × ℕ × ℕ × ℕ) :=", cname));
            out.push(format_tuples(chunk, "  "));
            out.push(String::new());
            out.push("set_option maxRecDepth 400000 in".to_string());
            out.push("set_option maxHeartbeats 1600000 in".to_string());
            out.push(format!("theorem {} :", cthm));
            out.push(format!(
                "    ∀ e ∈ {}, RppAllOKWLinQ {} {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) ({}) := by",
                cname, shift_den, rho_min, m_grid, rat_lit(*w_lo), rat_lit(*w_hi)
            ));
            out.push(format!(
                "  have h := rppPassTableFastWLinQ_sound {} {} {} {} {} {} {} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) {} (by decide +kernel)",
                shift_den, rho_min, m_grid, lp, lq, hp, hq, cname
            ));
            out.push(format!(
                "  rwa [show ((({} : ℕ) : ℚ) / (({} : ℕ) : ℚ)) = ({}) by norm_num, show ((({} : ℕ) : ℚ) / (({} : ℕ) : ℚ)) = ({}) by norm_num] at h",
                lp, lq, rat_lit(*w_lo), hp, hq, rat_lit(*w_hi)
            ));
            out.push(String::new());
        }

        out.push(format!(
            "/-- Maximal `RppAllOKWLinQ` shifts for `n = {}`, `W ∈ [{}/{}, {}/{}]`, `M = {}`. -/",
            n, lp, lq, hp, hq, m_grid
        ));
        out.push(format!("def {} : List (ℕ × ℕ × ℕ × ℕ) :=", tbl_name));
        out.push(format!("  [{}].flatten", chunk_names.join(", ")));
        out.push(String::new());
        out.push(format!("theorem {} :", thm_name));
        out.push(format!(
            "    ∀ e ∈ {}, RppAllOKWLinQ {} {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) ({}) := by",
            tbl_name, shift_den, rho_min, m_grid, rat_lit(*w_lo), rat_lit(*w_hi)
        ));
        out.push("  intro e he".to_string());
        out.push(format!(
            "  simp only [{}, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he",
            tbl_name
        ));
        out.push("  rcases he with ⟨l, hl, hel⟩".to_string());
        if chunk_thms.is_empty() {
            out.push("  cases hl".to_string());
        } else {
            let rfls = vec!["rfl"; chunk_thms.len()].join(" | ");
            out.push(format!("  rcases hl with {}", rfls));
            for cthm in &chunk_thms {
                out.push(format!("  · exact {} e hel", cthm));
            }
        }
        out.push(String::new());
    }

    out.push(format!(
        "/-- Master list of verified `(n, W_lo, W_hi, rows)` linear-metric slices (`{}`, `M = {}`). -/",
        ns_desc, m_grid
    ));
    out.push("def rppWLinSliceTables : List (ℕ × ℚ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [".to_string());
    for (idx, (n, w_lo, w_hi, tbl_name, _)) in slice_names.iter().enumerate() {
        let comma = if idx + 1 < slice_names.len() { "," } else { "" };
        out.push(format!(
            "  ({}, {}, {}, {}){}",
            n,
            rat_lit(*w_lo),
            rat_lit(*w_hi),
            tbl_name,
            comma
        ));
    }
    out.push("]".to_string());
    out.push(String::new());

    out.push("/-- Global soundness of `rppWLinSliceTables`. -/".to_string());
    out.push("theorem rppAllOKWLinQ_table_sound :".to_string());
    out.push("    ∀ entry ∈ rppWLinSliceTables, ∀ e ∈ entry.2.2.2,".to_string());
    out.push(format!(
        "      RppAllOKWLinQ {} {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} entry.2.1 entry.2.2.1 := by",
        shift_den, rho_min, m_grid
    ));
    out.push("  intro entry hentry e he".to_string());
    out.push("  simp only [rppWLinSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry".to_string());
    if slice_names.is_empty() {
        out.push("  cases hentry".to_string());
    } else {
        let rfls = vec!["rfl"; slice_names.len()].join(" | ");
        out.push(format!("  rcases hentry with {}", rfls));
        for (_, _, _, _, thm_name) in &slice_names {
            out.push(format!("  · exact {} e he", thm_name));
        }
    }
    out.push(String::new());

    out.push("def lookupRppWLinShift (n j s : ℕ) (W_lo W_hi : ℚ) : Option ℕ :=".to_string());
    out.push("  match rppWLinSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_lo && entry.2.2.1 == W_hi) with".to_string());
    out.push("  | none => none".to_string());
    out.push("  | some entry =>".to_string());
    out.push("    match entry.2.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with".to_string());
    out.push("    | none => none".to_string());
    out.push("    | some e => some e.2.2.2".to_string());
    out.push(String::new());

    out.push("theorem rppAllOKWLinQ_of_lookup {n j s a : ℕ} {W_lo W_hi : ℚ}".to_string());
    out.push("    (h : lookupRppWLinShift n j s W_lo W_hi = some a) :".to_string());
    out.push(format!(
        "    RppAllOKWLinQ {} {} n j s a {} W_lo W_hi := by",
        shift_den, rho_min, m_grid
    ));
    out.push("  unfold lookupRppWLinShift at h".to_string());
    out.push("  cases hfind1 : rppWLinSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_lo && entry.2.2.1 == W_hi) with".to_string());
    out.push("  | none => rw [hfind1] at h; dsimp only at h; cases h".to_string());
    out.push("  | some entry =>".to_string());
    out.push("    rw [hfind1] at h; dsimp only at h".to_string());
    out.push("    have hentry_mem : entry ∈ rppWLinSliceTables := List.mem_of_find?_eq_some hfind1".to_string());
    out.push("    have hentry_pred := List.find?_some hfind1".to_string());
    out.push("    simp only [Bool.and_eq_true, beq_iff_eq] at hentry_pred".to_string());
    out.push("    cases hfind2 : entry.2.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with".to_string());
    out.push("    | none => rw [hfind2] at h; dsimp only at h; cases h".to_string());
    out.push("    | some e =>".to_string());
    out.push("      rw [hfind2] at h; dsimp only at h; simp only [Option.some.injEq] at h".to_string());
    out.push("      have he_mem : e ∈ entry.2.2.2 := List.mem_of_find?_eq_some hfind2".to_string());
    out.push("      have he_pred := List.find?_some hfind2".to_string());
    out.push("      simp only [Bool.and_eq_true, beq_iff_eq] at he_pred".to_string());
    out.push("      have hok := rppAllOKWLinQ_table_sound entry hentry_mem e he_mem".to_string());
    out.push("      rw [← hentry_pred.1.2, ← hentry_pred.2, ← he_pred.1.1, ← he_pred.1.2, ← he_pred.2, ← h]".to_string());
    out.push("      exact hok".to_string());
    out.push(String::new());
    out.push(format!("end {}", module_name));
    out.push(String::new());
    out.join("\n")
}

/// Parse `(W_lo, W_hi)` intervals already certified in a `BudgetTablesWLin{n}.lean` file.
pub fn parse_budget_wlin_intervals(path: &Path) -> BTreeSet<(Q128, Q128)> {
    let mut out = BTreeSet::new();
    let Ok(txt) = fs::read_to_string(path) else {
        return out;
    };
    for line in txt.lines() {
        let t = line.trim();
        // Matches: `/-- Maximal `RppAllOKWLinQ` shifts for `n = 18`, `W ∈ [7/10, 9/10]`, `M = 256`. -/`
        if let Some(pos) = t.find("W ∈ [") {
            let rest = &t[pos + "W ∈ [".len()..];
            if let Some(end) = rest.find(']') {
                let inner = &rest[..end];
                if let Some((a, b)) = inner.split_once(',') {
                    let parse_frac = |s: &str| -> Option<Q128> {
                        let s = s.trim();
                        if let Some((num, den)) = s.split_once('/') {
                            Some(Q128::new(num.trim().parse().ok()?, den.trim().parse().ok()?))
                        } else {
                            Some(Q128::new(s.parse().ok()?, 1))
                        }
                    };
                    if let (Some(wl), Some(wh)) = (parse_frac(a), parse_frac(b)) {
                        out.insert((wl, wh));
                    }
                }
            }
        }
    }
    out
}

/// Emit an inline `section ExtraRppSlices` certifying `RppAllOKWLinQ` for any extra `(W_lo, W_hi)`
/// intervals not already present in the read-only `BudgetTablesWLin{n}.lean`.
pub fn emit_rpp_wlin_extra_slices_section(
    slices: &[(usize, Q128, Q128, Vec<RppRow>)],
    m_grid: usize,
    rho_min: usize,
    shift_den: usize,
) -> String {
    if slices.is_empty() {
        return String::new();
    }
    let mut out = Vec::new();
    out.push(format!(
        "/-! ## §2b  Additional Kernel-Verified `RppAllOKWLinQ` Slices (`{} slices`, `M = {}`) -/",
        slices.len(),
        m_grid
    ));
    out.push(String::new());
    out.push("section ExtraRppSlices".to_string());
    out.push(String::new());
    for (sidx, (n, w_lo, w_hi, rows)) in slices.iter().enumerate() {
        let lp = w_lo.num;
        let lq = w_lo.den;
        let hp = w_hi.num;
        let hq = w_hi.den;
        let tbl_name = format!("extraRppWLin_{}_s{}", n, sidx);
        let thm_name = format!("{}_pass", tbl_name);

        let mut by_j: BTreeMap<usize, Vec<RppRow>> = BTreeMap::new();
        for &row in rows {
            by_j.entry(row.1).or_default().push(row);
        }
        let mut chunks: Vec<Vec<RppRow>> = Vec::new();
        for (_j, jrows) in by_j {
            for sub in jrows.chunks(12) {
                chunks.push(sub.to_vec());
            }
        }
        let mut chunk_names = Vec::new();
        let mut chunk_thms = Vec::new();
        for (cidx, chunk) in chunks.iter().enumerate() {
            let cname = format!("{}_c{}", tbl_name, cidx);
            let cthm = format!("{}_pass", cname);
            chunk_names.push(cname.clone());
            chunk_thms.push(cthm.clone());
            out.push(format!("def {} : List (ℕ × ℕ × ℕ × ℕ) :=", cname));
            out.push(format_tuples(chunk, "  "));
            out.push(String::new());
            out.push("set_option maxRecDepth 400000 in".to_string());
            out.push("set_option maxHeartbeats 1600000 in".to_string());
            out.push(format!("theorem {} :", cthm));
            out.push(format!(
                "    ∀ e ∈ {}, RppAllOKWLinQ {} {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) ({}) := by",
                cname, shift_den, rho_min, m_grid, rat_lit(*w_lo), rat_lit(*w_hi)
            ));
            out.push(format!(
                "  have h := rppPassTableFastWLinQ_sound {} {} {} {} {} {} {} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) {} (by decide +kernel)",
                shift_den, rho_min, m_grid, lp, lq, hp, hq, cname
            ));
            out.push(format!(
                "  rwa [show ((({} : ℕ) : ℚ) / (({} : ℕ) : ℚ)) = ({}) by norm_num, show ((({} : ℕ) : ℚ) / (({} : ℕ) : ℚ)) = ({}) by norm_num] at h",
                lp, lq, rat_lit(*w_lo), hp, hq, rat_lit(*w_hi)
            ));
            out.push(String::new());
        }
        out.push(format!("def {} : List (ℕ × ℕ × ℕ × ℕ) :=", tbl_name));
        out.push(format!("  [{}].flatten", chunk_names.join(", ")));
        out.push(String::new());
        out.push(format!("theorem {} :", thm_name));
        out.push(format!(
            "    ∀ e ∈ {}, RppAllOKWLinQ {} {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) ({}) := by",
            tbl_name, shift_den, rho_min, m_grid, rat_lit(*w_lo), rat_lit(*w_hi)
        ));
        out.push("  intro e he".to_string());
        out.push(format!(
            "  simp only [{}, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he",
            tbl_name
        ));
        out.push("  rcases he with ⟨l, hl, hel⟩".to_string());
        if chunk_thms.is_empty() {
            out.push("  cases hl".to_string());
        } else {
            let rfls = vec!["rfl"; chunk_thms.len()].join(" | ");
            out.push(format!("  rcases hl with {}", rfls));
            for cthm in &chunk_thms {
                out.push(format!("  · exact {} e hel", cthm));
            }
        }
        out.push(String::new());
    }
    out.push("end ExtraRppSlices".to_string());
    out.push(String::new());
    out.join("\n")
}

fn load_used_intervals_filter(path: &str) -> BTreeSet<(usize, Q128, Q128)> {
    let txt = fs::read_to_string(Path::new(path)).unwrap();
    let root = crate::json::parse_json(&txt).unwrap();
    let mut out = BTreeSet::new();
    if let JsonValue::Object(cases) = root.get_req("cases") {
        for (nk, case_val) in cases {
            let n: usize = nk.parse().unwrap();
            if let JsonValue::Object(tracks) = case_val.get_req("stage2_W") {
                for (_tname, divs_val) in tracks {
                    if let JsonValue::Object(divs) = divs_val {
                        for (_dname, res_val) in divs {
                            for iv in res_val.get_req("intervals").as_array().unwrap() {
                                let wl_arr = iv.get_req("W_lo").as_array().unwrap();
                                let wh_arr = iv.get_req("W_hi").as_array().unwrap();
                                let w_lo = Q128::new(
                                    wl_arr[0].as_i128().unwrap(),
                                    wl_arr[1].as_i128().unwrap(),
                                );
                                let w_hi = Q128::new(
                                    wh_arr[0].as_i128().unwrap(),
                                    wh_arr[1].as_i128().unwrap(),
                                );
                                out.insert((n, w_lo, w_hi));
                            }
                        }
                    }
                }
            }
        }
    } else {
        panic!("Expected cases object in {}", path);
    }
    out
}

pub fn run_cli(args: &[String]) {
    let mut ns = Vec::new();
    let mut m_grid = 64usize;
    let mut rho_min = 2usize;
    let mut shift_den = 8usize;
    let mut fine_w = false;
    let mut workers = 6usize;
    let mut metric = Metric::Allikvere;
    let mut use_wlo_u0: Option<bool> = None;
    let mut verify_against: Option<String> = None;
    let mut in_json_path: Option<String> = None;
    let mut filter_w_from_path: Option<String> = None;
    let mut emit_lean_path: Option<String> = None;
    let mut out_json_path: Option<String> = None;
    let mut module_name = "LonelyRunner.BudgetTablesWLow".to_string();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--n" => {
                i += 1;
                while i < args.len() && !args[i].starts_with("--") {
                    ns.push(args[i].parse::<usize>().unwrap());
                    i += 1;
                }
            }
            "--M" => {
                m_grid = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--rho-min" => {
                rho_min = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--shift-den" => {
                shift_den = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--fine-w" => {
                fine_w = true;
                i += 1;
            }
            "--metric" => {
                metric = Metric::parse(&args[i + 1]);
                i += 2;
            }
            "--wlo-u0" => {
                use_wlo_u0 = Some(true);
                i += 1;
            }
            "--no-wlo-u0" => {
                use_wlo_u0 = Some(false);
                i += 1;
            }
            "--workers" => {
                workers = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--verify-against" => {
                verify_against = Some(args[i + 1].clone());
                i += 2;
            }
            "--in-json" => {
                in_json_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--filter-w-from" => {
                filter_w_from_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--emit-lean" => {
                emit_lean_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--out-json" => {
                out_json_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--module" => {
                module_name = args[i + 1].clone();
                i += 2;
            }
            other => panic!("Unknown arg for rpp-w: {}", other),
        }
    }

    let wlo_u0 = use_wlo_u0.unwrap_or(metric != Metric::Allikvere);
    if metric != Metric::Allikvere || wlo_u0 {
        let t0 = Instant::now();
        if ns.is_empty() {
            ns = vec![18, 19, 20];
        }
        let mut iv_slices = if let Some(ref fp) = filter_w_from_path {
            let allowed = load_used_intervals_filter(fp);
            let mut tasks: Vec<(usize, Q128, Q128)> = allowed
                .into_iter()
                .filter(|(n, _, _)| ns.contains(n))
                .collect();
            tasks.sort();
            let w = workers.max(1).min(tasks.len().max(1));
            let mut results: Vec<Option<(usize, Q128, Q128, Vec<RppRow>)>> = vec![None; tasks.len()];
            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            let rmux = std::sync::Mutex::new(&mut results);
            thread::scope(|s| {
                for _ in 0..w {
                    s.spawn(|| loop {
                        let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= tasks.len() {
                            break;
                        }
                        let (n, wl, wh) = tasks[idx];
                        let rows = compute_slice_metric(
                            metric, n, rho_min, m_grid, wl, wh, shift_den, wlo_u0,
                        );
                        rmux.lock().unwrap()[idx] = Some((n, wl, wh, rows));
                    });
                }
            });
            results.into_iter().map(|x| x.unwrap()).collect()
        } else {
            compute_interval_slices_metric(
                metric, &ns, rho_min, m_grid, shift_den, fine_w, wlo_u0, workers,
            )
        };
        iv_slices.sort_by_key(|&(n, wl, wh, _)| (n, wl, wh));
        let total_rows: usize = iv_slices.iter().map(|s| s.3.len()).sum();
        eprintln!(
            "[rpp-w metric={} wlo_u0={}] {} interval slices, {} total rows across n={:?} (Q={}, M={}) ready in {:.4}s",
            metric.name(),
            wlo_u0,
            iv_slices.len(),
            total_rows,
            ns,
            shift_den,
            m_grid,
            t0.elapsed().as_secs_f64()
        );
        if let Some(ref out_path) = emit_lean_path {
            assert_eq!(
                metric,
                Metric::Mix70_100,
                "--emit-lean for non-allikvere currently supports --metric mix70_100"
            );
            let ns_desc = format!("n = {}..{}", ns.iter().min().unwrap(), ns.iter().max().unwrap());
            let lean_src = emit_budget_tables_wlin_lean(
                &iv_slices,
                m_grid,
                rho_min,
                shift_den,
                &module_name,
                &ns_desc,
            );
            let lines = lean_src.lines().count();
            fs::write(out_path, lean_src).unwrap();
            eprintln!("[rpp-w] Wrote {} ({} lines)", out_path, lines);
        }
        if let Some(ref json_path) = out_json_path {
            let mut by_n: BTreeMap<usize, Vec<JsonValue>> = BTreeMap::new();
            for (n, w_lo, w_hi, rows) in &iv_slices {
                let rows_j = rows
                    .iter()
                    .map(|&(rn, j, s, a)| {
                        JsonValue::Array(vec![
                            JsonValue::Int(rn as i128),
                            JsonValue::Int(j as i128),
                            JsonValue::Int(s as i128),
                            JsonValue::Int(a as i128),
                        ])
                    })
                    .collect();
                by_n.entry(*n).or_default().push(JsonValue::Object(vec![
                    (
                        "w_lo".into(),
                        JsonValue::Array(vec![JsonValue::Int(w_lo.num), JsonValue::Int(w_lo.den)]),
                    ),
                    (
                        "w_hi".into(),
                        JsonValue::Array(vec![JsonValue::Int(w_hi.num), JsonValue::Int(w_hi.den)]),
                    ),
                    ("rows".into(), JsonValue::Array(rows_j)),
                ]));
            }
            let slices_obj = JsonValue::Object(
                by_n.into_iter()
                    .map(|(n, arr)| (n.to_string(), JsonValue::Array(arr)))
                    .collect(),
            );
            let root = JsonValue::Object(vec![
                ("metric".into(), JsonValue::Str(metric.name().to_string())),
                ("wlo_u0".into(), JsonValue::Bool(wlo_u0)),
                ("shift_den".into(), JsonValue::Int(shift_den as i128)),
                ("m_grid".into(), JsonValue::Int(m_grid as i128)),
                ("rho_min".into(), JsonValue::Int(rho_min as i128)),
                ("slices".into(), slices_obj),
            ]);
            if let Some(parent) = Path::new(json_path).parent() {
                if !parent.as_os_str().is_empty() {
                    fs::create_dir_all(parent).unwrap();
                }
            }
            let f = fs::File::create(json_path).unwrap();
            let mut bw = BufWriter::new(f);
            write_json_compact(&mut bw, &root).unwrap();
            eprintln!("[rpp-w] Wrote {}", json_path);
        }
        return;
    }

    let t0 = Instant::now();
    let mut slices = if let Some(ref jp) = in_json_path {
        let (j_sd, j_m, j_rho, loaded) = load_slices_from_json(jp, &ns);
        shift_den = j_sd;
        m_grid = j_m;
        rho_min = j_rho;
        if ns.is_empty() {
            let mut nset: BTreeSet<usize> = BTreeSet::new();
            for (n, _, _) in &loaded {
                nset.insert(*n);
            }
            ns = nset.into_iter().collect();
        }
        loaded
    } else {
        if ns.is_empty() {
            ns = vec![17, 18, 19, 20];
        }
        compute_slices_parallel_with(&ns, rho_min, m_grid, shift_den, fine_w, workers)
    };

    if let Some(ref fp) = filter_w_from_path {
        let allowed = load_used_w_filter(fp);
        let before = slices.len();
        slices.retain(|(n, w_hi, _)| allowed.contains(&(*n, *w_hi)));
        eprintln!(
            "[rpp-w] Filtered slices from {} to {} using {}",
            before,
            slices.len(),
            fp
        );
    }

    let total_rows: usize = slices.iter().map(|s| s.2.len()).sum();
    eprintln!(
        "[rpp-w] {} slices, {} total rows across n={:?} (Q={}, M={}) ready in {:.4}s",
        slices.len(),
        total_rows,
        ns,
        shift_den,
        m_grid,
        t0.elapsed().as_secs_f64()
    );

    if let Some(ref lean_path) = verify_against {
        let txt = fs::read_to_string(Path::new(lean_path)).unwrap();
        let ref_tables = parse_lean_rpp_tables(&txt);
        assert_eq!(ref_tables.len(), slices.len(), "slice count mismatch");
        for (n, w_hi, rows) in &slices {
            let expected = ref_tables
                .get(&(*n, w_hi.num, w_hi.den))
                .unwrap_or_else(|| panic!("missing slice ({}, {}/{})", n, w_hi.num, w_hi.den));
            assert_eq!(
                rows, expected,
                "row mismatch at slice ({}, {}/{})",
                n, w_hi.num, w_hi.den
            );
        }
        eprintln!(
            "[rpp-w] Verified 100% exact match across all {} slices against {}",
            slices.len(),
            lean_path
        );
    }

    if let Some(ref out_path) = emit_lean_path {
        let ns_desc = if ns.is_empty() {
            "empty".to_string()
        } else {
            format!("n = {}..{}", ns.iter().min().unwrap(), ns.iter().max().unwrap())
        };
        let lean_src = emit_budget_tables_w_lean(
            &slices,
            m_grid,
            rho_min,
            shift_den,
            &module_name,
            &ns_desc,
        );
        let lines = lean_src.lines().count();
        fs::write(out_path, lean_src).unwrap();
        eprintln!("[rpp-w] Wrote {} ({} lines)", out_path, lines);
    }

    if let Some(ref json_path) = out_json_path {
        let mut by_n: BTreeMap<usize, Vec<JsonValue>> = BTreeMap::new();
        for (n, w_hi, rows) in &slices {
            let rows_j = rows
                .iter()
                .map(|&(rn, j, s, a)| {
                    JsonValue::Array(vec![
                        JsonValue::Int(rn as i128),
                        JsonValue::Int(j as i128),
                        JsonValue::Int(s as i128),
                        JsonValue::Int(a as i128),
                    ])
                })
                .collect();
            by_n.entry(*n).or_default().push(JsonValue::Object(vec![
                (
                    "w_hi".into(),
                    JsonValue::Array(vec![JsonValue::Int(w_hi.num), JsonValue::Int(w_hi.den)]),
                ),
                ("rows".into(), JsonValue::Array(rows_j)),
            ]));
        }
        let slices_obj = JsonValue::Object(
            by_n.into_iter()
                .map(|(n, arr)| (n.to_string(), JsonValue::Array(arr)))
                .collect(),
        );
        let root = JsonValue::Object(vec![
            ("shift_den".into(), JsonValue::Int(shift_den as i128)),
            ("m_grid".into(), JsonValue::Int(m_grid as i128)),
            ("rho_min".into(), JsonValue::Int(rho_min as i128)),
            ("slices".into(), slices_obj),
        ]);
        if let Some(parent) = Path::new(json_path).parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).unwrap();
            }
        }
        let f = fs::File::create(json_path).unwrap();
        let mut bw = BufWriter::new(f);
        write_json_compact(&mut bw, &root).unwrap();
        eprintln!("[rpp-w] Wrote {}", json_path);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fast_exact_rpp_matches_naive() {
        for &(n, m_grid, shift_den, wp, wq) in &[
            (11usize, 64usize, 8usize, 3i128, 2i128),
            (15, 64, 128, 45, 16),
            (20, 64, 128, 49, 16),
            (20, 64, 128, 10, 1),
        ] {
            let w_hi = Q128::new(wp, wq);
            let fast = precompute_rpp_rad_w_exact(n, m_grid, w_hi);
            for (&(j, k, rho), &(fn_num, fn_den)) in &fast {
                let naive = rpp_rad_w_q(n, j, k, rho, m_grid, w_hi);
                assert_eq!(
                    (fn_num as i128, fn_den as i128),
                    (naive.num, naive.den),
                    "rad mismatch at n={} j={} k={} rho={} W={}/{}",
                    n, j, k, rho, wp, wq
                );
            }
            let fast_rows = compute_slice_with(n, 2, m_grid, w_hi, shift_den);
            let mut naive_cache = HashMap::new();
            for (&k, &(num, den)) in &fast {
                naive_cache.insert(k, Q128 { num: num as i128, den: den as i128 });
            }
            for &(rn, j, s, a) in &fast_rows {
                assert!(rpp_all_ok_w_with(2, rn, j, s, a, m_grid, w_hi, shift_den, Some(&naive_cache)));
                let a_max = shift_den * (rn - j) - (shift_den + 1);
                if a < a_max {
                    assert!(!rpp_all_ok_w_with(2, rn, j, s, a + 1, m_grid, w_hi, shift_den, Some(&naive_cache)));
                }
            }
        }
    }
}
