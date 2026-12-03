//! Fast sound LP lower bound for the residual set-cover node.
//! Dual (packing) LP: max sum_t y_t  s.t.  sum_{t in A_v ∩ U} y_t <= 1 for every allowed v, y >= 0.
//! Any feasible y gives  #further speeds >= sum y.  We run a primal simplex on the packing LP
//! (dense condensed tableau, slack start => always primal feasible), so every iterate is a valid
//! bound; exit as soon as the (re-verified, rescaled) bound exceeds `rem`.

pub type F = f32;

pub struct LpScratch {
    t: Vec<F>,
    b: Vec<F>,
    c: Vec<F>,
    rowlab: Vec<i32>,
    pub y: Vec<f64>,
}

impl LpScratch {
    pub fn new() -> Self {
        LpScratch {
            t: Vec::new(),
            b: Vec::new(),
            c: Vec::new(),
            rowlab: Vec::new(),
            y: Vec::new(),
        }
    }
}

#[allow(dead_code)]
#[derive(Default, Clone, Copy, Debug)]
pub struct LpResult {
    pub bound: f64,
    pub iters: u32,
    pub pruned: bool,
    pub m: u32,
    pub nu: u32,
    pub optimal: bool,
}

#[inline]
fn subset(a: &[u64], b: &[u64]) -> bool {
    a.iter().zip(b).all(|(x, y)| x & !y == 0)
}

/// `cols[v]` = bitset over U-indices (`0..nu`) of `A_v ∩ U`, for each allowed `v` with nonempty intersection.
/// `target`: prune iff verified bound > `target` (`= rem`). `early`: stop once pruned. `maxit`: iteration cap.
pub fn lp_bound(
    cols: &[Vec<u64>],
    nu: usize,
    target: f64,
    early: bool,
    maxit: u32,
    s: &mut LpScratch,
) -> LpResult {
    let nw = (nu + 63) / 64;
    // --- row reduction: drop constraints v dominated by (subset of) another kept one
    let mut ord: Vec<usize> = (0..cols.len()).collect();
    let pc: Vec<u32> = cols
        .iter()
        .map(|c| c.iter().map(|w| w.count_ones()).sum())
        .collect();
    ord.sort_by(|&a, &b| pc[b].cmp(&pc[a]));
    let mut keep: Vec<usize> = Vec::with_capacity(cols.len());
    for &v in &ord {
        if pc[v] == 0 {
            continue;
        }
        if keep.iter().any(|&w| subset(&cols[v], &cols[w])) {
            continue;
        }
        keep.push(v);
    }
    let m = keep.len();
    // --- column reduction: t' redundant (y_t' = 0 w.l.o.g.) if cov(t) ⊆ cov(t') for some other kept t
    let mw = (m + 63) / 64;
    let mut cov = vec![0u64; nu * mw];
    for (i, &v) in keep.iter().enumerate() {
        for w in 0..nw {
            let mut bits = cols[v][w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let t = (w << 6) + b;
                cov[t * mw + (i >> 6)] |= 1u64 << (i & 63);
            }
        }
    }
    let cc: Vec<u32> = (0..nu)
        .map(|t| cov[t * mw..(t + 1) * mw].iter().map(|w| w.count_ones()).sum())
        .collect();
    if cc.iter().any(|&x| x == 0) {
        s.y.clear();
        return LpResult {
            bound: f64::INFINITY,
            iters: 0,
            pruned: true,
            m: m as u32,
            nu: nu as u32,
            optimal: true,
        };
    }
    let mut tord: Vec<usize> = (0..nu).collect();
    tord.sort_by(|&a, &b| cc[a].cmp(&cc[b]));
    let mut tk: Vec<usize> = Vec::with_capacity(nu);
    for &t in &tord {
        let ct = &cov[t * mw..(t + 1) * mw];
        if tk.iter().any(|&u| subset(&cov[u * mw..(u + 1) * mw], ct)) {
            continue;
        }
        tk.push(t);
    }
    let n = tk.len();
    // --- tableau m x n (condensed / Tucker form), rows = constraints (basic slack s_i initially)
    s.t.clear();
    s.t.resize(m * n, 0.0);
    for (j, &t) in tk.iter().enumerate() {
        let ct = &cov[t * mw..(t + 1) * mw];
        for w in 0..mw {
            let mut bits = ct[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                s.t[((w << 6) + b) * n + j] = 1.0 as F;
            }
        }
    }
    s.b.clear();
    s.b.extend((0..m).map(|i| 1.0 + 1e-7 * (((i as u64).wrapping_mul(2654435761) % 100) as F)));
    s.c.clear();
    s.c.resize(n, 1.0);
    s.rowlab.clear();
    s.rowlab.extend((0..m).map(|i| (n + i) as i32)); // label < n: y_tk[label]; >= n: slack
    let mut collab: Vec<i32> = (0..n as i32).collect();
    let thr = target * (1.0 + 2e-8) + 1e-7;
    let mut z: f64 = 0.0;
    let mut it = 0u32;
    let mut res = LpResult {
        bound: 0.0,
        iters: 0,
        pruned: false,
        m: m as u32,
        nu: n as u32,
        optimal: false,
    };
    let mut rowk = vec![0 as F; n];
    loop {
        if early && z > thr {
            let bd = {
                let mut yy = std::mem::take(&mut s.y);
                let r = verify(cols, &tk, &s.rowlab, &s.b, nu, n, &mut yy);
                s.y = yy;
                r
            };
            res.bound = res.bound.max(bd);
            if bd > target + 1e-9 {
                res.pruned = true;
                res.iters = it;
                return res;
            }
        }
        if it >= maxit {
            break;
        }
        // Dantzig pricing
        let mut k = usize::MAX;
        let mut best: F = 1e-6;
        for j in 0..n {
            if s.c[j] > best {
                best = s.c[j];
                k = j;
            }
        }
        if k == usize::MAX {
            res.optimal = true;
            break;
        }
        // ratio test
        let mut r = usize::MAX;
        let mut rat = F::INFINITY;
        for i in 0..m {
            let a = s.t[i * n + k];
            if a > 1e-6 {
                let q = s.b[i] / a;
                if q < rat {
                    rat = q;
                    r = i;
                }
            }
        }
        if r == usize::MAX {
            // Bounded LP (every kept column has >= 1 constraint): can only happen from f32 drift.
            // Break out to exact verification rather than pruning without a verified certificate.
            break;
        }
        // pivot (r,k)
        let pv = s.t[r * n + k];
        let ip: F = 1.0 / pv;
        for j in 0..n {
            rowk[j] = s.t[r * n + j] * ip;
        }
        rowk[k] = ip;
        let br = s.b[r] * ip;
        for i in 0..m {
            if i == r {
                continue;
            }
            let f = s.t[i * n + k];
            if f == 0.0 {
                continue;
            }
            let row = &mut s.t[i * n..(i + 1) * n];
            for j in 0..n {
                row[j] -= f * rowk[j];
            }
            row[k] = -f * ip;
            s.b[i] -= f * br;
            if s.b[i] < 0.0 as F {
                s.b[i] = 0.0;
            }
        }
        let ck = s.c[k];
        for j in 0..n {
            s.c[j] -= ck * rowk[j];
        }
        s.c[k] = -ck * ip;
        z += (ck * br) as f64;
        s.t[r * n..(r + 1) * n].copy_from_slice(&rowk);
        s.b[r] = br;
        // swap labels
        let tmp = collab[k];
        collab[k] = s.rowlab[r];
        s.rowlab[r] = tmp;
        it += 1;
    }
    let bd = {
        let mut yy = std::mem::take(&mut s.y);
        let r = verify(cols, &tk, &s.rowlab, &s.b, nu, n, &mut yy);
        s.y = yy;
        r
    };
    res.bound = res.bound.max(bd);
    res.iters = it;
    res.pruned = res.bound > target + 1e-9;
    res
}

/// Extract `y` (basic `y`'s get rhs, rest 0), verify against ALL original constraints, rescale.
fn verify(
    cols: &[Vec<u64>],
    tk: &[usize],
    rowlab: &[i32],
    b: &[F],
    nu: usize,
    n: usize,
    y: &mut Vec<f64>,
) -> f64 {
    y.clear();
    y.resize(nu, 0.0);
    for (i, &l) in rowlab.iter().enumerate() {
        if l >= 0 && (l as usize) < n {
            let v = (b[i] as f64).max(0.0);
            y[tk[l as usize]] = v;
        }
    }
    let sum: f64 = y.iter().sum();
    let mut mx = 0f64;
    for c in cols {
        let mut load = 0f64;
        for (w, &word) in c.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let bb = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                load += y[(w << 6) + bb];
            }
        }
        if load > mx {
            mx = load;
        }
    }
    if mx <= 0.0 {
        return 0.0;
    }
    let sc = (1.0 - 1e-12) / mx;
    for v in y.iter_mut() {
        *v *= sc;
    }
    sum * sc
}
