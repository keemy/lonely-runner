//! Stateful (warm-startable) LP bound for the cover DFS. Packing dual:
//!   max sum_{t in U} y_t  s.t.  sum_{t in A_v} y_t <= 1  (allowed v),  y >= 0.
//! State = condensed simplex tableau (rows = basic vars, cols = nonbasic vars) over the PARENT's
//! times and classes. A child is the same LP with (a) cost 0 on times it already covers (dropping
//! them at the end only lowers loads) and (b) constraints of newly forbidden classes removed (their
//! slack becomes a free variable). The parent's optimal basis stays primal feasible, so the child
//! re-optimises with a primal simplex from there. Soundness never depends on the tableau: the bound
//! is always recomputed from an extracted y >= 0, verified against the child's true constraint set
//! and rescaled by the max load.

pub type F = f32;

#[derive(Clone, Default)]
pub struct LpState {
    pub m: usize,
    pub n: usize,
    pub t: Vec<F>,
    pub b: Vec<F>,
    /// Variable id: `< nt` => `y` of `times[id]`; `>= nt` => slack of `classes[id - nt]` (bit 31 = negated sign).
    pub rowlab: Vec<u32>,
    pub collab: Vec<u32>,
    pub times: Vec<u16>,
    pub classes: Vec<u16>,
    /// Per var id: slack whose constraint was removed.
    pub free: Vec<bool>,
    pub valid: bool,
}

#[allow(dead_code)]
#[derive(Default, Clone, Copy)]
pub struct LpOut {
    pub bound: f64,
    pub pruned: bool,
    pub iters: u32,
    pub optimal: bool,
}

/// Cold start. `times` = uncovered times, `classes` = allowed classes, `has(v, t)` bit test via closure.
pub fn cold(st: &mut LpState, times: &[u16], classes: &[u16], has: &dyn Fn(usize, usize) -> bool) {
    let n = times.len();
    let m = classes.len();
    st.m = m;
    st.n = n;
    st.times = times.to_vec();
    st.classes = classes.to_vec();
    st.t.clear();
    st.t.resize(m * n, 0.0);
    for (i, &v) in classes.iter().enumerate() {
        for (j, &t) in times.iter().enumerate() {
            if has(v as usize, t as usize) {
                st.t[i * n + j] = 1.0;
            }
        }
    }
    st.b.clear();
    st.b.extend((0..m).map(|i| 1.0 + 1e-7 * (((i as u64).wrapping_mul(2654435761) % 100) as F)));
    st.rowlab.clear();
    st.rowlab.extend((0..m).map(|i| (n + i) as u32));
    st.collab.clear();
    st.collab.extend(0..n as u32);
    st.free.clear();
    st.free.resize(n + m, false); // indexed by var id (times then classes)
    st.valid = true;
}

/// Run primal simplex on `st` with costs: `y` of time `t` costs 1 iff `live(t)`; classes with `!allowed(v)` are removed.
/// `verify` gets `y` over `st.times` (0 for non-live) and returns the verified bound.
#[allow(clippy::too_many_arguments)]
pub fn solve(
    st: &mut LpState,
    live: &dyn Fn(usize) -> bool,
    allowed: &dyn Fn(usize) -> bool,
    target: f64,
    maxit: u32,
    verify: &mut dyn FnMut(&[u16], &[f64]) -> f64,
    ybuf: &mut Vec<f64>,
    dbuf: &mut Vec<F>,
    rowk: &mut Vec<F>,
) -> LpOut {
    ybuf.clear();
    let (m, n) = (st.m, st.n);
    let nt = st.times.len();
    // mark removed constraints
    for (ci, &v) in st.classes.iter().enumerate() {
        if !allowed(v as usize) {
            st.free[nt + ci] = true;
        }
    }
    let cost = |id: u32, st: &LpState| -> F {
        if (id as usize) < nt && live(st.times[id as usize] as usize) {
            1.0
        } else {
            0.0
        }
    };
    // reduced costs d_j = c_j - sum_i c_bas(i) T[i][j]
    dbuf.clear();
    dbuf.extend((0..n).map(|j| cost(st.collab[j], st)));
    let mut z: f64 = 0.0;
    for i in 0..m {
        let cb = cost(st.rowlab[i], st);
        if cb != 0.0 {
            z += (cb * st.b[i]) as f64;
            let row = &st.t[i * n..(i + 1) * n];
            for j in 0..n {
                dbuf[j] -= cb * row[j];
            }
        }
    }
    rowk.clear();
    rowk.resize(n, 0.0);
    let thr = target * (1.0 + 2e-8) + 1e-7;
    let mut out = LpOut::default();
    let mut it = 0u32;
    let extract = |st: &LpState, ybuf: &mut Vec<f64>| {
        ybuf.clear();
        ybuf.resize(nt, 0.0);
        for i in 0..m {
            let l = st.rowlab[i] as usize;
            if l < nt && live(st.times[l] as usize) {
                ybuf[l] = (st.b[i] as f64).max(0.0);
            }
        }
    };
    loop {
        if z > thr {
            extract(st, ybuf);
            let bd = verify(&st.times, ybuf);
            out.bound = out.bound.max(bd);
            if bd > target + 1e-9 {
                out.pruned = true;
                out.iters = it;
                return out;
            }
        }
        if it >= maxit {
            break;
        }
        // pricing: Dantzig; free nonbasic slack may move either way
        let mut k = usize::MAX;
        let mut best: F = 1e-6;
        let mut neg = false;
        for j in 0..n {
            let d = dbuf[j];
            if d > best {
                best = d;
                k = j;
                neg = false;
            } else if -d > best && st.free[(st.collab[j] & !(1 << 31)) as usize] {
                best = -d;
                k = j;
                neg = true;
            }
        }
        if k == usize::MAX {
            out.optimal = true;
            break;
        }
        if neg {
            for i in 0..m {
                st.t[i * n + k] = -st.t[i * n + k];
            }
            dbuf[k] = -dbuf[k];
            st.collab[k] |= 1 << 31;
        }
        let mut r = usize::MAX;
        let mut rat = F::INFINITY;
        for i in 0..m {
            if st.free[(st.rowlab[i] & !(1 << 31)) as usize] {
                continue;
            }
            let a = st.t[i * n + k];
            if a > 1e-6 {
                let q = st.b[i] / a;
                if q < rat {
                    rat = q;
                    r = i;
                }
            }
        }
        if r == usize::MAX {
            ybuf.clear();
            out.bound = 0.0;
            out.iters = it;
            st.valid = false;
            return out; // unbounded: let caller decide (no prune)
        }
        let pv = st.t[r * n + k];
        let ip: F = 1.0 / pv;
        for j in 0..n {
            rowk[j] = st.t[r * n + j] * ip;
        }
        rowk[k] = ip;
        let br = st.b[r] * ip;
        for i in 0..m {
            if i == r {
                continue;
            }
            let f = st.t[i * n + k];
            if f == 0.0 {
                continue;
            }
            let row = &mut st.t[i * n..(i + 1) * n];
            for j in 0..n {
                row[j] -= f * rowk[j];
            }
            row[k] = -f * ip;
            st.b[i] -= f * br;
            if st.b[i] < 0.0 && !st.free[(st.rowlab[i] & !(1 << 31)) as usize] {
                st.b[i] = 0.0;
            }
        }
        let dk = dbuf[k];
        for j in 0..n {
            dbuf[j] -= dk * rowk[j];
        }
        dbuf[k] = -dk * ip;
        z += (dk * br) as f64;
        st.t[r * n..(r + 1) * n].copy_from_slice(rowk);
        st.b[r] = br;
        let tmp = st.collab[k];
        st.collab[k] = st.rowlab[r];
        st.rowlab[r] = tmp;
        it += 1;
    }
    extract(st, ybuf);
    let bd = verify(&st.times, ybuf);
    out.bound = out.bound.max(bd);
    out.iters = it;
    out.pruned = out.bound > target + 1e-9;
    out
}

/// Child state from parent, compacted: drop rows whose basic var is the slack of a removed constraint
/// (never used again), and drop nonbasic `y` columns of covered times (fixing `y_t = 0` is w.l.o.g.).
pub fn derive(
    ch: &mut LpState,
    par: &LpState,
    live: &dyn Fn(usize) -> bool,
    allowed: &dyn Fn(usize) -> bool,
) {
    let nt = par.times.len();
    ch.times.clone_from(&par.times);
    ch.classes.clone_from(&par.classes);
    ch.free.clone_from(&par.free);
    for (ci, &v) in par.classes.iter().enumerate() {
        if !allowed(v as usize) {
            ch.free[nt + ci] = true;
        }
    }
    let isfree = |id: u32, ch: &LpState| ch.free[(id & !(1 << 31)) as usize];
    let rows: Vec<usize> = (0..par.m)
        .filter(|&i| !isfree(par.rowlab[i], ch))
        .collect();
    let cols: Vec<usize> = (0..par.n)
        .filter(|&j| {
            let id = par.collab[j];
            !((id as usize) < nt && !live(par.times[id as usize] as usize))
        })
        .collect();
    let (m, n) = (rows.len(), cols.len());
    ch.m = m;
    ch.n = n;
    ch.t.clear();
    ch.t.reserve(m * n);
    for &i in &rows {
        let row = &par.t[i * par.n..(i + 1) * par.n];
        for &j in &cols {
            ch.t.push(row[j]);
        }
    }
    ch.b.clear();
    ch.b.extend(rows.iter().map(|&i| par.b[i]));
    ch.rowlab.clear();
    ch.rowlab.extend(rows.iter().map(|&i| par.rowlab[i]));
    ch.collab.clear();
    ch.collab.extend(cols.iter().map(|&j| par.collab[j]));
    ch.valid = true;
}
