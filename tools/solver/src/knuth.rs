//! Knuth random-probe estimator of the size of the level-1 cover DFS tree (mirrors solver.rs:
//! split region without cuts for depth < 1+split, then cover_dfs with CAP=2 + look-ahead).
use crate::bitset::BitSet;
use crate::math::{CoverTables, MAX_N};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, k: usize) -> usize {
        ((self.next() >> 11) % (k as u64)) as usize
    }
}

fn mrv(ct: &CoverTables, covered: &BitSet, forb: &BitSet) -> Option<(usize, u32)> {
    let mut best_t = usize::MAX;
    let mut best_deg = u32::MAX;
    for w in 0..ct.nw {
        let mut u = ct.full.w[w] & !covered.w[w];
        while u != 0 {
            let b = u.trailing_zeros() as usize;
            u &= u - 1;
            let t = (w << 6) + b;
            let d = ct.coverer_bits[t].count_and_not(forb, ct.cov_nw);
            if d < best_deg {
                best_deg = d;
                best_t = t;
                if d <= 1 {
                    return Some((t, d));
                }
            }
        }
    }
    if best_t == usize::MAX { None } else { Some((best_t, best_deg)) }
}


#[allow(dead_code)]
pub struct Ord {
    pub lvl: u32,
    pub t0: usize,
    pub root_rank: Vec<u16>,
    pub inv: Vec<u32>,
    pub rank1: Vec<Vec<u16>>,
    pub fr: Vec<Vec<BitSet>>, // fr[rho][v] = F_v for root subtree rho (O3)
}
#[inline(always)]
fn fold(x: u64, p: u64) -> usize { let r = (x % p) as usize; let p = p as usize; if r * 2 > p { p - r } else { r } }
impl Ord {
    pub fn new(ct: &CoverTables, lvl: u32) -> Self {
        let half = ct.half; let p = ct.p as u64;
        let mut root_rank = vec![u16::MAX; half + 1];
        let mut inv = vec![0u32; half + 1];
        let t0 = mrv(ct, &ct.masks[1], &BitSet::ZERO).map(|x| x.0).unwrap_or(usize::MAX);
        let mut rank1 = Vec::new(); let mut fr = Vec::new();
        if lvl >= 1 && t0 != usize::MAX {
            for (i, &v) in ct.coverers[t0].iter().enumerate() { root_rank[v as usize] = i as u16; }
            for v in 1..=half {
                inv[v] = crate::math::mod_inv(v as u32, ct.p).unwrap_or(0);
            }
            let mut f = BitSet::ZERO;
            for (rho, &r16) in ct.coverers[t0].iter().enumerate() {
                let r = r16 as usize;
                let mut rk = vec![u16::MAX; half + 1];
                if lvl >= 4 {
                    let cov = ct.masks[1].or(&ct.masks[r], ct.nw);
                    if let Some((t, _)) = mrv(ct, &cov, &f) { for (i, &v16) in ct.coverers[t].iter().enumerate() { rk[v16 as usize] = i as u16; } }
                }
                rank1.push(rk);
                if lvl >= 3 {
                    let rs = &ct.coverers[t0][..rho];
                    let mut tab = vec![BitSet::ZERO; half + 1];
                    for v in 1..=half {
                        if inv[v] == 0 { continue; }
                        let mut b = BitSet::ZERO;
                        for &q in rs {
                            b.set(fold(v as u64 * q as u64, p));
                            if inv[q as usize] != 0 {
                                b.set(fold(v as u64 * inv[q as usize] as u64, p));
                            }
                        }
                        tab[v] = b;
                    }
                    fr.push(tab);
                }
                f.set(r);
            }
        }
        Ord { lvl, t0, root_rank, inv, rank1, fr }
    }
    /// pairs/triples involving index >= lo; true = cut
    fn cut(&self, p: u64, acc: &[u32; MAX_N], depth: usize, lo: usize) -> bool {
        if self.lvl == 0 || depth < 2 { return false; }
        let rho = self.root_rank[acc[1] as usize];
        for j in lo.max(1)..depth {
            let invn = self.inv[acc[j] as usize] as u64;
            for i in 0..j {
                if invn != 0 && self.root_rank[fold(acc[i] as u64 * invn, p)] < rho { return true; }
                let invi = self.inv[acc[i] as usize] as u64;
                if invi != 0 && self.root_rank[fold(acc[j] as u64 * invi, p)] < rho { return true; }
            }
        }
        if self.lvl >= 4 && depth >= 3 {
            let rk = &self.rank1[rho as usize]; let sigma = rk[acc[2] as usize];
            if sigma != u16::MAX {
                for si in 0..depth {
                    let s = acc[si] as u64;
                    if s == 1 { continue; }
                    let invs = self.inv[s as usize] as u64;
                    if invs == 0 { continue; }
                    let b = fold(s * acc[1] as u64, p) as u32;
                    let mut has_b = false; let mut bnew = false;
                    for i in 0..depth { if acc[i] == b { has_b = true; if i >= lo { bnew = true; } } }
                    if !has_b { continue; }
                    let a_lo = if si >= lo || bnew { 0 } else { lo };
                    for ai in a_lo..depth { if rk[fold(acc[ai] as u64 * invs, p)] < sigma { return true; } }
                }
            }
        }
        false
    }
}

pub struct ProbeOut {
    pub nodes: [f64; MAX_N + 2],
    pub l1: f64,
    pub leaf: Option<([u32; MAX_N], f64)>,
}

#[allow(dead_code)]
pub fn probe(ct: &CoverTables, n: usize, split: usize, seed: u64) -> ProbeOut { probe_o(ct, n, split, seed, None) }
pub fn probe_o(ct: &CoverTables, n: usize, split: usize, seed: u64, ord: Option<&Ord>) -> ProbeOut {
    let mut rng = Rng(seed | 1);
    for _ in 0..4 { rng.next(); }
    let mut out = ProbeOut { nodes: [0.0; MAX_N + 2], l1: 0.0, leaf: None };
    let mut acc = [0u32; MAX_N];
    acc[0] = 1;
    let mut rem = n - 1;
    let mut covered = ct.masks[1];
    let mut forb = BitSet::ZERO;
    let mut depth = 1usize;
    let mut w = 1.0f64;
    let target = 1 + split.min(n - 1).max(1);
    let mut kids: Vec<(usize, BitSet)> = Vec::with_capacity(640);
    let mut entered = false;
    let pp = ct.p as u64;
    loop {
        kids.clear();
        let in_split = depth < target && rem > 1;
        if !in_split {
            if let Some(o) = ord {
                if !entered {
                    if o.cut(pp, &acc, depth, 0) { return out; }
                    if o.lvl >= 3 && depth >= 2 { let rho = o.root_rank[acc[1] as usize] as usize; for j in 0..depth { forb = forb.or(&o.fr[rho][acc[j] as usize], ct.cov_nw); } }
                }
            }
            out.nodes[depth] += w;
            if let Some(o) = ord { if entered && o.cut(pp, &acc, depth, depth - 1) { return out; } }
            entered = true;
            if rem == 0 {
                if ct.full.is_subset_of(&covered, ct.nw) { out.l1 += w; out.leaf = Some((acc, w)); }
                return out;
            }
            if rem == 1 {
                let uncov = ct.full.and_not(&covered, ct.nw);
                let mut cand: Vec<u32> = Vec::new();
                if let Some(t) = ct.full.first_diff(&covered, ct.nw) {
                    for &v16 in &ct.coverers[t] {
                        let v = v16 as usize;
                        if !forb.test(v) && uncov.is_subset_of(&ct.masks[v], ct.nw) { cand.push(v as u32); }
                    }
                } else {
                    for v in 1..=ct.half { if !forb.test(v) { cand.push(v as u32); } }
                }
                let c = cand.len();
                out.l1 += w * c as f64;
                if c > 0 { let mut a = acc; a[depth] = cand[rng.below(c)]; out.leaf = Some((a, w * c as f64)); }
                return out;
            }
        }
        // capacity cuts (only in cover_dfs region)
        let mut need = 0u32;
        let mut cv = [0u16; 641];
        let mut top = [0u32; MAX_N];
        let have_cap = !in_split;
        if have_cap {
            let uncov = ct.full.and_not(&covered, ct.nw);
            for i in 0..ct.nw { need += uncov.w[i].count_ones(); }
            for v in 1..=ct.half {
                if forb.test(v) { continue; }
                let m = &ct.masks[v];
                let mut c = 0u32;
                for i in 0..ct.nw { c += (m.w[i] & uncov.w[i]).count_ones(); }
                cv[v] = c as u16;
                if c > top[rem - 1] {
                    let mut j = rem - 1;
                    while j > 0 && top[j - 1] < c { top[j] = top[j - 1]; j -= 1; }
                    top[j] = c;
                }
            }
            let tot: u32 = top[..rem].iter().sum();
            if tot < need { return out; }
            if rem >= 3 {
                let mut lb = 0f64;
                for ww in 0..ct.nw {
                    let mut bits = uncov.w[ww];
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        let t = (ww << 6) + b;
                        let mut mx = 0u16;
                        for &v16 in &ct.coverers[t] { let c = cv[v16 as usize]; if c > mx { mx = c; } }
                        if mx == 0 { return out; }
                        lb += 1.0 / (mx as f64);
                    }
                }
                if lb > rem as f64 + 1e-9 { return out; }
            }
        }
        match mrv(ct, &covered, &forb) {
            Some((t, deg)) => {
                if deg == 0 { return out; }
                let mut cf = forb;
                for &v16 in &ct.coverers[t] {
                    let v = v16 as usize;
                    if cf.test(v) { continue; }
                    if have_cap {
                        let need2 = need - cv[v] as u32;
                        let ub: u32 = top[..rem - 1].iter().sum();
                        if need2 > ub { cf.set(v); continue; }
                    }
                    kids.push((v, cf));
                    cf.set(v);
                }
                if kids.is_empty() { return out; }
                let i = rng.below(kids.len());
                w *= kids.len() as f64;
                let (v, f) = kids[i];
                covered = covered.or(&ct.masks[v], ct.nw);
                forb = f;
                if let Some(o) = ord { if o.lvl >= 3 && entered && depth >= 2 { forb = forb.or(&o.fr[o.root_rank[acc[1] as usize] as usize][v], ct.cov_nw); } }
                acc[depth] = v as u32;
            }
            None => {
                let mut cf = forb;
                for v in 1..=ct.half { if !cf.test(v) { kids.push((v, cf)); cf.set(v); } }
                if kids.is_empty() { return out; }
                let i = rng.below(kids.len());
                w *= kids.len() as f64;
                forb = kids[i].1;
                acc[depth] = kids[i].0 as u32;
            }
        }
        rem -= 1;
        depth += 1;
    }
}

pub fn run(n: usize, p: u32, probes: u64, threads: usize, seed: u64) {
    let ct = CoverTables::new(n, p);
    let split: usize = std::env::var("LR_SPLIT_DEPTH").ok().and_then(|x| x.parse().ok()).unwrap_or(2);
    let lvl: u32 = std::env::var("LR_ORDERLY").ok().and_then(|x| x.parse().ok()).unwrap_or(0);
    let ordv = Ord::new(&ct, lvl);
    let per = probes / threads as u64;
    let res: Vec<(Vec<f64>, f64, f64, f64)> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads).map(|th| {
            let ct = &ct;
            let ordr = if lvl > 0 { Some(&ordv) } else { None };
            s.spawn(move || {
                let mut nd = vec![0f64; MAX_N + 2];
                let (mut l1, mut sum, mut sq) = (0f64, 0f64, 0f64);
                for i in 0..per {
                    let sd = seed.wrapping_mul(0x9E3779B97F4A7C15) ^ ((th as u64) << 40) ^ i.wrapping_mul(0xD1B54A32D192ED03);
                    let o = probe_o(ct, n, split, sd, ordr);
                    let tot: f64 = o.nodes.iter().sum();
                    for d in 0..MAX_N + 2 { nd[d] += o.nodes[d]; }
                    l1 += o.l1; sum += tot; sq += tot * tot;
                }
                (nd, l1, sum, sq)
            })
        }).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let m = (per * threads as u64) as f64;
    let mut nd = vec![0f64; MAX_N + 2];
    let (mut l1, mut sum, mut sq) = (0f64, 0f64, 0f64);
    for (a, b, c, d) in res { for i in 0..nd.len() { nd[i] += a[i]; } l1 += b; sum += c; sq += d; }
    let mean = sum / m;
    let var = (sq / m - mean * mean).max(0.0);
    let se = (var / m).sqrt();
    print!("KNUTH n={} p={} probes={} nodes={:.4e} se={:.2e} rel_se={:.3} l1={:.3e} depth:", n, p, m as u64, mean, se, se / mean, l1 / m);
    for d in 0..n + 1 { if nd[d] > 0.0 { print!(" {}:{:.2e}", d, nd[d] / m); } }
    println!();
}

/// Knuth importance-sampled lift-cost & survivor estimator (`klift`):
/// runs `probe_o`, and whenever a probe hits a level-1 cover leaf `(acc, w)`, evaluates the full
/// lift chain on that leaf to produce unbiased estimates of `l1_canon`, `lifts`, `lift_time`,
/// `survivors`, and `non_tight_survivors` (for stage-1 Idea B chain selection & lift-share sizing).
pub fn run_lift(
    n: usize,
    p: u32,
    steps: &[u32],
    use_ext: bool,
    probes: u64,
    threads: usize,
    seed: u64,
) {
    let ct = CoverTables::new(n, p);
    let split: usize = std::env::var("LR_SPLIT_DEPTH").ok().and_then(|x| x.parse().ok()).unwrap_or(2);
    let mut lvl: u32 = std::env::var("LR_ORDERLY").ok().and_then(|x| x.parse().ok()).unwrap_or(0);
    if lvl >= 4 && split < 2 {
        lvl = 3;
    }
    let leaf_dedupe = lvl >= 1
        && std::env::var("LR_ORDERLY_LEAF")
            .map(|x| x != "0" && !x.is_empty())
            .unwrap_or(false);
    let ordv = Ord::new(&ct, lvl);
    let eval = crate::solver::LiftEvaluator::new(n, p, steps, use_ext, lvl, leaf_dedupe);
    let per = (probes / threads as u64).max(1);
    let t_start = std::time::Instant::now();

    let res: Vec<(f64, f64, f64, f64, f64, f64, f64, f64, u64, u64)> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads)
            .map(|th| {
                let ct = &ct;
                let ordr = if lvl > 0 { Some(&ordv) } else { None };
                let eval = &eval;
                s.spawn(move || {
                    let (mut sum_nodes, mut sum_l1, mut sum_l1_canon) = (0f64, 0f64, 0f64);
                    let (mut sum_lifts, mut sum_lift_ns, mut sum_surv, mut sum_nontight) =
                        (0f64, 0f64, 0f64, 0f64);
                    let mut sum_lift_ns_sq = 0f64;
                    let (mut hits, mut canon_hits) = (0u64, 0u64);
                    for i in 0..per {
                        let sd = seed.wrapping_mul(0x9E3779B97F4A7C15)
                            ^ ((th as u64) << 40)
                            ^ i.wrapping_mul(0xD1B54A32D192ED03);
                        let o = probe_o(ct, n, split, sd, ordr);
                        sum_nodes += o.nodes.iter().sum::<f64>();
                        sum_l1 += o.l1;
                        if let Some((acc, w)) = o.leaf {
                            hits += 1;
                            let ls = eval.eval_leaf(&acc, 10_000);
                            if ls.canonical {
                                canon_hits += 1;
                                sum_l1_canon += w;
                            }
                            let wlifts = w * (ls.lifts as f64);
                            let wns = w * (ls.elapsed_ns as f64);
                            sum_lifts += wlifts;
                            sum_lift_ns += wns;
                            sum_lift_ns_sq += wns * wns;
                            sum_surv += w * (ls.survivors as f64);
                            sum_nontight += w * (ls.non_tight as f64);
                        }
                    }
                    (
                        sum_nodes,
                        sum_l1,
                        sum_l1_canon,
                        sum_lifts,
                        sum_lift_ns,
                        sum_lift_ns_sq,
                        sum_surv,
                        sum_nontight,
                        hits,
                        canon_hits,
                    )
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let m = (per * threads as u64) as f64;
    let (mut sn, mut sl1, mut sl1c, mut slifts, mut sns, mut sns2, mut ssurv, mut snt) =
        (0f64, 0f64, 0f64, 0f64, 0f64, 0f64, 0f64, 0f64);
    let (mut hits, mut chits) = (0u64, 0u64);
    for r in res {
        sn += r.0;
        sl1 += r.1;
        sl1c += r.2;
        slifts += r.3;
        sns += r.4;
        sns2 += r.5;
        ssurv += r.6;
        snt += r.7;
        hits += r.8;
        chits += r.9;
    }
    let lift_core_s = (sns / m) * 1e-9;
    let lift_se_s = (((sns2 / m - (sns / m) * (sns / m)).max(0.0)) / m).sqrt() * 1e-9;
    let us_per_canon = if sl1c > 0.0 { (sns / sl1c) * 1e-3 } else { 0.0 };
    println!(
        "KLIFT n={} p={} ell={} ell_fix={} O={} leaf={} probes={} ({:.2}s) leaf_hits={}/{} \
         nodes={:.3e} l1_raw={:.3e} l1_canon={:.3e} lifts={:.3e} lift_core_s={:.3e}±{:.2e} \
         us_per_l1={:.2} surv={:.3e} non_tight={:.3e}",
        n,
        p,
        eval.ell(),
        eval.ell_fix(),
        lvl,
        if leaf_dedupe { 1 } else { 0 },
        m as u64,
        t_start.elapsed().as_secs_f64(),
        chits,
        hits,
        sn / m,
        sl1 / m,
        sl1c / m,
        slifts / m,
        lift_core_s,
        lift_se_s,
        us_per_canon,
        ssurv / m,
        snt / m,
    );
}

