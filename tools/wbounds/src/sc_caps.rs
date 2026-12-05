//! Exact profile-level SC/SCP Gram-determinant cap generator & verifier (`RelationCaps*`).
//!
//! Adapted with MIT attribution from David H. Silver (`github.com/silverdavi/lonely-runner`,
//! Zenodo `10.5281/zenodo.24822932`).

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::thread;
use std::time::Instant;

use crate::bigint::BigUint;

pub fn riesz_delta_lo(n: usize) -> Option<(u64, u64)> {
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

pub fn g_full(r: usize, a: usize) -> u128 {
    if a % 2 == 0 {
        (a as u128 - 1).pow(r as u32)
    } else {
        (a as u128) * (a as u128 - 2).pow((r - 1) as u32)
    }
}

#[inline]
fn r6_eig_ok(j: usize, prod_all: u128, t: u128, l: u128) -> bool {
    if l > 1000 {
        return false;
    }
    if j == 1 {
        return true;
    }
    // Check L * (1000*j - L)^(j-1) * prod_all <= T * 1000^j * (j-1)^(j-1) in BigUint to prevent any overflow!
    let lhs = BigUint::from_u128(l)
        .mul(&BigUint::from_u128(1000 * j as u128 - l).pow((j - 1) as u32))
        .mul(&BigUint::from_u128(prod_all));
    let rhs = BigUint::from_u128(t)
        .mul(&BigUint::from_u64(1000).pow(j as u32))
        .mul(&BigUint::from_u64((j - 1) as u64).pow((j - 1) as u32));
    lhs <= rhs
}

pub fn r6_eig_l(j: usize, prod_all: u128, t: u128) -> u128 {
    if j <= 1 {
        return 1000;
    }
    let mut lo = 0u128;
    let mut hi = 1000u128;
    for _ in 0..11 {
        if lo < hi {
            let mid = (lo + hi + 1) / 2;
            if r6_eig_ok(j, prod_all, t, mid) {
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
    l: u128,
    rem: u128,
    b: u128,
    t: u128,
    prod_all: u128,
    par: bool,
) -> u128 {
    if s.is_empty() {
        return if par { 1 } else { 0 };
    }
    let si = s[0] as u128;
    let rest = &s[1..];
    let mut acc = r6_count_odd_aux(rest, l, rem, b, t, prod_all, par);
    let mut c: u128 = 1;
    loop {
        let term = l.saturating_mul(si).saturating_mul(c).saturating_mul(c);
        if term <= rem {
            let c2tsi = c
                .checked_mul(c)
                .and_then(|x| x.checked_mul(t))
                .and_then(|x| x.checked_mul(si));
            let bpa = b.checked_mul(prod_all);
            let ok = match (c2tsi, bpa) {
                (Some(lv), Some(rv)) => lv <= rv,
                _ => {
                    BigUint::from_u128(c)
                        .pow(2)
                        .mul(&BigUint::from_u128(t))
                        .mul(&BigUint::from_u128(si))
                        <= BigUint::from_u128(b).mul(&BigUint::from_u128(prod_all))
                }
            };
            if ok {
                acc += 2 * r6_count_odd_aux(rest, l, rem - term, b, t, prod_all, par ^ (c % 2 == 1));
                c += 1;
                continue;
            }
        }
        break;
    }
    acc
}

pub fn r6_abel_sum(n_odd: usize, dn: u64, dd: u64, m_vals: &[u128]) -> BigUint {
    let mut acc = BigUint::zero();
    let mut idx = 0usize;
    let mut w = 3usize;
    while w <= n_odd {
        let mw = BigUint::from_u128(m_vals[idx]);
        if w < n_odd {
            let coeff = 3 * dn as u64 + (3 * w as u64 - 2) * dd;
            let term = mw
                .mul_u64(coeff)
                .shl(n_odd - w - 2);
            acc = acc.add(&term);
        } else {
            let coeff = dn as u64 + (w as u64) * dd;
            let term = mw.mul_u64(coeff);
            acc = acc.add(&term);
        }
        idx += 1;
        w += 2;
    }
    acc
}

fn binom_u128(n: usize, k: usize) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut res = 1u128;
    for i in 0..k {
        res = res * (n - i) as u128 / (i + 1) as u128;
    }
    res
}

pub fn cum_k_bounds(a: usize, s: &[usize]) -> Vec<u128> {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let mut out = Vec::new();
    let mut sup_acc: u128 = 0;
    let mut w = 3usize;
    while w <= n_odd {
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 {
            out.push(0);
        } else {
            let pow2 = 1u128 << jw;
            let c_u = pow2.min(2 * binom_u128(a, w));
            sup_acc = sup_acc.saturating_add(c_u);
            out.push(pow2.min(sup_acc));
        }
        w += 2;
    }
    out
}

pub fn check_seq_scp(n: usize, a: usize, s: &[usize], t: u128, use_sc: bool) -> bool {
    let mut p = 1u128;
    for &x in s {
        p *= x as u128;
    }
    if p <= t {
        return true;
    }
    let (dn, dd) = riesz_delta_lo(n).expect("missing rieszDelta for n");
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let rhs = BigUint::from_u64(dn).shl(n_odd);
    let cu_list = cum_k_bounds(a, s);
    if r6_abel_sum(n_odd, dn, dd, &cu_list) <= rhs {
        return true;
    }
    if !use_sc || 4 * t < p {
        return false;
    }
    let r = s.len();
    let mut ls = vec![0u128; r + 1];
    for j in 1..=r {
        ls[j] = r6_eig_l(j, p, t);
    }
    let mut md1 = Vec::with_capacity(cu_list.len());
    let mut idx = 0usize;
    let mut w = 3usize;
    while w <= n_odd {
        let jw = s.iter().filter(|&&x| x <= w).count();
        let cu = cu_list[idx];
        if jw == 0 {
            md1.push(0);
        } else {
            let l = ls[jw];
            if l == 0 {
                md1.push(cu);
            } else {
                let cnt = r6_count_odd_aux(&s[..jw], l, 1000 * w as u128, w as u128, t, p, false);
                md1.push(cu.min(cnt));
            }
        }
        idx += 1;
        w += 2;
    }
    r6_abel_sum(n_odd, dn, dd, &md1) <= rhs
}

pub fn find_scp_cap(n: usize, r: usize, a: usize, use_sc: bool) -> (u128, u128, u64) {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let mut best_pure = 0u128;
    let mut leaves = 0u64;

    fn dfs_pure(
        n: usize,
        r: usize,
        a: usize,
        rem: usize,
        max_w: usize,
        sum_sf: usize,
        prod_sf: u128,
        rev_s: &mut Vec<usize>,
        best_pure: &mut u128,
        leaves: &mut u64,
    ) {
        if rem == 0 {
            *leaves += 1;
            if sum_sf < a || prod_sf <= *best_pure {
                return;
            }
            let mut s: Vec<usize> = rev_s.iter().rev().copied().collect();
            if a % 2 == 1 && r >= 2 && s[r - 2] == a {
                return;
            }
            if !check_seq_scp(n, a, &mut s, 0, false) && prod_sf > *best_pure {
                *best_pure = prod_sf;
            }
            return;
        }
        let max_poss = prod_sf.saturating_mul((max_w as u128).saturating_pow(rem as u32));
        if max_poss <= *best_pure || sum_sf + rem * max_w < a {
            return;
        }
        let mut w = max_w;
        while w >= 3 {
            rev_s.push(w);
            dfs_pure(n, r, a, rem - 1, w, sum_sf + w, prod_sf * w as u128, rev_s, best_pure, leaves);
            rev_s.pop();
            if w <= 3 {
                break;
            }
            w -= 2;
        }
    }

    let mut rev_s = Vec::with_capacity(r);
    dfs_pure(n, r, a, r, n_odd, 0, 1, &mut rev_s, &mut best_pure, &mut leaves);
    if !use_sc || best_pure == 0 {
        return (best_pure, best_pure, leaves);
    }

    let t_min_needed = (best_pure + 3) / 4;
    let mut cands_set = std::collections::BTreeSet::new();
    cands_set.insert(best_pure);
    let mut surv_ge: Vec<(u128, Vec<usize>)> = Vec::new();

    fn dfs_sc(
        n: usize,
        r: usize,
        a: usize,
        rem: usize,
        max_w: usize,
        sum_sf: usize,
        prod_sf: u128,
        t_min_needed: u128,
        best_pure: u128,
        rev_s: &mut Vec<usize>,
        surv_ge: &mut Vec<(u128, Vec<usize>)>,
        cands_set: &mut std::collections::BTreeSet<u128>,
    ) {
        if rem == 0 {
            if sum_sf < a || prod_sf < t_min_needed {
                return;
            }
            let s: Vec<usize> = rev_s.iter().rev().copied().collect();
            if a % 2 == 1 && r >= 2 && s[r - 2] == a {
                return;
            }
            if !check_seq_scp(n, a, &s, 0, false) {
                if prod_sf <= best_pure {
                    cands_set.insert(prod_sf);
                }
                surv_ge.push((prod_sf, s));
            }
            return;
        }
        let max_poss = prod_sf.saturating_mul((max_w as u128).saturating_pow(rem as u32));
        if max_poss < t_min_needed || sum_sf + rem * max_w < a {
            return;
        }
        let mut w = max_w;
        while w >= 3 {
            rev_s.push(w);
            dfs_sc(n, r, a, rem - 1, w, sum_sf + w, prod_sf * w as u128, t_min_needed, best_pure, rev_s, surv_ge, cands_set);
            rev_s.pop();
            if w <= 3 {
                break;
            }
            w -= 2;
        }
    }

    dfs_sc(n, r, a, r, n_odd, 0, 1, t_min_needed, best_pure, &mut rev_s, &mut surv_ge, &mut cands_set);
    let cands: Vec<u128> = cands_set.into_iter().collect();
    let mut best_sc = best_pure;
    if cands.len() <= 40 {
        for &t in &cands {
            if t * 4 < best_pure {
                continue;
            }
            if surv_ge.iter().filter(|(p, _)| *p > t).all(|(_, s)| check_seq_scp(n, a, s, t, true)) {
                best_sc = t;
                break;
            }
        }
    } else {
        let mut lo = 0usize;
        let mut hi = cands.len() - 1;
        while lo < hi {
            let mid = (lo + hi) / 2;
            let t = cands[mid];
            if t * 4 >= best_pure && surv_ge.iter().filter(|(p, _)| *p > t).all(|(_, s)| check_seq_scp(n, a, s, t, true)) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        best_sc = cands[lo];
    }
    (best_pure, best_sc, leaves)
}

pub fn compute_caps_parallel(
    ns: &[usize],
    r_lo: usize,
    r_hi: usize,
    use_sc: bool,
    workers: usize,
) -> BTreeMap<(usize, usize, usize), (u128, u128)> {
    let mut jobs = Vec::new();
    for &n in ns {
        for r in r_lo..=r_hi {
            for a in (r + 1)..=n {
                jobs.push((n, r, a));
            }
        }
    }
    let w = workers.max(1).min(jobs.len().max(1));
    let mut results: Vec<Option<(usize, usize, usize, u128, u128)>> = vec![None; jobs.len()];
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let mutex = std::sync::Mutex::new(&mut results);
    thread::scope(|s| {
        for _ in 0..w {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= jobs.len() {
                    break;
                }
                let (n, r, a) = jobs[idx];
                let (p, sc, _) = find_scp_cap(n, r, a, use_sc);
                let mut g = mutex.lock().unwrap();
                g[idx] = Some((n, r, a, p, sc));
            });
        }
    });
    let mut map = BTreeMap::new();
    for item in results.into_iter().flatten() {
        map.insert((item.0, item.1, item.2), (item.3, item.4));
    }
    map
}

fn parse_lean_sccap(txt: &str, ns: &[usize]) -> BTreeMap<(usize, usize, usize), u128> {
    let mut out = BTreeMap::new();
    for &n in ns {
        let marker = format!("def scCap{}", n);
        let part = txt.split(&marker).nth(1).unwrap().split("def ").next().unwrap();
        for line in part.lines() {
            let t = line.trim();
            if let Some(rest) = t.strip_prefix('|') {
                if let Some((r_str, rhs)) = rest.split_once("=> lookupCap a [") {
                    let r: usize = r_str.trim().parse().unwrap();
                    let list_str = rhs.split(']').next().unwrap();
                    let mut cur = list_str;
                    while let Some(p0) = cur.find('(') {
                        let p1 = cur[p0 + 1..].find(')').unwrap() + p0 + 1;
                        let parts: Vec<&str> = cur[p0 + 1..p1].split(',').collect();
                        let a: usize = parts[0].trim().parse().unwrap();
                        let cap: u128 = parts[1].trim().parse().unwrap();
                        out.insert((n, r, a), cap);
                        cur = &cur[p1 + 1..];
                    }
                }
            }
        }
    }
    out
}

pub fn emit_relation_caps_low_lean(
    caps: &BTreeMap<(usize, usize, usize), (u128, u128)>,
    ns: &[usize],
    r_lo: usize,
    r_hi: usize,
) -> String {
    let mut out = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import LonelyRunner.Sieve.RelationCaps".to_string());
    out.push("public import LonelyRunner.Sieve.RelationRankLow".to_string());
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    out.push("# Lower-`k` Profile-Level SC/SCP Gram-Determinant Caps (`n = 13..16`, `k = 14..17`)".to_string());
    out.push(String::new());
    out.push("Generated deterministically by `tools/wbounds` (`lr-wbounds sc-caps`), reusing".to_string());
    out.push("`LonelyRunner.RelationCaps.checkCapRowRange` / `rankR_det_le_of_checkProfileSC`".to_string());
    out.push("and `rieszDelta_{thirteen..sixteen}_ge`.".to_string());
    out.push(String::new());
    out.push("All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,".to_string());
    out.push("zero `sorry`, zero `native_decide`, and zero warnings.".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push("namespace LonelyRunner.RelationCapsLow".to_string());
    out.push(String::new());
    out.push("open scoped BigOperators Matrix".to_string());
    out.push("open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps".to_string());
    out.push(String::new());

    for &n in ns {
        out.push(format!("def scCap{} (r a : ℕ) : ℕ :=", n));
        out.push("  match r with".to_string());
        let r_start = if n <= 14 { 3 } else { r_lo.max(4) };
        let r_end = r_hi.min(n - 1);
        for r in r_start..=r_end {
            let entries: Vec<String> = ((r + 1)..=n)
                .map(|a| format!("({}, {})", a, caps[&(n, r, a)].1))
                .collect();
            out.push(format!("  | {} => lookupCap a [{}]", r, entries.join(", ")));
        }
        out.push("  | _ => 0".to_string());
        out.push(String::new());
    }

    let riesz_names = |n: usize| -> (&'static str, u64, u64) {
        match n {
            13 => ("rieszDelta_thirteen_ge", 3097, 1000),
            14 => ("rieszDelta_fourteen_ge", 4066, 1000),
            15 => ("rieszDelta_fifteen_ge", 5137, 1000),
            16 => ("rieszDelta_sixteen_ge", 6308, 1000),
            _ => panic!("unsupported n={}", n),
        }
    };

    for &n in ns {
        let (rthm, dn, dd) = riesz_names(n);
        let r_start = if n <= 14 { 3 } else { r_lo.max(4) };
        let r_end = r_hi.min(n - 1);
        for r in r_start..=r_end {
            out.push(format!(
                "theorem scCap{}_r{}_ok : checkCapRowRange {} {} {} {} scCap{} = true := by decide +kernel",
                n, r, n, r, dn, dd, n
            ));
        }
        out.push(String::new());
        out.push(format!(
            "theorem checkProfileSC_scCap{} {{r a : ℕ}} (hrlo : {} ≤ r) (hrhi : r ≤ {}) (hra : r + 1 ≤ a) (han : a ≤ {}) :",
            n, r_start, r_end, n
        ));
        out.push(format!(
            "    checkProfileSC r a (scCap{} r a) {} {} = true := by",
            n, dn, dd
        ));
        let ors: Vec<String> = (r_start..=r_end).map(|r| format!("r = {}", r)).collect();
        out.push(format!("  have hcases : {} := by omega", ors.join(" ∨ ")));
        let rfls = vec!["rfl"; r_end - r_start + 1].join(" | ");
        out.push(format!("  rcases hcases with {}", rfls));
        for r in r_start..=r_end {
            out.push(format!("  · exact checkProfileSC_of_rowRange scCap{}_r{}_ok hra han", n, r));
        }
        out.push(String::new());
        out.push(format!(
            "/-- Unconditional Gram-determinant bound at `n = {}` for any greedy basis of rank `r ∈ {}..{}` and support `a ∈ r+1..{}`. -/",
            n, r_start, r_end, n
        ));
        out.push(format!(
            "theorem rankR_det_le_scCap{} {{a r : ℕ}} (hrlo : {} ≤ r) (hrhi : r ≤ {}) (hra : r + 1 ≤ a) (han : a ≤ {})",
            n, r_start, r_end, n
        ));
        out.push(format!("    {{v : Fin a → ℕ}} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)"));
        out.push(format!("    (hriesz : rieszDelta {} <", n));
        out.push("      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),".to_string());
        out.push(format!("        (rieszDelta {} + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -", n));
        out.push("      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),".to_string());
        out.push(format!("        (rieszDelta {} + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))", n));
        out.push("    {h : Fin r → Fin a → ℤ}".to_string());
        out.push("    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))".to_string());
        out.push("    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))".to_string());
        out.push("    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))".to_string());
        out.push("    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),".to_string());
        out.push("      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))".to_string());
        out.push("    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),".to_string());
        out.push("      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →".to_string());
        out.push("      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →".to_string());
        out.push("      l1Weight (h j) ≤ l1Weight x)".to_string());
        out.push("    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :".to_string());
        out.push("    ∃ (b : Fin r → Fin a → ℤ),".to_string());
        out.push("      LinearIndependent ℝ (fun k => vecR (b k)) ∧".to_string());
        out.push("      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧".to_string());
        out.push("      Submodule.span ℝ (Set.range fun k => vecR (b k)) =".to_string());
        out.push("        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧".to_string());
        out.push(format!("      (gramMat (fun k => vecR (b k))).det ≤ (scCap{} r a : ℝ) := by", n));
        out.push("  exact rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)".to_string());
        out.push(format!("    (checkProfileSC_scCap{} hrlo hrhi hra han)", n));
        out.push(format!("    (by have h := {}; push_cast at h; exact h)", rthm));
        out.push("    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full".to_string());
        out.push(String::new());
    }

    out.push("end LonelyRunner.RelationCapsLow".to_string());
    out.push(String::new());
    out.join("\n")
}

pub fn run_cli(args: &[String]) {
    let mut ns = Vec::new();
    let mut r_lo = 3usize;
    let mut r_hi = 11usize;
    let mut workers = 6usize;
    let mut use_sc = true;
    let mut verify_against: Option<String> = None;
    let mut emit_lean_path: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--n" => {
                i += 1;
                while i < args.len() && !args[i].starts_with("--") {
                    ns.push(args[i].parse().unwrap());
                    i += 1;
                }
            }
            "--r-range" => {
                r_lo = args[i + 1].parse().unwrap();
                r_hi = args[i + 2].parse().unwrap();
                i += 3;
            }
            "--workers" => {
                workers = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--no-sc" => {
                use_sc = false;
                i += 1;
            }
            "--verify-against" => {
                verify_against = Some(args[i + 1].clone());
                i += 2;
            }
            "--emit-lean" => {
                emit_lean_path = Some(args[i + 1].clone());
                i += 2;
            }
            other => panic!("Unknown arg for sc-caps: {}", other),
        }
    }
    if ns.is_empty() {
        ns = vec![17, 18, 19, 20];
    }

    let t0 = Instant::now();
    let caps = compute_caps_parallel(&ns, r_lo, r_hi, use_sc, workers);
    eprintln!(
        "[sc-caps] Computed {} (n, r, a) caps across n={:?}, r={}..{} in {:.4}s (workers={})",
        caps.len(),
        ns,
        r_lo,
        r_hi,
        t0.elapsed().as_secs_f64(),
        workers
    );

    if let Some(ref lean_path) = verify_against {
        let txt = fs::read_to_string(Path::new(lean_path)).unwrap();
        let ref_caps = parse_lean_sccap(&txt, &ns);
        for (&(n, r, a), &expected_sc) in &ref_caps {
            let (_, got_sc) = caps[&(n, r, a)];
            assert_eq!(
                got_sc, expected_sc,
                "scCap mismatch at (n={}, r={}, a={}): got {}, expected {}",
                n, r, a, got_sc, expected_sc
            );
        }
        eprintln!(
            "[sc-caps] Verified 100% exact match across {} entries against {}",
            ref_caps.len(),
            lean_path
        );
    }

    if let Some(ref out_path) = emit_lean_path {
        let src = emit_relation_caps_low_lean(&caps, &ns, r_lo, r_hi);
        let lines = src.lines().count();
        fs::write(out_path, src).unwrap();
        eprintln!("[sc-caps] Wrote {} ({} lines)", out_path, lines);
    }
}
