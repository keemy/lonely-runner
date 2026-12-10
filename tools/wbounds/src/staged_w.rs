//! Exact BigRat Stage-2 W-sliced PB -> PD + PddWaste + Dmax builder & verifier (`k = 7..21`).
//!
//! Adapted with MIT attribution from David H. Silver (`github.com/silverdavi/lonely-runner`,
//! Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`).

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io::BufWriter;
use std::path::Path;
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

use crate::bigint::{BigRat, BigUint};
use crate::json::{parse_json, write_json_compact, JsonValue};
use crate::rpp_w::Q128;
use crate::sc_caps::g_full;
use crate::schur_w::h_base_for_nr;

// ==============================================================================
// 1. Parsers for Verified Lean Tables & JSON Inputs
// ==============================================================================

fn parse_bigrat_pair(arr: &JsonValue) -> BigRat {
    let items = arr.as_array().expect("expected 2-element rational array");
    let ns = items[0].to_dec_string().unwrap();
    let ds = items[1].to_dec_string().unwrap();
    let (neg, nmag) = if let Some(rest) = ns.strip_prefix('-') {
        (true, BigUint::from_str_dec(rest).unwrap())
    } else {
        (false, BigUint::from_str_dec(&ns).unwrap())
    };
    let dmag = BigUint::from_str_dec(&ds).unwrap();
    BigRat::from_big(neg, nmag, dmag)
}

fn format_q_pair_small(q: &BigRat) -> JsonValue {
    if let (Some(n), Some(d)) = (q.num.to_u64(), q.den.to_u64()) {
        let s_n = if q.neg { -(n as i128) } else { n as i128 };
        return JsonValue::Array(vec![JsonValue::Int(s_n), JsonValue::Int(d as i128)]);
    }
    JsonValue::Array(vec![
        JsonValue::Str(q.signed_num_string()),
        JsonValue::Str(q.den.to_dec_string()),
    ])
}

fn format_q_pair_str(q: &BigRat) -> JsonValue {
    JsonValue::Array(vec![
        JsonValue::Str(q.signed_num_string()),
        JsonValue::Str(q.den.to_dec_string()),
    ])
}

fn format_biguint_json(u: &BigUint) -> JsonValue {
    if let Some(v) = u.to_u128() {
        if let Ok(iv) = i128::try_from(v) {
            return JsonValue::Int(iv);
        }
    }
    JsonValue::RawNum(u.to_dec_string())
}

fn parse_biguint_json(v: &JsonValue) -> BigUint {
    let s = v.to_dec_string().expect("expected integer or decimal string");
    BigUint::from_str_dec(&s).unwrap()
}

pub fn parse_budget_tables_w_lean(path: &Path, s0_only_le14: bool) -> BTreeMap<usize, BTreeMap<Q128, Vec<usize>>> {
    let txt = fs::read_to_string(path).unwrap_or_else(|e| panic!("failed reading {}: {}", path.display(), e));
    let mut tmap: HashMap<String, Vec<(usize, usize, usize, usize)>> = HashMap::new();
    let mut lines = txt.lines().peekable();
    while let Some(line) = lines.next() {
        let trim = line.trim();
        if let Some(rest) = trim.strip_prefix("def tableRppW_") {
            let name_suffix = rest.split_whitespace().next().unwrap();
            let full_name = format!("tableRppW_{}", name_suffix);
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
            tmap.insert(full_name, rows);
        }
    }
    let body = txt
        .split("def rppWSliceTables")
        .nth(1)
        .unwrap()
        .split(":= [")
        .nth(1)
        .unwrap()
        .split(']')
        .next()
        .unwrap();
    let mut out: BTreeMap<usize, BTreeMap<Q128, Vec<usize>>> = BTreeMap::new();
    let mut cur = body;
    while let Some(p0) = cur.find('(') {
        let end_line = cur[p0..].find("tableRppW_").unwrap() + p0;
        let tbl_rest = &cur[end_line..];
        let tbl_end = tbl_rest
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .unwrap_or(tbl_rest.len());
        let tbl_name = &tbl_rest[..tbl_end];
        let inside = &cur[p0 + 1..end_line];
        let comma1 = inside.find(',').unwrap();
        let n: usize = inside[..comma1].trim().parse().unwrap();
        let q_part = inside[comma1 + 1..].trim().trim_end_matches(',').trim();
        // parse `(wp : ℚ) / wq` or `(wp : ℚ)`
        let qp0 = q_part.find('(').unwrap() + 1;
        let colon = q_part[qp0..].find(':').unwrap() + qp0;
        let wp: i128 = q_part[qp0..colon].trim().parse().unwrap();
        let wq: i128 = if let Some(slash) = q_part.find('/') {
            q_part[slash + 1..].trim().parse().unwrap()
        } else {
            1
        };
        let w_hi = Q128::new(wp, wq);
        let rows = &tmap[tbl_name];
        let mut by_j: BTreeMap<usize, usize> = BTreeMap::new();
        for &(_nn, j, s, a) in rows {
            if s0_only_le14 && n <= 14 {
                if s == 0 {
                    by_j.insert(j, a);
                }
            } else {
                by_j.entry(j).and_modify(|cur| *cur = (*cur).min(a)).or_insert(a);
            }
        }
        let max_j = if n <= 14 { n - 2 } else { n - 4 };
        let vec_j: Vec<usize> = (1..=max_j).map(|j| by_j[&j]).collect();
        out.entry(n).or_default().insert(w_hi, vec_j);
        cur = &cur[end_line + tbl_end..];
    }
    out
}

pub fn parse_schur_w_table_lean(path: &Path) -> BTreeMap<(usize, usize, Q128), BigRat> {
    let txt = fs::read_to_string(path).unwrap_or_else(|e| panic!("failed reading {}: {}", path.display(), e));
    let body = txt
        .split("def schurWTable")
        .nth(1)
        .unwrap()
        .split(":= [")
        .nth(1)
        .unwrap()
        .split(']')
        .next()
        .unwrap();
    let mut out: BTreeMap<(usize, usize, Q128), BigRat> = BTreeMap::new();
    let mut cur = body;
    while let Some(p0) = cur.find('⟨') {
        let p1 = cur[p0..].find('⟩').unwrap() + p0;
        let entry = &cur[p0 + '⟨'.len_utf8()..p1];
        let parts: Vec<&str> = entry.split(',').map(|s| s.trim()).collect();
        let n: usize = parts[0].parse().unwrap();
        let r: usize = parts[1].parse().unwrap();
        let parse_q = |s: &str| -> (i128, i128) {
            let s = s.trim();
            let s = s.strip_prefix('(').unwrap_or(s);
            let s = s.strip_suffix(": ℚ)").unwrap_or(s).trim();
            if let Some((a, b)) = s.split_once('/') {
                (a.trim().parse().unwrap(), b.trim().parse().unwrap())
            } else {
                (s.parse().unwrap(), 1)
            }
        };
        let (wn, wd) = parse_q(parts[2]);
        let (hn, hd) = parse_q(parts[3]);
        let w_lo = Q128::new(wn, wd);
        let h_val = BigRat::from_i128(hn, hd);
        out.entry((n, r, w_lo))
            .and_modify(|cur| {
                if h_val > *cur {
                    *cur = h_val.clone();
                }
            })
            .or_insert(h_val);
        cur = &cur[p1 + '⟩'.len_utf8()..];
    }
    out
}

pub fn parse_sc_caps_lean(path: &Path, ns: &[usize]) -> BTreeMap<usize, BTreeMap<(usize, usize), usize>> {
    let txt = fs::read_to_string(path).unwrap_or_else(|e| panic!("failed reading {}: {}", path.display(), e));
    let mut out = BTreeMap::new();
    for &n in ns {
        let marker = format!("def scCap{}", n);
        let Some(after) = txt.split(&marker).nth(1) else { continue; };
        let part = after.split("def ").next().unwrap();
        let mut caps = BTreeMap::new();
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
                        let cap: usize = parts[1].trim().parse().unwrap();
                        caps.insert((r, a), cap);
                        cur = &cur[p1 + 1..];
                    }
                }
            }
        }
        out.insert(n, caps);
    }
    out
}

pub fn parse_budget_tables_w_json(
    path: &Path,
    s0_only_le14: bool,
) -> (usize, BTreeMap<usize, BTreeMap<Q128, Vec<usize>>>) {
    let txt = fs::read_to_string(path).unwrap_or_else(|e| panic!("failed reading {}: {}", path.display(), e));
    let root = parse_json(&txt).unwrap();
    let shift_den = root.get_req("shift_den").as_usize().unwrap();
    let JsonValue::Object(slices_obj) = root.get_req("slices") else {
        panic!("bad slices in {}", path.display());
    };
    let mut out: BTreeMap<usize, BTreeMap<Q128, Vec<usize>>> = BTreeMap::new();
    for (n_str, arr_v) in slices_obj {
        let n: usize = n_str.parse().unwrap();
        let max_j = if n <= 14 { n - 2 } else { n - 4 };
        let mut by_w: BTreeMap<Q128, Vec<usize>> = BTreeMap::new();
        for sl in arr_v.as_array().unwrap() {
            let wh_arr = sl.get_req("w_hi").as_array().unwrap();
            let w_hi = Q128::new(wh_arr[0].as_i128().unwrap(), wh_arr[1].as_i128().unwrap());
            let mut by_j: BTreeMap<usize, usize> = BTreeMap::new();
            for row in sl.get_req("rows").as_array().unwrap() {
                let r_arr = row.as_array().unwrap();
                let j = r_arr[1].as_usize().unwrap();
                let s = r_arr[2].as_usize().unwrap();
                let a = r_arr[3].as_usize().unwrap();
                if s0_only_le14 && n <= 14 {
                    if s == 0 {
                        by_j.insert(j, a);
                    }
                } else {
                    by_j.entry(j).and_modify(|cur| *cur = (*cur).min(a)).or_insert(a);
                }
            }
            let vec_j: Vec<usize> = (1..=max_j)
                .map(|j| by_j.get(&j).copied().unwrap_or(0))
                .collect();
            by_w.insert(w_hi, vec_j);
        }
        out.insert(n, by_w);
    }
    (shift_den, out)
}

pub fn parse_schur_w_table_json(path: &Path) -> BTreeMap<(usize, usize, Q128), BigRat> {
    let txt = fs::read_to_string(path).unwrap_or_else(|e| panic!("failed reading {}: {}", path.display(), e));
    let root = parse_json(&txt).unwrap();
    let mut out: BTreeMap<(usize, usize, Q128), BigRat> = BTreeMap::new();
    for ent in root.get_req("entries").as_array().unwrap() {
        let n = ent.get_req("n").as_usize().unwrap();
        let r = ent.get_req("r").as_usize().unwrap();
        let w_arr = ent.get_req("w_lo").as_array().unwrap();
        let w_lo = Q128::new(w_arr[0].as_i128().unwrap(), w_arr[1].as_i128().unwrap());
        let h_val = parse_bigrat_pair(ent.get_req("h_val"));
        out.entry((n, r, w_lo))
            .and_modify(|cur| {
                if h_val > *cur {
                    *cur = h_val.clone();
                }
            })
            .or_insert(h_val);
    }
    out
}

pub fn parse_sc_caps_json(path: &Path, ns: &[usize]) -> BTreeMap<usize, BTreeMap<(usize, usize), usize>> {
    let txt = fs::read_to_string(path).unwrap_or_else(|e| panic!("failed reading {}: {}", path.display(), e));
    let root = parse_json(&txt).unwrap();
    let caps_obj = root.get_req("caps");
    let mut out = BTreeMap::new();
    for &n in ns {
        let Some(arr_v) = caps_obj.get(&n.to_string()) else {
            continue;
        };
        let mut caps = BTreeMap::new();
        for ent in arr_v.as_array().unwrap() {
            let r = ent.get_req("r").as_usize().unwrap();
            let a = ent.get_req("a").as_usize().unwrap();
            let sc = ent.get_req("sc").as_usize().unwrap();
            caps.insert((r, a), sc);
        }
        out.insert(n, caps);
    }
    out
}

// ==============================================================================
// 2. Exact Rational Combinators, PAV, Log Certs, Dmax, & PddWaste
// ==============================================================================

#[inline]
pub fn q_to_big(q: Q128) -> BigRat {
    BigRat::from_i128(q.num, q.den)
}

pub fn base_lcm(n: usize) -> u128 {
    let mut acc = 1u128;
    for k in 2..=(n as u128 + 1) {
        acc = acc / crate::bigint::gcd_u128(acc, k) * k;
    }
    acc
}

pub fn forced_dn(n: usize) -> Option<u128> {
    match n {
        16 => Some(882_161_280),
        17 => Some(1_764_322_560),
        18 => Some(33_522_128_640),
        19 => Some(1_005_663_859_200),
        20 => Some(1_005_663_859_200),
        _ => None,
    }
}

pub fn exact_d_max_table(n: usize) -> Vec<u64> {
    match n {
        6 => vec![1, 1, 4, 72],
        7 => vec![1, 1, 2, 18],
        8 => vec![1, 1, 2, 12, 384],
        9 => vec![1, 1, 2, 12, 192],
        10 => vec![1, 1, 2, 12, 144, 7200],
        11 => vec![1, 1, 2, 6, 48, 1200],
        12 => vec![1, 1, 2, 6, 48, 960],
        13 => vec![1, 1, 2, 6, 48, 720],
        14 => vec![1, 1, 2, 6, 48, 480],
        15..=18 => vec![1, 1, 2, 6, 24, 240],
        19..=20 => vec![1, 1, 2, 6, 24, 120],
        _ => vec![1],
    }
}

pub fn sharp_m_bracket(n: usize) -> BigRat {
    match n {
        6 => return BigRat::from_i128(1, 64),
        7 => return BigRat::from_i128(1, 128),
        8 => return BigRat::from_i128(1, 256),
        9 => return BigRat::from_i128(12, 4745),
        10 => return BigRat::from_i128(128, 65861),
        11 => return BigRat::from_i128(41, 26574),
        12 => return BigRat::from_i128(107, 85211),
        13 => return BigRat::from_i128(59, 56596),
        14 => return BigRat::from_i128(20, 22737),
        15 => return BigRat::from_i128(29, 38546),
        16 => return BigRat::from_i128(17, 26116),
        17 => return BigRat::from_i128(22, 38677),
        18 => return BigRat::from_i128(31, 61833),
        19 => return BigRat::from_i128(16, 35935),
        20 => return BigRat::from_i128(37, 92945),
        _ => {}
    }
    if n <= 6 {
        return BigRat::from_i128(1, 1i128 << n);
    }
    let nf = n as f64;
    let disc = nf * nf - 8.0 * nf + 8.0;
    let um = ((nf - 2.0) - disc.sqrt()) / (2.0 * (nf - 1.0));
    let scale = 1i128 << 20;
    let k_lo = (um * scale as f64).floor() as i128;
    let u_lo = BigRat::from_i128(k_lo, scale);
    let u_hi = BigRat::from_i128(k_lo + 1, scale);
    let q_lo = BigRat::one()
        .add(&u_lo.mul(&BigRat::from_int(2)))
        .sub(&u_lo.mul(&u_lo));
    let m_cand = u_hi.mul(&u_hi).div(&q_lo.pow(n as u32));
    let two_n = BigRat::from_big(false, BigUint::one(), BigUint::one().shl(n));
    let m_raw = if m_cand > two_n { m_cand } else { two_n };
    if n <= 8 {
        m_raw
    } else {
        BigRat::simplest_in_interval(&m_raw, &m_raw.mul(&BigRat::from_i128(1000001, 1000000)))
    }
}

#[inline]
pub fn flag_b_q(n: usize, j: usize) -> Q128 {
    if j == 0 {
        Q128::from_int(0)
    } else {
        let r = Q128::new((2 * j) as i128, ((n + 1) * (n + 1 - j)) as i128);
        r.mul(r)
    }
}

#[inline]
pub fn flag_c_q(n: usize, j: usize) -> Q128 {
    flag_b_q(n, j).sub(flag_b_q(n, j - 1))
}

#[inline]
pub fn flag_fdelta_q_with(n: usize, j: usize, a: usize, shift_den: usize) -> Q128 {
    let r = crate::rpp_w::rq_with(n, j, a, shift_den);
    Q128::from_int(4).mul(r).mul(r)
}

#[inline]
pub fn t3w_ok_q_with(n: usize, j: usize, k: usize, a: usize, shift_den: usize) -> bool {
    let d = crate::rpp_w::den_q_with(n, j, a, shift_den);
    if !d.gt(Q128::from_int(2)) {
        return false;
    }
    let g = Q128::new(1, (n + 1) as i128);
    let r = crate::rpp_w::rq_with(n, j, a, shift_den);
    let rhs = Q128::new(1, (k + 1) as i128).sub(g);
    rhs.num > 0 && !Q128::from_int(2).mul(r).mul(r).gt(rhs.mul(rhs))
}

pub fn flag_k_big(n: usize) -> BigRat {
    let mut acc = BigRat::one();
    for j in 1..n {
        acc = acc.mul(&q_to_big(flag_c_q(n, j)));
    }
    acc
}

pub fn flag_tau_big(n: usize, r: usize) -> BigRat {
    let mut acc = BigRat::one();
    for j in (n - r)..n {
        acc = acc.mul(&q_to_big(flag_c_q(n, j)));
    }
    acc
}

pub fn check_pool_big(fs: &[BigRat], ds: &[BigRat]) -> bool {
    if fs.len() != ds.len() {
        return false;
    }
    let m = ds.len();
    if ds.iter().any(|d| !d.is_pos()) {
        return false;
    }
    let four = BigRat::from_int(4);
    let three = BigRat::from_int(3);
    for i in 0..m.saturating_sub(1) {
        if ds[i].mul(&four) > ds[i + 1].mul(&three) {
            return false;
        }
    }
    let mut cum = BigRat::zero();
    for j in 0..m {
        cum = cum.add(&ds[j]);
        if cum > fs[j] {
            return false;
        }
    }
    true
}

pub fn gamma_from_pool_big(n: usize, ds: &[BigRat]) -> BigRat {
    let mut acc = BigRat::one();
    for (idx, d) in ds.iter().enumerate() {
        acc = acc.mul(&d.div(&q_to_big(flag_c_q(n, idx + 1))));
    }
    acc
}

const EL_NUM_RED: u64 = 679_570_457;
const EL_DEN_RED: u64 = 250_000_000;
pub(crate) const EH_NUM_RED: u64 = 13_591_409_143;
pub(crate) const EH_DEN_RED: u64 = 5_000_000_000;

fn taylor_num_den(r_num: &BigUint, r_den: &BigUint, t: u32) -> (BigUint, BigUint) {
    if t == 0 {
        return (BigUint::zero(), BigUint::one());
    }
    let mut sum_num = BigUint::one();
    let mut term_num = BigUint::one();
    let mut den = BigUint::one();
    for i in 1..t {
        sum_num = sum_num.mul(r_den).mul_u64(i as u64);
        term_num = term_num.mul(r_num);
        sum_num = sum_num.add(&term_num);
        den = den.mul(r_den).mul_u64(i as u64);
    }
    (sum_num, den)
}

pub fn check_rat_log_cert(n: usize, ratio: &BigRat, b: &BigRat, cert: &(u32, u32, BigRat)) -> bool {
    let (m, t, ref r) = *cert;
    if !ratio.is_pos() || r.neg {
        return false;
    }
    if BigRat::from_int(m as i128).add(r) > b.mul(&BigRat::from_int(2)) {
        return false;
    }
    let val_num = if n == 1 { ratio.num.clone() } else { ratio.num.pow(n as u32) };
    let val_den = if n == 1 { ratio.den.clone() } else { ratio.den.pow(n as u32) };
    let el_num_m = BigUint::from_u64(EL_NUM_RED).pow(m);
    let el_den_m = BigUint::from_u64(EL_DEN_RED).pow(m);
    let (t_num, t_den) = taylor_num_den(&r.num, &r.den, t);
    let lhs = val_num.mul(&el_den_m).mul(&t_den);
    let rhs = val_den.mul(&el_num_m).mul(&t_num);
    lhs < rhs
}

pub fn check_cell_final(
    n: usize,
    r: usize,
    m: usize,
    x: &BigRat,
    fs: &[BigRat],
    ds: &[BigRat],
    b_prime: &BigRat,
    b_scen: &BigRat,
    cert: &(u32, u32, BigRat),
) -> bool {
    if fs.len() != m || ds.len() != m || !check_pool_big(fs, ds) || b_prime > b_scen {
        return false;
    }
    let ratio = x
        .mul(&flag_tau_big(n, r))
        .div(&gamma_from_pool_big(n, ds))
        .div(&BigRat::from_int((4 * n * n) as i128))
        .div(&flag_k_big(n));
    check_rat_log_cert(n, &ratio, b_prime, cert)
}

pub fn pav_exact_big(fs: &[BigRat]) -> Vec<BigRat> {
    let m = fs.len();
    let mut f = fs.to_vec();
    for j in (0..m.saturating_sub(1)).rev() {
        if f[j + 1] < f[j] {
            f[j] = f[j + 1].clone();
        }
    }
    let w: Vec<BigRat> = (0..m)
        .map(|i| BigRat::from_i128(4, 3).pow(i as u32))
        .collect();
    let mut blocks: Vec<(BigRat, BigRat, usize, usize)> = Vec::with_capacity(m);
    for j in 0..m {
        let db = if j > 0 { f[j].sub(&f[j - 1]) } else { f[j].clone() };
        blocks.push((db, w[j].clone(), j, j));
        while blocks.len() >= 2 {
            let len = blocks.len();
            if blocks[len - 2].0.div(&blocks[len - 2].1) > blocks[len - 1].0.div(&blocks[len - 1].1) {
                let b2 = blocks.pop().unwrap();
                let b1 = blocks.pop().unwrap();
                blocks.push((b1.0.add(&b2.0), b1.1.add(&b2.1), b1.2, b2.3));
            } else {
                break;
            }
        }
    }
    let mut ds = vec![BigRat::zero(); m];
    for (db, sw, s, e) in blocks {
        let y = db.div(&sw);
        for i in s..=e {
            ds[i] = y.mul(&w[i]);
        }
    }
    ds
}

pub fn compact_pool_ds_big(fs: &[BigRat], eps: &BigRat) -> Vec<BigRat> {
    let ds_exact = pav_exact_big(fs);
    let m = ds_exact.len();
    let one_minus_eps = BigRat::one().sub(eps);
    let four_thirds = BigRat::from_i128(4, 3);
    let mut ds_q: Vec<BigRat> = Vec::with_capacity(m);
    for i in 0..m {
        let hi = &ds_exact[i];
        let mut lo = hi.mul(&one_minus_eps);
        if i > 0 {
            let low_43 = ds_q[i - 1].mul(&four_thirds);
            if low_43 > lo {
                lo = low_43;
            }
        } else if lo.is_zero() {
            lo = hi.mul(&BigRat::from_i128(1, 2));
        }
        if lo > *hi {
            lo = hi.clone();
        }
        let mut d_i = BigRat::simplest_in_interval(&lo, hi);
        if !d_i.is_pos() {
            d_i = hi.clone();
        }
        ds_q.push(d_i);
    }
    assert!(check_pool_big(fs, &ds_q), "compact_pool_ds_big violated checkPool");
    ds_q
}

pub fn build_rat_log_cert_big(n: usize, ratio: &BigRat, max_t: u32, max_den_r: i128) -> (BigRat, (u32, u32, BigRat)) {
    let val_num = if n == 1 { ratio.num.clone() } else { ratio.num.pow(n as u32) };
    let val_den = if n == 1 { ratio.den.clone() } else { ratio.den.pow(n as u32) };
    let log_val = val_num.log_f64() - val_den.log_f64();
    let mut m = log_val.floor().max(0.0) as u32;
    let mut el_num_m = BigUint::from_u64(EL_NUM_RED).pow(m);
    let mut el_den_m = BigUint::from_u64(EL_DEN_RED).pow(m);

    while m > 0 && val_num.mul(&el_den_m) < val_den.mul(&el_num_m) {
        m -= 1;
        el_num_m = BigUint::from_u64(EL_NUM_RED).pow(m);
        el_den_m = BigUint::from_u64(EL_DEN_RED).pow(m);
    }
    while val_num.mul(&el_den_m).mul_u64(EL_DEN_RED) >= val_den.mul(&el_num_m).mul_u64(EL_NUM_RED) {
        m += 1;
        el_num_m = el_num_m.mul_u64(EL_NUM_RED);
        el_den_m = el_den_m.mul_u64(EL_DEN_RED);
    }
    let rem_approx = log_val - (el_num_m.log_f64() - el_den_m.log_f64());
    let mut t = 18.min(max_t);
    let r_lo = (rem_approx + 1e-7).max(0.0);
    let r_hi = r_lo + 5e-4;
    let mut r_cand = BigRat::simplest_in_interval(
        &BigRat::from_i128((r_lo * 1_000_000.0).floor() as i128, 1_000_000),
        &BigRat::from_i128((r_hi * 1_000_000.0).ceil() as i128, 1_000_000),
    );
    let lhs_base = val_num.mul(&el_den_m);
    let rhs_base = val_den.mul(&el_num_m);
    let passes = |rc: &BigRat, tc: u32| -> bool {
        let (t_num, t_den) = taylor_num_den(&rc.num, &rc.den, tc);
        lhs_base.mul(&t_den) < rhs_base.mul(&t_num)
    };
    while !passes(&r_cand, t) {
        if t < max_t {
            t += 2;
        }
        if !passes(&r_cand, t) {
            r_cand = r_cand.add(&BigRat::from_i128(1, max_den_r));
        }
    }
    let b_prime = BigRat::from_int(m as i128)
        .add(&r_cand)
        .div(&BigRat::from_int(2));
    let cert = (m, t, r_cand);
    debug_assert!(passes(&cert.2, cert.1));
    (b_prime, cert)
}

// ==============================================================================
// 3. PDD Cofactor Bonus & Prime Certificates
// ==============================================================================

pub fn is_prime(x: u64) -> bool {
    if x < 2 {
        return false;
    }
    if x % 2 == 0 {
        return x == 2;
    }
    let mut d = 3u64;
    while d * d <= x {
        if x % d == 0 {
            return false;
        }
        d += 2;
    }
    true
}

pub fn factorize_d(d_val: u128) -> Vec<(u64, u32)> {
    let mut facs = Vec::new();
    let mut rem = d_val;
    let mut d = 2u128;
    while d * d <= rem {
        if rem % d == 0 {
            let mut e = 0u32;
            while rem % d == 0 {
                rem /= d;
                e += 1;
            }
            facs.push((d as u64, e));
        }
        d += 1;
    }
    if rem > 1 {
        facs.push((rem as u64, 1));
    }
    facs
}

#[inline]
pub fn pdd_exp_nat(vp: u32, k: u32) -> u32 {
    let mut best = vp;
    for a in 0..=vp {
        let val = (k * a).max(vp) - (k - 1) * a;
        if val < best {
            best = val;
        }
    }
    best
}

pub fn pdd_bonus_list(facs: &[(u64, u32)], k: u32) -> BigUint {
    let mut acc = BigUint::one();
    for &(p, vp) in facs {
        acc = acc.mul(&BigUint::from_u64(p).pow(pdd_exp_nat(vp, k)));
    }
    acc
}

pub fn check_dvd_facs(d_val: &BigUint, facs: &[(u64, u32)]) -> bool {
    if d_val.is_zero() {
        return false;
    }
    for i in 0..facs.len().saturating_sub(1) {
        if facs[i].0 >= facs[i + 1].0 {
            return false;
        }
    }
    let mut prod = BigUint::one();
    for &(p, e) in facs {
        if !is_prime(p) {
            return false;
        }
        prod = prod.mul(&BigUint::from_u64(p).pow(e));
    }
    prod == *d_val
}

pub fn check_w_cover(n: usize, intervals: &[(BigRat, BigRat)]) -> bool {
    if intervals.is_empty() || intervals[0].0 > BigRat::from_i128(1, 2) {
        return false;
    }
    let mut prev_hi = intervals[0].1.clone();
    for (lo, hi) in &intervals[1..] {
        if *lo > prev_hi {
            return false;
        }
        prev_hi = hi.clone();
    }
    BigRat::from_i128(n as i128, 2) <= prev_hi
}

pub fn verify_log_bound_cert_sub(
    b_rat: &BigRat,
    d_val: &BigUint,
    primes: &[u64],
    cert: &(u32, u32, u64, u64, BigUint),
) -> bool {
    let (m, k, c, d, ref n_big) = *cert;
    if d == 0 {
        return false;
    }
    let mut prod_p = d_val.clone();
    for &p in primes {
        prod_p = prod_p.mul_u64(p);
    }
    if *n_big != prod_p {
        return false;
    }
    let k_c_d = BigRat::from_i128((k as i128) * (c as i128), d as i128);
    if b_rat.add(&k_c_d) > BigRat::from_int(m as i128) {
        return false;
    }
    let lhs = BigUint::from_u64(EH_NUM_RED).pow(m).mul(&BigUint::from_u64(d).pow(k));
    let rhs = n_big
        .mul(&BigUint::from_u64(EH_DEN_RED).pow(m))
        .mul(&BigUint::from_u64(c + d).pow(k));
    lhs < rhs
}

pub fn build_log_bound_cert_sub(
    b_rat: &BigRat,
    d_val: &BigUint,
    primes: &[u64],
) -> (u32, u32, u64, u64, BigUint) {
    let mut n_big = d_val.clone();
    for &p in primes {
        n_big = n_big.mul_u64(p);
    }
    let log_n = n_big.log_f64();
    let b_flt = b_rat.to_f64();
    assert!(log_n > b_flt, "Threshold not cleared: log_N={} <= B={}", log_n, b_flt);
    let mut m_bu = b_rat.floor_nonneg();
    if BigRat::from_big(false, m_bu.clone(), BigUint::one()) < *b_rat {
        m_bu.add_u64_assign(1);
    }
    let m = m_bu.to_u64().unwrap() as u32;
    let m_rat = BigRat::from_int(m as i128);
    if m_rat == *b_rat {
        let cert = (m, 0, 0, 1, n_big);
        assert!(verify_log_bound_cert_sub(b_rat, d_val, primes, &cert));
        return cert;
    }
    let m_minus_b = m_rat.sub(b_rat);
    for &k in &[1u32, 4, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] {
        let target_cd = m_minus_b.div(&BigRat::from_int(k as i128));
        let t_den = target_cd.den.to_u64().unwrap_or(1);
        let mut dens = vec![100u64, 1000, 10000];
        if !dens.contains(&t_den) && t_den <= 10_000_000 {
            dens.push(t_den);
        }
        for den in dens {
            let c_bu = target_cd
                .num
                .mul_u64(den)
                .div_rem(&target_cd.den)
                .0;
            let Some(c) = c_bu.to_u64() else { continue; };
            if c == 0 && target_cd.is_pos() {
                continue;
            }
            let cert = (m, k, c, den, n_big.clone());
            if verify_log_bound_cert_sub(b_rat, d_val, primes, &cert) {
                return cert;
            }
        }
    }
    panic!("Could not construct log_bound_of_cert_sub");
}

#[allow(dead_code)]
pub fn greedy_prime_list(b_rat: &BigRat, d_val: u128, p_min: u64) -> (Vec<u64>, f64, f64, (u32, u32, u64, u64, BigUint)) {
    let target_f = b_rat.to_f64();
    let log_d = (d_val as f64).ln();
    let mut acc_log = log_d;
    let mut chosen = Vec::new();
    for p in p_min..=4000 {
        if is_prime(p) {
            chosen.push(p);
            acc_log += (p as f64).ln();
            if acc_log - target_f > 5e-4 {
                break;
            }
        }
    }
    if chosen.len() >= 2 {
        for i in (0..(chosen.len() - 1)).rev() {
            let rem_log = log_d
                + chosen
                    .iter()
                    .enumerate()
                    .filter(|&(j, _)| j != i)
                    .map(|(_, &q)| (q as f64).ln())
                    .sum::<f64>();
            if rem_log > target_f + 1e-3 {
                chosen.remove(i);
                break;
            }
        }
    }
    let d_big = BigUint::from_u128(d_val);
    let cert = build_log_bound_cert_sub(b_rat, &d_big, &chosen);
    let log_n = log_d + chosen.iter().map(|&q| (q as f64).ln()).sum::<f64>();
    let margin = log_n - target_f;
    (chosen, log_n, margin, cert)
}

/// Analytic `k`-aware prime-gate cost model capturing both `p^b` growth and the
/// `(p - 1) mod k` covering-density sawtooth:
///   `cost_k(p) = (p / 100)^b * exp(-beta * ((p - 1) mod k) / (p - 1))`
/// with `b = 0.46 * (k - 1)` (`7.82` at `k = 18`, matching Silver's `7.80`) and
/// `beta = 2.2 * (k - 1)` (`37.4` at `k = 18`, calibrated to Hybrid/CPU sweeps).
pub fn prime_cost_model(k: usize, p: u64) -> f64 {
    let n = (k.saturating_sub(1)).max(1) as f64;
    let b = 0.46 * n;
    let beta = 2.2 * n;
    let r_minus_1 = ((p - 1) % (k as u64)) as f64;
    ((p as f64) / 100.0).powf(b) * (-beta * r_minus_1 / ((p - 1) as f64)).exp()
}

/// Exact `k`-aware `cost(p)/log(p)` 0-1 knapsack prime picker.
///
/// Always includes `extras` (verified prime, coprime to `d_val`, not in `exclude`),
/// excludes `exclude` and any prime dividing `d_val`, and chooses a subset of primes
/// `p >= p_min` minimizing `sum cost(p)` subject to
/// `ln(d_val) + sum ln(p) > b_rat + 5e-4`, verified with `verify_log_bound_cert_sub`.
pub fn knapsack_prime_list(
    k: usize,
    b_rat: &BigRat,
    d_val: u128,
    p_min: u64,
    extras: &[u64],
    exclude: &[u64],
) -> (Vec<u64>, f64, f64, (u32, u32, u64, u64, BigUint)) {
    knapsack_prime_list_with_costs(k, b_rat, d_val, p_min, extras, exclude, &HashMap::new(), 1.0)
}

/// Full U-curve `k`-aware 0-1 knapsack prime picker supporting measured/sampled
/// per-prime costs (`measured_costs`) plus a calibrated `model_scale` for unmeasured
/// primes (`model_scale * prime_cost_model(k, p)`).
pub fn knapsack_prime_list_with_costs(
    k: usize,
    b_rat: &BigRat,
    d_val: u128,
    p_min: u64,
    extras: &[u64],
    exclude: &[u64],
    measured_costs: &HashMap<u64, f64>,
    model_scale: f64,
) -> (Vec<u64>, f64, f64, (u32, u32, u64, u64, BigUint)) {
    let target_f = b_rat.to_f64();
    let req_log = target_f + 5e-4;
    let log_d = (d_val as f64).ln();

    let cost_of = |p: u64| -> f64 {
        measured_costs
            .get(&p)
            .copied()
            .unwrap_or_else(|| model_scale * prime_cost_model(k, p))
    };

    let mut clean_extras: Vec<u64> = extras.to_vec();
    clean_extras.sort_unstable();
    clean_extras.dedup();
    for &p in &clean_extras {
        assert!(is_prime(p), "extra {} is not prime", p);
        assert!(d_val % (p as u128) != 0, "extra {} divides d_val {}", p, d_val);
        assert!(!exclude.contains(&p), "extra {} is also in exclude", p);
    }
    let extras_log: f64 = clean_extras.iter().map(|&p| (p as f64).ln()).sum();

    let d_big = BigUint::from_u128(d_val);
    if log_d + extras_log > req_log {
        let cert = build_log_bound_cert_sub(b_rat, &d_big, &clean_extras);
        assert!(verify_log_bound_cert_sub(b_rat, &d_big, &clean_extras, &cert));
        let log_n = log_d + extras_log;
        return (clean_extras, log_n, log_n - target_f, cert);
    }

    // Find consecutive prime ceiling needed to exceed req_log
    let mut acc_cons = log_d + extras_log;
    let mut p_cons_max = p_min;
    for p in p_min..=4000 {
        if is_prime(p) && d_val % (p as u128) != 0 && !exclude.contains(&p) && !clean_extras.contains(&p) {
            acc_cons += (p as f64).ln();
            p_cons_max = p;
            if acc_cons > req_log {
                break;
            }
        }
    }
    assert!(acc_cons > req_log, "insufficient primes up to 4000 to reach {}", target_f);

    let p_ceil = (p_cons_max + 250).min(4000);
    let mut scored: Vec<(f64, f64, f64, u64)> = Vec::new();
    for p in p_min..=p_ceil {
        if is_prime(p) && d_val % (p as u128) != 0 && !exclude.contains(&p) && !clean_extras.contains(&p) {
            let c = cost_of(p);
            let lp = (p as f64).ln();
            scored.push((c / lp, c, lp, p));
        }
    }
    scored.sort_by(|a, b| a.0.total_cmp(&b.0).then_with(|| a.3.cmp(&b.3)));

    // Greedy cutoff by cost(p) / ln(p)
    let mut acc_g = log_d + extras_log;
    let mut k_cut = 0usize;
    for (i, &(_, _, lp, _)) in scored.iter().enumerate() {
        acc_g += lp;
        k_cut = i + 1;
        if acc_g > req_log {
            break;
        }
    }

    // Initial fallback = greedy prefix (guarantees we never do worse than greedy)
    let mut best_set: Vec<u64> = clean_extras.clone();
    let mut best_cost: f64 = 0.0;
    for i in 0..k_cut {
        best_set.push(scored[i].3);
        best_cost += scored[i].1;
    }

    // Exact 0-1 Knapsack DP over an active band of up to 44 primes around k_cut
    let lo = k_cut.saturating_sub(20);
    let hi = (k_cut + 24).min(scored.len());
    let mut fixed_in: Vec<u64> = clean_extras.clone();
    let mut fixed_log = log_d + extras_log;
    let mut fixed_cost = 0.0f64;
    for i in 0..lo {
        fixed_in.push(scored[i].3);
        fixed_log += scored[i].2;
        fixed_cost += scored[i].1;
    }

    let band = &scored[lo..hi];
    let rem_need = (req_log - fixed_log).max(0.0);
    if rem_need == 0.0 {
        if fixed_cost < best_cost {
            best_set = fixed_in;
        }
    } else if !band.is_empty() {
        assert!(band.len() <= 64, "knapsack band exceeds u64 bitmask");
        const SCALE: f64 = 500.0;
        let max_band_lp = band.iter().map(|x| x.2).fold(0.0f64, f64::max);
        let target_i = ((rem_need * SCALE).floor() as usize).saturating_sub(5);
        let max_i = ((rem_need + max_band_lp + 0.25) * SCALE).ceil() as usize;
        let mut dp = vec![f64::INFINITY; max_i + 1];
        let mut mask = vec![0u64; max_i + 1];
        dp[0] = 0.0;
        for (idx, &(_, c, lp, _)) in band.iter().enumerate() {
            let w = (lp * SCALE).round() as usize;
            let bit = 1u64 << idx;
            if w <= max_i {
                for s in (w..=max_i).rev() {
                    let nv = dp[s - w] + c;
                    if nv < dp[s] {
                        dp[s] = nv;
                        mask[s] = mask[s - w] | bit;
                    }
                }
            }
        }
        for s in target_i..=max_i {
            let tot_c = fixed_cost + dp[s];
            if tot_c < best_cost {
                let m = mask[s];
                let mut picked = fixed_in.clone();
                for (idx, &(_, _, _, p)) in band.iter().enumerate() {
                    if (m >> idx) & 1 != 0 {
                        picked.push(p);
                    }
                }
                let exact_log = log_d + picked.iter().map(|&q| (q as f64).ln()).sum::<f64>();
                if exact_log > req_log {
                    best_cost = tot_c;
                    best_set = picked;
                }
            }
        }
    }

    // Post-DP slack cleanup: if margin still exceeds a non-extra prime in best_set,
    // drop the highest-cost removable non-extra prime using exact cost_of(q).
    loop {
        let cur_log = log_d + best_set.iter().map(|&q| (q as f64).ln()).sum::<f64>();
        let mut best_drop: Option<(usize, f64)> = None;
        for (idx, &q) in best_set.iter().enumerate() {
            if !clean_extras.contains(&q) && cur_log - (q as f64).ln() > req_log {
                let c = cost_of(q);
                if best_drop.map_or(true, |(_, bc)| c > bc) {
                    best_drop = Some((idx, c));
                }
            }
        }
        if let Some((idx, _)) = best_drop {
            best_set.remove(idx);
        } else {
            break;
        }
    }

    best_set.sort_unstable();
    let cert = build_log_bound_cert_sub(b_rat, &d_big, &best_set);
    assert!(verify_log_bound_cert_sub(b_rat, &d_big, &best_set, &cert));
    let log_n = log_d + best_set.iter().map(|&q| (q as f64).ln()).sum::<f64>();
    let margin = log_n - target_f;
    (best_set, log_n, margin, cert)
}

// ==============================================================================
// 4. Cell Prefixes, D_max Witness, & PddWaste PD Witness
// ==============================================================================

pub fn compute_lam_map_from_cells(cells: &[CellRecord]) -> Vec<(usize, BigRat)> {
    let mut by_r: BTreeMap<usize, BigRat> = BTreeMap::new();
    for c in cells {
        if c.r == 0 {
            assert_eq!(c.d_cell, 1, "Rank-0 cell must have D_cell == 1");
        }
        let mut pds = BigRat::one();
        for d in &c.ds {
            assert!(d.is_pos());
            pds = pds.mul(d);
        }
        let ratio = BigRat::from_int(c.d_cell as i128).div(&pds);
        by_r.entry(c.r)
            .and_modify(|cur| {
                if ratio > *cur {
                    *cur = ratio.clone();
                }
            })
            .or_insert(ratio);
    }
    let hi_mul = BigRat::from_i128(1_000_001, 1_000_000);
    by_r.into_iter()
        .map(|(r, raw)| {
            let lam_r = BigRat::simplest_in_interval(&raw, &raw.mul(&hi_mul));
            assert!(raw <= lam_r);
            (r, lam_r)
        })
        .collect()
}

pub fn check_cell_lambda(lam_list: &[(usize, BigRat)], cells: &[CellRecord]) -> bool {
    let lam_map: HashMap<usize, &BigRat> = lam_list.iter().map(|(r, q)| (*r, q)).collect();
    for c in cells {
        if c.d_cell == 0 || c.ds.len() != c.m || (c.r == 0 && c.d_cell != 1) {
            return false;
        }
        let Some(&lam_r) = lam_map.get(&c.r) else { return false; };
        let mut prod_ds = BigRat::one();
        for d in &c.ds {
            prod_ds = prod_ds.mul(d);
        }
        if BigRat::from_int(c.d_cell as i128).div(&prod_ds) > *lam_r {
            return false;
        }
    }
    true
}

pub fn rank_pref_pow_n_rat(
    n: usize,
    k: usize,
    mn: &BigRat,
    is_sharp: bool,
    r: usize,
    lam: &BigRat,
) -> BigRat {
    let e = n - k;
    let lam_n = lam.pow(n as u32);
    let e_big = BigUint::from_u64(e as u64);
    let am = lam_n
        .mul(&BigRat::from_big(false, BigUint::one().shl(r), BigUint::one()))
        .div(&BigRat::from_big(
            false,
            e_big.pow(n as u32),
            if r == 0 { BigUint::one().shl(n - 1) } else { BigUint::one() },
        ));
    let am = if r == 0 {
        lam_n.div(&BigRat::from_big(
            false,
            e_big.pow(n as u32).shl(n - 1),
            BigUint::one(),
        ))
    } else {
        am
    };
    if !is_sharp {
        return am;
    }
    let sh = if r == 0 {
        lam_n
            .mul(&mn.pow((e - 1) as u32))
            .div(&BigRat::from_big(
                false,
                e_big.pow(k as u32).shl(k),
                BigUint::one(),
            ))
    } else {
        let a = r.min(e);
        lam_n
            .mul(&BigRat::from_big(false, BigUint::one().shl(e + r - a), BigUint::one()))
            .mul(&mn.pow((e - a) as u32))
            .div(&BigRat::from_big(false, e_big.pow(k as u32), BigUint::one()))
    };
    if sh < am { sh } else { am }
}

pub fn max_cell_pref_pow_n_rat(
    n: usize,
    k: usize,
    mn: &BigRat,
    is_sharp: bool,
    lam_list: &[(usize, BigRat)],
) -> BigRat {
    let mut acc = BigRat::zero();
    for (r, lam) in lam_list {
        let v = rank_pref_pow_n_rat(n, k, mn, is_sharp, *r, lam);
        if v > acc {
            acc = v;
        }
    }
    acc
}

pub fn log_rank_pref_pow_n_float(
    n: usize,
    k: usize,
    m_val_f: f64,
    is_sharp: bool,
    r: usize,
    log_lam: f64,
) -> f64 {
    let e = (n - k) as f64;
    let log2 = std::f64::consts::LN_2;
    let loge = e.ln();
    let log_m = m_val_f.ln();
    let nf = n as f64;
    let kf = k as f64;
    if r == 0 {
        let am = nf * log_lam - (nf - 1.0) * log2 - nf * loge;
        if is_sharp {
            let sh = nf * log_lam + (e - 1.0) * log_m - kf * (log2 + loge);
            sh.min(am)
        } else {
            am
        }
    } else {
        let rf = r as f64;
        let am = nf * log_lam + rf * log2 - nf * loge;
        if is_sharp {
            let a = r.min(n - k) as f64;
            let sh = nf * log_lam + (e + rf - a) * log2 + (e - a) * log_m - kf * loge;
            sh.min(am)
        } else {
            am
        }
    }
}

pub fn max_cell_log_pref_pow_n_float(
    n: usize,
    k: usize,
    m_val_f: f64,
    is_sharp: bool,
    log_lam_map: &BTreeMap<usize, f64>,
) -> f64 {
    log_lam_map
        .iter()
        .map(|(&r, &ll)| log_rank_pref_pow_n_float(n, k, m_val_f, is_sharp, r, ll))
        .fold(f64::NEG_INFINITY, f64::max)
}

pub fn verify_dmax_witness_cell_sharp(
    n: usize,
    j: usize,
    k: usize,
    dmax: u64,
    mn: &BigRat,
    f_q: &BigRat,
    eta_sq: &BigRat,
    lam_list: &[(usize, BigRat)],
    b_tgt: &BigRat,
    u_cert: &(u32, u32, BigRat),
) -> bool {
    if !(1 <= j && 1 <= k && k < n && 1 <= dmax && f_q.is_pos() && eta_sq.is_pos() && mn.is_pos()) {
        return false;
    }
    if mn.mul(&BigRat::from_int(2)) > BigRat::one() || lam_list.is_empty() {
        return false;
    }
    let th2 = BigRat::from_big(false, BigUint::one().shl(j), BigUint::one())
        .mul(&f_q.div(&BigRat::from_int(j as i128)).pow(j as u32))
        .div(eta_sq);
    let dmax_sq = BigRat::from_int((dmax as i128) * (dmax as i128));
    let d2th2 = dmax_sq.mul(&th2);
    if d2th2 >= BigRat::one() {
        return false;
    }
    let is_sharp = d2th2 < BigRat::from_i128(1, n as i128);
    let inner = BigRat::from_int((n - k) as i128)
        .mul(&d2th2)
        .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&d2th2)));
    let pref = max_cell_pref_pow_n_rat(n, k, mn, is_sharp, lam_list);
    if !pref.is_pos() || !inner.is_pos() {
        return false;
    }
    let x_u = pref.mul(&inner.pow(k as u32));
    check_rat_log_cert(1, &x_u, b_tgt, u_cert)
}

pub fn try_build_dmax_witness_cell(
    n: usize,
    j: usize,
    k: usize,
    a: usize,
    shift_den: usize,
    dmax: u64,
    mn: &BigRat,
    lam_list: &[(usize, BigRat)],
    b_tgt: &BigRat,
) -> Option<DmaxWitness> {
    let f_q = q_to_big(flag_fdelta_q_with(n, j, a, shift_den));
    let eta_sq = BigRat::one();
    let th2 = BigRat::from_big(false, BigUint::one().shl(j), BigUint::one())
        .mul(&f_q.div(&BigRat::from_int(j as i128)).pow(j as u32));
    let d2th2 = BigRat::from_int((dmax as i128) * (dmax as i128)).mul(&th2);
    if d2th2 >= BigRat::one() {
        return None;
    }
    let is_sharp = d2th2 < BigRat::from_i128(1, n as i128);
    let inner = BigRat::from_int((n - k) as i128)
        .mul(&d2th2)
        .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&d2th2)));
    let pref = max_cell_pref_pow_n_rat(n, k, mn, is_sharp, lam_list);
    if !inner.is_pos() || !pref.is_pos() {
        return None;
    }
    let x_u = pref.mul(&inner.pow(k as u32));
    if 0.5 * x_u.log_abs_f64() >= b_tgt.to_f64() {
        return None;
    }
    let (b_prime, u_cert) = build_rat_log_cert_big(1, &x_u, 22, 2048);
    if b_prime > *b_tgt {
        return None;
    }
    assert!(verify_dmax_witness_cell_sharp(
        n, j, k, dmax, mn, &f_q, &eta_sq, lam_list, b_tgt, &u_cert
    ));
    Some(DmaxWitness {
        j,
        k,
        a,
        dmax,
        f_q,
        eta_sq,
        u_cert,
    })
}

pub fn verify_pd_witness_cell_sharp_pdd(
    n: usize,
    j: usize,
    k: usize,
    a: usize,
    shift_den: usize,
    b0: &BigRat,
    mn: &BigRat,
    lam_list: &[(usize, BigRat)],
    n_q: &BigUint,
    facs: &[(u64, u32)],
    g_p: &BigRat,
    u_cert: &(u32, u32, BigRat),
    pd_cert: &(u32, u32, u64, u64),
) -> bool {
    if !(g_p.is_pos() && mn.is_pos() && mn.mul(&BigRat::from_int(2)) <= BigRat::one() && j >= 1 && k >= 2 && k < n) {
        return false;
    }
    let fj = q_to_big(flag_fdelta_q_with(n, j, a, shift_den));
    if !fj.is_pos() {
        return false;
    }
    let th2 = BigRat::from_big(false, BigUint::one().shl(j), BigUint::one())
        .mul(&fj.div(&BigRat::from_int(j as i128)).pow(j as u32));
    let gp2_th2 = g_p.mul(g_p).mul(&th2);
    if gp2_th2 >= BigRat::one() {
        return false;
    }
    let is_sharp = gp2_th2 < BigRat::from_i128(1, n as i128);
    let inner = BigRat::from_int((n - k) as i128)
        .mul(&gp2_th2)
        .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&gp2_th2)));
    let pref = max_cell_pref_pow_n_rat(n, k, mn, is_sharp, lam_list);
    if !inner.is_pos() || !pref.is_pos() {
        return false;
    }
    let x_u = pref.mul(&inner.pow(k as u32));
    let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
    if n_eff.is_zero() {
        return false;
    }
    let (m_pd, k_pd, c_pd, d_pd) = *pd_cert;
    if d_pd == 0 {
        return false;
    }
    let k_c_d = BigRat::from_i128((k_pd as i128) * (c_pd as i128), d_pd as i128);
    if b0.add(&k_c_d) > BigRat::from_int(m_pd as i128) {
        return false;
    }
    let lhs = BigUint::from_u64(EH_NUM_RED)
        .pow(m_pd)
        .mul(&BigUint::from_u64(d_pd).pow(k_pd))
        .mul(&g_p.den.pow((k - 1) as u32));
    let rhs = n_eff
        .mul(&g_p.num.pow((k - 1) as u32))
        .mul(&BigUint::from_u64(EH_DEN_RED).pow(m_pd))
        .mul(&BigUint::from_u64(c_pd + d_pd).pow(k_pd));
    if !(lhs < rhs) {
        return false;
    }
    check_rat_log_cert(1, &x_u, b0, u_cert)
}

// ==============================================================================
// 5. Data Types & Interval / Stage Optimizers
// ==============================================================================

#[derive(Clone, Debug)]
pub struct CellSpec {
    pub r: usize,
    pub a_supp: usize,
    pub d_cell: usize,
    pub h_r: BigRat,
    pub last_f_floor: BigRat,
}

#[derive(Clone, Debug)]
pub struct CellRecord {
    pub r: usize,
    pub a_supp: usize,
    pub d_cell: usize,
    pub h_r: BigRat,
    pub m: usize,
    pub x: BigRat,
    pub shifts_used: Vec<usize>,
    pub fs: Vec<BigRat>,
    pub ds: Vec<BigRat>,
    pub gamma: BigRat,
    pub cell_ratio: BigRat,
    pub b_prime: BigRat,
    pub cert: (u32, u32, BigRat),
}

#[derive(Clone, Debug)]
pub struct DmaxWitness {
    pub j: usize,
    pub k: usize,
    pub a: usize,
    pub dmax: u64,
    pub f_q: BigRat,
    pub eta_sq: BigRat,
    pub u_cert: (u32, u32, BigRat),
}

#[derive(Clone, Debug)]
pub struct PdWitness {
    pub j: usize,
    pub k: usize,
    pub a: usize,
    pub g_p: BigRat,
    pub u_cert: (u32, u32, BigRat),
    pub pd_cert: (u32, u32, u64, u64),
}

#[derive(Clone, Debug)]
pub struct StageRecord {
    pub stage: usize,
    pub a_prev: Vec<usize>,
    pub a_next: Vec<usize>,
    pub b_prior: BigRat,
    pub lam_list: Vec<(usize, BigRat)>,
    pub cells_prev: Option<Vec<CellRecord>>,
    pub cells_prev_is_init: bool,
    pub dmax_witnesses: Vec<DmaxWitness>,
    pub pd_witnesses: Vec<PdWitness>,
}

#[derive(Clone, Debug)]
pub struct IntervalRecord {
    pub w_lo: BigRat,
    pub w_hi: BigRat,
    pub a_init: Vec<usize>,
    pub a_final: Vec<usize>,
    pub b_scen: BigRat,
    pub stages: Vec<StageRecord>,
    pub cells: Vec<CellRecord>,
}

#[derive(Clone, Debug)]
pub struct PrimeListVariant {
    pub name: String,
    pub p_min: u64,
    pub count: usize,
    pub p_max: u64,
    pub primes: Vec<u64>,
    pub log_n: f64,
    pub margin: f64,
    pub cert_sub: (u32, u32, u64, u64, BigUint),
    pub interval_pd_witnesses: Option<Vec<Vec<Vec<PdWitness>>>>,
}

#[derive(Clone, Debug)]
pub struct TrackDivResult {
    pub track_name: String,
    pub div_label: String,
    pub divisor_d: u128,
    pub facs: Vec<(u64, u32)>,
    pub b_rppw_only_f: f64,
    pub b0_pb: BigRat,
    pub b_scen: BigRat,
    pub b_target: BigRat,
    pub intervals: Vec<IntervalRecord>,
    pub prime_variants: Vec<PrimeListVariant>,
}

#[inline]
pub fn effective_j_for_cell(n: usize, r: usize, a_supp: usize, j: usize) -> usize {
    if r == 0 {
        return j;
    }
    if a_supp <= r + 2 || j < n + 2 - a_supp {
        j
    } else {
        j + 1
    }
}

pub fn evaluate_cell_exact(n: usize, spec: &CellSpec, avec: &[usize], shift_den: usize) -> CellRecord {
    let m = n - 1 - spec.r;
    let x = BigRat::from_int((4 * n * n * spec.d_cell) as i128).div(&spec.h_r);
    let mut fs = Vec::with_capacity(m);
    let mut shifts_used = Vec::with_capacity(m);
    for j in 1..=m {
        let je = effective_j_for_cell(n, spec.r, spec.a_supp, j);
        let a_j = avec.get(je - 1).copied().unwrap_or(0);
        fs.push(q_to_big(flag_fdelta_q_with(n, je, a_j, shift_den)));
        shifts_used.push(a_j);
    }
    if spec.last_f_floor.is_pos() && !fs.is_empty() && fs[m - 1] < spec.last_f_floor {
        fs[m - 1] = spec.last_f_floor.clone();
    }
    let eps = BigRat::from_i128(1, 2000);
    let ds = compact_pool_ds_big(&fs, &eps);
    let gamma = gamma_from_pool_big(n, &ds);
    let ratio = x
        .mul(&flag_tau_big(n, spec.r))
        .div(&gamma)
        .div(&BigRat::from_int((4 * n * n) as i128))
        .div(&flag_k_big(n));
    let (b_prime, cert) = build_rat_log_cert_big(n, &ratio, 20, 512);
    assert!(check_cell_final(
        n, spec.r, m, &x, &fs, &ds, &b_prime, &b_prime, &cert
    ));
    CellRecord {
        r: spec.r,
        a_supp: spec.a_supp,
        d_cell: spec.d_cell,
        h_r: spec.h_r.clone(),
        m,
        x,
        shifts_used,
        fs,
        ds,
        gamma,
        cell_ratio: ratio,
        b_prime,
        cert,
    }
}

// Fast float PAV evaluation for Stage-2 search
struct CellFloat {
    r: usize,
    a_supp: usize,
    d_cell: usize,
    h_f: f64,
    floor_f: f64,
}

fn eval_cells_float(
    n: usize,
    cells: &[CellFloat],
    avec: &[usize],
    shift_den: usize,
    k_f: f64,
    cs_f: &[f64],
    taus_f: &HashMap<usize, f64>,
    w_pows: &[f64],
) -> (f64, (usize, usize), BTreeMap<usize, f64>) {
    let mut bmax = -1e9f64;
    let mut argmax = (0usize, 0usize);
    let mut log_lam_map: BTreeMap<usize, f64> = BTreeMap::new();
    let mut fs_f = Vec::with_capacity(n);
    let mut blocks: Vec<(f64, f64, usize, usize)> = Vec::with_capacity(n);
    let mut ds_f = Vec::with_capacity(n);

    for cell in cells {
        let m = n - 1 - cell.r;
        fs_f.clear();
        for j in 1..=m {
            let je = effective_j_for_cell(n, cell.r, cell.a_supp, j);
            let a_j = avec.get(je - 1).copied().unwrap_or(0);
            let qv = flag_fdelta_q_with(n, je, a_j, shift_den);
            fs_f.push((qv.num as f64) / (qv.den as f64));
        }
        if cell.floor_f > 0.0 && !fs_f.is_empty() && fs_f[m - 1] < cell.floor_f {
            fs_f[m - 1] = cell.floor_f;
        }
        for j in (0..m.saturating_sub(1)).rev() {
            if fs_f[j + 1] < fs_f[j] {
                fs_f[j] = fs_f[j + 1];
            }
        }
        blocks.clear();
        for j in 0..m {
            let db = if j > 0 { fs_f[j] - fs_f[j - 1] } else { fs_f[j] };
            blocks.push((db, w_pows[j], j, j));
            while blocks.len() >= 2 {
                let len = blocks.len();
                if blocks[len - 2].0 / blocks[len - 2].1 > blocks[len - 1].0 / blocks[len - 1].1 {
                    let b2 = blocks.pop().unwrap();
                    let b1 = blocks.pop().unwrap();
                    blocks.push((b1.0 + b2.0, b1.1 + b2.1, b1.2, b2.3));
                } else {
                    break;
                }
            }
        }
        ds_f.resize(m, 0.0);
        for &(db, sw, s, e) in &blocks {
            let y = db / sw;
            for i in s..=e {
                ds_f[i] = y * w_pows[i];
            }
        }
        let mut gam_f = 1.0f64;
        let mut log_pds = 0.0f64;
        for (idx, &d) in ds_f.iter().enumerate() {
            gam_f *= d / cs_f[idx];
            log_pds += d.ln();
        }
        let dc_f = cell.d_cell as f64;
        let log_lam = dc_f.ln() - log_pds;
        log_lam_map
            .entry(cell.r)
            .and_modify(|cur| *cur = cur.max(log_lam))
            .or_insert(log_lam);
        let tau_r = taus_f[&cell.r];
        let b = (n as f64 / 2.0) * (dc_f * tau_r / (cell.h_f * gam_f * k_f)).ln();
        if b > bmax {
            bmax = b;
            argmax = (cell.r, cell.a_supp);
        }
    }
    (bmax, argmax, log_lam_map)
}

fn u_bound_dmax_cell_float(
    n: usize,
    j: usize,
    a: usize,
    shift_den: usize,
    k: usize,
    dmax: u64,
    m_val_f: f64,
    log_lam_map: &BTreeMap<usize, f64>,
) -> f64 {
    let fq = flag_fdelta_q_with(n, j, a, shift_den);
    let f = fq.num as f64 / fq.den as f64;
    let th2 = 2.0f64.powi(j as i32) * (f / j as f64).powi(j as i32);
    let dm_f = dmax as f64;
    let d2th2 = dm_f * dm_f * th2;
    if d2th2 >= 1.0 {
        return 1e9;
    }
    let inner = (n - k) as f64 * d2th2 / (k as f64 * (1.0 - d2th2));
    let is_sharp = d2th2 < 1.0 / n as f64;
    let log_pref = max_cell_log_pref_pow_n_float(n, k, m_val_f, is_sharp, log_lam_map);
    0.5 * (log_pref + (k as f64) * inner.ln())
}

fn class_pd_req_cell(
    n: usize,
    j: usize,
    a: usize,
    shift_den: usize,
    k: usize,
    b0: f64,
    diff_d: f64,
    m_val_f: f64,
    log_lam_map: &BTreeMap<usize, f64>,
) -> f64 {
    let fq = flag_fdelta_q_with(n, j, a, shift_den);
    let f = fq.num as f64 / fq.den as f64;
    let th2 = 2.0f64.powi(j as i32) * (f / j as f64).powi(j as i32);

    let log_pref_am = max_cell_log_pref_pow_n_float(n, k, m_val_f, false, log_lam_map);
    let log_e_am = (2.0 * b0 - log_pref_am) / (k as f64);
    let g_max_am = if log_e_am > 400.0 {
        (0.999999 / th2).sqrt()
    } else {
        let e_am = log_e_am.exp();
        ((k as f64 * e_am / ((n - k) as f64 + k as f64 * e_am)) / th2).sqrt()
    };
    let req_am = b0 - ((k - 1) as f64) * g_max_am.ln() + diff_d;

    let log_pref_sh = max_cell_log_pref_pow_n_float(n, k, m_val_f, true, log_lam_map);
    let log_e_sh = (2.0 * b0 - log_pref_sh) / (k as f64);
    let rho_sh = if log_e_sh > 400.0 {
        0.9999 / (n as f64)
    } else {
        let e_sh = log_e_sh.exp();
        (0.9999 / (n as f64)).min((k as f64) * e_sh / ((n - k) as f64 + k as f64 * e_sh))
    };
    let g_max_sh = (rho_sh / th2).sqrt();
    let req_sh = b0 - ((k - 1) as f64) * g_max_sh.ln() + diff_d;
    req_am.min(req_sh)
}

fn step_shifts_pdd(
    n: usize,
    max_j: usize,
    a_prev_full: &[usize],
    a_cap_full: &[usize],
    shift_den: usize,
    b0_f: f64,
    dmax_tgt_f: f64,
    pd_tgt_f: f64,
    pdd_logs: &[f64],
    m_f: f64,
    log_lam_map: &BTreeMap<usize, f64>,
    dmax_tab: &[u64],
) -> Vec<usize> {
    let mut a_next = a_prev_full.to_vec();
    for j in 1..=max_j {
        let a_start = a_prev_full[j - 1];
        let a_hi = a_cap_full[j - 1];
        let mut best_a = a_start;
        if a_start < a_hi {
            let check_a = |a: usize| -> bool {
                for k in 2..=(n - j) {
                    if t3w_ok_q_with(n, j, k, a, shift_den) {
                        continue;
                    }
                    let e = n - k;
                    if e < dmax_tab.len()
                        && u_bound_dmax_cell_float(n, j, a, shift_den, k, dmax_tab[e], m_f, log_lam_map)
                            < dmax_tgt_f - 0.001
                    {
                        continue;
                    }
                    if class_pd_req_cell(n, j, a, shift_den, k, b0_f, pdd_logs[k], m_f, log_lam_map) > pd_tgt_f {
                        return false;
                    }
                }
                true
            };
            if check_a(a_hi) {
                best_a = a_hi;
            } else {
                let mut lo = a_start + 1;
                let mut hi = a_hi - 1;
                while lo <= hi {
                    let mid = lo + (hi - lo) / 2;
                    if check_a(mid) {
                        best_a = mid;
                        lo = mid + 1;
                    } else {
                        if mid == 0 {
                            break;
                        }
                        hi = mid - 1;
                    }
                }
            }
        }
        a_next[j - 1] = best_a;
    }
    a_next
}

// ==============================================================================
// 6. Tier-B / RelationRank Cell Specs for n = 6..20
// ==============================================================================

pub(crate) fn max_surviving_prod_dp(n: usize, r: usize, a_supp: usize) -> usize {
    let mut odds = Vec::new();
    let lim = a_supp.min(n);
    let mut w = 3usize;
    while w <= lim {
        odds.push(w);
        w += 2;
    }
    if odds.is_empty() {
        return 0;
    }
    let (dn, dd) = crate::sc_caps::riesz_delta_lo(n).unwrap();
    let mut max_p = 0usize;
    let mut seq = vec![0usize; r];
    fn comb(
        idx: usize,
        start: usize,
        odds: &[usize],
        r: usize,
        n: usize,
        a_supp: usize,
        dn: u64,
        dd: u64,
        seq: &mut [usize],
        max_p: &mut usize,
    ) {
        if idx == r {
            if a_supp % 2 == 1 && r >= 2 && seq[r - 2] == a_supp {
                return;
            }
            let p: usize = seq.iter().product();
            if p <= *max_p {
                return;
            }
            if !crate::sc_caps::check_seq_scp(n, a_supp, seq, 0, false)
                && !crate::sc_caps::check_seq_rr(n, a_supp, seq, None)
            {
                *max_p = p;
            }
            return;
        }
        for i in start..odds.len() {
            seq[idx] = odds[i];
            comb(idx + 1, i, odds, r, n, a_supp, dn, dd, seq, max_p);
        }
    }
    comb(0, 0, &odds, r, n, a_supp, dn, dd, &mut seq, &mut max_p);
    max_p
}

fn expand_tier_b_cells(
    n: usize,
    dp_cells: &[(usize, usize, usize)],
    h_map: &BTreeMap<usize, BigRat>,
) -> Vec<CellSpec> {
    let q14 = BigRat::from_i128(((n - 3) * (n - 3)) as i128, (4 * (n + 1) * (n + 1)) as i128);
    let q29 = BigRat::from_i128(
        4 * ((2 * n as i128 - 7) * (2 * n as i128 - 7)),
        (81 * (n + 1) * (n + 1)) as i128,
    );
    let h4_126_eff = |nn: usize| -> Option<BigRat> {
        match nn {
            15 => Some(BigRat::from_int(348)),
            16 => Some(BigRat::from_int(433)),
            17 => Some(BigRat::from_i128(1059, 2)),
            18 => Some(BigRat::from_i128(1277, 2)),
            19 => Some(BigRat::from_int(749)),
            20 => Some(BigRat::from_int(871)),
            _ => None,
        }
    };
    let r5_dlim = |nn: usize, a_s: usize| -> Option<usize> {
        let idx = if nn >= 18 { 18 } else { nn };
        match (idx, a_s) {
            (15, 6) | (15, 7) => Some(1531),
            (15, 8) => Some(4169),
            (15, 9) => Some(6863),
            (15, 10) => Some(11161),
            (15, 11) => Some(17890),
            (16, 6) | (16, 7) => Some(1373),
            (16, 8) => Some(3712),
            (16, 9) => Some(6031),
            (16, 10) => Some(9653),
            (16, 11) => Some(15151),
            (17, 6) | (17, 7) => Some(1231),
            (17, 8) => Some(3310),
            (17, 9) => Some(5321),
            (17, 10) => Some(8412),
            (17, 11) => Some(12995),
            (18, 6) | (18, 7) => Some(1107),
            (18, 8) => Some(2962),
            (18, 9) => Some(4721),
            (18, 10) => Some(7391),
            (18, 11) => Some(11277),
            _ => None,
        }
    };

    let mut out = Vec::new();
    for &(r, a_supp, dc) in dp_cells {
        let h_r = h_map[&r].clone();
        if n <= 14 {
            // For n = 13, 14 (and 11, 12 MR), emit standard MR cells
            out.push(CellSpec {
                r,
                a_supp,
                d_cell: dc,
                h_r,
                last_f_floor: BigRat::zero(),
            });
            continue;
        }
        if r == 4 {
            if a_supp == 5 {
                if n >= 17 {
                    continue;
                }
                if n == 15 {
                    out.push(CellSpec {
                        r: 4,
                        a_supp: 5,
                        d_cell: dc.min(100),
                        h_r,
                        last_f_floor: BigRat::from_i128(9, 64),
                    });
                } else {
                    out.push(CellSpec {
                        r: 4,
                        a_supp: 5,
                        d_cell: dc.min(88),
                        h_r: h_r.clone(),
                        last_f_floor: q14.clone(),
                    });
                    out.push(CellSpec {
                        r: 4,
                        a_supp: 5,
                        d_cell: dc.min(100),
                        h_r,
                        last_f_floor: BigRat::from_i128(25, 144),
                    });
                }
            } else if a_supp == 6 {
                let dcap = match n {
                    15 => 225,
                    16 | 17 => 133,
                    _ => 81,
                };
                out.push(CellSpec {
                    r: 4,
                    a_supp: 6,
                    d_cell: dc.min(dcap),
                    h_r: h_r.clone(),
                    last_f_floor: q14.clone(),
                });
                let ex_list: Vec<(usize, BigRat, BigRat)> = match n {
                    15 => vec![
                        (48, BigRat::from_i128(760, 10000), h_r.clone()),
                        (64, BigRat::from_i128(1680, 10000), h_r.clone()),
                        (72, BigRat::from_i128(1149, 10000), h_r.clone()),
                        (120, BigRat::from_i128(1462, 10000), h_r.clone()),
                        (147, BigRat::from_i128(1093, 10000), h_r.clone()),
                        (174, BigRat::from_i128(1276, 10000), h_r.clone()),
                        (225, BigRat::from_i128(1409, 10000), BigRat::from_i128(3268, 10)),
                        (225, BigRat::from_i128(1288, 10000), BigRat::from_int(364)),
                        (225, BigRat::from_i128(1258, 10000), BigRat::from_int(376)),
                        (225, BigRat::from_i128(1288, 10000), BigRat::from_int(360)),
                        (193, BigRat::from_i128(1258, 10000), BigRat::from_i128(3268, 10)),
                    ],
                    16 => vec![
                        (48, BigRat::from_i128(824, 10000), h_r.clone()),
                        (64, BigRat::from_i128(1734, 10000), h_r.clone()),
                        (72, BigRat::from_i128(1207, 10000), h_r.clone()),
                        (120, BigRat::from_i128(1507, 10000), h_r.clone()),
                    ],
                    17 => vec![
                        (48, BigRat::from_i128(864, 10000), h_r.clone()),
                        (64, BigRat::from_i128(1783, 10000), h_r.clone()),
                        (72, BigRat::from_i128(1253, 10000), h_r.clone()),
                        (120, BigRat::from_i128(1547, 10000), h_r.clone()),
                    ],
                    18 => vec![
                        (48, BigRat::from_i128(901, 10000), h_r.clone()),
                        (64, BigRat::from_i128(1828, 10000), h_r.clone()),
                        (72, BigRat::from_i128(1294, 10000), h_r.clone()),
                    ],
                    19 => vec![
                        (48, BigRat::from_i128(935, 10000), h_r.clone()),
                        (64, BigRat::from_i128(1868, 10000), h_r.clone()),
                        (72, BigRat::from_i128(1294, 10000), h_r.clone()),
                    ],
                    _ => vec![
                        (48, BigRat::from_i128(966, 10000), h_r.clone()),
                        (64, BigRat::from_i128(1905, 10000), h_r.clone()),
                        (72, BigRat::from_i128(1294, 10000), h_r.clone()),
                    ],
                };
                for (dex, cex, hex) in ex_list {
                    out.push(CellSpec {
                        r: 4,
                        a_supp: 6,
                        d_cell: dc.min(dex),
                        h_r: hex,
                        last_f_floor: cex,
                    });
                }
            } else if a_supp == 7 {
                let dcap = if n == 15 { 225 } else { 171 };
                out.push(CellSpec {
                    r: 4,
                    a_supp: 7,
                    d_cell: dc.min(dcap),
                    h_r: h_r.clone(),
                    last_f_floor: q14.clone(),
                });
                let h126 = h4_126_eff(n).unwrap_or(h_r);
                out.push(CellSpec {
                    r: 4,
                    a_supp: 7,
                    d_cell: dc.min(126),
                    h_r: h126,
                    last_f_floor: q29.clone(),
                });
            } else {
                let dcap = if a_supp == 8 {
                    let cap8 = match n {
                        15 => 525,
                        16 => 441,
                        _ => 375,
                    };
                    dc.min(cap8)
                } else if a_supp == 9 {
                    dc.min(if n <= 17 { 675 } else { 567 })
                } else if a_supp % 2 == 0 {
                    dc.min(9 * (a_supp - 1) * (a_supp - 1))
                } else {
                    dc.min(9 * (a_supp - 2) * a_supp)
                };
                if dcap <= 175 * (a_supp - 5) {
                    out.push(CellSpec {
                        r: 4,
                        a_supp,
                        d_cell: dcap,
                        h_r: h_r.clone(),
                        last_f_floor: q14.clone(),
                    });
                    if n == 15 && a_supp == 8 {
                        out.push(CellSpec {
                            r: 4,
                            a_supp: 8,
                            d_cell: dc.min(285),
                            h_r,
                            last_f_floor: q29.clone(),
                        });
                    }
                } else {
                    out.push(CellSpec {
                        r: 4,
                        a_supp,
                        d_cell: dcap,
                        h_r,
                        last_f_floor: BigRat::zero(),
                    });
                }
            }
        } else if r == 5 {
            let dcap = r5_dlim(n, a_supp).map_or(dc, |c| dc.min(c));
            out.push(CellSpec {
                r: 5,
                a_supp,
                d_cell: dcap,
                h_r,
                last_f_floor: BigRat::zero(),
            });
        } else if r == 6 {
            let dcap = if a_supp == 8 {
                dc.min(36015)
            } else if a_supp == 10 {
                dc.min(178605)
            } else if a_supp >= 11 && n <= 18 {
                dc.min(337000)
            } else {
                dc
            };
            out.push(CellSpec {
                r: 6,
                a_supp,
                d_cell: dcap,
                h_r,
                last_f_floor: BigRat::zero(),
            });
        } else {
            out.push(CellSpec {
                r,
                a_supp,
                d_cell: dc,
                h_r,
                last_f_floor: BigRat::zero(),
            });
        }
    }
    out
}

fn make_cells_for_interval(
    n: usize,
    use_r0_only: bool,
    w_lo: Q128,
    dp_cells: &[(usize, usize, usize)],
    h_uncond: &BTreeMap<usize, BigRat>,
    schur_w: &BTreeMap<(usize, usize, Q128), BigRat>,
    sc_caps: &BTreeMap<(usize, usize), usize>,
    gmap: Option<&BTreeMap<(usize, usize), usize>>,
) -> Vec<CellSpec> {
    if use_r0_only {
        let mut h0 = h_uncond[&0].clone();
        for (&(nn, rr, wl), hv) in schur_w {
            if nn == n && rr == 0 && !wl.gt(w_lo) && *hv > h0 {
                h0 = hv.clone();
            }
        }
        return vec![CellSpec {
            r: 0,
            a_supp: n,
            d_cell: 1,
            h_r: h0,
            last_f_floor: BigRat::zero(),
        }];
    }

    let r_top = if n <= 14 {
        match n {
            11 => 7,
            12 => 8,
            13 => 8,
            14 => 9,
            _ => 0,
        }
    } else {
        9
    };
    let r_lo = match n {
        11 | 12 => 2,
        13 | 14 => 3,
        _ => 4,
    };
    let mut h_w = BTreeMap::new();
    for r in r_lo..=r_top {
        let mut best = h_uncond[&r].clone();
        for (&(nn, rr, wl), hv) in schur_w {
            if nn == n && rr == r && !wl.gt(w_lo) && *hv > best {
                best = hv.clone();
            }
        }
        h_w.insert(r, best);
    }

    let mut ext = Vec::new();
    for mut cs in expand_tier_b_cells(n, dp_cells, &h_w) {
        if n >= 15 && cs.r == 4 && cs.a_supp == 7 && cs.d_cell <= 126 {
            if cs.h_r < h_w[&4] {
                cs.h_r = h_w[&4].clone();
            }
        }
        let mut cap = *sc_caps.get(&(cs.r, cs.a_supp)).unwrap_or(&cs.d_cell);
        if let Some(gm) = gmap {
            if let Some(&gcap) = gm.get(&(cs.r, cs.a_supp)) {
                if gcap == 0 {
                    continue;
                }
                cap = cap.min(gcap);
            }
        }
        cs.d_cell = cs.d_cell.min(cap);
        let d_cell_unweighted = cs.d_cell;
        if cs.d_cell == 0 {
            continue;
        }
        // The final profile cap can newly satisfy the already-proved rank-4
        // quarter-clearance determinant hypothesis. Apply this after taking
        // the real unweighted cap, rather than losing the floor using only the
        // pre-cap Dmax or spuriously gaining it from a weighted-only diagnostic.
        if cs.r == 4 && cs.a_supp >= 8 && d_cell_unweighted <= 175 * (cs.a_supp - 5) {
            let q14 = BigRat::from_i128(
                ((n - 3) * (n - 3)) as i128,
                (4 * (n + 1) * (n + 1)) as i128,
            );
            cs.last_f_floor = cs.last_f_floor.max(q14);
        }
        ext.push(cs);
    }
    ext
}

// ==============================================================================
// 7. Stage-2 Global Plan, Coarsening, Exact Interval Construction & Verification
// ==============================================================================

struct EvalHelpers {
    k_f: f64,
    cs_f: Vec<f64>,
    taus_f: HashMap<usize, f64>,
    w_pows: Vec<f64>,
}

impl EvalHelpers {
    fn new(n: usize) -> Self {
        let k_f = flag_k_big(n).to_f64();
        let cs_f: Vec<f64> = (1..n).map(|j| {
            let c = flag_c_q(n, j);
            c.num as f64 / c.den as f64
        }).collect();
        let mut taus_f = HashMap::new();
        for r in 0..n {
            taus_f.insert(r, flag_tau_big(n, r).to_f64());
        }
        let w_pows: Vec<f64> = (0..n).map(|i| (4.0f64 / 3.0).powi(i as i32)).collect();
        Self { k_f, cs_f, taus_f, w_pows }
    }
}

fn solve_interval_stage2_sound(
    n: usize,
    max_j: usize,
    cells_f: &[CellFloat],
    a_init_sub: &[usize],
    a_cap_w_sub: &[usize],
    shift_den: usize,
    b0_init_f: f64,
    b_tgt_f: f64,
    pd_tgt_f: f64,
    pdd_logs: &[f64],
    m_f: f64,
    dmax_tab: &[u64],
    max_stages: usize,
    stop_at_target: bool,
    eh: &EvalHelpers,
) -> f64 {
    let mut a_cur = vec![0usize; n - 1];
    a_cur[..a_init_sub.len()].copy_from_slice(a_init_sub);
    let mut a_cap_full = vec![0usize; n - 1];
    a_cap_full[..a_cap_w_sub.len()].copy_from_slice(a_cap_w_sub);
    let mut b_prior = b0_init_f;

    for _st_idx in 0..max_stages {
        let (bsc_now, _, log_lam) = eval_cells_float(n, cells_f, &a_cur, shift_den, eh.k_f, &eh.cs_f, &eh.taus_f, &eh.w_pows);
        if stop_at_target && bsc_now <= b_tgt_f - 0.002 {
            return bsc_now;
        }
        if bsc_now + 0.002 < b_prior {
            b_prior = bsc_now + 0.002;
        }
        let a_nxt = step_shifts_pdd(n, max_j, &a_cur, &a_cap_full, shift_den, b_prior, b_tgt_f, pd_tgt_f, pdd_logs, m_f, &log_lam, dmax_tab);
        if a_nxt == a_cur {
            break;
        }
        a_cur = a_nxt;
    }
    eval_cells_float(n, cells_f, &a_cur, shift_den, eh.k_f, &eh.cs_f, &eh.taus_f, &eh.w_pows).0
}

fn to_cells_float(specs: &[CellSpec]) -> Vec<CellFloat> {
    specs
        .iter()
        .map(|s| CellFloat {
            r: s.r,
            a_supp: s.a_supp,
            d_cell: s.d_cell,
            h_f: s.h_r.to_f64(),
            floor_f: s.last_f_floor.to_f64(),
        })
        .collect()
}

pub(crate) fn pmin_lists_for_n(n: usize, is_low_mode: bool) -> Vec<(String, u64)> {
    if !is_low_mode {
        return match n {
            17 => vec![("p_gt_18".into(), 19), ("p_ge_163".into(), 163), ("p_ge_211".into(), 211), ("p_ge_257".into(), 257)],
            18 => vec![("p_gt_19".into(), 23), ("p_ge_211".into(), 211), ("p_ge_331".into(), 331)],
            19 => vec![("p_gt_20".into(), 23), ("p_ge_347".into(), 347)],
            20 => vec![("p_gt_21".into(), 23), ("p_ge_401".into(), 401)],
            _ => panic!("unexpected n={}", n),
        };
    }
    match n {
        6 => vec![("p_gt_7".into(), 11), ("B43".into(), 43)],
        7 => vec![("p_gt_8".into(), 11), ("B47".into(), 47), ("B59".into(), 59)],
        8 => vec![("p_gt_9".into(), 11), ("B53".into(), 53), ("B73".into(), 73)],
        9 => vec![("p_gt_10".into(), 11), ("B97".into(), 97), ("B137".into(), 137)],
        10 => vec![("p_gt_11".into(), 13), ("B113".into(), 113)],
        11 => vec![("p_gt_12".into(), 13), ("B47".into(), 47), ("B137".into(), 137)],
        12 => vec![("p_gt_13".into(), 17), ("B157".into(), 157), ("B167".into(), 167)],
        13 => vec![("p_gt_14".into(), 17), ("B191".into(), 191)],
        14 => vec![("p_gt_15".into(), 17), ("B211".into(), 211)],
        15 => vec![("p_gt_16".into(), 17), ("p_ge_181".into(), 181)],
        16 => vec![("p_gt_17".into(), 19), ("p_ge_257".into(), 257)],
        _ => panic!("unexpected low n={}", n),
    }
}

fn build_pd_witnesses_for_stage_pdd(
    n: usize,
    max_j: usize,
    shift_den: usize,
    a_prev_full: &[usize],
    a_next_full: &[usize],
    b0_rat: &BigRat,
    lam_list: &[(usize, BigRat)],
    primes: &[u64],
    facs: &[(u64, u32)],
    mn_rat: &BigRat,
    skip_jk: &[(usize, usize)],
) -> Vec<PdWitness> {
    let mut n_q = BigUint::one();
    for &p in primes {
        n_q = n_q.mul_u64(p);
    }
    let b0_f = b0_rat.to_f64();
    let m_val_f = mn_rat.to_f64();
    let log_lam_map: BTreeMap<usize, f64> = lam_list.iter().map(|(r, q)| (*r, q.log_abs_f64())).collect();
    let mut witnesses = Vec::new();
    let n_rat = BigRat::from_int(n as i128);
    let one_over_n = BigRat::from_i128(1, n as i128);

    for j in 1..=max_j {
        let a = a_next_full[j - 1];
        if a <= a_prev_full[j - 1] {
            continue;
        }
        let fq = q_to_big(flag_fdelta_q_with(n, j, a, shift_den));
        let th2 = BigRat::from_big(false, BigUint::one().shl(j), BigUint::one())
            .mul(&fq.div(&BigRat::from_int(j as i128)).pow(j as u32));
        let th2_f = th2.to_f64();
        for k in 2..=(n - j) {
            if t3w_ok_q_with(n, j, k, a, shift_den) || skip_jk.contains(&(j, k)) {
                continue;
            }
            let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
            let log_neff = n_eff.log_f64();
            let g_min = ((b0_f - log_neff) / ((k - 1) as f64)).exp();

            let gmax_for = |is_sh: bool| -> f64 {
                let log_pref = max_cell_log_pref_pow_n_float(n, k, m_val_f, is_sh, &log_lam_map);
                let log_e = (2.0 * b0_f - log_pref) / (k as f64);
                let rho = if log_e > 400.0 {
                    if is_sh { 0.9999 / (n as f64) } else { 0.999999 }
                } else {
                    let e = log_e.exp();
                    let base = (k as f64) * e / ((n - k) as f64 + (k as f64) * e);
                    if is_sh { base.min(0.9999 / (n as f64)) } else { base }
                };
                (rho / th2_f).sqrt()
            };
            let g_max_am = gmax_for(false);
            let g_max_sh = gmax_for(true);
            let (g_win_lo, g_win_hi) = if g_min < g_max_sh {
                (g_min, g_max_sh)
            } else {
                (g_min.max((1.0 / ((n as f64) * th2_f)).sqrt()), g_max_am)
            };
            assert!(
                g_win_lo < g_win_hi,
                "PDD window empty at (n={}, j={}, k={}, a={}): G_min={}, sh={}, am={}",
                n, j, k, a, g_min, g_max_sh, g_max_am
            );
            let (g_p, u_cert, pd_cert) = {
                let mut solved = None;
                for &(f_lo, f_hi) in &[(0.1f64, 0.9f64), (0.55f64, 0.95f64), (0.8f64, 0.98f64)] {
                    let g_lo_f = g_win_lo + f_lo * (g_win_hi - g_win_lo);
                    let g_hi_f = g_win_lo + f_hi * (g_win_hi - g_win_lo);
                    let scale: i128 = if g_hi_f - g_lo_f > 5e-4 {
                        10000
                    } else if g_hi_f - g_lo_f > 1e-6 {
                        1_000_000
                    } else {
                        1_000_000_000
                    };
                    let lo_q = BigRat::from_i128((g_lo_f * scale as f64).ceil() as i128, scale);
                    let hi_q = BigRat::from_i128((g_hi_f * scale as f64).floor() as i128, scale);
                    let cand_gp = BigRat::simplest_in_interval(&lo_q, &hi_q);

                    let gp2_th2 = cand_gp.mul(&cand_gp).mul(&th2);
                    if gp2_th2 >= BigRat::one() {
                        continue;
                    }
                    let is_sharp = gp2_th2 < one_over_n;
                    let inner = BigRat::from_int((n - k) as i128)
                        .mul(&gp2_th2)
                        .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&gp2_th2)));
                    let x_u = max_cell_pref_pow_n_rat(n, k, mn_rat, is_sharp, lam_list).mul(&inner.pow(k as u32));
                    let (bu_prime, cand_u_cert) = build_rat_log_cert_big(1, &x_u, 22, 2048);
                    if bu_prime > *b0_rat {
                        continue;
                    }

                    let mut m_pd_bu = b0_rat.floor_nonneg();
                    if BigRat::from_big(false, m_pd_bu.clone(), BigUint::one()) < *b0_rat {
                        m_pd_bu.add_u64_assign(1);
                    }
                    let m_pd = m_pd_bu.to_u64().unwrap() as u32;
                    let m_pd_rat = BigRat::from_int(m_pd as i128);
                    let gp_pow_num = cand_gp.num.pow((k - 1) as u32);
                    let gp_pow_den = cand_gp.den.pow((k - 1) as u32);
                    let eh_num_m = BigUint::from_u64(EH_NUM_RED).pow(m_pd);
                    let eh_den_m = BigUint::from_u64(EH_DEN_RED).pow(m_pd);
                    let lhs_base = eh_num_m.mul(&gp_pow_den);
                    let rhs_base = n_eff.mul(&gp_pow_num).mul(&eh_den_m);

                    let cand_pd_cert = if m_pd_rat == *b0_rat {
                        Some((m_pd, 0, 0, 1))
                    } else {
                        let m_minus_b0 = m_pd_rat.sub(b0_rat);
                        let mut found: Option<(u32, u32, u64, u64)> = None;
                        'k_loop: for &k_pd in &[1u32, 4, 16, 64, 256, 1024, 4096, 16384] {
                            let tgt = m_minus_b0.div(&BigRat::from_int(k_pd as i128));
                            let t_den = tgt.den.to_u64().unwrap_or(1);
                            let mut dens = vec![100u64, 1000, 10000, 100_000, 1_000_000];
                            if !dens.contains(&t_den) && t_den <= 10_000_000 {
                                dens.push(t_den);
                            }
                            for d_pd in dens {
                                let c_pd_bu = tgt.num.mul_u64(d_pd).div_rem(&tgt.den).0;
                                let Some(c_pd) = c_pd_bu.to_u64() else { continue; };
                                let lhs = lhs_base.mul(&BigUint::from_u64(d_pd).pow(k_pd));
                                let rhs = rhs_base.mul(&BigUint::from_u64(c_pd + d_pd).pow(k_pd));
                                if lhs < rhs {
                                    found = Some((m_pd, k_pd, c_pd, d_pd));
                                    break 'k_loop;
                                }
                            }
                        }
                        found
                    };
                    if let Some(pc) = cand_pd_cert {
                        solved = Some((cand_gp, cand_u_cert, pc));
                        break;
                    }
                }
                solved.unwrap_or_else(|| panic!("PD E_HI cert failed at (n={}, j={}, k={})", n, j, k))
            };
            assert!(verify_pd_witness_cell_sharp_pdd(
                n, j, k, a, shift_den, b0_rat, mn_rat, lam_list, &n_q, facs, &g_p, &u_cert, &pd_cert
            ));
            let _ = &n_rat;
            witnesses.push(PdWitness {
                j,
                k,
                a,
                g_p,
                u_cert,
                pd_cert,
            });
        }
    }
    witnesses
}

fn solve_track_div(
    n: usize,
    use_r0_only: bool,
    max_j: usize,
    shift_den: usize,
    is_low_mode: bool,
    track_name: &str,
    gmap: Option<&BTreeMap<(usize, usize), usize>>,
    div_label: &str,
    d_val: u128,
    base_ints: &[(Q128, Q128)],
    rpp_w_n: &BTreeMap<Q128, Vec<usize>>,
    dp_cells: &[(usize, usize, usize)],
    h_uncond: &BTreeMap<usize, BigRat>,
    schur_w: &BTreeMap<(usize, usize, Q128), BigRat>,
    sc_caps: &BTreeMap<(usize, usize), usize>,
    s1_cells: &[CellRecord],
    a_init_sub: &[usize],
    b0_rat: &BigRat,
    mn_rat: &BigRat,
    dmax_tab: &[u64],
    silver_q18: &[u64],
) -> TrackDivResult {
    let facs = factorize_d(d_val);
    assert!(check_dvd_facs(&BigUint::from_u128(d_val), &facs));
    let eh = EvalHelpers::new(n);
    let m_f = mn_rat.to_f64();
    let b0_f = b0_rat.to_f64();
    let d_big = BigUint::from_u128(d_val);
    let mut pdd_logs = vec![0.0f64; n + 1];
    for k in 2..=n {
        let bon = pdd_bonus_list(&facs, k as u32);
        pdd_logs[k] = (d_val as f64).ln() - bon.log_f64();
    }

    let base_items: Vec<(Q128, Q128, Vec<CellFloat>)> = base_ints
        .iter()
        .map(|&(wl, wh)| {
            let sp = make_cells_for_interval(n, use_r0_only, wl, dp_cells, h_uncond, schur_w, sc_caps, gmap);
            (wl, wh, to_cells_float(&sp))
        })
        .collect();

    let mut b_rppw_only_f = -1e9f64;
    for (_wl, wh, cf) in &base_items {
        let b = eval_cells_float(n, cf, &rpp_w_n[wh], shift_den, eh.k_f, &eh.cs_f, &eh.taus_f, &eh.w_pows).0;
        if b > b_rppw_only_f {
            b_rppw_only_f = b;
        }
    }

    // Binary search minimum sound Stage-2 B_target across all base intervals
    let all_close_with = |btgt: f64, pd_tgt: f64| -> bool {
        base_items.iter().all(|(_wl, wh, cf)| {
            solve_interval_stage2_sound(
                n, max_j, cf, a_init_sub, &rpp_w_n[wh], shift_den, b0_f, btgt, pd_tgt, &pdd_logs, m_f, dmax_tab, 48, false, &eh,
            ) <= btgt
        })
    };
    let pmin_list = pmin_lists_for_n(n, is_low_mode);
    let b_plan_indep = if all_close_with(b_rppw_only_f + 0.005, b_rppw_only_f + 0.005) {
        b_rppw_only_f
    } else {
        let mut lo = b_rppw_only_f;
        let mut hi = b0_f;
        for _ in 0..22 {
            let mid = 0.5 * (lo + hi);
            if all_close_with(mid, mid) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    };
    // If prime-list-independent Stage-2 stalls above the R++ floor, check whether the actual
    // prime lists covering b_rppw_only_f provide a higher PD threshold min_log_n > b_tgt_f
    // (sound: PddWaste.checkPDWitnessCellSharpPddQ uses D * N_Q directly, while Dmax still uses B_target).
    let b_plan = if b_plan_indep > b_rppw_only_f + 0.01 {
        let b_try_rat = BigRat::from_i128(((b_rppw_only_f + 0.005) * 10000.0).ceil() as i128, 10000);
        let mut min_log_n = f64::INFINITY;
        for &(_, p_start) in &pmin_list {
            let (_, log_n, _, _) = knapsack_prime_list(n + 1, &b_try_rat, d_val, p_start, &[], &[]);
            if log_n < min_log_n {
                min_log_n = log_n;
            }
        }
        if n == 18 && div_label == "baseLcm" && (track_name == "G_SetI" || track_name == "G_SetII") {
            let log_q18 = (d_val as f64).ln() + silver_q18.iter().map(|&q| (q as f64).ln()).sum::<f64>();
            if log_q18 < min_log_n {
                min_log_n = log_q18;
            }
        }
        let pd_avail = (min_log_n - 0.002).max(b_rppw_only_f + 0.005);
        if all_close_with(b_rppw_only_f + 0.005, pd_avail) {
            b_rppw_only_f
        } else if pd_avail > b_rppw_only_f + 0.01 {
            let mut lo = b_rppw_only_f;
            let mut hi = b_plan_indep;
            for _ in 0..22 {
                let mid = 0.5 * (lo + hi);
                if all_close_with(mid, pd_avail.max(mid)) {
                    hi = mid;
                } else {
                    lo = mid;
                }
            }
            hi
        } else {
            b_plan_indep
        }
    } else {
        b_plan_indep
    };

    let mut cushion = 0.005f64;
    loop {
        let cm = if n <= 14 { 0.002 } else { (cushion * 0.4).clamp(0.002, 0.02) };
        let b_tgt_try = ((b_plan + cushion) * 10000.0).ceil() as i128;
        let b_tgt_rat = BigRat::from_i128(b_tgt_try, 10000);
        let b_tgt_f = b_tgt_rat.to_f64();

        let mut prime_variants: Vec<PrimeListVariant> = Vec::new();
        for (pl_name, p_start) in &pmin_list {
            let (primes, log_n, margin, cert_sub) = knapsack_prime_list(n + 1, &b_tgt_rat, d_val, *p_start, &[], &[]);
            assert!(verify_log_bound_cert_sub(&b_tgt_rat, &d_big, &primes, &cert_sub));
            prime_variants.push(PrimeListVariant {
                name: pl_name.clone(),
                p_min: *p_start,
                count: primes.len(),
                p_max: *primes.last().unwrap(),
                primes,
                log_n,
                margin,
                cert_sub,
                interval_pd_witnesses: None,
            });
        }
        if n == 18 && div_label == "baseLcm" && (track_name == "G_SetI" || track_name == "G_SetII") {
            let cert_q18 = build_log_bound_cert_sub(&b_tgt_rat, &d_big, silver_q18);
            assert!(verify_log_bound_cert_sub(&b_tgt_rat, &d_big, silver_q18, &cert_q18));
            let log_n = (d_val as f64).ln() + silver_q18.iter().map(|&q| (q as f64).ln()).sum::<f64>();
            prime_variants.push(PrimeListVariant {
                name: "Silver_Q18".into(),
                p_min: silver_q18[0],
                count: silver_q18.len(),
                p_max: *silver_q18.last().unwrap(),
                primes: silver_q18.to_vec(),
                log_n,
                margin: log_n - b_tgt_f,
                cert_sub: cert_q18,
                interval_pd_witnesses: None,
            });
        }
        let min_log_n = prime_variants.iter().map(|pv| pv.log_n).fold(f64::INFINITY, f64::min);
        let pd_tgt_f = (min_log_n - 0.002).max(b_tgt_f - 0.0002);

        // Coarsen adjacent intervals
        let mut merged: Vec<(Q128, Q128)> = Vec::new();
        for &(wl, wh) in base_ints {
            if merged.is_empty() {
                merged.push((wl, wh));
                continue;
            }
            let cand_lo = merged.last().unwrap().0;
            let sp = make_cells_for_interval(n, use_r0_only, cand_lo, dp_cells, h_uncond, schur_w, sc_caps, gmap);
            let cf = to_cells_float(&sp);
            let b_cand = solve_interval_stage2_sound(
                n, max_j, &cf, a_init_sub, &rpp_w_n[&wh], shift_den, b0_f, b_tgt_f - cm, pd_tgt_f, &pdd_logs, m_f, dmax_tab, 48, true, &eh,
            );
            if b_cand <= b_tgt_f - cm {
                merged.last_mut().unwrap().1 = wh;
            } else {
                merged.push((wl, wh));
            }
        }

        let first_primes = prime_variants[0].primes.clone();
        let mut interval_entries = Vec::new();
        let mut failed = false;

        for (wl, wh) in merged {
            let specs = make_cells_for_interval(n, use_r0_only, wl, dp_cells, h_uncond, schur_w, sc_caps, gmap);
            let mut a_cur = vec![0usize; n - 1];
            a_cur[..a_init_sub.len()].copy_from_slice(a_init_sub);
            let mut a_cap_full = vec![0usize; n - 1];
            let rpp_wh = &rpp_w_n[&wh];
            a_cap_full[..rpp_wh.len()].copy_from_slice(rpp_wh);

            let cells_init_w: Vec<CellRecord> = specs.iter().map(|s| evaluate_cell_exact(n, s, &a_cur, shift_den)).collect();
            let b_init_rat = cells_init_w.iter().map(|c| c.b_prime.clone()).max().unwrap();

            let mut stages = Vec::new();
            let mut cells_cur_is_init_w = b_init_rat <= *b0_rat;
            let mut b_prior_rat = if cells_cur_is_init_w {
                b_init_rat.clone()
            } else {
                b0_rat.clone()
            };
            let mut cells_cur = if cells_cur_is_init_w {
                cells_init_w.clone()
            } else {
                s1_cells.to_vec()
            };
            let mut lam_cur = compute_lam_map_from_cells(&cells_cur);

            for st_idx in 0..48 {
                if st_idx >= 1 {
                    let cand_cells: Vec<CellRecord> = specs.iter().map(|s| evaluate_cell_exact(n, s, &a_cur, shift_den)).collect();
                    let b_cand_rat = cand_cells.iter().map(|c| c.b_prime.clone()).max().unwrap();
                    let cand_lam = compute_lam_map_from_cells(&cand_cells);
                    if b_cand_rat < b_prior_rat || cand_lam != lam_cur {
                        if b_cand_rat < b_prior_rat {
                            b_prior_rat = b_cand_rat.clone();
                        }
                        cells_cur = cand_cells;
                        lam_cur = cand_lam;
                    }
                    if b_cand_rat <= b_tgt_rat {
                        break;
                    }
                }
                let log_lam_map: BTreeMap<usize, f64> = lam_cur.iter().map(|(r, q)| (*r, q.log_abs_f64())).collect();
                let a_next = step_shifts_pdd(
                    n, max_j, &a_cur, &a_cap_full, shift_den, b_prior_rat.to_f64(), b_tgt_f - 0.0002, pd_tgt_f, &pdd_logs, m_f, &log_lam_map, dmax_tab,
                );
                if a_next == a_cur {
                    failed = true;
                    break;
                }
                let mut dwits = Vec::new();
                let mut skip_jk = Vec::new();
                for j in 1..=max_j {
                    let aj = a_next[j - 1];
                    if aj <= a_cur[j - 1] {
                        continue;
                    }
                    for k in 2..=(n - j) {
                        if t3w_ok_q_with(n, j, k, aj, shift_den) {
                            continue;
                        }
                        let e = n - k;
                        if e < dmax_tab.len() {
                            if let Some(dw) = try_build_dmax_witness_cell(
                                n, j, k, aj, shift_den, dmax_tab[e], mn_rat, &lam_cur, &b_tgt_rat,
                            ) {
                                skip_jk.push((j, k));
                                dwits.push(dw);
                            }
                        }
                    }
                }
                let pd_wits = build_pd_witnesses_for_stage_pdd(
                    n, max_j, shift_den, &a_cur, &a_next, &b_prior_rat, &lam_cur, &first_primes, &facs, mn_rat, &skip_jk,
                );
                stages.push(StageRecord {
                    stage: st_idx,
                    a_prev: a_cur[..max_j].to_vec(),
                    a_next: a_next[..max_j].to_vec(),
                    b_prior: b_prior_rat.clone(),
                    lam_list: lam_cur.clone(),
                    cells_prev: if st_idx > 0 || cells_cur_is_init_w { Some(cells_cur.clone()) } else { None },
                    cells_prev_is_init: st_idx == 0 && cells_cur_is_init_w,
                    dmax_witnesses: dwits,
                    pd_witnesses: pd_wits,
                });
                cells_cur_is_init_w = false;
                a_cur = a_next;
            }
            if failed {
                break;
            }
            let final_certs: Vec<CellRecord> = specs.iter().map(|s| evaluate_cell_exact(n, s, &a_cur, shift_den)).collect();
            let b_fin_rat = final_certs.iter().map(|c| c.b_prime.clone()).max().unwrap();
            if b_fin_rat > b_tgt_rat {
                failed = true;
                break;
            }
            interval_entries.push(IntervalRecord {
                w_lo: q_to_big(wl),
                w_hi: q_to_big(wh),
                a_init: a_init_sub.to_vec(),
                a_final: a_cur[..max_j].to_vec(),
                b_scen: b_fin_rat,
                stages,
                cells: final_certs,
            });
        }

        if !failed {
            for pi in 1..prime_variants.len() {
                let primes_pi = prime_variants[pi].primes.clone();
                let mut pl_wits = Vec::with_capacity(interval_entries.len());
                for iv in &interval_entries {
                    let mut iv_wits = Vec::with_capacity(iv.stages.len());
                    for st in &iv.stages {
                        let skip_jk: Vec<(usize, usize)> = st.dmax_witnesses.iter().map(|d| (d.j, d.k)).collect();
                        let mut ap = vec![0usize; n - 1];
                        ap[..st.a_prev.len()].copy_from_slice(&st.a_prev);
                        let mut an = vec![0usize; n - 1];
                        an[..st.a_next.len()].copy_from_slice(&st.a_next);
                        let wits = build_pd_witnesses_for_stage_pdd(
                            n, max_j, shift_den, &ap, &an, &st.b_prior, &st.lam_list, &primes_pi, &facs, mn_rat, &skip_jk,
                        );
                        iv_wits.push(wits);
                    }
                    pl_wits.push(iv_wits);
                }
                prime_variants[pi].interval_pd_witnesses = Some(pl_wits);
            }

            let b_scen_rat = interval_entries.iter().map(|iv| iv.b_scen.clone()).max().unwrap();
            return TrackDivResult {
                track_name: track_name.to_string(),
                div_label: div_label.to_string(),
                divisor_d: d_val,
                facs,
                b_rppw_only_f,
                b0_pb: b0_rat.clone(),
                b_scen: b_scen_rat,
                b_target: b_tgt_rat,
                intervals: interval_entries,
                prime_variants,
            };
        }
        cushion += if n <= 8 {
            0.005
        } else if cushion < 0.04 {
            0.005
        } else if cushion < 0.15 {
            0.01
        } else if cushion < 0.5 {
            0.025
        } else {
            0.10
        };
        if cushion > 4.0 {
            panic!("Failed to converge Stage 2 W-sliced at n={} {}/{}", n, track_name, div_label);
        }
    }
}

pub fn verify_track_div_exact(
    n: usize,
    shift_den: usize,
    b0_rat: &BigRat,
    mn_rat: &BigRat,
    s1_cells: &[CellRecord],
    td: &TrackDivResult,
) {
    let d_big = BigUint::from_u128(td.divisor_d);
    assert!(check_dvd_facs(&d_big, &td.facs));
    assert!(td.b_scen <= td.b_target);
    let w_ints: Vec<(BigRat, BigRat)> = td.intervals.iter().map(|iv| (iv.w_lo.clone(), iv.w_hi.clone())).collect();
    assert!(check_w_cover(n, &w_ints), "checkWCover failed at n={} {}", n, td.track_name);
    for pl in &td.prime_variants {
        assert!(verify_log_bound_cert_sub(&td.b_target, &d_big, &pl.primes, &pl.cert_sub));
    }
    let mut n_q_first = BigUint::one();
    for &p in &td.prime_variants[0].primes {
        n_q_first = n_q_first.mul_u64(p);
    }
    let mut n_qs: Vec<BigUint> = Vec::with_capacity(td.prime_variants.len());
    for pl in &td.prime_variants {
        let mut prod = BigUint::one();
        for &p in &pl.primes {
            prod = prod.mul_u64(p);
        }
        n_qs.push(prod);
    }
    for (iv_idx, iv) in td.intervals.iter().enumerate() {
        for c in &iv.cells {
            assert!(check_cell_final(
                n, c.r, c.m, &c.x, &c.fs, &c.ds, &c.b_prime, &td.b_scen, &c.cert
            ));
        }
        for (st_idx, st) in iv.stages.iter().enumerate() {
            assert!(st.b_prior <= *b0_rat);
            if let Some(ref cprev) = st.cells_prev {
                assert!(check_cell_lambda(&st.lam_list, cprev));
            } else if st.stage == 0 && !st.cells_prev_is_init {
                assert!(check_cell_lambda(&st.lam_list, s1_cells));
            }
            for dw in &st.dmax_witnesses {
                assert!(verify_dmax_witness_cell_sharp(
                    n, dw.j, dw.k, dw.dmax, mn_rat, &dw.f_q, &dw.eta_sq, &st.lam_list, &td.b_target, &dw.u_cert
                ));
            }
            for pw in &st.pd_witnesses {
                assert!(verify_pd_witness_cell_sharp_pdd(
                    n, pw.j, pw.k, pw.a, shift_den, &st.b_prior, mn_rat, &st.lam_list, &n_q_first, &td.facs, &pw.g_p, &pw.u_cert, &pw.pd_cert
                ));
            }
            for (pi, pl) in td.prime_variants.iter().enumerate() {
                if let Some(ref ipw) = pl.interval_pd_witnesses {
                    for pw in &ipw[iv_idx][st_idx] {
                        assert!(verify_pd_witness_cell_sharp_pdd(
                            n, pw.j, pw.k, pw.a, shift_den, &st.b_prior, mn_rat, &st.lam_list, &n_qs[pi], &td.facs, &pw.g_p, &pw.u_cert, &pw.pd_cert
                        ));
                    }
                }
            }
        }
    }
}

// ==============================================================================
// 8. JSON Serialization & Verification From Disk
// ==============================================================================

fn cell_record_to_json(c: &CellRecord) -> JsonValue {
    JsonValue::Object(vec![
        ("r".into(), JsonValue::Int(c.r as i128)),
        ("a_supp".into(), JsonValue::Int(c.a_supp as i128)),
        ("D_cell".into(), JsonValue::Int(c.d_cell as i128)),
        ("H_r".into(), format_q_pair_small(&c.h_r)),
        ("m".into(), JsonValue::Int(c.m as i128)),
        ("X".into(), format_q_pair_str(&c.x)),
        (
            "shifts_used".into(),
            JsonValue::Array(c.shifts_used.iter().map(|&s| JsonValue::Int(s as i128)).collect()),
        ),
        ("Fs".into(), JsonValue::Array(c.fs.iter().map(format_q_pair_str).collect())),
        ("ds".into(), JsonValue::Array(c.ds.iter().map(format_q_pair_str).collect())),
        ("gamma".into(), format_q_pair_str(&c.gamma)),
        ("cell_ratio".into(), format_q_pair_str(&c.cell_ratio)),
        ("B_prime".into(), format_q_pair_small(&c.b_prime)),
        ("B_prime_float".into(), JsonValue::Float((c.b_prime.to_f64() * 1e6).round() / 1e6)),
        (
            "cert".into(),
            JsonValue::Array(vec![
                JsonValue::Int(c.cert.0 as i128),
                JsonValue::Int(c.cert.1 as i128),
                format_q_pair_small(&c.cert.2),
            ]),
        ),
    ])
}

fn json_to_cell_record(v: &JsonValue) -> CellRecord {
    CellRecord {
        r: v.get_req("r").as_usize().unwrap(),
        a_supp: v.get_req("a_supp").as_usize().unwrap(),
        d_cell: v.get_req("D_cell").as_usize().unwrap(),
        h_r: parse_bigrat_pair(v.get_req("H_r")),
        m: v.get_req("m").as_usize().unwrap(),
        x: parse_bigrat_pair(v.get_req("X")),
        shifts_used: v
            .get_req("shifts_used")
            .as_array()
            .unwrap()
            .iter()
            .map(|x| x.as_usize().unwrap())
            .collect(),
        fs: v.get_req("Fs").as_array().unwrap().iter().map(parse_bigrat_pair).collect(),
        ds: v.get_req("ds").as_array().unwrap().iter().map(parse_bigrat_pair).collect(),
        gamma: parse_bigrat_pair(v.get_req("gamma")),
        cell_ratio: parse_bigrat_pair(v.get_req("cell_ratio")),
        b_prime: parse_bigrat_pair(v.get_req("B_prime")),
        cert: {
            let ca = v.get_req("cert").as_array().unwrap();
            (
                ca[0].as_usize().unwrap() as u32,
                ca[1].as_usize().unwrap() as u32,
                parse_bigrat_pair(&ca[2]),
            )
        },
    }
}

fn pd_wit_to_json(pw: &PdWitness) -> JsonValue {
    JsonValue::Object(vec![
        ("j".into(), JsonValue::Int(pw.j as i128)),
        ("k".into(), JsonValue::Int(pw.k as i128)),
        ("a".into(), JsonValue::Int(pw.a as i128)),
        ("G_p".into(), format_q_pair_small(&pw.g_p)),
        (
            "u_cert".into(),
            JsonValue::Array(vec![
                JsonValue::Int(pw.u_cert.0 as i128),
                JsonValue::Int(pw.u_cert.1 as i128),
                format_q_pair_small(&pw.u_cert.2),
            ]),
        ),
        (
            "pd_cert".into(),
            JsonValue::Array(vec![
                JsonValue::Int(pw.pd_cert.0 as i128),
                JsonValue::Int(pw.pd_cert.1 as i128),
                JsonValue::Int(pw.pd_cert.2 as i128),
                JsonValue::Int(pw.pd_cert.3 as i128),
            ]),
        ),
    ])
}

fn json_to_pd_wit(v: &JsonValue) -> PdWitness {
    let uc = v.get_req("u_cert").as_array().unwrap();
    let pc = v.get_req("pd_cert").as_array().unwrap();
    PdWitness {
        j: v.get_req("j").as_usize().unwrap(),
        k: v.get_req("k").as_usize().unwrap(),
        a: v.get_req("a").as_usize().unwrap(),
        g_p: parse_bigrat_pair(v.get_req("G_p")),
        u_cert: (
            uc[0].as_usize().unwrap() as u32,
            uc[1].as_usize().unwrap() as u32,
            parse_bigrat_pair(&uc[2]),
        ),
        pd_cert: (
            pc[0].as_usize().unwrap() as u32,
            pc[1].as_usize().unwrap() as u32,
            pc[2].as_i128().unwrap() as u64,
            pc[3].as_i128().unwrap() as u64,
        ),
    }
}

fn track_div_to_json(td: &TrackDivResult) -> JsonValue {
    let facs_j = td
        .facs
        .iter()
        .map(|&(p, e)| JsonValue::Array(vec![JsonValue::Int(p as i128), JsonValue::Int(e as i128)]))
        .collect();
    let ivs_j: Vec<JsonValue> = td
        .intervals
        .iter()
        .map(|iv| {
            let stages_j: Vec<JsonValue> = iv
                .stages
                .iter()
                .map(|st| {
                    let lam_j = st
                        .lam_list
                        .iter()
                        .map(|(r, q)| JsonValue::Array(vec![JsonValue::Int(*r as i128), format_q_pair_str(q)]))
                        .collect();
                    let dw_j = st
                        .dmax_witnesses
                        .iter()
                        .map(|dw| {
                            JsonValue::Object(vec![
                                ("j".into(), JsonValue::Int(dw.j as i128)),
                                ("k".into(), JsonValue::Int(dw.k as i128)),
                                ("a".into(), JsonValue::Int(dw.a as i128)),
                                ("Dmax".into(), JsonValue::Int(dw.dmax as i128)),
                                ("F".into(), format_q_pair_str(&dw.f_q)),
                                ("etaSq".into(), format_q_pair_str(&dw.eta_sq)),
                                (
                                    "u_cert".into(),
                                    JsonValue::Array(vec![
                                        JsonValue::Int(dw.u_cert.0 as i128),
                                        JsonValue::Int(dw.u_cert.1 as i128),
                                        format_q_pair_small(&dw.u_cert.2),
                                    ]),
                                ),
                            ])
                        })
                        .collect();
                    let cp_j = match &st.cells_prev {
                        None => JsonValue::Null,
                        Some(cs) => JsonValue::Array(cs.iter().map(cell_record_to_json).collect()),
                    };
                    JsonValue::Object(vec![
                        ("stage".into(), JsonValue::Int(st.stage as i128)),
                        (
                            "a_prev".into(),
                            JsonValue::Array(st.a_prev.iter().map(|&x| JsonValue::Int(x as i128)).collect()),
                        ),
                        (
                            "a_next".into(),
                            JsonValue::Array(st.a_next.iter().map(|&x| JsonValue::Int(x as i128)).collect()),
                        ),
                        ("B_prior".into(), format_q_pair_small(&st.b_prior)),
                        ("lam_list".into(), JsonValue::Array(lam_j)),
                        ("cells_prev".into(), cp_j),
                        ("cells_prev_is_init".into(), JsonValue::Bool(st.cells_prev_is_init)),
                        ("dmax_witnesses".into(), JsonValue::Array(dw_j)),
                        (
                            "pd_witnesses".into(),
                            JsonValue::Array(st.pd_witnesses.iter().map(pd_wit_to_json).collect()),
                        ),
                    ])
                })
                .collect();
            JsonValue::Object(vec![
                ("W_lo".into(), format_q_pair_small(&iv.w_lo)),
                ("W_hi".into(), format_q_pair_small(&iv.w_hi)),
                (
                    "a_init".into(),
                    JsonValue::Array(iv.a_init.iter().map(|&x| JsonValue::Int(x as i128)).collect()),
                ),
                (
                    "a_final".into(),
                    JsonValue::Array(iv.a_final.iter().map(|&x| JsonValue::Int(x as i128)).collect()),
                ),
                ("S".into(), JsonValue::Int(iv.stages.len() as i128)),
                ("B_scen".into(), format_q_pair_small(&iv.b_scen)),
                ("B_scen_float".into(), JsonValue::Float((iv.b_scen.to_f64() * 1e4).round() / 1e4)),
                ("stages".into(), JsonValue::Array(stages_j)),
                (
                    "cells".into(),
                    JsonValue::Array(iv.cells.iter().map(cell_record_to_json).collect()),
                ),
            ])
        })
        .collect();

    let pls_j: Vec<(String, JsonValue)> = td
        .prime_variants
        .iter()
        .map(|pl| {
            let mut entries = vec![
                ("p_min".into(), JsonValue::Int(pl.p_min as i128)),
                ("count".into(), JsonValue::Int(pl.count as i128)),
                ("p_max".into(), JsonValue::Int(pl.p_max as i128)),
                (
                    "primes".into(),
                    JsonValue::Array(pl.primes.iter().map(|&p| JsonValue::Int(p as i128)).collect()),
                ),
                ("log_N".into(), JsonValue::Float((pl.log_n * 1e6).round() / 1e6)),
                ("margin".into(), JsonValue::Float((pl.margin * 1e6).round() / 1e6)),
                (
                    "cert_sub".into(),
                    JsonValue::Array(vec![
                        JsonValue::Int(pl.cert_sub.0 as i128),
                        JsonValue::Int(pl.cert_sub.1 as i128),
                        JsonValue::Int(pl.cert_sub.2 as i128),
                        JsonValue::Int(pl.cert_sub.3 as i128),
                        format_biguint_json(&pl.cert_sub.4),
                    ]),
                ),
            ];
            if let Some(ref ipw) = pl.interval_pd_witnesses {
                let ipw_j = ipw
                    .iter()
                    .map(|iv_w| {
                        JsonValue::Array(
                            iv_w.iter()
                                .enumerate()
                                .map(|(st_idx, ws)| {
                                    JsonValue::Object(vec![
                                        ("stage".into(), JsonValue::Int(st_idx as i128)),
                                        ("witnesses".into(), JsonValue::Array(ws.iter().map(pd_wit_to_json).collect())),
                                    ])
                                })
                                .collect(),
                        )
                    })
                    .collect();
                entries.push(("interval_pd_witnesses".into(), JsonValue::Array(ipw_j)));
            }
            (pl.name.clone(), JsonValue::Object(entries))
        })
        .collect();

    let total_stages: usize = td.intervals.iter().map(|iv| iv.stages.len()).sum();
    let total_dw: usize = td.intervals.iter().flat_map(|iv| iv.stages.iter()).map(|s| s.dmax_witnesses.len()).sum();
    let total_pw: usize = td.intervals.iter().flat_map(|iv| iv.stages.iter()).map(|s| s.pd_witnesses.len()).sum();

    JsonValue::Object(vec![
        ("divisor_D".into(), JsonValue::Int(td.divisor_d as i128)),
        ("facs".into(), JsonValue::Array(facs_j)),
        ("B_rppW_only_float".into(), JsonValue::Float((td.b_rppw_only_f * 1e4).round() / 1e4)),
        ("B0_PB".into(), format_q_pair_small(&td.b0_pb)),
        ("B0_PB_float".into(), JsonValue::Float((td.b0_pb.to_f64() * 1e4).round() / 1e4)),
        ("B_scen".into(), format_q_pair_small(&td.b_scen)),
        ("B_scen_float".into(), JsonValue::Float((td.b_scen.to_f64() * 1e4).round() / 1e4)),
        ("B_target".into(), format_q_pair_small(&td.b_target)),
        ("B_target_float".into(), JsonValue::Float((td.b_target.to_f64() * 1e4).round() / 1e4)),
        ("num_intervals".into(), JsonValue::Int(td.intervals.len() as i128)),
        ("total_stages".into(), JsonValue::Int(total_stages as i128)),
        ("total_dmax_witnesses".into(), JsonValue::Int(total_dw as i128)),
        ("total_pd_witnesses".into(), JsonValue::Int(total_pw as i128)),
        ("intervals".into(), JsonValue::Array(ivs_j)),
        ("prime_lists".into(), JsonValue::Object(pls_j)),
    ])
}

// ==============================================================================
// 9. CLI Handlers: build-w / build-w-low / verify-w
// ==============================================================================

struct TaskSpec {
    n: usize,
    use_r0_only: bool,
    max_j: usize,
    is_low_mode: bool,
    track_name: String,
    gmap: Option<BTreeMap<(usize, usize), usize>>,
    div_label: String,
    d_val: u128,
}

struct NContext {
    base_ints: Vec<(Q128, Q128)>,
    rpp_w_all_n: BTreeMap<Q128, Vec<usize>>,
    rpp_w_s0_n: Option<BTreeMap<Q128, Vec<usize>>>,
    dp_cells: Vec<(usize, usize, usize)>,
    h_uncond: BTreeMap<usize, BigRat>,
    schur_w_n: BTreeMap<(usize, usize, Q128), BigRat>,
    sc_caps_n: BTreeMap<(usize, usize), usize>,
    s1_cells: Vec<CellRecord>,
    a_init_sub: Vec<usize>,
    b0_rat: BigRat,
    s1_allok_cells: Option<Vec<CellRecord>>,
    a_allok_sub: Option<Vec<usize>>,
    b0_allok_rat: Option<BigRat>,
    mn_rat: BigRat,
    dmax_tab: Vec<u64>,
    b_r9_max: f64,
    arg_r9: (usize, usize),
    track_order: Vec<String>,
}

pub fn run_cli_build(args: &[String], low_mode: bool) {
    // Dispatch to generalized metric Stage-2 builder if `--metric` is non-Allikvere.
    for w in args.windows(2) {
        if w[0] == "--metric" && crate::metric::Metric::parse(&w[1]) != crate::metric::Metric::Allikvere {
            crate::staged_lin::run_cli_build_metric(args);
            return;
        }
    }
    let mut ns: Vec<usize> = Vec::new();
    let mut workers = 6usize;
    let mut out_path = if low_mode {
        "scripts/staged_cells_w_low_data.json".to_string()
    } else {
        "scripts/staged_cells_w_data.json".to_string()
    };
    let mut genum_path: Option<String> = if low_mode {
        let p = Path::new("tools/genum/genum_caps_k16_k17.json");
        if p.exists() { Some(p.to_string_lossy().into_owned()) } else { None }
    } else {
        Some("tools/genum/genum_caps_k18_k21.json".to_string())
    };
    let mut budget_path = if low_mode {
        "LonelyRunner/Sieve/BudgetTablesWLow.lean".to_string()
    } else {
        "LonelyRunner/Sieve/BudgetTablesW.lean".to_string()
    };
    let mut schur_path = if low_mode {
        "LonelyRunner/Sieve/SchurShapeWCertsLow.lean".to_string()
    } else {
        "LonelyRunner/Sieve/SchurShapeWCerts.lean".to_string()
    };
    let mut relcaps_path = if low_mode {
        "LonelyRunner/Sieve/RelationCapsLow.lean".to_string()
    } else {
        "LonelyRunner/Sieve/RelationCaps.lean".to_string()
    };

    let mut budget_json_path: Option<String> = None;
    let mut schur_json_path: Option<String> = None;
    let mut relcaps_json_path: Option<String> = None;
    let mut shift_den_override: Option<usize> = None;
    let mut probe_only = false;
    let mut base_only = false;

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
            "--workers" => { workers = args[i + 1].parse().unwrap(); i += 2; }
            "--out" => { out_path = args[i + 1].clone(); i += 2; }
            "--genum" => { genum_path = Some(args[i + 1].clone()); i += 2; }
            "--budget-lean" => { budget_path = args[i + 1].clone(); i += 2; }
            "--schur-lean" => { schur_path = args[i + 1].clone(); i += 2; }
            "--relcaps-lean" => { relcaps_path = args[i + 1].clone(); i += 2; }
            "--budget-json" => { budget_json_path = Some(args[i + 1].clone()); i += 2; }
            "--schur-json" => { schur_json_path = Some(args[i + 1].clone()); i += 2; }
            "--relcaps-json" => { relcaps_json_path = Some(args[i + 1].clone()); i += 2; }
            "--shift-den" => { shift_den_override = Some(args[i + 1].parse().unwrap()); i += 2; }
            "--probe" => { probe_only = true; i += 1; }
            "--base-only" => { base_only = true; i += 1; }
            other => panic!("Unknown arg: {}", other),
        }
    }
    if ns.is_empty() {
        ns = if low_mode { (6..=16).collect() } else { vec![17, 18, 19, 20] };
    }
    ns.sort();
    ns.dedup();

    let t0 = Instant::now();
    let (sd_from_budget, rpp_w_all) = if let Some(ref p) = budget_json_path {
        parse_budget_tables_w_json(Path::new(p), false)
    } else {
        (8usize, parse_budget_tables_w_lean(Path::new(&budget_path), false))
    };
    let rpp_w_s0 = if low_mode {
        Some(if let Some(ref p) = budget_json_path {
            parse_budget_tables_w_json(Path::new(p), true).1
        } else {
            parse_budget_tables_w_lean(Path::new(&budget_path), true)
        })
    } else {
        None
    };
    let shift_den = shift_den_override.unwrap_or(sd_from_budget);
    assert!(
        shift_den >= 8 && shift_den % 8 == 0,
        "shift_den must be a positive multiple of 8 (got {})",
        shift_den
    );
    let shift_scale = shift_den / 8;

    let schur_w = if let Some(ref p) = schur_json_path {
        parse_schur_w_table_json(Path::new(p))
    } else {
        parse_schur_w_table_lean(Path::new(&schur_path))
    };
    let sc_caps_all = if let Some(ref p) = relcaps_json_path {
        parse_sc_caps_json(Path::new(p), &ns)
    } else if Path::new(&relcaps_path).exists() {
        parse_sc_caps_lean(Path::new(&relcaps_path), &ns)
    } else {
        BTreeMap::new()
    };
    let genum_json = genum_path.as_ref().map(|p| {
        let s = fs::read_to_string(p).unwrap_or_else(|e| panic!("failed reading {}: {}", p, e));
        parse_json(&s).unwrap()
    });
    let staged_ext_json = if ns.iter().any(|&n| n >= 15) {
        let s = fs::read_to_string("scripts/staged_cells_data.json").unwrap();
        Some(parse_json(&s).unwrap())
    } else {
        None
    };
    let staged_low_json = if ns.iter().any(|&n| n <= 14) {
        let s = fs::read_to_string("scripts/staged_cells_low_data.json").unwrap();
        Some(parse_json(&s).unwrap())
    } else {
        None
    };

    let silver_q18: Vec<u64> = {
        let mut v = vec![31u64, 37, 53, 71, 73];
        for p in 127..=733u64 {
            if is_prime(p) && p != 139 && p != 229 && p != 233 {
                v.push(p);
            }
        }
        v
    };

    let mut contexts: BTreeMap<usize, NContext> = BTreeMap::new();
    let mut tasks: Vec<TaskSpec> = Vec::new();

    for &n in &ns {
        let mn_rat = sharp_m_bracket(n);
        let dmax_tab = exact_d_max_table(n);
        let rpp_w_all_n = rpp_w_all[&n].clone();
        let rpp_w_s0_n = if low_mode && n <= 14 {
            rpp_w_s0.as_ref().and_then(|m| m.get(&n).cloned())
        } else {
            None
        };
        let w_his: Vec<Q128> = rpp_w_all_n.keys().copied().collect();
        let base_ints: Vec<(Q128, Q128)> = (0..w_his.len())
            .map(|idx| (if idx == 0 { Q128::new(1, 2) } else { w_his[idx - 1] }, w_his[idx]))
            .collect();

        let mut h_uncond = BTreeMap::new();
        let (r_lo, r_hi) = if n <= 10 {
            (0, 0)
        } else if n == 11 {
            (0, 7)
        } else if n == 12 {
            (0, 8)
        } else if n == 13 {
            (3, 8)
        } else if n == 14 {
            (3, 9)
        } else {
            (4, 9)
        };
        if n <= 12 {
            let h0_int = match n {
                6 => 101, 7 => 157, 8 => 228, 9 => 316, 10 => 416, 11 => 530, 12 => 659, _ => unreachable!()
            };
            h_uncond.insert(0, BigRat::from_int(h0_int));
        }
        for r in r_lo.max(2)..=r_hi {
            h_uncond.insert(r, h_base_for_nr(n, r));
        }

        let dp_cells: Vec<(usize, usize, usize)> = if n <= 10 {
            Vec::new()
        } else {
            let (mr_lo, mr_hi) = match n {
                11 => (2, 7),
                12 => (2, 8),
                13 => (3, 8),
                14 => (3, 9),
                _ => (4, 8),
            };
            let mut v = Vec::new();
            for r in mr_lo..=mr_hi {
                for a_supp in (r + 1)..=n {
                    let mp = if n <= 14 && r == mr_hi {
                        g_full(r, a_supp) as usize
                    } else {
                        (max_surviving_prod_dp(n, r, a_supp) as u128).min(g_full(r, a_supp)) as usize
                    };
                    if mp > 0 {
                        v.push((r, a_supp, mp));
                    }
                }
            }
            v
        };

        let mut schur_w_n = BTreeMap::new();
        for (&(nn, rr, wl), hv) in &schur_w {
            if nn == n {
                schur_w_n.insert((nn, rr, wl), hv.clone());
            }
        }
        let sc_caps_n = sc_caps_all.get(&n).cloned().unwrap_or_default();

        let (s1_cells, a_init_sub, b0_rat, s1_allok_cells, a_allok_sub, b0_allok_rat) = if n <= 14 {
            let oc = staged_low_json.as_ref().unwrap().get_req("cases").get_req(&n.to_string());
            let sd = oc.get_req("strict_PB_Dmax");
            let s1c: Vec<CellRecord> = sd.get_req("cells").as_array().unwrap().iter().map(json_to_cell_record).collect();
            let a_i: Vec<usize> = sd.get_req("a_stage2").as_array().unwrap().iter().map(|x| x.as_usize().unwrap() * shift_scale).collect();
            let b0 = parse_bigrat_pair(sd.get_req("B_target"));

            let s1a = oc.get_req("stage1_PB");
            let sac: Vec<CellRecord> = s1a.get_req("cells").as_array().unwrap().iter().map(json_to_cell_record).collect();
            let a_ak: Vec<usize> = oc.get_req("shifts").get_req("a_allok_s0").as_array().unwrap().iter().map(|x| x.as_usize().unwrap() * shift_scale).collect();
            let b0_ak = parse_bigrat_pair(s1a.get_req("B_PB"));
            (s1c, a_i, b0, Some(sac), Some(a_ak), Some(b0_ak))
        } else {
            let oc = staged_ext_json.as_ref().unwrap().get_req("cases").get_req(&n.to_string());
            let s1 = oc.get_req("stage1_PB");
            let s1c: Vec<CellRecord> = s1.get_req("strict_dmax_cells").as_array().unwrap().iter().map(json_to_cell_record).collect();
            let a_i: Vec<usize> = oc.get_req("shifts").get_req("a_strict_dmax").as_array().unwrap().iter().map(|x| x.as_usize().unwrap() * shift_scale).collect();
            let b0 = parse_bigrat_pair(s1.get_req("B_PB_strict"));
            (s1c, a_i, b0, None, None, None)
        };

        let (b_r9_max, arg_r9) = if n >= 15 {
            let w_hi_max = *rpp_w_all_n.keys().max().unwrap();
            let cells_r9: Vec<CellFloat> = (10..=n)
                .map(|a_s| CellFloat {
                    r: 9,
                    a_supp: a_s,
                    d_cell: *sc_caps_n.get(&(9, a_s)).unwrap_or(&(g_full(9, a_s) as usize)),
                    h_f: h_uncond[&9].to_f64(),
                    floor_f: 0.0,
                })
                .collect();
            let eh = EvalHelpers::new(n);
            let mut av = vec![0usize; n - 1];
            let rvec = &rpp_w_all_n[&w_hi_max];
            av[..rvec.len()].copy_from_slice(rvec);
            let (bm, am, _) = eval_cells_float(n, &cells_r9, &av, shift_den, eh.k_f, &eh.cs_f, &eh.taus_f, &eh.w_pows);
            (bm, am)
        } else {
            (0.0, (0, 0))
        };

        let parse_gmap = |gj: &JsonValue, key: &str| -> Option<BTreeMap<(usize, usize), usize>> {
            let node = gj.get(key)?;
            let mut m = BTreeMap::new();
            for c in node.get_req("cells").as_array().unwrap() {
                let r = c.get_req("r").as_usize().unwrap();
                let a = c.get_req("a").as_usize().unwrap();
                let mg = c.get_req("maxg").as_usize().unwrap();
                m.insert((r, a), mg);
            }
            Some(m)
        };

        let mut track_order = Vec::new();
        if n <= 14 {
            // Run Track P (Strict->PD, zero coloop) AND Track B (AllOK->PD)
            track_order.push("P".to_string());
            tasks.push(TaskSpec {
                n,
                use_r0_only: n <= 12, // n=11,12 Stage 1 strictDmax starts from r=0
                max_j: n - 2,
                is_low_mode: true,
                track_name: "P".into(),
                gmap: None,
                div_label: "baseLcm".into(),
                d_val: base_lcm(n),
            });
            track_order.push("B".to_string());
            tasks.push(TaskSpec {
                n,
                use_r0_only: n <= 10, // n=11,12 Track B uses MR (r=2..7/8); n=13,14 use MR
                max_j: n - 2,
                is_low_mode: true,
                track_name: "B".into(),
                gmap: None,
                div_label: "baseLcm".into(),
                d_val: base_lcm(n),
            });
            if n >= 11 {
                if let Some(ref gj) = genum_json {
                    if let Some(gm) = parse_gmap(gj, &format!("n{}", n)) {
                        track_order.push("G".to_string());
                        tasks.push(TaskSpec {
                            n,
                            use_r0_only: false,
                            max_j: n - 2,
                            is_low_mode: true,
                            track_name: "G".into(),
                            gmap: Some(gm.clone()),
                            div_label: "baseLcm".into(),
                            d_val: base_lcm(n),
                        });
                        track_order.push("BG".to_string());
                        tasks.push(TaskSpec {
                            n,
                            use_r0_only: false,
                            max_j: n - 2,
                            is_low_mode: true,
                            track_name: "BG".into(),
                            gmap: Some(gm),
                            div_label: "baseLcm".into(),
                            d_val: base_lcm(n),
                        });
                    }
                }
            }
        } else {
            let mut track_defs: Vec<(String, Option<BTreeMap<(usize, usize), usize>>)> = vec![("P".into(), None)];
            if let Some(ref gj) = genum_json {
                if n == 18 {
                    if let Some(gm) = parse_gmap(gj, "n18_SetI") {
                        track_defs.push(("G_SetI".into(), Some(gm)));
                    }
                    if let Some(gm) = parse_gmap(gj, "n18_SetII") {
                        track_defs.push(("G_SetII".into(), Some(gm)));
                    }
                } else if let Some(gm) = parse_gmap(gj, &format!("n{}", n)) {
                    track_defs.push(("G".into(), Some(gm)));
                }
            }
            for (tname, gm) in track_defs {
                track_order.push(tname.clone());
                let mut divs = vec![("baseLcm".to_string(), base_lcm(n))];
                if let Some(df) = forced_dn(n) {
                    divs.push(("D_forced".to_string(), df));
                }
                for (dlab, dval) in divs {
                    tasks.push(TaskSpec {
                        n,
                        use_r0_only: false,
                        max_j: n - 4,
                        is_low_mode: low_mode,
                        track_name: tname.clone(),
                        gmap: gm.clone(),
                        div_label: dlab,
                        d_val: dval,
                    });
                }
            }
        }

        contexts.insert(
            n,
            NContext {
                base_ints,
                rpp_w_all_n,
                rpp_w_s0_n,
                dp_cells,
                h_uncond,
                schur_w_n,
                sc_caps_n,
                s1_cells,
                a_init_sub,
                b0_rat,
                s1_allok_cells,
                a_allok_sub,
                b0_allok_rat,
                mn_rat,
                dmax_tab,
                b_r9_max,
                arg_r9,
                track_order,
            },
        );
    }

    if base_only {
        tasks.retain(|t| t.div_label == "baseLcm");
    }

    if probe_only {
        for t in &tasks {
            let is_legacy_s0 = (t.track_name == "B" || t.track_name == "BG") && t.n <= 14;
            if is_legacy_s0 {
                continue;
            }
            let ctx = &contexts[&t.n];
            let (a_init, b0) = (ctx.a_init_sub.as_slice(), &ctx.b0_rat);
            let facs = factorize_d(t.d_val);
            let eh = EvalHelpers::new(t.n);
            let m_f = ctx.mn_rat.to_f64();
            let b0_f = b0.to_f64();
            let mut pdd_logs = vec![0.0f64; t.n + 1];
            for k in 2..=t.n {
                let bon = pdd_bonus_list(&facs, k as u32);
                pdd_logs[k] = (t.d_val as f64).ln() - bon.log_f64();
            }
            let base_items: Vec<(Q128, Q128, Vec<CellFloat>)> = ctx
                .base_ints
                .iter()
                .map(|&(wl, wh)| {
                    let sp = make_cells_for_interval(
                        t.n,
                        t.use_r0_only,
                        wl,
                        &ctx.dp_cells,
                        &ctx.h_uncond,
                        &ctx.schur_w_n,
                        &ctx.sc_caps_n,
                        t.gmap.as_ref(),
                    );
                    (wl, wh, to_cells_float(&sp))
                })
                .collect();
            let mut b_rppw = -1e9f64;
            let mut rppw_iv = (Q128::from_int(0), Q128::from_int(0));
            let mut rppw_cell = (0usize, 0usize);
            for (wl, wh, cf) in &base_items {
                let (b, arg, _) = eval_cells_float(
                    t.n, cf, &ctx.rpp_w_all_n[wh], shift_den, eh.k_f, &eh.cs_f, &eh.taus_f, &eh.w_pows,
                );
                if b > b_rppw {
                    b_rppw = b;
                    rppw_iv = (*wl, *wh);
                    rppw_cell = arg;
                }
            }
            let all_close = |btgt: f64| -> bool {
                base_items.iter().all(|(_wl, wh, cf)| {
                    solve_interval_stage2_sound(
                        t.n, t.max_j, cf, a_init, &ctx.rpp_w_all_n[wh], shift_den, b0_f, btgt, btgt, &pdd_logs, m_f, &ctx.dmax_tab, 48, false, &eh,
                    ) <= btgt
                })
            };
            let b_plan = if all_close(b_rppw + 0.005) {
                b_rppw
            } else {
                let mut lo = b_rppw;
                let mut hi = b0_f;
                for _ in 0..24 {
                    let mid = 0.5 * (lo + hi);
                    if all_close(mid) {
                        hi = mid;
                    } else {
                        lo = mid;
                    }
                }
                hi
            };
            let mut worst_b = -1e9f64;
            let mut worst_iv = (Q128::from_int(0), Q128::from_int(0));
            for (wl, wh, cf) in &base_items {
                let bv = solve_interval_stage2_sound(
                    t.n, t.max_j, cf, a_init, &ctx.rpp_w_all_n[wh], shift_den, b0_f, b_plan - 0.001, b_plan - 0.001, &pdd_logs, m_f, &ctx.dmax_tab, 48, false, &eh,
                );
                if bv > worst_b {
                    worst_b = bv;
                    worst_iv = (*wl, *wh);
                }
            }
            println!(
                "PROBE n={:2} k={:2} {:7} {:7} rppW={:8.4} ({}/{}-{}/{} r={} a={}) plan={:8.4} gap={:+7.4} worst_iv={}/{}-{}/{}",
                t.n,
                t.n + 1,
                t.track_name,
                t.div_label,
                b_rppw,
                rppw_iv.0.num, rppw_iv.0.den, rppw_iv.1.num, rppw_iv.1.den,
                rppw_cell.0, rppw_cell.1,
                b_plan,
                b_plan - b_rppw,
                worst_iv.0.num, worst_iv.0.den, worst_iv.1.num, worst_iv.1.den,
            );
        }
        return;
    }

    let w = workers.max(1).min(tasks.len().max(1));
    let mut results: Vec<Option<(usize, f64, TrackDivResult)>> = (0..tasks.len()).map(|_| None).collect();
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let rmux = Mutex::new(&mut results);

    thread::scope(|s| {
        for _ in 0..w {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= tasks.len() {
                    break;
                }
                let t = &tasks[idx];
                let ctx = &contexts[&t.n];
                let t1 = Instant::now();
                let is_legacy_s0 = (t.track_name == "B" || t.track_name == "BG") && t.n <= 14;
                let (s1c, a_init, b0) = if is_legacy_s0 {
                    (
                        ctx.s1_allok_cells.as_ref().unwrap().as_slice(),
                        ctx.a_allok_sub.as_ref().unwrap().as_slice(),
                        ctx.b0_allok_rat.as_ref().unwrap(),
                    )
                } else {
                    (ctx.s1_cells.as_slice(), ctx.a_init_sub.as_slice(), &ctx.b0_rat)
                };
                let rpp_w_for_track = if is_legacy_s0 {
                    ctx.rpp_w_s0_n.as_ref().expect("missing s0 table for legacy B/BG track")
                } else {
                    &ctx.rpp_w_all_n
                };
                let td = solve_track_div(
                    t.n,
                    t.use_r0_only,
                    t.max_j,
                    shift_den,
                    t.is_low_mode,
                    &t.track_name,
                    t.gmap.as_ref(),
                    &t.div_label,
                    t.d_val,
                    &ctx.base_ints,
                    rpp_w_for_track,
                    &ctx.dp_cells,
                    &ctx.h_uncond,
                    &ctx.schur_w_n,
                    &ctx.sc_caps_n,
                    s1c,
                    a_init,
                    b0,
                    &ctx.mn_rat,
                    &ctx.dmax_tab,
                    &silver_q18,
                );
                verify_track_div_exact(t.n, shift_den, b0, &ctx.mn_rat, s1c, &td);
                if !is_legacy_s0 {
                    for iv in &td.intervals {
                        let rpp_wh = ctx
                            .rpp_w_all_n
                            .iter()
                            .find(|(wh, _)| q_to_big(**wh) == iv.w_hi)
                            .map(|(_, v)| v)
                            .unwrap_or_else(|| {
                                panic!("missing W_hi entry in rpp_w_all_n for n={} {}", t.n, t.track_name)
                            });
                        for (idx, &a_val) in iv.a_final.iter().enumerate() {
                            assert!(
                                a_val <= rpp_wh[idx],
                                "Soundness violation: n={} {}/{} j={} a_final={} > rpp_w_all={}",
                                t.n, t.track_name, t.div_label, idx + 1, a_val, rpp_wh[idx]
                            );
                        }
                    }
                }
                let dt = t1.elapsed().as_secs_f64();
                let tot_pd: usize = td.intervals.iter().flat_map(|iv| iv.stages.iter()).map(|st| st.pd_witnesses.len()).sum();
                eprintln!(
                    "[done {:.2}s] n={} {}/{}: rppW={:.4}, scen={:.4}, tgt={:.4}, ints={}, pd={}",
                    dt, t.n, t.track_name, t.div_label, td.b_rppw_only_f, td.b_scen.to_f64(), td.b_target.to_f64(), td.intervals.len(), tot_pd
                );
                rmux.lock().unwrap()[idx] = Some((t.n, dt, td));
            });
        }
    });

    let mut by_n: BTreeMap<usize, BTreeMap<String, BTreeMap<String, TrackDivResult>>> = BTreeMap::new();
    for item in results.into_iter().flatten() {
        let (n, _dt, td) = item;
        by_n.entry(n)
            .or_default()
            .entry(td.track_name.clone())
            .or_default()
            .insert(td.div_label.clone(), td);
    }

    let mut cases_entries: Vec<(String, JsonValue)> = Vec::new();
    for (&n, ctx) in &contexts {
        let mut track_entries = Vec::new();
        for tname in &ctx.track_order {
            if let Some(divs) = by_n.get(&n).and_then(|m| m.get(tname)) {
                let div_entries: Vec<(String, JsonValue)> = divs
                    .iter()
                    .map(|(dlab, td)| (dlab.clone(), track_div_to_json(td)))
                    .collect();
                track_entries.push((tname.clone(), JsonValue::Object(div_entries)));
            }
        }
        cases_entries.push((
            n.to_string(),
            JsonValue::Object(vec![
                ("n".into(), JsonValue::Int(n as i128)),
                ("k".into(), JsonValue::Int((n + 1) as i128)),
                ("sharp_M".into(), format_q_pair_small(&ctx.mn_rat)),
                ("B_PB_strict".into(), format_q_pair_small(&ctx.b0_rat)),
                ("B_PB_strict_float".into(), JsonValue::Float((ctx.b0_rat.to_f64() * 1e4).round() / 1e4)),
                (
                    "a_strict_dmax".into(),
                    JsonValue::Array(ctx.a_init_sub.iter().map(|&x| JsonValue::Int(x as i128)).collect()),
                ),
                ("r9_max_float".into(), JsonValue::Float((ctx.b_r9_max * 1e4).round() / 1e4)),
                (
                    "r9_worst_cell".into(),
                    JsonValue::Array(vec![JsonValue::Int(ctx.arg_r9.0 as i128), JsonValue::Int(ctx.arg_r9.1 as i128)]),
                ),
                ("stage2_W".into(), JsonValue::Object(track_entries)),
            ]),
        ));
    }

    let elapsed = (t0.elapsed().as_secs_f64() * 100.0).round() / 100.0;
    let out_obj = JsonValue::Object(vec![
        (
            "metadata".into(),
            JsonValue::Object(vec![
                ("algo".into(), JsonValue::Str(format!("Stage1 -> Stage2 W-sliced PB->PD (RppAllOKW shift_den={}, PddWaste + Dmax, Rust lr-wbounds)", shift_den))),
                ("shift_den".into(), JsonValue::Int(shift_den as i128)),
                ("mit_attribution".into(), JsonValue::Str("David H. Silver (github.com/silverdavi/lonely-runner, Zenodo 10.5281/zenodo.24822932)".into())),
                ("total_elapsed_s".into(), JsonValue::Float(elapsed)),
            ]),
        ),
        ("cases".into(), JsonValue::Object(cases_entries)),
    ]);

    let file = fs::File::create(&out_path).unwrap();
    let mut bw = BufWriter::new(file);
    write_json_compact(&mut bw, &out_obj).unwrap();
    eprintln!("Wrote {} in {:.2}s", out_path, elapsed);
}

pub fn run_cli_verify(args: &[String]) {
    let mut in_path = "scripts/staged_cells_w_data.json".to_string();
    let mut workers = 6usize;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--in" => { in_path = args[i + 1].clone(); i += 2; }
            "--workers" => { workers = args[i + 1].parse().unwrap(); i += 2; }
            other => panic!("Unknown arg for verify-w: {}", other),
        }
    }

    let t0 = Instant::now();
    let data = parse_json(&fs::read_to_string(&in_path).unwrap()).unwrap();
    let shift_den = data
        .get("metadata")
        .and_then(|m| m.get("shift_den"))
        .and_then(|v| v.as_usize())
        .unwrap_or(8);
    let cases = match data.get_req("cases") {
        JsonValue::Object(entries) => entries,
        _ => panic!("cases not object"),
    };

    let need_ext = cases.iter().any(|(ns, _)| ns.parse::<usize>().unwrap() >= 15);
    let need_low = cases.iter().any(|(ns, _)| ns.parse::<usize>().unwrap() <= 14);
    let staged_ext = if need_ext {
        Some(parse_json(&fs::read_to_string("scripts/staged_cells_data.json").unwrap()).unwrap())
    } else { None };
    let staged_low = if need_low {
        Some(parse_json(&fs::read_to_string("scripts/staged_cells_low_data.json").unwrap()).unwrap())
    } else { None };

    let mut verify_tasks: Vec<(usize, String, String, BigRat, BigRat, Vec<CellRecord>, TrackDivResult)> = Vec::new();
    for (n_s, case_v) in cases {
        let n: usize = n_s.parse().unwrap();
        let mn_rat = parse_bigrat_pair(case_v.get_req("sharp_M"));
        let b0_strict = parse_bigrat_pair(case_v.get_req("B_PB_strict"));
        let s1_strict: Vec<CellRecord> = if n <= 14 {
            staged_low.as_ref().unwrap().get_req("cases").get_req(n_s).get_req("strict_PB_Dmax").get_req("cells").as_array().unwrap().iter().map(json_to_cell_record).collect()
        } else {
            staged_ext.as_ref().unwrap().get_req("cases").get_req(n_s).get_req("stage1_PB").get_req("strict_dmax_cells").as_array().unwrap().iter().map(json_to_cell_record).collect()
        };
        let s1_allok: Option<Vec<CellRecord>> = if n <= 14 {
            Some(staged_low.as_ref().unwrap().get_req("cases").get_req(n_s).get_req("stage1_PB").get_req("cells").as_array().unwrap().iter().map(json_to_cell_record).collect())
        } else { None };

        let JsonValue::Object(tracks) = case_v.get_req("stage2_W") else { panic!("bad stage2_W") };
        for (tname, tval) in tracks {
            let JsonValue::Object(divs) = tval else { panic!("bad track") };
            for (dlab, res) in divs {
                let b0_case = if (tname == "B" || tname == "BG") && n <= 14 {
                    parse_bigrat_pair(res.get_req("B0_PB"))
                } else {
                    b0_strict.clone()
                };
                let s1_cells = if (tname == "B" || tname == "BG") && n <= 14 {
                    s1_allok.as_ref().unwrap().clone()
                } else {
                    s1_strict.clone()
                };
                let td = json_to_track_div(tname, dlab, res);
                verify_tasks.push((n, tname.clone(), dlab.clone(), b0_case, mn_rat.clone(), s1_cells, td));
            }
        }
    }

    let w = workers.max(1).min(verify_tasks.len().max(1));
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    thread::scope(|s| {
        for _ in 0..w {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= verify_tasks.len() {
                    break;
                }
                let (n, ref tname, ref dlab, ref b0, ref mn, ref s1c, ref td) = verify_tasks[idx];
                verify_track_div_exact(n, shift_den, b0, mn, s1c, td);
                eprintln!("[verify-w OK] n={} {}/{} (ints={})", n, tname, dlab, td.intervals.len());
            });
        }
    });
    eprintln!("All {} W-sliced tracks verified cleanly in {:.2}s!", verify_tasks.len(), t0.elapsed().as_secs_f64());
}

fn json_to_track_div(tname: &str, dlab: &str, res: &JsonValue) -> TrackDivResult {
    let divisor_d = res.get_req("divisor_D").as_i128().unwrap() as u128;
    let facs = res.get_req("facs").as_array().unwrap().iter().map(|x| {
        let a = x.as_array().unwrap();
        (a[0].as_i128().unwrap() as u64, a[1].as_i128().unwrap() as u32)
    }).collect();
    let b0_pb = parse_bigrat_pair(res.get_req("B0_PB"));
    let b_scen = parse_bigrat_pair(res.get_req("B_scen"));
    let b_target = parse_bigrat_pair(res.get_req("B_target"));

    let intervals: Vec<IntervalRecord> = res.get_req("intervals").as_array().unwrap().iter().map(|iv| {
        let stages = iv.get_req("stages").as_array().unwrap().iter().map(|st| {
            let lam_list = st.get_req("lam_list").as_array().unwrap().iter().map(|item| {
                let arr = item.as_array().unwrap();
                (arr[0].as_usize().unwrap(), parse_bigrat_pair(&arr[1]))
            }).collect();
            let cells_prev = match st.get_req("cells_prev") {
                JsonValue::Null => None,
                JsonValue::Array(arr) => Some(arr.iter().map(json_to_cell_record).collect()),
                _ => panic!("bad cells_prev"),
            };
            let dwits = st.get_req("dmax_witnesses").as_array().unwrap().iter().map(|dw| {
                let uc = dw.get_req("u_cert").as_array().unwrap();
                DmaxWitness {
                    j: dw.get_req("j").as_usize().unwrap(),
                    k: dw.get_req("k").as_usize().unwrap(),
                    a: dw.get_req("a").as_usize().unwrap(),
                    dmax: dw.get_req("Dmax").as_i128().unwrap() as u64,
                    f_q: parse_bigrat_pair(dw.get_req("F")),
                    eta_sq: parse_bigrat_pair(dw.get_req("etaSq")),
                    u_cert: (uc[0].as_usize().unwrap() as u32, uc[1].as_usize().unwrap() as u32, parse_bigrat_pair(&uc[2])),
                }
            }).collect();
            let pdw = st.get_req("pd_witnesses").as_array().unwrap().iter().map(json_to_pd_wit).collect();
            StageRecord {
                stage: st.get_req("stage").as_usize().unwrap(),
                a_prev: st.get_req("a_prev").as_array().unwrap().iter().map(|x| x.as_usize().unwrap()).collect(),
                a_next: st.get_req("a_next").as_array().unwrap().iter().map(|x| x.as_usize().unwrap()).collect(),
                b_prior: parse_bigrat_pair(st.get_req("B_prior")),
                lam_list,
                cells_prev,
                cells_prev_is_init: st.get("cells_prev_is_init").and_then(|v| v.as_bool()).unwrap_or(false),
                dmax_witnesses: dwits,
                pd_witnesses: pdw,
            }
        }).collect();
        IntervalRecord {
            w_lo: parse_bigrat_pair(iv.get_req("W_lo")),
            w_hi: parse_bigrat_pair(iv.get_req("W_hi")),
            a_init: iv.get_req("a_init").as_array().unwrap().iter().map(|x| x.as_usize().unwrap()).collect(),
            a_final: iv.get_req("a_final").as_array().unwrap().iter().map(|x| x.as_usize().unwrap()).collect(),
            b_scen: parse_bigrat_pair(iv.get_req("B_scen")),
            stages,
            cells: iv.get_req("cells").as_array().unwrap().iter().map(json_to_cell_record).collect(),
        }
    }).collect();

    let JsonValue::Object(pls_obj) = res.get_req("prime_lists") else { panic!("bad prime_lists") };
    let prime_variants = pls_obj.iter().map(|(pname, pv)| {
        let cs = pv.get_req("cert_sub").as_array().unwrap();
        let ipw = pv.get("interval_pd_witnesses").map(|arr| {
            arr.as_array().unwrap().iter().map(|iv_a| {
                iv_a.as_array().unwrap().iter().map(|st_o| {
                    st_o.get_req("witnesses").as_array().unwrap().iter().map(json_to_pd_wit).collect()
                }).collect()
            }).collect()
        });
        PrimeListVariant {
            name: pname.clone(),
            p_min: pv.get_req("p_min").as_i128().unwrap() as u64,
            count: pv.get_req("count").as_usize().unwrap(),
            p_max: pv.get_req("p_max").as_i128().unwrap() as u64,
            primes: pv.get_req("primes").as_array().unwrap().iter().map(|x| x.as_i128().unwrap() as u64).collect(),
            log_n: 0.0,
            margin: 0.0,
            cert_sub: (
                cs[0].as_usize().unwrap() as u32,
                cs[1].as_usize().unwrap() as u32,
                cs[2].as_i128().unwrap() as u64,
                cs[3].as_i128().unwrap() as u64,
                parse_biguint_json(&cs[4]),
            ),
            interval_pd_witnesses: ipw,
        }
    }).collect();

    TrackDivResult {
        track_name: tname.to_string(),
        div_label: dlab.to_string(),
        divisor_d,
        facs,
        b_rppw_only_f: 0.0,
        b0_pb,
        b_scen,
        b_target,
        intervals,
        prime_variants,
    }
}

fn parse_csv_u64(s: &str) -> Vec<u64> {
    if s.trim().is_empty() {
        return Vec::new();
    }
    s.split(',')
        .map(|tok| tok.trim().parse::<u64>().expect("invalid integer in CSV"))
        .collect()
}

fn parse_costs_file(path: &str) -> HashMap<u64, f64> {
    let txt = fs::read_to_string(path).unwrap_or_else(|e| panic!("failed to read --costs {}: {}", path, e));
    let mut map = HashMap::new();
    for line in txt.lines() {
        let s = line.split('#').next().unwrap_or("").trim();
        if s.is_empty() {
            continue;
        }
        let parts: Vec<&str> = s.split(|c: char| c.is_whitespace() || c == ',').filter(|x| !x.is_empty()).collect();
        assert!(parts.len() >= 2, "invalid cost line in {}: '{}'", path, line);
        let p: u64 = parts[0].parse().expect("invalid prime in --costs");
        let c: f64 = parts[1].parse().expect("invalid cost in --costs");
        map.insert(p, c);
    }
    map
}

pub fn run_cli_pick_primes(args: &[String]) {
    let mut k: Option<usize> = None;
    let mut bound: Option<f64> = None;
    let mut d_val: Option<u128> = None;
    let mut p_min: Option<u64> = None;
    let mut extras: Vec<u64> = Vec::new();
    let mut exclude: Vec<u64> = Vec::new();
    let mut pp_mult: u128 = 1;
    let mut costs_path: Option<String> = None;
    let mut model_scale_arg: Option<f64> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--k" => {
                i += 1;
                k = Some(args[i].parse().expect("invalid --k"));
            }
            "--bound" => {
                i += 1;
                bound = Some(args[i].parse().expect("invalid --bound"));
            }
            "--d" => {
                i += 1;
                d_val = Some(args[i].parse().expect("invalid --d"));
            }
            "--p-min" => {
                i += 1;
                p_min = Some(args[i].parse().expect("invalid --p-min"));
            }
            "--extras" => {
                i += 1;
                extras = parse_csv_u64(&args[i]);
            }
            "--exclude" => {
                i += 1;
                exclude = parse_csv_u64(&args[i]);
            }
            "--pp-mult" => {
                i += 1;
                pp_mult = args[i].parse().expect("invalid --pp-mult");
            }
            "--costs" => {
                i += 1;
                costs_path = Some(args[i].clone());
            }
            "--model-scale" => {
                i += 1;
                model_scale_arg = Some(args[i].parse().expect("invalid --model-scale"));
            }
            "--help" | "-h" => {
                println!("Usage: lr-wbounds pick-primes --k <K> --bound <B> --d <D> --p-min <P> [--extras 31,53,71] [--exclude 181] [--pp-mult 17] [--costs FILE] [--model-scale S]");
                return;
            }
            other => {
                eprintln!("Unknown flag '{}'", other);
                std::process::exit(1);
            }
        }
        i += 1;
    }

    let k = k.expect("missing --k");
    let bound = bound.expect("missing --bound");
    let d_base = d_val.expect("missing --d");
    let p_min = p_min.expect("missing --p-min");
    let d_eff = d_base.checked_mul(pp_mult).expect("d * pp_mult overflow");

    let measured_costs = match &costs_path {
        Some(path) => parse_costs_file(path),
        None => HashMap::new(),
    };
    let model_scale = match model_scale_arg {
        Some(s) => s,
        None => {
            if let Some((&p_max_m, &c_max_m)) = measured_costs.iter().max_by_key(|&(&p, _)| p) {
                let mc = prime_cost_model(k, p_max_m);
                if mc > 0.0 { c_max_m / mc } else { 1.0 }
            } else {
                1.0
            }
        }
    };
    let has_real_scale = costs_path.is_some() || model_scale_arg.is_some();
    let cost_unit = if has_real_scale { "s" } else { "model" };

    let cost_of = |p: u64| -> f64 {
        measured_costs
            .get(&p)
            .copied()
            .unwrap_or_else(|| model_scale * prime_cost_model(k, p))
    };

    let b_num = (bound * 10000.0).ceil() as i128;
    let b_rat = BigRat::from_i128(b_num, 10000);
    let target_f = b_rat.to_f64();
    let log_d = (d_eff as f64).ln();

    // Consecutive baseline respecting extras, exclude, and d_eff
    let mut cons: Vec<u64> = extras.clone();
    cons.sort_unstable();
    cons.dedup();
    let mut acc = log_d + cons.iter().map(|&p| (p as f64).ln()).sum::<f64>();
    if acc <= target_f + 5e-4 {
        for p in p_min..=4000 {
            if is_prime(p) && d_eff % (p as u128) != 0 && !exclude.contains(&p) && !cons.contains(&p) {
                cons.push(p);
                acc += (p as f64).ln();
                if acc > target_f + 5e-4 {
                    break;
                }
            }
        }
    }
    cons.sort_unstable();

    let (opt, opt_log, opt_margin, cert) =
        knapsack_prime_list_with_costs(k, &b_rat, d_eff, p_min, &extras, &exclude, &measured_costs, model_scale);
    let d_big = BigUint::from_u128(d_eff);
    let cert_ok = verify_log_bound_cert_sub(&b_rat, &d_big, &opt, &cert);

    let cons_cost: f64 = cons.iter().filter(|p| !extras.contains(p)).map(|&p| cost_of(p)).sum();
    let opt_cost: f64 = opt.iter().filter(|p| !extras.contains(p)).map(|&p| cost_of(p)).sum();
    let save_pct = if cons_cost > 0.0 { (1.0 - opt_cost / cons_cost) * 100.0 } else { 0.0 };

    let dropped: Vec<(u64, u64, f64)> = cons
        .iter()
        .filter(|p| !opt.contains(p))
        .map(|&p| (p, p % (k as u64), (cost_of(p) * 1000.0).round() / 1000.0))
        .collect();
    let added: Vec<(u64, u64, f64)> = opt
        .iter()
        .filter(|p| !cons.contains(p))
        .map(|&p| (p, p % (k as u64), (cost_of(p) * 1000.0).round() / 1000.0))
        .collect();

    println!(
        "pick-primes k={} B={:.4} D_eff={} (D={} * pp_mult={}) p_min={} extras={:?} exclude={:?} measured={} model_scale={:.3e}",
        k, target_f, d_eff, d_base, pp_mult, p_min, extras, exclude, measured_costs.len(), model_scale
    );
    println!(
        "  Consecutive: count={} p_max={} log_n={:.4} margin=+{:.4} cost={:.3} {}",
        cons.len(),
        cons.last().copied().unwrap_or(0),
        acc,
        acc - target_f,
        cons_cost,
        cost_unit
    );
    println!(
        "  Knapsack DP: count={} p_max={} log_n={:.4} margin=+{:.4} cost={:.3} {} (saves {:.2}%)",
        opt.len(),
        opt.last().copied().unwrap_or(0),
        opt_log,
        opt_margin,
        opt_cost,
        cost_unit,
        save_pct
    );
    println!("  Dropped (p, p mod {}, {}): {:?}", k, cost_unit, dropped);
    println!("  Added   (p, p mod {}, {}): {:?}", k, cost_unit, added);
    println!("  verify_log_bound_cert_sub: {}", if cert_ok { "PASS" } else { "FAIL" });
    println!("  Primes: {:?}", opt);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sum_model_cost(k: usize, primes: &[u64], extras: &[u64]) -> f64 {
        primes
            .iter()
            .filter(|p| !extras.contains(p))
            .map(|&p| prime_cost_model(k, p))
            .sum()
    }

    #[test]
    fn test_knapsack_k18_silver_bound() {
        let b_rat = BigRat::from_i128(5_619_800, 10_000);
        let d_val: u128 = 1_764_322_560;
        let extras = [31u64, 53, 71];
        let exclude = [181u64];
        let (opt, log_n, margin, cert) = knapsack_prime_list(18, &b_rat, d_val, 173, &extras, &exclude);
        assert!(verify_log_bound_cert_sub(&b_rat, &BigUint::from_u128(d_val), &opt, &cert));
        assert!(margin > 5e-4 && log_n > 561.98);
        assert!(opt.windows(2).all(|w| w[0] < w[1]));
        for &e in &extras {
            assert!(opt.contains(&e));
        }
        assert!(!opt.contains(&181));

        // Compare against consecutive Silver Q_17 list
        let mut cons: Vec<u64> = extras.to_vec();
        let mut acc = (d_val as f64).ln() + extras.iter().map(|&p| (p as f64).ln()).sum::<f64>();
        for p in 173..=4000 {
            if is_prime(p) && p != 181 {
                cons.push(p);
                acc += (p as f64).ln();
                if acc > 561.98 + 5e-4 {
                    break;
                }
            }
        }
        assert!(sum_model_cost(18, &opt, &extras) < sum_model_cost(18, &cons, &extras));
        assert!(!opt.contains(&709), "expected 709 (mod 18 = 7) to be swapped out");
        assert!(opt.contains(&733), "expected 733 (mod 18 = 13) to be swapped in");
    }

    #[test]
    fn test_knapsack_k18_track_g_p257() {
        let b_rat = BigRat::from_i128(5_166_089, 10_000);
        let d_val: u128 = 12_252_240;
        let (opt, _log_n, margin, cert) = knapsack_prime_list(18, &b_rat, d_val, 257, &[], &[]);
        assert!(verify_log_bound_cert_sub(&b_rat, &BigUint::from_u128(d_val), &opt, &cert));
        assert!(margin > 5e-4);
        assert!(opt.windows(2).all(|w| w[0] < w[1]));
        for &bad in &[739u64, 757, 761] {
            assert!(!opt.contains(&bad), "expected {} to be dropped", bad);
        }
        for &good in &[769u64, 773, 787] {
            assert!(opt.contains(&good), "expected {} to be added", good);
        }
        let (greedy, _, _, _) = greedy_prime_list(&b_rat, d_val, 257);
        assert!(sum_model_cost(18, &opt, &[]) < sum_model_cost(18, &greedy, &[]));
    }

    #[test]
    fn test_knapsack_general_k14_to_k21() {
        let cases: &[(usize, i128, u128, u64)] = &[
            (14, 2_653_835, 360_360, 191),
            (16, 3_753_193, 720_720, 181),
            (18, 5_166_089, 12_252_240, 173),
            (19, 5_973_011, 232_792_560, 211),
            (20, 6_878_362, 232_792_560, 347),
            (21, 7_899_294, 232_792_560, 401),
        ];
        for &(k, b_num, d_val, p_min) in cases {
            let b_rat = BigRat::from_i128(b_num, 10_000);
            let (opt, _log_n, margin, cert) = knapsack_prime_list(k, &b_rat, d_val, p_min, &[], &[]);
            assert!(verify_log_bound_cert_sub(&b_rat, &BigUint::from_u128(d_val), &opt, &cert));
            assert!(margin > 5e-4);
            assert!(opt.windows(2).all(|w| w[0] < w[1]));
            for &p in &opt {
                assert!(is_prime(p));
                assert!(d_val % (p as u128) != 0);
            }
            let (greedy, _, _, _) = greedy_prime_list(&b_rat, d_val, p_min);
            let opt_c = sum_model_cost(k, &opt, &[]);
            let grd_c = sum_model_cost(k, &greedy, &[]);
            assert!(
                opt_c <= grd_c * (1.0 + 1e-12),
                "k={}: opt_cost {} > greedy_cost {}",
                k,
                opt_c,
                grd_c
            );
        }
    }

    #[test]
    fn test_knapsack_k14_u_curve_measured_costs() {
        let meas: &[(u64, f64)] = &[
            (109, 9.587), (131, 1.583), (137, 8.261), (139, 0.643), (149, 1.545),
            (151, 1.377), (157, 1.414), (163, 1.243), (167, 0.689), (173, 2.475),
            (179, 1.119), (181, 0.945), (191, 1.035), (193, 0.999), (197, 2.576),
            (199, 1.926), (211, 2.607), (223, 1.514), (227, 2.029), (229, 2.042),
            (233, 1.939), (239, 2.528), (241, 2.032), (251, 1.281), (257, 2.738),
            (263, 1.958), (269, 3.573), (271, 2.602), (277, 1.829), (281, 3.713),
            (283, 3.490), (293, 2.641), (307, 2.900), (311, 3.851), (313, 3.570),
            (317, 3.803), (331, 4.300), (337, 6.411), (347, 4.633), (349, 4.221),
            (353, 7.354), (359, 5.762), (367, 8.838), (373, 6.766), (379, 11.762),
            (383, 9.098), (389, 8.131), (397, 11.942), (401, 11.185), (419, 10.642),
        ];
        let map: HashMap<u64, f64> = meas.iter().copied().collect();
        let scale = 10.642 / prime_cost_model(14, 419);
        let b_rat = BigRat::from_i128(2_653_835, 10_000);
        let d_val: u128 = 360_360;
        let exclude = [113u64, 127];
        let (opt, _log_n, margin, cert) =
            knapsack_prime_list_with_costs(14, &b_rat, d_val, 109, &[], &exclude, &map, scale);
        assert!(verify_log_bound_cert_sub(&b_rat, &BigUint::from_u128(d_val), &opt, &cert));
        assert!(margin > 5e-4);
        assert!(!opt.contains(&109), "expected slow small outlier 109 (9.587s) to be dropped");
        assert!(opt.contains(&131), "expected cheap 131 (1.583s) to be kept");
        assert!(opt.contains(&419), "expected 419 (10.642s) to be kept");
        let tot: f64 = opt
            .iter()
            .map(|&p| map.get(&p).copied().unwrap_or_else(|| scale * prime_cost_model(14, p)))
            .sum();
        assert!(tot < 158.0, "expected U-curve knapsack cost < 158s, got {:.2}s", tot);
    }
}

