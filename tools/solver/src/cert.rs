//! Proof certificates (`CoverCert` / `LiftCert`) matching `LonelyRunner/Sieve/CertChecker.lean`,
//! plus compact `LRC1` binary bytecode encoding, independent self-verification, and Lean 4 emission.

use std::fmt::Write as FmtWrite;

use crate::bitset::BitSet;
use crate::math::{CoverTables, gap_holds, is_prime};

/// Exact match for `CertChecker.LiftCert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LiftCert {
    Witness(u32),
    GcdFail { skip: u32, d: u32 },
    FewExcept(u32),
    LiftSplit {
        c: u32,
        fix0: bool,
        children: Vec<LiftCert>,
    },
    LiftAuto(Vec<(u32, bool)>),
    /// Tight-orbit leaf (`OP_TIGHT_ORBIT = 10` in `TightOrbitLrc1.lean`):
    /// verifies `inTightOrbitOf p v` (zero extra payload bytes).
    TightOrbit,
}

/// Exact match for `CertChecker.CoverCert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoverCert {
    Uncov(u32),
    Lift(LiftCert),
    Split { t: u32, children: Vec<CoverCert> },
    Extend(Vec<CoverCert>),
}

#[derive(Default, Debug, Clone, Copy)]
pub struct CertStats {
    pub cover_nodes: usize,
    pub uncov_leaves: usize,
    pub lift_leaves: usize,
    pub lift_nodes: usize,
    pub witness_leaves: usize,
    pub gcd_leaves: usize,
    pub few_except_leaves: usize,
    pub auto_leaves: usize,
    pub tight_orbit_leaves: usize,
}

impl LiftCert {
    pub fn accumulate_stats(&self, s: &mut CertStats) {
        s.lift_nodes += 1;
        match self {
            LiftCert::Witness(_) => s.witness_leaves += 1,
            LiftCert::GcdFail { .. } => s.gcd_leaves += 1,
            LiftCert::FewExcept(_) => s.few_except_leaves += 1,
            LiftCert::LiftAuto(_) => s.auto_leaves += 1,
            LiftCert::TightOrbit => s.tight_orbit_leaves += 1,
            LiftCert::LiftSplit { children, .. } => {
                for ch in children {
                    ch.accumulate_stats(s);
                }
            }
        }
    }

    /// Format as a Lean 4 `LiftCert` expression matching `LonelyRunner.Sieve.CertChecker`.
    pub fn write_lean(&self, out: &mut String) {
        match self {
            LiftCert::Witness(t) => {
                let _ = write!(out, ".witness {t}");
            }
            LiftCert::GcdFail { skip, d } => {
                let _ = write!(out, ".gcdFail {skip} {d}");
            }
            LiftCert::FewExcept(d) => {
                let _ = write!(out, ".fewExcept {d}");
            }
            LiftCert::LiftAuto(steps) => {
                out.push_str(".liftAuto [");
                for (i, &(c, fix0)) in steps.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let _ = write!(out, "({c}, {fix0})");
                }
                out.push(']');
            }
            LiftCert::TightOrbit => {
                out.push_str(".tightOrbit");
            }
            LiftCert::LiftSplit { c, fix0, children } => {
                let _ = write!(out, ".liftSplit {c} {fix0} [");
                for (i, ch) in children.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    ch.write_lean(out);
                }
                out.push(']');
            }
        }
    }
}

impl CoverCert {
    pub fn stats(&self) -> CertStats {
        let mut s = CertStats::default();
        self.accumulate_stats(&mut s);
        s
    }

    pub fn accumulate_stats(&self, s: &mut CertStats) {
        s.cover_nodes += 1;
        match self {
            CoverCert::Uncov(_) => s.uncov_leaves += 1,
            CoverCert::Lift(lc) => {
                s.lift_leaves += 1;
                lc.accumulate_stats(s);
            }
            CoverCert::Split { children, .. } | CoverCert::Extend(children) => {
                for ch in children {
                    ch.accumulate_stats(s);
                }
            }
        }
    }

    /// Format as a Lean 4 `CoverCert` expression matching `LonelyRunner.Sieve.CertChecker`.
    pub fn write_lean(&self, out: &mut String) {
        match self {
            CoverCert::Uncov(t) => {
                let _ = write!(out, ".uncov {t}");
            }
            CoverCert::Lift(lc) => {
                out.push_str(".lift (");
                lc.write_lean(out);
                out.push(')');
            }
            CoverCert::Split { t, children } => {
                let _ = write!(out, ".split {t} [");
                for (i, ch) in children.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    ch.write_lean(out);
                }
                out.push(']');
            }
            CoverCert::Extend(children) => {
                out.push_str(".extend [");
                for (i, ch) in children.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    ch.write_lean(out);
                }
                out.push(']');
            }
        }
    }
}

// ============================================================================
// Compact `LRC1` Binary Bytecode Format (designed for Block K1 `FastCertChecker`)
// ============================================================================

const MAGIC: &[u8; 4] = b"LRC1";

const OP_UNCOV: u8 = 0;
const OP_LIFT: u8 = 1;
const OP_SPLIT: u8 = 2;
const OP_EXTEND: u8 = 3;

const OP_WITNESS: u8 = 4;
const OP_GCD_FAIL: u8 = 5;
const OP_FEW_EXCEPT: u8 = 6;
const OP_LIFT_SPLIT: u8 = 7;
const OP_LIFT_AUTO: u8 = 8;
const OP_TIGHT_ORBIT: u8 = 10;

fn write_varu32(buf: &mut Vec<u8>, mut x: u32) {
    while x >= 0x80 {
        buf.push(((x & 0x7F) as u8) | 0x80);
        x >>= 7;
    }
    buf.push(x as u8);
}

fn read_varu32(data: &[u8], pos: &mut usize) -> Result<u32, String> {
    let mut val = 0u32;
    let mut shift = 0u32;
    loop {
        if *pos >= data.len() {
            return Err("unexpected EOF in varu32".into());
        }
        let b = data[*pos];
        *pos += 1;
        val |= ((b & 0x7F) as u32)
            .checked_shl(shift)
            .ok_or_else(|| "varu32 overflow".to_string())?;
        if (b & 0x80) == 0 {
            return Ok(val);
        }
        shift += 7;
        if shift >= 35 {
            return Err("varu32 too long".into());
        }
    }
}

fn encode_lift(lc: &LiftCert, out: &mut Vec<u8>) {
    match lc {
        LiftCert::Witness(t) => {
            out.push(OP_WITNESS);
            write_varu32(out, *t);
        }
        LiftCert::GcdFail { skip, d } => {
            out.push(OP_GCD_FAIL);
            write_varu32(out, *skip);
            write_varu32(out, *d);
        }
        LiftCert::FewExcept(d) => {
            out.push(OP_FEW_EXCEPT);
            write_varu32(out, *d);
        }
        LiftCert::LiftSplit { c, fix0, children } => {
            out.push(OP_LIFT_SPLIT);
            write_varu32(out, *c);
            out.push(if *fix0 { 1 } else { 0 });
            write_varu32(out, children.len() as u32);
            for ch in children {
                encode_lift(ch, out);
            }
        }
        LiftCert::LiftAuto(steps) => {
            out.push(OP_LIFT_AUTO);
            write_varu32(out, steps.len() as u32);
            for &(c, fix0) in steps {
                write_varu32(out, c);
                out.push(if fix0 { 1 } else { 0 });
            }
        }
        LiftCert::TightOrbit => {
            out.push(OP_TIGHT_ORBIT);
        }
    }
}

fn encode_cover(cc: &CoverCert, out: &mut Vec<u8>) {
    match cc {
        CoverCert::Uncov(t) => {
            out.push(OP_UNCOV);
            write_varu32(out, *t);
        }
        CoverCert::Lift(lc) => {
            out.push(OP_LIFT);
            encode_lift(lc, out);
        }
        CoverCert::Split { t, children } => {
            out.push(OP_SPLIT);
            write_varu32(out, *t);
            write_varu32(out, children.len() as u32);
            for ch in children {
                encode_cover(ch, out);
            }
        }
        CoverCert::Extend(children) => {
            out.push(OP_EXTEND);
            write_varu32(out, children.len() as u32);
            for ch in children {
                encode_cover(ch, out);
            }
        }
    }
}

pub fn encode_lrc1(n: u32, p: u32, ell_target: u32, ell_fix: u32, cert: &CoverCert) -> Vec<u8> {
    let mut out = Vec::with_capacity(4096);
    out.extend_from_slice(MAGIC);
    write_varu32(&mut out, n);
    write_varu32(&mut out, p);
    write_varu32(&mut out, ell_target);
    write_varu32(&mut out, ell_fix);
    encode_cover(cert, &mut out);
    out
}

fn decode_lift(data: &[u8], pos: &mut usize) -> Result<LiftCert, String> {
    if *pos >= data.len() {
        return Err("unexpected EOF in LiftCert".into());
    }
    let op = data[*pos];
    *pos += 1;
    match op {
        OP_WITNESS => Ok(LiftCert::Witness(read_varu32(data, pos)?)),
        OP_GCD_FAIL => {
            let skip = read_varu32(data, pos)?;
            let d = read_varu32(data, pos)?;
            Ok(LiftCert::GcdFail { skip, d })
        }
        OP_FEW_EXCEPT => Ok(LiftCert::FewExcept(read_varu32(data, pos)?)),
        OP_LIFT_SPLIT => {
            let c = read_varu32(data, pos)?;
            if *pos >= data.len() {
                return Err("unexpected EOF in fix0".into());
            }
            let fix0 = data[*pos] != 0;
            *pos += 1;
            let len = read_varu32(data, pos)? as usize;
            let mut children = Vec::with_capacity(len);
            for _ in 0..len {
                children.push(decode_lift(data, pos)?);
            }
            Ok(LiftCert::LiftSplit { c, fix0, children })
        }
        OP_LIFT_AUTO => {
            let len = read_varu32(data, pos)? as usize;
            let mut steps = Vec::with_capacity(len);
            for _ in 0..len {
                let c = read_varu32(data, pos)?;
                if *pos >= data.len() {
                    return Err("unexpected EOF in liftAuto fix0".into());
                }
                let fix0 = data[*pos] != 0;
                *pos += 1;
                steps.push((c, fix0));
            }
            Ok(LiftCert::LiftAuto(steps))
        }
        OP_TIGHT_ORBIT => Ok(LiftCert::TightOrbit),
        _ => Err(format!("unknown LiftCert opcode {op}")),
    }
}

fn decode_cover(data: &[u8], pos: &mut usize) -> Result<CoverCert, String> {
    if *pos >= data.len() {
        return Err("unexpected EOF in CoverCert".into());
    }
    let op = data[*pos];
    *pos += 1;
    match op {
        OP_UNCOV => Ok(CoverCert::Uncov(read_varu32(data, pos)?)),
        OP_LIFT => Ok(CoverCert::Lift(decode_lift(data, pos)?)),
        OP_SPLIT => {
            let t = read_varu32(data, pos)?;
            let len = read_varu32(data, pos)? as usize;
            let mut children = Vec::with_capacity(len);
            for _ in 0..len {
                children.push(decode_cover(data, pos)?);
            }
            Ok(CoverCert::Split { t, children })
        }
        OP_EXTEND => {
            let len = read_varu32(data, pos)? as usize;
            let mut children = Vec::with_capacity(len);
            for _ in 0..len {
                children.push(decode_cover(data, pos)?);
            }
            Ok(CoverCert::Extend(children))
        }
        _ => Err(format!("unknown CoverCert opcode {op}")),
    }
}

pub fn decode_lrc1(data: &[u8]) -> Result<(u32, u32, u32, u32, CoverCert), String> {
    if data.len() < 4 || &data[0..4] != MAGIC {
        return Err("invalid LRC1 magic header".into());
    }
    let mut pos = 4usize;
    let n = read_varu32(data, &mut pos)?;
    let p = read_varu32(data, &mut pos)?;
    let ell_target = read_varu32(data, &mut pos)?;
    let ell_fix = read_varu32(data, &mut pos)?;
    let cert = decode_cover(data, &mut pos)?;
    if pos != data.len() {
        return Err(format!("trailing bytes: {pos} != {}", data.len()));
    }
    Ok((n, p, ell_target, ell_fix, cert))
}

// ============================================================================
// Independent Exact Verifier (mirrors `CertChecker.verifyCert` 1-to-1!)
// ============================================================================

/// Enumerate fiber lifts in the EXACT lexicographic order of `CertChecker.fiberLiftsAux`.
fn fiber_lifts_lex(c: u32, q_old: u32, fix0: bool, v: &[u32]) -> Vec<Vec<u32>> {
    if v.is_empty() {
        return vec![vec![]];
    }
    let tails = fiber_lifts_lex(c, q_old, false, &v[1..]);
    let mut out = Vec::new();
    if fix0 {
        out.reserve(tails.len());
        for t in tails {
            let mut row = Vec::with_capacity(v.len());
            row.push(v[0]);
            row.extend_from_slice(&t);
            out.push(row);
        }
    } else {
        out.reserve((c as usize) * tails.len());
        for a in 0..c {
            let head = v[0] + a * q_old;
            for t in &tails {
                let mut row = Vec::with_capacity(v.len());
                row.push(head);
                row.extend_from_slice(t);
                out.push(row);
            }
        }
    }
    out
}

fn verify_lift_auto_naive(
    n: u32,
    p: u32,
    ell: u32,
    steps: &[(u32, bool)],
    v: &[u32],
) -> bool {
    let q = ell * p;
    // Check ordinary GCD obstruction
    for skip in 0..v.len() {
        let mut g = 0u32;
        for (i, &vi) in v.iter().enumerate() {
            if i != skip {
                g = crate::math::gcd(g, vi);
            }
        }
        if crate::math::gcd(g, q) > 1 {
            return true;
        }
    }
    // Check grid time witness
    for t in 1..=(q / 2) {
        if v.iter().all(|&vi| gap_holds(n, t, q, vi)) {
            return true;
        }
    }
    let Some((&(c, fix0), rest)) = steps.split_first() else {
        return false;
    };
    let children = fiber_lifts_lex(c, q, fix0, v);
    children
        .iter()
        .all(|w| verify_lift_auto_naive(n, p, c * ell, rest, w))
}

fn verify_lift_cert(
    n: u32,
    p: u32,
    ell_target: u32,
    ell_fix: u32,
    ell: u32,
    v: &[u32],
    cert: &LiftCert,
) -> Result<(), String> {
    let q = ell * p;
    match cert {
        LiftCert::Witness(t) => {
            if *t >= q {
                return Err(format!("witness t={t} >= q={q}"));
            }
            for &vi in v {
                if !gap_holds(n, *t, q, vi) {
                    return Err(format!("witness t={t} fails at v={vi}, q={q}"));
                }
            }
            Ok(())
        }
        LiftCert::GcdFail { skip, d } => {
            if *d <= 1 || q % *d != 0 || (*skip as usize) >= v.len() {
                return Err(format!("invalid gcdFail skip={skip} d={d} q={q}"));
            }
            for (i, &vi) in v.iter().enumerate() {
                if i != *skip as usize && vi % *d != 0 {
                    return Err(format!("gcdFail d={d} does not divide v[{i}]={vi}"));
                }
            }
            Ok(())
        }
        LiftCert::FewExcept(d) => {
            if !is_prime(*d) || q % *d != 0 {
                return Err(format!("invalid fewExcept d={d} q={q}"));
            }
            let e = v.iter().filter(|&&vi| vi % *d != 0).count() as u32;
            let rhs = e * ((2 * *d - 1) / (n + 1) + 1);
            if !(1 <= e && e < n && rhs < *d) {
                return Err(format!("fewExcept d={d} fails e={e} rhs={rhs}"));
            }
            Ok(())
        }
        LiftCert::LiftSplit { c, fix0, children } => {
            if *c == 0 || ell_target % (*c * ell) != 0 {
                return Err(format!("invalid liftSplit c={c} ell={ell} target={ell_target}"));
            }
            if *fix0 && ell_fix % (*c * ell) != 0 {
                return Err(format!("invalid fix0 at c*ell={} ell_fix={ell_fix}", *c * ell));
            }
            let lifts = fiber_lifts_lex(*c, q, *fix0, v);
            if lifts.len() != children.len() {
                return Err(format!(
                    "liftSplit child count mismatch: expected {}, got {}",
                    lifts.len(),
                    children.len()
                ));
            }
            for (w, sub) in lifts.iter().zip(children.iter()) {
                verify_lift_cert(n, p, ell_target, ell_fix, *c * ell, w, sub)?;
            }
            Ok(())
        }
        LiftCert::LiftAuto(steps) => {
            let mut cur_ell = ell;
            for &(c, fix0) in steps {
                if c == 0 {
                    return Err("liftAuto c == 0".into());
                }
                cur_ell *= c;
                if fix0 && ell_fix % cur_ell != 0 {
                    return Err("liftAuto invalid fix0".into());
                }
            }
            if cur_ell != ell_target {
                return Err(format!("liftAuto ell mismatch: {cur_ell} != {ell_target}"));
            }
            if !verify_lift_auto_naive(n, p, ell, steps, v) {
                return Err("liftAuto check failed".into());
            }
            Ok(())
        }
        LiftCert::TightOrbit => {
            if !crate::solver::is_tight_orbit_mod_p(v, p) {
                return Err(format!("tightOrbit check failed at p={p}, v={v:?}"));
            }
            Ok(())
        }
    }
}

fn verify_cover_rec(
    ct: &CoverTables,
    ell_target: u32,
    ell_fix: u32,
    rem: usize,
    covered: BitSet,
    forb: BitSet,
    acc: &mut Vec<u32>,
    cert: &CoverCert,
) -> Result<(), String> {
    if rem == 0 {
        match cert {
            CoverCert::Uncov(t) => {
                let tu = *t as usize;
                if tu < ct.half && !covered.test(tu) {
                    Ok(())
                } else {
                    Err(format!("uncov t={t} invalid or already covered"))
                }
            }
            CoverCert::Lift(lc) => {
                verify_lift_cert(ct.n as u32, ct.p, ell_target, ell_fix, 1, acc, lc)
            }
            _ => Err("expected Uncov or Lift at rem=0".into()),
        }
    } else {
        match cert {
            CoverCert::Split { t, children } => {
                let tu = *t as usize;
                if tu >= ct.half || covered.test(tu) {
                    return Err(format!("split t={t} invalid or already covered"));
                }
                let mut cur_forb = forb;
                let mut idx = 0usize;
                for &v16 in &ct.coverers[tu] {
                    let v = v16 as usize;
                    if cur_forb.test(v) {
                        continue;
                    }
                    if idx >= children.len() {
                        return Err(format!("split t={t} missing child at v={v}"));
                    }
                    let next_cov = covered.or(&ct.masks[v], ct.nw);
                    acc.push(v as u32);
                    verify_cover_rec(
                        ct,
                        ell_target,
                        ell_fix,
                        rem - 1,
                        next_cov,
                        cur_forb,
                        acc,
                        &children[idx],
                    )?;
                    acc.pop();
                    cur_forb.set(v);
                    idx += 1;
                }
                if idx != children.len() {
                    return Err(format!(
                        "split t={t} extra children: used {idx}, had {}",
                        children.len()
                    ));
                }
                Ok(())
            }
            CoverCert::Extend(children) => {
                let mut cur_forb = forb;
                let mut idx = 0usize;
                for v in 1..=ct.half {
                    if cur_forb.test(v) {
                        continue;
                    }
                    if idx >= children.len() {
                        return Err(format!("extend missing child at v={v}"));
                    }
                    let next_cov = covered.or(&ct.masks[v], ct.nw);
                    acc.push(v as u32);
                    verify_cover_rec(
                        ct,
                        ell_target,
                        ell_fix,
                        rem - 1,
                        next_cov,
                        cur_forb,
                        acc,
                        &children[idx],
                    )?;
                    acc.pop();
                    cur_forb.set(v);
                    idx += 1;
                }
                if idx != children.len() {
                    return Err(format!(
                        "extend extra children: used {idx}, had {}",
                        children.len()
                    ));
                }
                Ok(())
            }
            _ => Err("expected Split or Extend at rem>0".into()),
        }
    }
}

/// Independently verify a `CoverCert` using the exact semantics of `CertChecker.verifyCert`.
pub fn verify_cert(
    n: usize,
    p: u32,
    ell_target: u32,
    ell_fix: u32,
    cert: &CoverCert,
) -> Result<(), String> {
    if n == 0 {
        return Err("n == 0".into());
    }
    let ct = CoverTables::new(n, p);
    let mut acc = Vec::with_capacity(n);
    acc.push(1);
    verify_cover_rec(
        &ct,
        ell_target,
        ell_fix,
        n - 1,
        ct.masks[1],
        BitSet::ZERO,
        &mut acc,
        cert,
    )
}
