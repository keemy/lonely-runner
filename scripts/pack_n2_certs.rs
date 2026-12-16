//! Fast, zero-dependency Rust packer converting `StagedCellsN2Delta20*.lean`
//! into compact `QCert1` wire-format `.cert` blobs + thin `include_str` Lean wrappers.
//!
//! Compile:
//!   rustc -O scripts/pack_n2_certs.rs -o <scratch>/pack_n2_certs
//! Run:
//!   <scratch>/pack_n2_certs --smoke
//!   <scratch>/pack_n2_certs --full

use std::collections::HashMap;
use std::env;
use std::fs;
use std::path::Path;
use std::thread;
use std::time::Instant;

// ---------------------------------------------------------------------------
// QCert1 wire-format primitives (must match QuarticCertCodec.lean exactly)
// ---------------------------------------------------------------------------

fn encode_dec_to_b64(dec: &str, out: &mut Vec<u8>) {
    let s = dec.trim_start_matches('0');
    if s.is_empty() {
        out.push(b'0');
        return;
    }
    if s.len() <= 18 {
        let mut v: u64 = s.parse().expect("u64 decimal parse");
        let mut buf = [0u8; 16];
        let mut n = 0usize;
        while v > 0 {
            buf[n] = (v & 63) as u8 + 48;
            v >>= 6;
            n += 1;
        }
        for i in (0..n).rev() {
            out.push(buf[i]);
        }
        return;
    }
    // Arbitrary-precision base-10^9 -> base-64 conversion
    let bytes = s.as_bytes();
    let mut limbs: Vec<u32> = Vec::with_capacity((bytes.len() + 8) / 9);
    let mut idx = 0usize;
    let first = bytes.len() % 9;
    if first > 0 {
        let mut v = 0u32;
        for &b in &bytes[0..first] {
            v = v * 10 + (b - b'0') as u32;
        }
        limbs.push(v);
        idx = first;
    }
    while idx < bytes.len() {
        let mut v = 0u32;
        for &b in &bytes[idx..idx + 9] {
            v = v * 10 + (b - b'0') as u32;
        }
        limbs.push(v);
        idx += 9;
    }
    let mut digits: Vec<u8> = Vec::with_capacity(bytes.len());
    while !limbs.is_empty() {
        let mut rem: u64 = 0;
        let mut next: Vec<u32> = Vec::with_capacity(limbs.len());
        for &limb in &limbs {
            let cur = rem * 1_000_000_000u64 + limb as u64;
            let q = (cur >> 6) as u32;
            rem = cur & 63;
            if !next.is_empty() || q != 0 {
                next.push(q);
            }
        }
        digits.push(rem as u8 + 48);
        limbs = next;
    }
    for &d in digits.iter().rev() {
        out.push(d);
    }
}

fn write_usize(out: &mut Vec<u8>, mut v: usize) {
    if v == 0 {
        out.push(b'0');
        out.push(b' ');
        return;
    }
    let mut buf = [0u8; 16];
    let mut n = 0usize;
    while v > 0 {
        buf[n] = (v & 63) as u8 + 48;
        v >>= 6;
        n += 1;
    }
    for i in (0..n).rev() {
        out.push(buf[i]);
    }
    out.push(b' ');
}

fn write_nat_str(out: &mut Vec<u8>, dec: &str) {
    encode_dec_to_b64(dec, out);
    out.push(b' ');
}

fn write_rat_parts(out: &mut Vec<u8>, neg: bool, num: &str, den: &str) {
    if neg && num.trim_start_matches('0') != "" {
        out.push(b'-');
    }
    encode_dec_to_b64(num, out);
    if den != "1" {
        out.push(b'/');
        encode_dec_to_b64(den, out);
    }
    out.push(b' ');
}

fn write_bool(out: &mut Vec<u8>, b: bool) {
    out.push(if b { b'1' } else { b'0' });
    out.push(b' ');
}

fn fnv1a_64(data: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in data {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

// ---------------------------------------------------------------------------
// Lean expression lexer & parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum Expr {
    Nat(String),
    Neg(Box<Expr>),
    Div(Box<Expr>, Box<Expr>),
    Ident(String),
    Dot(String),
    Angle(Vec<Expr>),
    List(Vec<Expr>),
    Tuple(Vec<Expr>),
    App(Vec<Expr>),
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> Parser<'a> {
    fn new(s: &'a str) -> Self {
        Self { b: s.as_bytes(), i: 0 }
    }

    fn skip_ws(&mut self) {
        while self.i < self.b.len() {
            let c = self.b[self.i];
            if c == b' ' || c == b'\t' || c == b'\r' || c == b'\n' {
                self.i += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.b.get(self.i).copied()
    }

    fn at_langle(&mut self) -> bool {
        self.skip_ws();
        self.i + 3 <= self.b.len()
            && self.b[self.i] == 0xE2
            && self.b[self.i + 1] == 0x9F
            && self.b[self.i + 2] == 0xA8
    }

    fn at_rangle(&mut self) -> bool {
        self.skip_ws();
        self.i + 3 <= self.b.len()
            && self.b[self.i] == 0xE2
            && self.b[self.i + 1] == 0x9F
            && self.b[self.i + 2] == 0xA9
    }

    fn parse_ident_raw(&mut self) -> String {
        let start = self.i;
        while self.i < self.b.len() {
            let c = self.b[self.i];
            if c.is_ascii_alphanumeric() || c == b'_' || c == b'\'' || c == b'.' {
                self.i += 1;
            } else {
                break;
            }
        }
        std::str::from_utf8(&self.b[start..self.i]).unwrap().to_string()
    }

    fn parse_atom(&mut self) -> Option<Expr> {
        self.skip_ws();
        if self.i >= self.b.len() {
            return None;
        }
        if self.at_langle() {
            self.i += 3;
            let mut items = Vec::new();
            if !self.at_rangle() {
                loop {
                    items.push(self.parse_expr());
                    self.skip_ws();
                    if self.peek() == Some(b',') {
                        self.i += 1;
                    } else {
                        break;
                    }
                }
            }
            assert!(self.at_rangle(), "expected ⟩ near byte {}", self.i);
            self.i += 3;
            return Some(Expr::Angle(items));
        }
        let c = self.b[self.i];
        match c {
            b'[' => {
                self.i += 1;
                let mut items = Vec::new();
                if self.peek() != Some(b']') {
                    loop {
                        items.push(self.parse_expr());
                        if self.peek() == Some(b',') {
                            self.i += 1;
                        } else {
                            break;
                        }
                    }
                }
                assert_eq!(self.peek(), Some(b']'), "expected ] near byte {}", self.i);
                self.i += 1;
                Some(Expr::List(items))
            }
            b'(' => {
                self.i += 1;
                let first = self.parse_expr();
                self.skip_ws();
                if self.peek() == Some(b':') {
                    // Type ascription `(e : ℚ)` -> skip until matching `)`
                    let mut depth = 1usize;
                    self.i += 1;
                    while self.i < self.b.len() && depth > 0 {
                        match self.b[self.i] {
                            b'(' => depth += 1,
                            b')' => depth -= 1,
                            _ => {}
                        }
                        self.i += 1;
                    }
                    Some(first)
                } else if self.peek() == Some(b',') {
                    let mut items = vec![first];
                    while self.peek() == Some(b',') {
                        self.i += 1;
                        items.push(self.parse_expr());
                    }
                    assert_eq!(self.peek(), Some(b')'), "expected ) near byte {}", self.i);
                    self.i += 1;
                    Some(Expr::Tuple(items))
                } else {
                    assert_eq!(self.peek(), Some(b')'), "expected ) near byte {}", self.i);
                    self.i += 1;
                    Some(first)
                }
            }
            b'-' => {
                self.i += 1;
                let inner = self.parse_atom().expect("expected atom after -");
                Some(Expr::Neg(Box::new(inner)))
            }
            b'.' => {
                self.i += 1;
                let name = self.parse_ident_raw();
                assert!(!name.is_empty(), "empty dot constructor near byte {}", self.i);
                Some(Expr::Dot(name))
            }
            b'0'..=b'9' => {
                let start = self.i;
                while self.i < self.b.len() && self.b[self.i].is_ascii_digit() {
                    self.i += 1;
                }
                let s = std::str::from_utf8(&self.b[start..self.i]).unwrap().to_string();
                Some(Expr::Nat(s))
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                let name = self.parse_ident_raw();
                Some(Expr::Ident(name))
            }
            _ => None,
        }
    }

    fn parse_div(&mut self) -> Option<Expr> {
        let mut lhs = self.parse_atom()?;
        while self.peek() == Some(b'/') {
            self.i += 1;
            let rhs = self.parse_atom().expect("expected rhs after /");
            lhs = Expr::Div(Box::new(lhs), Box::new(rhs));
        }
        Some(lhs)
    }

    fn parse_expr(&mut self) -> Expr {
        let mut parts = Vec::new();
        while let Some(e) = self.parse_div() {
            parts.push(e);
            self.skip_ws();
            if self.i >= self.b.len() || self.at_rangle() {
                break;
            }
            let c = self.b[self.i];
            if c == b',' || c == b')' || c == b']' || c == b':' {
                break;
            }
        }
        assert!(!parts.is_empty(), "empty expr near byte {}", self.i);
        if parts.len() == 1 {
            parts.pop().unwrap()
        } else {
            Expr::App(parts)
        }
    }
}

fn parse_lean_expr(s: &str) -> Expr {
    let mut p = Parser::new(s);
    let e = p.parse_expr();
    p.skip_ws();
    assert_eq!(
        p.i,
        p.b.len(),
        "unconsumed trailing input: {:?}",
        &s[p.i..s.len().min(p.i + 80)]
    );
    e
}

// ---------------------------------------------------------------------------
// Per-shard deduplication tables & typed encoders
// ---------------------------------------------------------------------------

#[derive(Default)]
struct ShardTables {
    calc_pos: Vec<Vec<u8>>,
    calc_pos_map: HashMap<Vec<u8>, usize>,
    calc_neg: Vec<Vec<u8>>,
    calc_neg_map: HashMap<Vec<u8>, usize>,
    lmin: Vec<Vec<u8>>,
    lmin_map: HashMap<Vec<u8>, usize>,
    lmout: Vec<Vec<u8>>,
    lmout_map: HashMap<Vec<u8>, usize>,
    splits: Vec<Vec<u8>>,
    splits_map: HashMap<Vec<u8>, usize>,
}

impl ShardTables {
    fn intern(vec: &mut Vec<Vec<u8>>, map: &mut HashMap<Vec<u8>, usize>, item: Vec<u8>) -> usize {
        if let Some(&idx) = map.get(&item) {
            idx
        } else {
            let idx = vec.len();
            map.insert(item.clone(), idx);
            vec.push(item);
            idx
        }
    }

    fn write_tables(&self, out: &mut Vec<u8>) {
        write_usize(out, self.calc_pos.len());
        for b in &self.calc_pos {
            out.extend_from_slice(b);
        }
        write_usize(out, self.calc_neg.len());
        for b in &self.calc_neg {
            out.extend_from_slice(b);
        }
        write_usize(out, self.lmin.len());
        for b in &self.lmin {
            out.extend_from_slice(b);
        }
        write_usize(out, self.lmout.len());
        for b in &self.lmout {
            out.extend_from_slice(b);
        }
        write_usize(out, self.splits.len());
        for b in &self.splits {
            out.extend_from_slice(b);
        }
    }
}

struct Encoder<'a> {
    defs: &'a HashMap<String, Expr>,
    tbl: ShardTables,
}

impl<'a> Encoder<'a> {
    fn resolve(&self, mut e: &'a Expr) -> &'a Expr {
        while let Expr::Ident(name) = e {
            if let Some(def_e) = self.defs.get(name) {
                e = def_e;
            } else {
                break;
            }
        }
        e
    }

    fn expect_nat(&self, e: &'a Expr) -> &'a str {
        match self.resolve(e) {
            Expr::Nat(s) => s.as_str(),
            other => panic!("expected Nat, got {:?}", other),
        }
    }

    fn extract_rat(&self, e: &'a Expr) -> (bool, String, String) {
        match self.resolve(e) {
            Expr::Nat(s) => (false, s.clone(), "1".to_string()),
            Expr::Neg(inner) => {
                let (neg, n, d) = self.extract_rat(inner);
                (!neg, n, d)
            }
            Expr::Div(a, b) => {
                let (neg_a, na, da) = self.extract_rat(a);
                let (neg_b, nb, db) = self.extract_rat(b);
                assert_eq!(da, "1", "nested fraction numerator");
                assert_eq!(db, "1", "nested fraction denominator");
                (neg_a ^ neg_b, na, nb)
            }
            other => panic!("expected Rat, got {:?}", other),
        }
    }

    fn enc_nat(&self, e: &'a Expr, out: &mut Vec<u8>) {
        write_nat_str(out, self.expect_nat(e));
    }

    fn enc_rat(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let (neg, n, d) = self.extract_rat(e);
        write_rat_parts(out, neg, &n, &d);
    }

    fn enc_bool(&self, e: &'a Expr, out: &mut Vec<u8>) {
        match self.resolve(e) {
            Expr::Ident(s) if s == "true" => write_bool(out, true),
            Expr::Ident(s) if s == "false" => write_bool(out, false),
            other => panic!("expected Bool, got {:?}", other),
        }
    }

    fn expect_angle(&self, e: &'a Expr) -> &'a [Expr] {
        match self.resolve(e) {
            Expr::Angle(v) => v.as_slice(),
            other => panic!("expected Angle, got {:?}", other),
        }
    }

    fn expect_list(&self, e: &'a Expr) -> &'a [Expr] {
        match self.resolve(e) {
            Expr::List(v) => v.as_slice(),
            other => panic!("expected List, got {:?}", other),
        }
    }

    fn expect_pair(&self, e: &'a Expr) -> (&'a Expr, &'a Expr) {
        match self.resolve(e) {
            Expr::Tuple(v) if v.len() == 2 => (&v[0], &v[1]),
            other => panic!("expected 2-tuple, got {:?}", other),
        }
    }

    fn expect_triple(&self, e: &'a Expr) -> (&'a Expr, &'a Expr, &'a Expr) {
        match self.resolve(e) {
            Expr::Tuple(v) if v.len() == 3 => (&v[0], &v[1], &v[2]),
            Expr::Tuple(v) if v.len() == 2 => {
                let (b, c) = self.expect_pair(&v[1]);
                (&v[0], b, c)
            }
            other => panic!("expected 3-tuple, got {:?}", other),
        }
    }

    fn expect_quad(&self, e: &'a Expr) -> (&'a Expr, &'a Expr, &'a Expr, &'a Expr) {
        match self.resolve(e) {
            Expr::Tuple(v) if v.len() == 4 => (&v[0], &v[1], &v[2], &v[3]),
            Expr::Tuple(v) if v.len() == 2 => {
                let (b, c, d) = self.expect_triple(&v[1]);
                (&v[0], b, c, d)
            }
            other => panic!("expected 4-tuple, got {:?}", other),
        }
    }

    fn expect_option(&self, e: &'a Expr) -> Option<&'a Expr> {
        match self.resolve(e) {
            Expr::Ident(s) if s == "none" => None,
            Expr::App(v) if v.len() == 2 => match &v[0] {
                Expr::Ident(s) if s == "some" => Some(&v[1]),
                _ => panic!("expected Option, got {:?}", e),
            },
            other => panic!("expected Option, got {:?}", other),
        }
    }

    fn intern_calc_pos(&mut self, e: &'a Expr) -> usize {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 7, "QuarticCalcPosCert len");
        let mut buf = Vec::with_capacity(64);
        self.enc_rat(&f[0], &mut buf);
        self.enc_rat(&f[1], &mut buf);
        self.enc_nat(&f[2], &mut buf);
        self.enc_bool(&f[3], &mut buf);
        self.enc_rat(&f[4], &mut buf);
        self.enc_rat(&f[5], &mut buf);
        self.enc_nat(&f[6], &mut buf);
        ShardTables::intern(&mut self.tbl.calc_pos, &mut self.tbl.calc_pos_map, buf)
    }

    fn intern_calc_neg(&mut self, e: &'a Expr) -> usize {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 9, "QuarticCalcNegCert len");
        let mut buf = Vec::with_capacity(80);
        self.enc_rat(&f[0], &mut buf);
        self.enc_rat(&f[1], &mut buf);
        self.enc_nat(&f[2], &mut buf);
        self.enc_rat(&f[3], &mut buf);
        self.enc_rat(&f[4], &mut buf);
        self.enc_nat(&f[5], &mut buf);
        self.enc_rat(&f[6], &mut buf);
        self.enc_rat(&f[7], &mut buf);
        self.enc_nat(&f[8], &mut buf);
        ShardTables::intern(&mut self.tbl.calc_neg, &mut self.tbl.calc_neg_map, buf)
    }

    fn intern_lmin(&mut self, e: &'a Expr) -> usize {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 5, "LagrangeMinCert len");
        let mut buf = Vec::with_capacity(48);
        self.enc_rat(&f[0], &mut buf);
        self.enc_rat(&f[1], &mut buf);
        self.enc_rat(&f[2], &mut buf);
        self.enc_nat(&f[3], &mut buf);
        self.enc_rat(&f[4], &mut buf);
        ShardTables::intern(&mut self.tbl.lmin, &mut self.tbl.lmin_map, buf)
    }

    fn intern_lmout(&mut self, e: &'a Expr) -> usize {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 5, "LagrangeMoutCert len");
        let mut buf = Vec::with_capacity(48);
        self.enc_rat(&f[0], &mut buf);
        self.enc_rat(&f[1], &mut buf);
        self.enc_rat(&f[2], &mut buf);
        self.enc_nat(&f[3], &mut buf);
        self.enc_rat(&f[4], &mut buf);
        ShardTables::intern(&mut self.tbl.lmout, &mut self.tbl.lmout_map, buf)
    }

    fn enc_exp_endpoint(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 3, "ExpEndpointCert len");
        self.enc_nat(&f[0], out);
        self.enc_nat(&f[1], out);
        self.enc_rat(&f[2], out);
    }

    fn enc_rat_log_cert(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 3, "RatLogCert len");
        self.enc_nat(&f[0], out);
        self.enc_nat(&f[1], out);
        self.enc_rat(&f[2], out);
    }

    fn intern_split(&mut self, e: &'a Expr) -> usize {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 6, "Stage2LagrangeSplitCert len");
        let i_min_c = self.intern_lmin(&f[0]);
        let i_mout_c = self.intern_lmout(&f[1]);
        let i_min_e = self.intern_lmin(&f[3]);
        let i_mout_e = self.intern_lmout(&f[4]);
        let mut buf = Vec::with_capacity(48);
        write_usize(&mut buf, i_min_c);
        write_usize(&mut buf, i_mout_c);
        self.enc_exp_endpoint(&f[2], &mut buf);
        write_usize(&mut buf, i_min_e);
        write_usize(&mut buf, i_mout_e);
        self.enc_exp_endpoint(&f[5], &mut buf);
        ShardTables::intern(&mut self.tbl.splits, &mut self.tbl.splits_map, buf)
    }

    fn enc_pool_mode(&self, e: &'a Expr, out: &mut Vec<u8>) {
        match self.resolve(e) {
            Expr::Dot(s) if s == "vor2D" => write_usize(out, 0),
            Expr::Dot(s) if s == "hkz3" => write_usize(out, 1),
            other => panic!("expected QuarticPoolMode, got {:?}", other),
        }
    }

    fn enc_hw_cert(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let v = match self.resolve(e) {
            Expr::App(v) => v,
            other => panic!("expected QuarticHWCert app, got {:?}", other),
        };
        let head = match &v[0] {
            Expr::Ident(s) => s.as_str(),
            Expr::Dot(s) => s.as_str(),
            other => panic!("expected QuarticHWCert ctor, got {:?}", other),
        };
        match head {
            "QuarticHWCert.directPos" | "directPos" => {
                assert_eq!(v.len(), 10);
                write_usize(out, 0);
                for k in 1..=8 {
                    self.enc_nat(&v[k], out);
                }
                let idx = self.intern_calc_pos(&v[9]);
                write_usize(out, idx);
            }
            "QuarticHWCert.directNeg" | "directNeg" => {
                assert_eq!(v.len(), 10);
                write_usize(out, 1);
                for k in 1..=8 {
                    self.enc_nat(&v[k], out);
                }
                let idx = self.intern_calc_neg(&v[9]);
                write_usize(out, idx);
            }
            "QuarticHWCert.schurPos" | "schurPos" => {
                assert_eq!(v.len(), 14);
                write_usize(out, 2);
                for k in 1..=12 {
                    self.enc_nat(&v[k], out);
                }
                let idx = self.intern_calc_pos(&v[13]);
                write_usize(out, idx);
            }
            "QuarticHWCert.schurNeg" | "schurNeg" => {
                assert_eq!(v.len(), 14);
                write_usize(out, 3);
                for k in 1..=12 {
                    self.enc_nat(&v[k], out);
                }
                let idx = self.intern_calc_neg(&v[13]);
                write_usize(out, idx);
            }
            _ => panic!("unknown QuarticHWCert ctor: {}", head),
        }
    }

    fn enc_hw_cert_ign(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let v = match self.resolve(e) {
            Expr::App(v) => v,
            other => panic!("expected QuarticHWCertIgnition app, got {:?}", other),
        };
        let head = match &v[0] {
            Expr::Ident(s) => s.as_str(),
            Expr::Dot(s) => s.as_str(),
            other => panic!("expected QuarticHWCertIgnition ctor, got {:?}", other),
        };
        match head {
            "QuarticHWCertIgnition.std" | "std" => {
                assert_eq!(v.len(), 2);
                write_usize(out, 0);
                self.enc_hw_cert(&v[1], out);
            }
            "QuarticHWCertIgnition.tailCutDirectW2" | "tailCutDirectW2" => {
                assert_eq!(v.len(), 13);
                write_usize(out, 1);
                self.enc_nat(&v[1], out);
                self.enc_nat(&v[2], out);
                self.enc_nat(&v[3], out);
                self.enc_rat(&v[4], out);
                self.enc_rat(&v[5], out);
                self.enc_rat(&v[6], out);
                self.enc_rat(&v[7], out);
                self.enc_rat(&v[8], out);
                let i1 = self.intern_lmin(&v[9]);
                let o1 = self.intern_lmout(&v[10]);
                let i2 = self.intern_lmin(&v[11]);
                let o2 = self.intern_lmout(&v[12]);
                write_usize(out, i1);
                write_usize(out, o1);
                write_usize(out, i2);
                write_usize(out, o2);
            }
            _ => panic!("unknown QuarticHWCertIgnition ctor: {}", head),
        }
    }

    fn enc_hw_entry(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 3, "QuarticHWEntryIgnition len");
        self.enc_nat(&f[0], out);
        self.enc_rat(&f[1], out);
        self.enc_hw_cert_ign(&f[2], out);
    }

    fn enc_coloop_wf_cell(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 3, "ColoopWfCell len");
        self.enc_rat(&f[0], out);
        self.enc_rat(&f[1], out);
        self.enc_rat(&f[2], out);
    }

    fn enc_coloop_row(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let (a, b) = self.expect_pair(e);
        let la = self.expect_list(a);
        write_usize(out, la.len());
        for c in la {
            self.enc_coloop_wf_cell(c, out);
        }
        let lb = self.expect_list(b);
        write_usize(out, lb.len());
        for c in lb {
            self.enc_coloop_wf_cell(c, out);
        }
    }

    fn enc_rpp_kind(&self, e: &'a Expr, out: &mut Vec<u8>) {
        match self.resolve(e) {
            Expr::Dot(s) if s == "tang" => write_usize(out, 0),
            Expr::App(v) if v.len() == 3 => match &v[0] {
                Expr::Dot(s) if s == "grid" => {
                    write_usize(out, 1);
                    self.enc_nat(&v[1], out);
                    self.enc_nat(&v[2], out);
                }
                _ => panic!("expected QuarticRppKindIgnition, got {:?}", e),
            },
            other => panic!("expected QuarticRppKindIgnition, got {:?}", other),
        }
    }

    fn enc_rpp_entry_ign(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 5, "QuarticRppEntryIgnition len");
        self.enc_rpp_kind(&f[0], out);
        self.enc_nat(&f[1], out);
        self.enc_nat(&f[2], out);
        self.enc_rat(&f[3], out);
        let cert_f = self.expect_angle(&f[4]);
        assert_eq!(cert_f.len(), 1, "ColoopQuarticLevelCert len");
        let rows = self.expect_list(&cert_f[0]);
        write_usize(out, rows.len());
        for row in rows {
            self.enc_coloop_row(row, out);
        }
    }

    fn enc_rpp_n2_cell(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 6, "RppN2CellQ len");
        for k in 0..6 {
            self.enc_rat(&f[k], out);
        }
    }

    fn enc_rpp_n2_rank2(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 3, "RppN2Rank2Entry len");
        self.enc_nat(&f[0], out);
        let la = self.expect_list(&f[1]);
        write_usize(out, la.len());
        for c in la {
            self.enc_rpp_n2_cell(c, out);
        }
        let lb = self.expect_list(&f[2]);
        write_usize(out, lb.len());
        for c in lb {
            self.enc_rpp_n2_cell(c, out);
        }
    }

    fn enc_rpp_n2_wf_cell(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let v = match self.resolve(e) {
            Expr::App(v) => v,
            other => panic!("expected RppN2WfCell app, got {:?}", other),
        };
        let head = match &v[0] {
            Expr::Dot(s) => s.as_str(),
            other => panic!("expected RppN2WfCell dot, got {:?}", other),
        };
        match head {
            "iso" => {
                assert_eq!(v.len(), 4);
                write_usize(out, 0);
                self.enc_rat(&v[1], out);
                self.enc_rat(&v[2], out);
                self.enc_rat(&v[3], out);
            }
            "aniso1" => {
                assert_eq!(v.len(), 2);
                write_usize(out, 1);
                self.enc_rpp_n2_cell(&v[1], out);
            }
            "aniso2" => {
                assert_eq!(v.len(), 2);
                write_usize(out, 2);
                self.enc_rpp_n2_cell(&v[1], out);
            }
            _ => panic!("unknown RppN2WfCell ctor: {}", head),
        }
    }

    fn enc_rpp_n2_wf_pair(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let (a, b) = self.expect_pair(e);
        let la = self.expect_list(a);
        write_usize(out, la.len());
        for c in la {
            self.enc_rpp_n2_wf_cell(c, out);
        }
        let lb = self.expect_list(b);
        write_usize(out, lb.len());
        for c in lb {
            self.enc_rpp_n2_wf_cell(c, out);
        }
    }

    fn enc_rpp_n2_entry(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let v = match self.resolve(e) {
            Expr::App(v) => v,
            other => panic!("expected QuarticRppN2Entry app, got {:?}", other),
        };
        let head = match &v[0] {
            Expr::Dot(s) => s.as_str(),
            other => panic!("expected QuarticRppN2Entry dot, got {:?}", other),
        };
        match head {
            "ign" => {
                assert_eq!(v.len(), 2);
                write_usize(out, 0);
                self.enc_rpp_entry_ign(&v[1], out);
            }
            "aniso" => {
                assert_eq!(v.len(), 7);
                write_usize(out, 1);
                self.enc_nat(&v[1], out);
                self.enc_nat(&v[2], out);
                self.enc_rat(&v[3], out);
                let rows = self.expect_list(&v[4]);
                write_usize(out, rows.len());
                for r in rows {
                    self.enc_coloop_row(r, out);
                }
                match self.expect_option(&v[5]) {
                    None => write_usize(out, 0),
                    Some(p) => {
                        write_usize(out, 1);
                        let (a, b) = self.expect_pair(p);
                        let la = self.expect_list(a);
                        write_usize(out, la.len());
                        for c in la {
                            self.enc_rpp_n2_cell(c, out);
                        }
                        let lb = self.expect_list(b);
                        write_usize(out, lb.len());
                        for c in lb {
                            self.enc_rpp_n2_cell(c, out);
                        }
                    }
                }
                match self.expect_option(&v[6]) {
                    None => write_usize(out, 0),
                    Some(c) => {
                        write_usize(out, 1);
                        self.enc_rpp_n2_cell(c, out);
                    }
                }
            }
            "anisoFull" => {
                assert_eq!(v.len(), 10);
                write_usize(out, 2);
                self.enc_nat(&v[1], out);
                self.enc_nat(&v[2], out);
                self.enc_rat(&v[3], out);
                self.enc_rat(&v[4], out);
                self.enc_nat(&v[5], out);
                let s0r2 = self.expect_list(&v[6]);
                write_usize(out, s0r2.len());
                for r in s0r2 {
                    self.enc_rpp_n2_rank2(r, out);
                }
                let crows = self.expect_list(&v[7]);
                write_usize(out, crows.len());
                for row in crows {
                    let (cr, sk, r2) = self.expect_triple(row);
                    self.enc_coloop_row(cr, out);
                    self.enc_nat(sk, out);
                    let r2l = self.expect_list(r2);
                    write_usize(out, r2l.len());
                    for x in r2l {
                        self.enc_rpp_n2_rank2(x, out);
                    }
                }
                match self.expect_option(&v[8]) {
                    None => write_usize(out, 0),
                    Some(row) => {
                        write_usize(out, 1);
                        let (wp, sk, r2) = self.expect_triple(row);
                        self.enc_rpp_n2_wf_pair(wp, out);
                        self.enc_nat(sk, out);
                        let r2l = self.expect_list(r2);
                        write_usize(out, r2l.len());
                        for x in r2l {
                            self.enc_rpp_n2_rank2(x, out);
                        }
                    }
                }
                match self.expect_option(&v[9]) {
                    None => write_usize(out, 0),
                    Some(wp) => {
                        write_usize(out, 1);
                        self.enc_rpp_n2_wf_pair(wp, out);
                    }
                }
            }
            _ => panic!("unknown QuarticRppN2Entry ctor: {}", head),
        }
    }

    fn enc_cell_row_hkz3(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 9, "CellRowHkz3 len");
        self.enc_nat(&f[0], out);
        self.enc_nat(&f[1], out);
        self.enc_nat(&f[2], out);
        self.enc_rat(&f[3], out);
        let fs = self.expect_list(&f[4]);
        write_usize(out, fs.len());
        for x in fs {
            self.enc_rat(x, out);
        }
        let fs_nat = self.expect_list(&f[5]);
        write_usize(out, fs_nat.len());
        for x in fs_nat {
            self.enc_nat(x, out);
        }
        let ps_nat = self.expect_list(&f[6]);
        write_usize(out, ps_nat.len());
        for x in ps_nat {
            self.enc_nat(x, out);
        }
        self.enc_rat(&f[7], out);
        self.enc_rat_log_cert(&f[8], out);
    }

    fn enc_stage_row(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 2, "QuarticStageRow len");
        self.enc_rat(&f[0], out);
        self.enc_cell_row_hkz3(&f[1], out);
    }

    fn enc_rho_t3w_pdd_row(&self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 5, "Stage2RhoT3wPddRow len");
        for k in 0..5 {
            self.enc_nat(&f[k], out);
        }
    }

    fn enc_lagrange_dmax_row(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 5, "Stage2LagrangeDmaxRow len");
        self.enc_rat(&f[0], out);
        self.enc_bool(&f[1], out);
        let sps = self.expect_list(&f[2]);
        write_usize(out, sps.len());
        for sp in sps {
            let idx = self.intern_split(sp);
            write_usize(out, idx);
        }
        self.enc_rat(&f[3], out);
        self.enc_rat_log_cert(&f[4], out);
    }

    fn enc_lagrange_pdd_row(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 10, "Stage2LagrangePddRow len");
        for k in 0..5 {
            self.enc_nat(&f[k], out);
        }
        self.enc_rat(&f[5], out);
        self.enc_bool(&f[6], out);
        let sps = self.expect_list(&f[7]);
        write_usize(out, sps.len());
        for sp in sps {
            let idx = self.intern_split(sp);
            write_usize(out, idx);
        }
        self.enc_rat(&f[8], out);
        self.enc_rat_log_cert(&f[9], out);
    }

    fn enc_lagrange_pdd_bucket(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 12, "Stage2LagrangePddBucket len");
        self.enc_nat(&f[0], out);
        self.enc_nat(&f[1], out);
        self.enc_rat(&f[2], out);
        for k in 3..7 {
            self.enc_nat(&f[k], out);
        }
        self.enc_rat(&f[7], out);
        self.enc_bool(&f[8], out);
        let sps = self.expect_list(&f[9]);
        write_usize(out, sps.len());
        for sp in sps {
            let idx = self.intern_split(sp);
            write_usize(out, idx);
        }
        self.enc_rat(&f[10], out);
        self.enc_rat_log_cert(&f[11], out);
    }

    fn enc_lagrange_pdd_ladder_row(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 3, "Stage2LagrangePddLadderRow len");
        self.enc_nat(&f[0], out);
        match self.expect_option(&f[1]) {
            None => write_usize(out, 0),
            Some(q) => {
                write_usize(out, 1);
                let (a, b, c, d) = self.expect_quad(q);
                self.enc_nat(a, out);
                self.enc_nat(b, out);
                self.enc_nat(c, out);
                self.enc_nat(d, out);
            }
        }
        let bks = self.expect_list(&f[2]);
        write_usize(out, bks.len());
        for bk in bks {
            self.enc_lagrange_pdd_bucket(bk, out);
        }
    }

    fn enc_tail_le_cert(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 10, "Stage2LagrangeTailLeCert len");
        self.enc_nat(&f[0], out);
        self.enc_rat(&f[1], out);
        let i_min_c = self.intern_lmin(&f[2]);
        let i_mout_c = self.intern_lmout(&f[3]);
        let i_min_t = self.intern_lmin(&f[4]);
        let i_mout_t = self.intern_lmout(&f[5]);
        let i_min_e = self.intern_lmin(&f[6]);
        let i_mout_e = self.intern_lmout(&f[7]);
        write_usize(out, i_min_c);
        write_usize(out, i_mout_c);
        write_usize(out, i_min_t);
        write_usize(out, i_mout_t);
        write_usize(out, i_min_e);
        write_usize(out, i_mout_e);
        self.enc_exp_endpoint(&f[8], out);
        self.enc_bool(&f[9], out);
    }

    fn enc_tail_le_dmax_row(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 4, "Stage2LagrangeTailLeDmaxRow len");
        self.enc_rat(&f[0], out);
        self.enc_rat(&f[1], out);
        self.enc_tail_le_cert(&f[2], out);
        self.enc_rat_log_cert(&f[3], out);
    }

    fn enc_tail_le_pdd_row(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 9, "Stage2LagrangeTailLePddRow len");
        for k in 0..5 {
            self.enc_nat(&f[k], out);
        }
        self.enc_rat(&f[5], out);
        self.enc_rat(&f[6], out);
        self.enc_tail_le_cert(&f[7], out);
        self.enc_rat_log_cert(&f[8], out);
    }

    fn enc_witness_ign(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        match self.resolve(e) {
            Expr::Dot(s) if s == "coloopComplement" => write_usize(out, 7),
            Expr::App(v) => {
                let head = match &v[0] {
                    Expr::Dot(s) => s.as_str(),
                    other => panic!("expected QuarticStage2WitnessIgnition dot, got {:?}", other),
                };
                match head {
                    "dmax" => {
                        assert_eq!(v.len(), 3);
                        write_usize(out, 0);
                        self.enc_nat(&v[1], out);
                        self.enc_lagrange_dmax_row(&v[2], out);
                    }
                    "pdd" => {
                        assert_eq!(v.len(), 3);
                        write_usize(out, 1);
                        self.enc_nat(&v[1], out);
                        self.enc_lagrange_pdd_row(&v[2], out);
                    }
                    "rhoT3wDmax" => {
                        assert_eq!(v.len(), 2);
                        write_usize(out, 2);
                        self.enc_nat(&v[1], out);
                    }
                    "rhoT3wPdd" => {
                        assert_eq!(v.len(), 3);
                        write_usize(out, 3);
                        self.enc_nat(&v[1], out);
                        self.enc_rho_t3w_pdd_row(&v[2], out);
                    }
                    "pddLadder" => {
                        assert_eq!(v.len(), 3);
                        write_usize(out, 4);
                        self.enc_nat(&v[1], out);
                        self.enc_lagrange_pdd_ladder_row(&v[2], out);
                    }
                    "wComplDmax" => {
                        assert_eq!(v.len(), 2);
                        write_usize(out, 5);
                        self.enc_nat(&v[1], out);
                    }
                    "wComplPdd" => {
                        assert_eq!(v.len(), 3);
                        write_usize(out, 6);
                        self.enc_nat(&v[1], out);
                        self.enc_rho_t3w_pdd_row(&v[2], out);
                    }
                    _ => panic!("unknown QuarticStage2WitnessIgnition ctor: {}", head),
                }
            }
            other => panic!("expected QuarticStage2WitnessIgnition, got {:?}", other),
        }
    }

    fn enc_witness_boost(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let v = match self.resolve(e) {
            Expr::App(v) => v,
            other => panic!("expected QuarticStage2WitnessBoost app, got {:?}", other),
        };
        let head = match &v[0] {
            Expr::Dot(s) => s.as_str(),
            other => panic!("expected QuarticStage2WitnessBoost dot, got {:?}", other),
        };
        match head {
            "ign" => {
                assert_eq!(v.len(), 2);
                write_usize(out, 0);
                self.enc_witness_ign(&v[1], out);
            }
            "t3wBoost" => {
                assert_eq!(v.len(), 2);
                write_usize(out, 1);
                let cuts = self.expect_list(&v[1]);
                write_usize(out, cuts.len());
                for c in cuts {
                    self.enc_rat(c, out);
                }
            }
            "rhoT3wBoostDmax" => {
                assert_eq!(v.len(), 3);
                write_usize(out, 2);
                self.enc_nat(&v[1], out);
                let cuts = self.expect_list(&v[2]);
                write_usize(out, cuts.len());
                for c in cuts {
                    self.enc_rat(c, out);
                }
            }
            "rhoT3wBoostPdd" => {
                assert_eq!(v.len(), 4);
                write_usize(out, 3);
                self.enc_nat(&v[1], out);
                let cuts = self.expect_list(&v[2]);
                write_usize(out, cuts.len());
                for c in cuts {
                    self.enc_rat(c, out);
                }
                self.enc_rho_t3w_pdd_row(&v[3], out);
            }
            _ => panic!("unknown QuarticStage2WitnessBoost ctor: {}", head),
        }
    }

    fn enc_advance_boost(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 3, "QuarticLevelAdvanceBoost len");
        self.enc_nat(&f[0], out);
        self.enc_nat(&f[1], out);
        let certs = self.expect_list(&f[2]);
        write_usize(out, certs.len());
        for c in certs {
            let (k, w) = self.expect_pair(c);
            self.enc_nat(k, out);
            self.enc_witness_boost(w, out);
        }
    }

    fn enc_step_boost(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 2, "QuarticStageStepBoost len");
        self.enc_stage_row(&f[0], out);
        let advs = self.expect_list(&f[1]);
        write_usize(out, advs.len());
        for a in advs {
            self.enc_advance_boost(a, out);
        }
    }

    fn enc_ladder_round_boost(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 2, "QuarticLadderRoundBoost len");
        self.enc_rat(&f[0], out);
        let steps = self.expect_list(&f[1]);
        write_usize(out, steps.len());
        for st in steps {
            self.enc_step_boost(st, out);
        }
    }

    fn enc_cell_chain_boost(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 9, "QuarticCellChainBoostCert len");
        self.enc_pool_mode(&f[0], out);
        self.enc_nat(&f[1], out);
        self.enc_nat(&f[2], out);
        self.enc_nat(&f[3], out);
        self.enc_nat(&f[4], out);
        self.enc_nat(&f[5], out);
        self.enc_stage_row(&f[6], out);
        let rds = self.expect_list(&f[7]);
        write_usize(out, rds.len());
        for rd in rds {
            self.enc_ladder_round_boost(rd, out);
        }
        let steps = self.expect_list(&f[8]);
        write_usize(out, steps.len());
        for st in steps {
            self.enc_step_boost(st, out);
        }
    }

    fn enc_interval_boost(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 6, "WIntervalChainBoost len");
        self.enc_rat(&f[0], out);
        self.enc_rat(&f[1], out);
        let hws = self.expect_list(&f[2]);
        write_usize(out, hws.len());
        for hw in hws {
            self.enc_hw_entry(hw, out);
        }
        let rpps = self.expect_list(&f[3]);
        write_usize(out, rpps.len());
        for rpp in rpps {
            self.enc_rpp_entry_ign(rpp, out);
        }
        let cells = self.expect_list(&f[4]);
        write_usize(out, cells.len());
        for c in cells {
            self.enc_cell_chain_boost(c, out);
        }
        self.enc_cell_chain_boost(&f[5], out);
    }

    fn enc_region_boost(&mut self, e: &'a Expr, out: &mut Vec<u8>, bounds: &mut Vec<(String, String)>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 3, "WRegionBoost len");
        let lo = self.format_rat_lean(&f[0]);
        let hi = self.format_rat_lean(&f[1]);
        bounds.push((lo, hi));
        self.enc_rat(&f[0], out);
        self.enc_rat(&f[1], out);
        let ivs = self.expect_list(&f[2]);
        write_usize(out, ivs.len());
        for iv in ivs {
            self.enc_interval_boost(iv, out);
        }
    }

    fn enc_witness_n2(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let v = match self.resolve(e) {
            Expr::App(v) => v,
            other => panic!("expected QuarticStage2WitnessN2 app, got {:?}", other),
        };
        let head = match &v[0] {
            Expr::Dot(s) => s.as_str(),
            other => panic!("expected QuarticStage2WitnessN2 dot, got {:?}", other),
        };
        match head {
            "ign" => {
                assert_eq!(v.len(), 2);
                write_usize(out, 0);
                self.enc_witness_ign(&v[1], out);
            }
            "tailGeDmax" => {
                assert_eq!(v.len(), 4);
                write_usize(out, 1);
                self.enc_nat(&v[1], out);
                self.enc_nat(&v[2], out);
                self.enc_rat(&v[3], out);
            }
            "tailGePdd" => {
                assert_eq!(v.len(), 5);
                write_usize(out, 2);
                self.enc_nat(&v[1], out);
                self.enc_nat(&v[2], out);
                self.enc_rat(&v[3], out);
                self.enc_rho_t3w_pdd_row(&v[4], out);
            }
            "tailLeLagrangeDmax" => {
                assert_eq!(v.len(), 3);
                write_usize(out, 3);
                self.enc_nat(&v[1], out);
                self.enc_tail_le_dmax_row(&v[2], out);
            }
            "tailLeLagrangePdd" => {
                assert_eq!(v.len(), 3);
                write_usize(out, 4);
                self.enc_nat(&v[1], out);
                self.enc_tail_le_pdd_row(&v[2], out);
            }
            _ => panic!("unknown QuarticStage2WitnessN2 ctor: {}", head),
        }
    }

    fn enc_advance_n2(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 3, "QuarticLevelAdvanceN2 len");
        self.enc_nat(&f[0], out);
        self.enc_nat(&f[1], out);
        let certs = self.expect_list(&f[2]);
        write_usize(out, certs.len());
        for c in certs {
            let (k, w) = self.expect_pair(c);
            self.enc_nat(k, out);
            self.enc_witness_n2(w, out);
        }
    }

    fn enc_step_n2(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 2, "QuarticStageStepN2 len");
        self.enc_stage_row(&f[0], out);
        let advs = self.expect_list(&f[1]);
        write_usize(out, advs.len());
        for a in advs {
            self.enc_advance_n2(a, out);
        }
    }

    fn enc_ladder_round_n2(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 2, "QuarticLadderRoundN2 len");
        self.enc_rat(&f[0], out);
        let steps = self.expect_list(&f[1]);
        write_usize(out, steps.len());
        for st in steps {
            self.enc_step_n2(st, out);
        }
    }

    fn enc_cell_chain_n2(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 9, "QuarticCellChainN2Cert len");
        self.enc_pool_mode(&f[0], out);
        self.enc_nat(&f[1], out);
        self.enc_nat(&f[2], out);
        self.enc_nat(&f[3], out);
        self.enc_nat(&f[4], out);
        self.enc_nat(&f[5], out);
        self.enc_stage_row(&f[6], out);
        let rds = self.expect_list(&f[7]);
        write_usize(out, rds.len());
        for rd in rds {
            self.enc_ladder_round_n2(rd, out);
        }
        let steps = self.expect_list(&f[8]);
        write_usize(out, steps.len());
        for st in steps {
            self.enc_step_n2(st, out);
        }
    }

    fn enc_interval_n2(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 6, "WIntervalChainN2 len");
        self.enc_rat(&f[0], out);
        self.enc_rat(&f[1], out);
        let hws = self.expect_list(&f[2]);
        write_usize(out, hws.len());
        for hw in hws {
            self.enc_hw_entry(hw, out);
        }
        let rpps = self.expect_list(&f[3]);
        write_usize(out, rpps.len());
        for rpp in rpps {
            self.enc_rpp_n2_entry(rpp, out);
        }
        let cells = self.expect_list(&f[4]);
        write_usize(out, cells.len());
        for c in cells {
            self.enc_cell_chain_n2(c, out);
        }
        self.enc_cell_chain_n2(&f[5], out);
    }

    fn enc_tail_layer_n2(&mut self, e: &'a Expr, out: &mut Vec<u8>) {
        let f = self.expect_angle(e);
        assert_eq!(f.len(), 4, "WTailLayerN2 len");
        self.enc_nat(&f[0], out);
        self.enc_rat(&f[1], out);
        self.enc_bool(&f[2], out);
        let ivs = self.expect_list(&f[3]);
        write_usize(out, ivs.len());
        for iv in ivs {
            self.enc_interval_n2(iv, out);
        }
    }

    fn enc_region_n2(&mut self, e: &'a Expr, out: &mut Vec<u8>, bounds: &mut Vec<(String, String)>) {
        match self.resolve(e) {
            Expr::App(v) if v.len() == 4 => {
                if let Expr::Ident(s) = &v[0] {
                    if s == "WRegionN2.uncut" {
                        let lo = self.format_rat_lean(&v[1]);
                        let hi = self.format_rat_lean(&v[2]);
                        bounds.push((lo, hi));
                        self.enc_rat(&v[1], out);
                        self.enc_rat(&v[2], out);
                        write_usize(out, 1); // 1 layer
                        write_usize(out, 0); // s_cut = 0
                        write_rat_parts(out, false, "0", "1"); // w_cut = 0
                        write_bool(out, false); // closeTailLe = false
                        let ivs = self.expect_list(&v[3]);
                        write_usize(out, ivs.len());
                        for iv in ivs {
                            self.enc_interval_n2(iv, out);
                        }
                        return;
                    }
                }
                panic!("unexpected App in WRegionN2: {:?}", e);
            }
            _ => {
                let f = self.expect_angle(e);
                assert_eq!(f.len(), 3, "WRegionN2 len");
                let lo = self.format_rat_lean(&f[0]);
                let hi = self.format_rat_lean(&f[1]);
                bounds.push((lo, hi));
                self.enc_rat(&f[0], out);
                self.enc_rat(&f[1], out);
                let lays = self.expect_list(&f[2]);
                write_usize(out, lays.len());
                for lay in lays {
                    self.enc_tail_layer_n2(lay, out);
                }
            }
        }
    }

    fn format_rat_lean(&self, e: &'a Expr) -> String {
        let (neg, n, d) = self.extract_rat(e);
        let sign = if neg && n.trim_start_matches('0') != "" { "-" } else { "" };
        if d == "1" {
            format!("{}{}", sign, n)
        } else {
            format!("({}{} / {})", sign, n, d)
        }
    }
}

// ---------------------------------------------------------------------------
// Shard loader & round metadata parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct RoundMeta {
    idx: usize,
    is_n2: bool,
    r_hi: usize,
    b_prior: String,
    b_scen: String,
    b_round: String,
    shards: Vec<usize>,
}

fn parse_rounds_from_agg(k: usize, agg_path: &str) -> (Vec<RoundMeta>, String) {
    let n = k - 1;
    let txt = fs::read_to_string(agg_path).expect("read aggregator");
    let mut rounds: Vec<RoundMeta> = Vec::new();
    let mut priors: HashMap<usize, String> = HashMap::new();
    let mut b_ign_line = String::new();

    let def_pfx = format!("def round_n2_{}_", n);
    let thm_pfx = format!("theorem round_n2_{}_", n);
    let pdd_tok = format!("pddCtx_n2_{} ", n);
    let rd_tok = format!(" round_n2_{}_", n);
    let bign_pfx = format!("def B_ign_n2_{} ", n);

    for line in txt.lines() {
        let l = line.trim();
        if l.starts_with(&bign_pfx) {
            b_ign_line = l.to_string();
        } else if l.starts_with(&def_pfx) {
            let is_n2 = l.contains(": N2ShardedRound :=");
            let after_def = l.strip_prefix(&def_pfx).unwrap();
            let idx_str = after_def.split_whitespace().next().unwrap();
            let idx: usize = idx_str.parse().unwrap();
            let rhs = l.split(":=").nth(1).unwrap().trim();
            let e = parse_lean_expr(rhs);
            let f = match &e {
                Expr::Angle(v) => v,
                _ => panic!("expected round Angle"),
            };
            let r_hi: usize = match &f[0] {
                Expr::Nat(s) => s.parse().unwrap(),
                _ => panic!("expected r_hi"),
            };
            let empty_defs = HashMap::new();
            let enc = Encoder { defs: &empty_defs, tbl: ShardTables::default() };
            let b_scen = enc.format_rat_lean(&f[1]);
            let b_round = enc.format_rat_lean(&f[2]);
            let mut shards = Vec::new();
            if let Expr::List(sh_list) = &f[3] {
                for item in sh_list {
                    if let Expr::Ident(nm) = item {
                        let s_str = nm.rsplit("_s").next().unwrap();
                        shards.push(s_str.parse::<usize>().unwrap());
                    }
                }
            }
            rounds.push(RoundMeta {
                idx,
                is_n2,
                r_hi,
                b_prior: String::new(),
                b_scen,
                b_round,
                shards,
            });
        } else if l.starts_with(&thm_pfx) && l.contains("_valid :") {
            let after = l.strip_prefix(&thm_pfx).unwrap();
            let idx_str = after.split("_valid").next().unwrap();
            let idx: usize = idx_str.parse().unwrap();
            let p1 = l.split(&pdd_tok).nth(1).unwrap();
            let p2 = p1.split(&rd_tok).next().unwrap().trim();
            priors.insert(idx, p2.to_string());
        }
    }
    assert!(!b_ign_line.is_empty(), "missing B_ign_n2_{}", n);
    for rd in &mut rounds {
        rd.b_prior = priors.get(&rd.idx).expect("missing bPrior").clone();
    }
    rounds.sort_by_key(|r| r.idx);
    (rounds, b_ign_line)
}

fn load_defs_from_file(path: &Path, defs: &mut HashMap<String, Expr>) {
    let txt = fs::read_to_string(path).unwrap_or_else(|e| panic!("read {:?}: {}", path, e));
    for line in txt.lines() {
        let l = line.trim();
        if !l.starts_with("def ") {
            continue;
        }
        let rest = &l[4..];
        let name = rest.split_whitespace().next().unwrap().to_string();
        if let Some(pos) = l.find(":=") {
            let rhs = l[pos + 2..].trim();
            let expr = parse_lean_expr(rhs);
            defs.insert(name, expr);
        }
    }
}

struct PackedShard {
    shard_idx: usize,
    bytes: Vec<u8>,
    bounds: Vec<(String, String)>,
    raw_bytes: usize,
}

fn pack_one_shard(k: usize, round_idx: usize, is_n2: bool, shard_idx: usize) -> PackedShard {
    let ss = format!("{:02}", shard_idx);
    let prefix = format!("LonelyRunner/Sieve/StagedCellsN2Delta{}_Shard{}", k, ss);
    let mut defs: HashMap<String, Expr> = HashMap::new();
    let mut raw_bytes = 0usize;

    let head_path = format!("{}_Head.lean", prefix);
    if Path::new(&head_path).exists() {
        raw_bytes += fs::metadata(&head_path).unwrap().len() as usize;
        load_defs_from_file(Path::new(&head_path), &mut defs);
    }
    let mut c_idx = 0usize;
    loop {
        let c_path = format!("{}_C{:02}.lean", prefix, c_idx);
        if !Path::new(&c_path).exists() {
            break;
        }
        raw_bytes += fs::metadata(&c_path).unwrap().len() as usize;
        load_defs_from_file(Path::new(&c_path), &mut defs);
        c_idx += 1;
    }
    let main_path = format!("{}.lean", prefix);
    raw_bytes += fs::metadata(&main_path).unwrap().len() as usize;
    load_defs_from_file(Path::new(&main_path), &mut defs);

    let shard_name = format!("shard_r{}_s{}", round_idx, ss);
    let shard_expr = defs
        .get(&shard_name)
        .unwrap_or_else(|| panic!("missing def {} in k={}", shard_name, k));

    let mut enc = Encoder { defs: &defs, tbl: ShardTables::default() };
    let mut body = Vec::with_capacity(65536);
    let mut bounds: Vec<(String, String)> = Vec::new();

    let shard_fields = enc.expect_angle(shard_expr);
    assert_eq!(shard_fields.len(), 1, "Shard must have 1 field (regions)");
    let regions = enc.expect_list(&shard_fields[0]);
    write_usize(&mut body, regions.len());
    for reg in regions {
        if is_n2 {
            enc.enc_region_n2(reg, &mut body, &mut bounds);
        } else {
            enc.enc_region_boost(reg, &mut body, &mut bounds);
        }
    }

    let mut out = Vec::with_capacity(body.len() + 16384);
    enc.tbl.write_tables(&mut out);
    out.extend_from_slice(&body);

    PackedShard { shard_idx, bytes: out, bounds, raw_bytes }
}

fn format_bounds_lean(bounds: &[(String, String)]) -> String {
    let items: Vec<String> = bounds.iter().map(|(a, b)| format!("({}, {})", a, b)).collect();
    format!("[{}]", items.join(", "))
}

fn build_chunk_blob(shards: &[&PackedShard]) -> (Vec<u8>, Vec<(String, String)>, usize) {
    let mut blob = Vec::new();
    write_usize(&mut blob, shards.len());
    let mut bounds = Vec::new();
    let mut raw_total = 0usize;
    for sh in shards {
        blob.extend_from_slice(&sh.bytes);
        bounds.extend_from_slice(&sh.bounds);
        raw_total += sh.raw_bytes;
    }
    (blob, bounds, raw_total)
}

// ---------------------------------------------------------------------------
// Byte-balanced chunk planning & canonical emitter for any k in 18..=21
// ---------------------------------------------------------------------------

struct ChunkSpec {
    name: String,
    round_idx: usize,
    is_n2: bool,
    shards: Vec<usize>,
}

fn plan_balanced_chunks(
    rounds: &[RoundMeta],
    by_shard: &HashMap<usize, &PackedShard>,
    target_raw_bytes: usize,
) -> Vec<ChunkSpec> {
    let letters = [
        'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n', 'o', 'p', 'q', 'r',
        's', 't', 'u', 'v', 'w', 'x', 'y', 'z',
    ];
    let mut chunks = Vec::new();
    for rd in rounds {
        let pfx = if rd.is_n2 { "N" } else { "B" };
        let total_rd: usize = rd.shards.iter().map(|s| by_shard[s].raw_bytes).sum();
        if total_rd <= target_raw_bytes || rd.shards.len() <= 1 {
            chunks.push(ChunkSpec {
                name: format!("{}{:02}", pfx, rd.idx),
                round_idx: rd.idx,
                is_n2: rd.is_n2,
                shards: rd.shards.clone(),
            });
        } else {
            let mut groups: Vec<Vec<usize>> = Vec::new();
            let mut cur: Vec<usize> = Vec::new();
            let mut cur_bytes = 0usize;
            for &s in &rd.shards {
                let sb = by_shard[&s].raw_bytes;
                if !cur.is_empty() && cur_bytes + sb > target_raw_bytes {
                    groups.push(cur);
                    cur = Vec::new();
                    cur_bytes = 0;
                }
                cur.push(s);
                cur_bytes += sb;
            }
            if !cur.is_empty() {
                groups.push(cur);
            }
            for (gi, grp) in groups.into_iter().enumerate() {
                chunks.push(ChunkSpec {
                    name: format!("{}{:02}{}", pfx, rd.idx, letters[gi]),
                    round_idx: rd.idx,
                    is_n2: rd.is_n2,
                    shards: grp,
                });
            }
        }
    }
    chunks
}

fn run_pack_k(k: usize) {
    let n = k - 1;
    let t0 = Instant::now();
    let agg_path = format!("LonelyRunner/Sieve/StagedCellsN2Delta{}.lean", k);
    let (rounds, b_ign_line) = parse_rounds_from_agg(k, &agg_path);
    let orig_agg = fs::read_to_string(&agg_path).expect("read original agg");

    let cert_dir = format!("LonelyRunner/Sieve/CertData{}", k);
    if Path::new(&cert_dir).exists() {
        for entry in fs::read_dir(&cert_dir).unwrap() {
            let p = entry.unwrap().path();
            if p.extension().and_then(|e| e.to_str()) == Some("cert") {
                fs::remove_file(p).unwrap();
            }
        }
    } else {
        fs::create_dir_all(&cert_dir).unwrap();
    }

    // Collect all (round_idx, is_n2, shard_idx) jobs
    let mut jobs: Vec<(usize, bool, usize)> = Vec::new();
    for rd in &rounds {
        for &s in &rd.shards {
            jobs.push((rd.idx, rd.is_n2, s));
        }
    }

    // Parallel pack across 8 threads
    let n_threads = 8usize;
    let chunk_size = (jobs.len() + n_threads - 1) / n_threads;
    let mut all_packed: Vec<PackedShard> = Vec::with_capacity(jobs.len());
    thread::scope(|sc| {
        let mut handles = Vec::new();
        for part in jobs.chunks(chunk_size) {
            handles.push(sc.spawn(move || {
                part.iter()
                    .map(|&(r, is_n2, s)| pack_one_shard(k, r, is_n2, s))
                    .collect::<Vec<_>>()
            }));
        }
        for h in handles {
            all_packed.extend(h.join().unwrap());
        }
    });

    let by_shard: HashMap<usize, &PackedShard> =
        all_packed.iter().map(|p| (p.shard_idx, p)).collect();

    // Target ~55 MB raw Lean (~12-14 MB .cert blob) per chunk
    let chunks = plan_balanced_chunks(&rounds, &by_shard, 55_000_000);
    let mut total_raw = 0usize;
    let mut total_cert = 0usize;
    let mut chunks_by_round: HashMap<usize, Vec<String>> = HashMap::new();

    for ch in &chunks {
        let rd = &rounds[ch.round_idx];
        let sh_refs: Vec<&PackedShard> = ch.shards.iter().map(|s| by_shard[s]).collect();
        let (blob, bounds, raw_sz) = build_chunk_blob(&sh_refs);
        total_raw += raw_sz;
        total_cert += blob.len();

        let cert_rel = format!("CertData{}/{}.cert", k, ch.name);
        let cert_path = format!("LonelyRunner/Sieve/{}", cert_rel);
        fs::write(&cert_path, &blob).unwrap();

        let h = fnv1a_64(&blob);
        let (shard_ty, sound_fn) = if ch.is_n2 {
            ("N2Shard", "checkDecodedN2Shards_sound")
        } else {
            ("BoostedShard", "checkDecodedBoostedShards_sound")
        };

        let lean = format!(
            r#"import LonelyRunner.Sieve.StagedCellsN2Delta{k}_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: {name}={h:016x}

namespace LonelyRunner.StagedCellsN2Delta{k}

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_{name} : String := include_str "{cert_rel}"
def bounds_{name} : List (ℚ × ℚ) := {bounds}

theorem chunk_{name}_valid :
    ∃ shards : List {shard_ty},
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_{name} ∧
      ∀ sh ∈ shards, sh.check {n} {r_hi} capN2_{n} {b_prior} {b_scen} {b_round} pddCtx_n2_{n} = true :=
  {sound_fn} (blob := blob_{name}) (by native_decide)

end LonelyRunner.StagedCellsN2Delta{k}
"#,
            k = k,
            n = n,
            name = ch.name,
            h = h,
            cert_rel = cert_rel,
            bounds = format_bounds_lean(&bounds),
            shard_ty = shard_ty,
            sound_fn = sound_fn,
            r_hi = rd.r_hi,
            b_prior = rd.b_prior,
            b_scen = rd.b_scen,
            b_round = rd.b_round,
        );
        let lean_path = format!("LonelyRunner/Sieve/StagedCellsN2Delta{}_{}.lean", k, ch.name);
        fs::write(&lean_path, lean).unwrap();
        chunks_by_round.entry(ch.round_idx).or_default().push(ch.name.clone());
    }

    // Build canonical aggregator StagedCellsN2Delta{k}.lean
    let tail_marker = format!("private theorem nqFloor_n2_{}_le_prod", n);
    let tail_pos = orig_agg.find(&tail_marker).unwrap_or_else(|| panic!("find {}", tail_marker));
    let orig_tail = &orig_agg[tail_pos..];

    let mut agg = String::new();
    agg.push_str(&format!("import LonelyRunner.Sieve.StagedCellsN2Delta{}_Base\n", k));
    agg.push_str("import LonelyRunner.Sieve.QuarticCertCodec\n");
    for ch in &chunks {
        agg.push_str(&format!("import LonelyRunner.Sieve.StagedCellsN2Delta{}_{}\n", k, ch.name));
    }
    agg.push_str(&format!(
        r#"
namespace LonelyRunner.StagedCellsN2Delta{k}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

"#,
        k = k,
    ));

    let mut boost_idxs = Vec::new();
    let mut n2_idxs = Vec::new();

    for rd in &rounds {
        if rd.is_n2 {
            n2_idxs.push(rd.idx);
        } else {
            boost_idxs.push(rd.idx);
        }
        let cnames = &chunks_by_round[&rd.idx];
        let bounds_expr = cnames
            .iter()
            .map(|c| format!("bounds_{}", c))
            .collect::<Vec<_>>()
            .join(" ++ ");
        let (round_ty, valid_ty, append_fn, build_fn) = if rd.is_n2 {
            (
                "N2ShardedRound",
                "N2ShardedRoundValid",
                "exists_n2Shards_append",
                "exists_n2ShardedRound_of_shards",
            )
        } else {
            (
                "BoostedShardedRound",
                "BoostedShardedRoundValid",
                "exists_boostedShards_append",
                "exists_boostedShardedRound_of_shards",
            )
        };
        let mut proof_expr = format!("chunk_{}_valid", cnames[0]);
        for c in &cnames[1..] {
            proof_expr = format!("{} ({}) chunk_{}_valid", append_fn, proof_expr, c);
        }
        agg.push_str(&format!(
            "def bounds_r{idx} : List (ℚ × ℚ) := {bexpr}\n\
             theorem cover_r{idx}_ok : checkWCoverQuartic {n} bounds_r{idx} = true := by native_decide\n\
             theorem round_r{idx}_exists : ∃ rd : {rty}, rd.B_round = {br} ∧ {vty} {n} capN2_{n} pddCtx_n2_{n} {bp} rd :=\n  \
               {bfn} (by decide) (by decide) (by native_decide) cover_r{idx}_ok ({pexpr})\n\n",
            n = n,
            idx = rd.idx,
            bexpr = bounds_expr,
            rty = round_ty,
            br = rd.b_round,
            vty = valid_ty,
            bp = rd.b_prior,
            bfn = build_fn,
            pexpr = proof_expr,
        ));
    }

    agg.push_str(&format!("{}\n\n", b_ign_line));

    // Generate rounds_boost_{n}_exists
    agg.push_str(&format!(
        "theorem rounds_boost_{n}_exists :\n    ∃ rds : List BoostedShardedRound,\n      BoostedLadderValid {n} capN2_{n} pddCtx_n2_{n} B_ign_n2_{n} none rds := by\n",
        n = n
    ));
    for &i in &boost_idxs {
        agg.push_str(&format!("  rcases round_r{i}_exists with ⟨r{i}, hr{i}, hv{i}⟩\n", i = i));
    }
    let blist: String = boost_idxs.iter().map(|i| format!("r{}", i)).collect::<Vec<_>>().join(", ");
    agg.push_str(&format!("  refine ⟨[{}], hv{}, ?_⟩\n", blist, boost_idxs[0]));
    for w in boost_idxs.windows(2) {
        agg.push_str(&format!("  rw [hr{}]; refine ⟨hv{}, ?_⟩\n", w[0], w[1]));
    }
    agg.push_str(&format!("  rw [hr{}]; first | exact le_rfl | decide\n\n", boost_idxs.last().unwrap()));

    // Generate rounds_n2_{n}_exists
    agg.push_str(&format!(
        "theorem rounds_n2_{n}_exists :\n    ∃ rds : List N2ShardedRound,\n      N2ShardedLadderValid {n} capN2_{n} pddCtx_n2_{n} B_target_n2_{n} (some B_ign_n2_{n}) rds := by\n",
        n = n
    ));
    for &i in &n2_idxs {
        agg.push_str(&format!("  rcases round_r{i}_exists with ⟨r{i}, hr{i}, hv{i}⟩\n", i = i));
    }
    let nlist: String = n2_idxs.iter().map(|i| format!("r{}", i)).collect::<Vec<_>>().join(", ");
    agg.push_str(&format!("  refine ⟨[{}], hv{}, ?_⟩\n", nlist, n2_idxs[0]));
    for w in n2_idxs.windows(2) {
        agg.push_str(&format!("  rw [hr{}]; refine ⟨hv{}, ?_⟩\n", w[0], w[1]));
    }
    agg.push_str(&format!("  rw [hr{}]; first | exact le_rfl | decide\n\n", n2_idxs.last().unwrap()));

    let old1 = format!(
        "  lonelyRunnerPosInt_of_boost_then_n2_primeCert (by omega) hprev capN2_{n} (hasCapSound_capN2_{n} hgen)\n    rounds_boost_{n} rounds_n2_{n} B_ign_n2_{n} B_target_n2_{n} pc facs_n2_{n} hprime (hpcD ▸ facs_n2_{n}_ok) hB_cert\n    (boostedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) rounds_boost_{n}_valid)\n    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) rounds_n2_{n}_valid)\n    hD hq",
        n = n
    );
    let new1 = format!(
        "  by\n  rcases rounds_boost_{n}_exists with ⟨rb, hrb⟩\n  rcases rounds_n2_{n}_exists with ⟨rn, hrn⟩\n  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert (by omega) hprev capN2_{n} (hasCapSound_capN2_{n} hgen)\n    rb rn B_ign_n2_{n} B_target_n2_{n} pc facs_n2_{n} hprime (hpcD ▸ facs_n2_{n}_ok) hB_cert\n    (boostedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) hrb)\n    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) hrn)\n    hD hq",
        n = n
    );
    let old2 = format!(
        "  lonelyRunnerPosInt_of_boost_then_n2_primeCert_noImproper (by omega) hprev capN2_{n} (hasCapSound_capN2_{n} hgen)\n    rounds_boost_{n} rounds_n2_{n} B_ign_n2_{n} B_target_n2_{n} pc facs_n2_{n} hprime (hpcD ▸ facs_n2_{n}_ok) hB_cert\n    (boostedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) rounds_boost_{n}_valid)\n    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) rounds_n2_{n}_valid)\n    hD hnoImp",
        n = n
    );
    let new2 = format!(
        "  by\n  rcases rounds_boost_{n}_exists with ⟨rb, hrb⟩\n  rcases rounds_n2_{n}_exists with ⟨rn, hrn⟩\n  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert_noImproper (by omega) hprev capN2_{n} (hasCapSound_capN2_{n} hgen)\n    rb rn B_ign_n2_{n} B_target_n2_{n} pc facs_n2_{n} hprime (hpcD ▸ facs_n2_{n}_ok) hB_cert\n    (boostedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) hrb)\n    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) hrn)\n    hD hnoImp",
        n = n
    );

    let adapted_tail = orig_tail.replace(&old1, &new1).replace(&old2, &new2);
    assert!(
        adapted_tail.contains(&format!("rcases rounds_boost_{}_exists", n)),
        "failed to adapt aggregator tail for k={}",
        k
    );
    agg.push_str(&adapted_tail);
    fs::write(&agg_path, agg).unwrap();

    println!(
        "k={} packed in {:.2}s: {} shards -> {} chunks | {:.1} MB raw -> {:.1} MB .cert ({:.1}x smaller)",
        k,
        t0.elapsed().as_secs_f64(),
        all_packed.len(),
        chunks.len(),
        total_raw as f64 / 1e6,
        total_cert as f64 / 1e6,
        total_raw as f64 / total_cert as f64,
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("--all");
    if mode == "--all" {
        for k in [18usize, 19, 20, 21] {
            run_pack_k(k);
        }
    } else {
        let k: usize = mode.parse().expect("usage: pack_n2_certs [--all | 18 | 19 | 20 | 21]");
        run_pack_k(k);
    }
}
