//! Direct `QCert1` binary wire-format encoder (matching `QuarticCertCodec.lean` bit-for-bit)
//! and direct `.cert` + `.lean` emitter (zero intermediate Lean AST files!).

use crate::bigint::{BigRat, BigUint};
use crate::caps::{base_lcm_for_n, KConfig};
use crate::types::{
    BranchAClosure, CalcNegCert, CalcPosCert, CellRowHkz3, ColoopRow, ColoopWfCell, CoupledD1CellQ,
    CoupledJ2CellQ, CoupledJ3D2CellQ, ExpEndpointCert, LagrangeCert, PddLogCert, PoolMode,
    PrimeCert, QuarticCellChainBoostCert, QuarticCellChainN2Cert, QuarticCellChainN3Cert,
    QuarticHWCert, QuarticHWCertIgnition, QuarticHWEntryIgnition, QuarticLadderRoundBoost,
    QuarticLadderRoundN2, QuarticLadderRoundN3, QuarticLevelAdvanceBoost, QuarticLevelAdvanceN2,
    QuarticLevelAdvanceN3, QuarticRppEntryIgnition, QuarticRppN2Entry, QuarticRppN3DeepEntry,
    QuarticRppN3DeepHkz3Entry, QuarticRppN3DeepW3Entry,
    QuarticRppN3Entry, QuarticStage2WitnessBoost, QuarticStage2WitnessFused,
    QuarticStage2WitnessIgnition, QuarticStage2WitnessN2, QuarticStageRow, QuarticStageStepBoost,
    QuarticStageStepN2, QuarticStageStepN3, RatLogCert, RppN2CellQ, RppN2Rank2Entry, RppN2WfCell,
    RppN2WfPair, RppN3DeepColoopRow, RppN3DeepSjm2Row, RppN3DeepSjm3Row, RppN3Rank2CellDeep,
    RppN3Rank2EntryDeep, RppN3Rank3CellDeep, RppN3Rank3EntryDeep, RppN3Sjm3WfCell, RppN3WfCell,
    RppN3WfPair, SolvedRegion, Stage2BranchCoupledPddRow, Stage2BranchCoupledRow,
    Stage2LagrangeCoupledCert, Stage2LagrangeDmaxRow, Stage2LagrangePddBucket,
    Stage2LagrangePddLadderRow, Stage2LagrangePddRow, Stage2LagrangeSplitCert,
    Stage2LagrangeTailLeCert, Stage2LagrangeTailLeDmaxRow, Stage2LagrangeTailLePddRow,
    Stage2RhoT3wPddRow, WIntervalChainBoost, WIntervalChainN2, WIntervalChainN3,
    WIntervalChainN3Deep, WIntervalChainN3DeepHkz3, WIntervalChainN3DeepW3, WRegionBoost,
    WRegionN2, WRegionN3, WRegionN3Deep, WRegionN3DeepHkz3, WRegionN3DeepW3, WTailLayerN2,
    WTailLayerN3, WTailLayerN3Deep, WTailLayerN3DeepHkz3, WTailLayerN3DeepW3,
};
use std::collections::HashMap;
use std::fs;
use std::path::Path;

// ============================================================================
// 1. QCert1 Low-Level Primitives
// ============================================================================

#[inline]
fn write_u64(out: &mut Vec<u8>, mut v: u64) {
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

#[inline]
fn write_u128(out: &mut Vec<u8>, mut v: u128) {
    if v == 0 {
        out.push(b'0');
        out.push(b' ');
        return;
    }
    let mut buf = [0u8; 24];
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

#[inline]
fn write_usize(out: &mut Vec<u8>, v: usize) {
    write_u64(out, v as u64);
}

#[inline]
fn write_u32(out: &mut Vec<u8>, v: u32) {
    write_u64(out, v as u64);
}

#[inline]
fn write_biguint(out: &mut Vec<u8>, v: &BigUint) {
    v.encode_b64_into(out);
    out.push(b' ');
}

#[inline]
fn write_rat(out: &mut Vec<u8>, r: &BigRat) {
    r.encode_qcert_into(out);
}

#[inline]
fn write_bool(out: &mut Vec<u8>, b: bool) {
    out.push(if b { b'1' } else { b'0' });
    out.push(b' ');
}

pub fn fnv1a_64(data: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in data {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

// ============================================================================
// 2. Per-Shard Deduplication Tables & Typed Encoders
// ============================================================================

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

    fn intern_calc_pos(&mut self, c: &CalcPosCert) -> usize {
        let mut buf = Vec::with_capacity(64);
        write_rat(&mut buf, &c.lam_lo);
        write_rat(&mut buf, &c.lam_hi);
        write_u32(&mut buf, c.k_lam);
        write_bool(&mut buf, c.is_mono_dec);
        write_rat(&mut buf, &c.t_l);
        write_rat(&mut buf, &c.t_r);
        write_u32(&mut buf, c.k_b);
        Self::intern(&mut self.calc_pos, &mut self.calc_pos_map, buf)
    }

    fn intern_calc_neg(&mut self, c: &CalcNegCert) -> usize {
        let mut buf = Vec::with_capacity(80);
        write_rat(&mut buf, &c.mu_lo);
        write_rat(&mut buf, &c.mu_hi);
        write_u32(&mut buf, c.k_mu);
        write_rat(&mut buf, &c.tb_l);
        write_rat(&mut buf, &c.tb_r);
        write_u32(&mut buf, c.k_b);
        write_rat(&mut buf, &c.ti_l);
        write_rat(&mut buf, &c.ti_r);
        write_u32(&mut buf, c.k_i);
        Self::intern(&mut self.calc_neg, &mut self.calc_neg_map, buf)
    }

    fn intern_lmin(&mut self, c: &LagrangeCert) -> usize {
        let mut buf = Vec::with_capacity(48);
        write_rat(&mut buf, &c.mu);
        write_rat(&mut buf, &c.t_l);
        write_rat(&mut buf, &c.t_r);
        write_u32(&mut buf, c.k_exp);
        write_rat(&mut buf, &c.bound);
        Self::intern(&mut self.lmin, &mut self.lmin_map, buf)
    }

    fn intern_lmout(&mut self, c: &LagrangeCert) -> usize {
        let mut buf = Vec::with_capacity(48);
        write_rat(&mut buf, &c.mu);
        write_rat(&mut buf, &c.t_l);
        write_rat(&mut buf, &c.t_r);
        write_u32(&mut buf, c.k_exp);
        write_rat(&mut buf, &c.bound);
        Self::intern(&mut self.lmout, &mut self.lmout_map, buf)
    }

    fn intern_split(&mut self, s: &Stage2LagrangeSplitCert) -> usize {
        let i_min_c = self.intern_lmin(&s.min_c);
        let i_mout_c = self.intern_lmout(&s.mout_c);
        let i_min_e = self.intern_lmin(&s.min_e);
        let i_mout_e = self.intern_lmout(&s.mout_e);
        let mut buf = Vec::with_capacity(48);
        write_usize(&mut buf, i_min_c);
        write_usize(&mut buf, i_mout_c);
        enc_exp_endpoint(&s.end_c, &mut buf);
        write_usize(&mut buf, i_min_e);
        write_usize(&mut buf, i_mout_e);
        enc_exp_endpoint(&s.end_e, &mut buf);
        Self::intern(&mut self.splits, &mut self.splits_map, buf)
    }
}

fn enc_exp_endpoint(e: &ExpEndpointCert, out: &mut Vec<u8>) {
    write_u32(out, e.k_lo);
    write_u32(out, e.k_hi);
    write_rat(out, &e.bound);
}

fn enc_rat_log_cert(c: &RatLogCert, out: &mut Vec<u8>) {
    write_u32(out, c.m);
    write_u32(out, c.t);
    write_rat(out, &c.r_rem);
}

fn enc_pool_mode(m: PoolMode, out: &mut Vec<u8>) {
    match m {
        PoolMode::Vor2D => write_usize(out, 0),
        PoolMode::Hkz3 => write_usize(out, 1),
    }
}

fn enc_pdd_cert(p: PddLogCert, out: &mut Vec<u8>) {
    write_u32(out, p.m_c);
    write_u32(out, p.k_c);
    write_u64(out, p.c_c);
    write_u64(out, p.d_c);
}

fn enc_rho_t3w_pdd_row(r: &Stage2RhoT3wPddRow, out: &mut Vec<u8>) {
    write_u128(out, r.gp);
    enc_pdd_cert(r.pdd, out);
}

fn enc_hw_cert(tbl: &mut ShardTables, c: &QuarticHWCert, out: &mut Vec<u8>) {
    match c {
        QuarticHWCert::DirectPos {
            c_num, c_den, aux_num, aux_den, cb_num, cb_den, ci_num, ci_den, cert,
        } => {
            write_usize(out, 0);
            write_u64(out, *c_num);
            write_u64(out, *c_den);
            write_u64(out, *aux_num);
            write_u64(out, *aux_den);
            write_u64(out, *cb_num);
            write_u64(out, *cb_den);
            write_u64(out, *ci_num);
            write_u64(out, *ci_den);
            let idx = tbl.intern_calc_pos(cert);
            write_usize(out, idx);
        }
        QuarticHWCert::DirectNeg {
            d_num, d_den, aux_num, aux_den, cb_num, cb_den, ci_num, ci_den, cert,
        } => {
            write_usize(out, 1);
            write_u64(out, *d_num);
            write_u64(out, *d_den);
            write_u64(out, *aux_num);
            write_u64(out, *aux_den);
            write_u64(out, *cb_num);
            write_u64(out, *cb_den);
            write_u64(out, *ci_num);
            write_u64(out, *ci_den);
            let idx = tbl.intern_calc_neg(cert);
            write_usize(out, idx);
        }
        QuarticHWCert::SchurPos {
            t0_num, t0_den, s2_num, s2_den, c_num, c_den, aux_num, aux_den, cb_num, cb_den, ci_num, ci_den, cert,
        } => {
            write_usize(out, 2);
            write_u64(out, *t0_num);
            write_u64(out, *t0_den);
            write_u64(out, *s2_num);
            write_u64(out, *s2_den);
            write_u64(out, *c_num);
            write_u64(out, *c_den);
            write_u64(out, *aux_num);
            write_u64(out, *aux_den);
            write_u64(out, *cb_num);
            write_u64(out, *cb_den);
            write_u64(out, *ci_num);
            write_u64(out, *ci_den);
            let idx = tbl.intern_calc_pos(cert);
            write_usize(out, idx);
        }
        QuarticHWCert::SchurNeg {
            t0_num, t0_den, s2_num, s2_den, d_num, d_den, aux_num, aux_den, cb_num, cb_den, ci_num, ci_den, cert,
        } => {
            write_usize(out, 3);
            write_u64(out, *t0_num);
            write_u64(out, *t0_den);
            write_u64(out, *s2_num);
            write_u64(out, *s2_den);
            write_u64(out, *d_num);
            write_u64(out, *d_den);
            write_u64(out, *aux_num);
            write_u64(out, *aux_den);
            write_u64(out, *cb_num);
            write_u64(out, *cb_den);
            write_u64(out, *ci_num);
            write_u64(out, *ci_den);
            let idx = tbl.intern_calc_neg(cert);
            write_usize(out, idx);
        }
    }
}

fn enc_hw_cert_ign(tbl: &mut ShardTables, c: &QuarticHWCertIgnition, out: &mut Vec<u8>) {
    match c {
        QuarticHWCertIgnition::Std(inner) => {
            write_usize(out, 0);
            enc_hw_cert(tbl, inner, out);
        }
        QuarticHWCertIgnition::TailCutDirectW2 {
            s, k_exp1, k_exp2, w_cut, mu1, mu2, e_cap1, e_cap2,
            cert_in1, cert_out1, cert_in2, cert_out2,
        } => {
            write_usize(out, 1);
            write_usize(out, *s);
            write_u32(out, *k_exp1);
            write_u32(out, *k_exp2);
            write_rat(out, w_cut);
            write_rat(out, mu1);
            write_rat(out, mu2);
            write_rat(out, e_cap1);
            write_rat(out, e_cap2);
            let i1 = tbl.intern_lmin(cert_in1);
            let o1 = tbl.intern_lmout(cert_out1);
            let i2 = tbl.intern_lmin(cert_in2);
            let o2 = tbl.intern_lmout(cert_out2);
            write_usize(out, i1);
            write_usize(out, o1);
            write_usize(out, i2);
            write_usize(out, o2);
        }
    }
}

fn enc_hw_entry(tbl: &mut ShardTables, e: &QuarticHWEntryIgnition, out: &mut Vec<u8>) {
    write_usize(out, e.r);
    write_rat(out, &e.h_val);
    enc_hw_cert_ign(tbl, &e.cert, out);
}

fn enc_coloop_wf_cell(c: &ColoopWfCell, out: &mut Vec<u8>) {
    write_rat(out, &c.wf_lo);
    write_rat(out, &c.wf_hi);
    write_rat(out, &c.lam);
}

fn enc_coloop_row(r: &ColoopRow, out: &mut Vec<u8>) {
    write_usize(out, r.0.len());
    for c in &r.0 {
        enc_coloop_wf_cell(c, out);
    }
    write_usize(out, r.1.len());
    for c in &r.1 {
        enc_coloop_wf_cell(c, out);
    }
}

fn enc_rpp_entry_ign(e: &QuarticRppEntryIgnition, out: &mut Vec<u8>) {
    write_usize(out, 0); // .tang
    write_usize(out, e.j);
    write_usize(out, e.s_max);
    write_rat(out, &e.r_rad);
    write_usize(out, e.rows.len());
    for row in &e.rows {
        enc_coloop_row(row, out);
    }
}

fn enc_rpp_n2_cell(c: &RppN2CellQ, out: &mut Vec<u8>) {
    write_rat(out, &c.w_lo);
    write_rat(out, &c.w_hi);
    write_rat(out, &c.lam);
    write_rat(out, &c.alpha_sq);
    write_rat(out, &c.r1);
    write_rat(out, &c.r2);
}

fn enc_rpp_n2_rank2(e: &RppN2Rank2Entry, out: &mut Vec<u8>) {
    write_usize(out, e.k_g);
    write_usize(out, e.cells_a.len());
    for c in &e.cells_a {
        enc_rpp_n2_cell(c, out);
    }
    write_usize(out, e.cells_b.len());
    for c in &e.cells_b {
        enc_rpp_n2_cell(c, out);
    }
}

fn enc_rpp_n2_wf_cell(c: &RppN2WfCell, out: &mut Vec<u8>) {
    match c {
        RppN2WfCell::Iso { w_lo, w_hi, lam } => {
            write_usize(out, 0);
            write_rat(out, w_lo);
            write_rat(out, w_hi);
            write_rat(out, lam);
        }
        RppN2WfCell::Aniso1(cell) => {
            write_usize(out, 1);
            enc_rpp_n2_cell(cell, out);
        }
        RppN2WfCell::Aniso2(cell) => {
            write_usize(out, 2);
            enc_rpp_n2_cell(cell, out);
        }
    }
}

fn enc_rpp_n2_wf_pair(p: &RppN2WfPair, out: &mut Vec<u8>) {
    write_usize(out, p.0.len());
    for c in &p.0 {
        enc_rpp_n2_wf_cell(c, out);
    }
    write_usize(out, p.1.len());
    for c in &p.1 {
        enc_rpp_n2_wf_cell(c, out);
    }
}

fn enc_rpp_n2_entry(e: &QuarticRppN2Entry, out: &mut Vec<u8>) {
    match e {
        QuarticRppN2Entry::Ign(inner) => {
            write_usize(out, 0);
            enc_rpp_entry_ign(inner, out);
        }
        QuarticRppN2Entry::AnisoFull {
            j, s_max, r_rad, r_t3w_sq, s0_skip, s0_rank2, coloop_rows, sjm2_row, sjm1_row,
        } => {
            write_usize(out, 2);
            write_usize(out, *j);
            write_usize(out, *s_max);
            write_rat(out, r_rad);
            write_rat(out, r_t3w_sq);
            write_usize(out, *s0_skip);
            write_usize(out, s0_rank2.len());
            for r2 in s0_rank2 {
                enc_rpp_n2_rank2(r2, out);
            }
            write_usize(out, coloop_rows.len());
            for (cr, sk, r2l) in coloop_rows {
                enc_coloop_row(cr, out);
                write_usize(out, *sk);
                write_usize(out, r2l.len());
                for r2 in r2l {
                    enc_rpp_n2_rank2(r2, out);
                }
            }
            match sjm2_row {
                None => write_usize(out, 0),
                Some((wp, sk, r2l)) => {
                    write_usize(out, 1);
                    enc_rpp_n2_wf_pair(wp, out);
                    write_usize(out, *sk);
                    write_usize(out, r2l.len());
                    for r2 in r2l {
                        enc_rpp_n2_rank2(r2, out);
                    }
                }
            }
            match sjm1_row {
                None => write_usize(out, 0),
                Some(wp) => {
                    write_usize(out, 1);
                    enc_rpp_n2_wf_pair(wp, out);
                }
            }
        }
    }
}

fn enc_cell_row_hkz3(row: &CellRowHkz3, out: &mut Vec<u8>) {
    write_usize(out, row.r);
    write_usize(out, row.m);
    write_u128(out, row.d_cell);
    write_rat(out, &row.x);
    write_usize(out, row.fs.len());
    for f in &row.fs {
        write_rat(out, f);
    }
    write_usize(out, row.fs_nat.len());
    for &f in &row.fs_nat {
        write_u64(out, f);
    }
    write_usize(out, row.ps_nat.len());
    for p in &row.ps_nat {
        write_biguint(out, p);
    }
    write_rat(out, &row.b_prime);
    enc_rat_log_cert(&row.cert, out);
}

fn enc_stage_row(st: &QuarticStageRow, out: &mut Vec<u8>) {
    write_rat(out, &st.b_stage);
    enc_cell_row_hkz3(&st.row, out);
}

fn enc_lagrange_dmax_row(tbl: &mut ShardTables, row: &Stage2LagrangeDmaxRow, out: &mut Vec<u8>) {
    write_rat(out, &row.lag_bound);
    write_bool(out, row.is_sharp);
    write_usize(out, row.split_certs.len());
    for sp in &row.split_certs {
        let idx = tbl.intern_split(sp);
        write_usize(out, idx);
    }
    write_rat(out, &row.lam_hi);
    enc_rat_log_cert(&row.u_cert, out);
}

fn enc_lagrange_pdd_row(tbl: &mut ShardTables, row: &Stage2LagrangePddRow, out: &mut Vec<u8>) {
    write_u128(out, row.gp);
    enc_pdd_cert(row.pdd, out);
    write_rat(out, &row.lag_bound);
    write_bool(out, row.is_sharp);
    write_usize(out, row.split_certs.len());
    for sp in &row.split_certs {
        let idx = tbl.intern_split(sp);
        write_usize(out, idx);
    }
    write_rat(out, &row.lam_hi);
    enc_rat_log_cert(&row.u_cert, out);
}

fn enc_lagrange_pdd_bucket(tbl: &mut ShardTables, b: &Stage2LagrangePddBucket, out: &mut Vec<u8>) {
    write_u128(out, b.d_lo);
    write_u128(out, b.d_hi);
    write_rat(out, &b.b_lower);
    enc_pdd_cert(b.pdd, out);
    write_rat(out, &b.lag_bound);
    write_bool(out, b.is_sharp);
    write_usize(out, b.split_certs.len());
    for sp in &b.split_certs {
        let idx = tbl.intern_split(sp);
        write_usize(out, idx);
    }
    write_rat(out, &b.lam_hi);
    enc_rat_log_cert(&b.u_cert, out);
}

fn enc_lagrange_pdd_ladder_row(tbl: &mut ShardTables, r: &Stage2LagrangePddLadderRow, out: &mut Vec<u8>) {
    write_u128(out, r.g_top);
    match r.top_pdd {
        None => write_usize(out, 0),
        Some(p) => {
            write_usize(out, 1);
            enc_pdd_cert(p, out);
        }
    }
    write_usize(out, r.buckets.len());
    for b in &r.buckets {
        enc_lagrange_pdd_bucket(tbl, b, out);
    }
}

fn enc_tail_le_cert(tbl: &mut ShardTables, c: &Stage2LagrangeTailLeCert, out: &mut Vec<u8>) {
    write_usize(out, c.s_t);
    write_rat(out, &c.w_cut);
    let i_min_c = tbl.intern_lmin(&c.min_c);
    let i_mout_c = tbl.intern_lmout(&c.mout_c);
    let i_min_t = tbl.intern_lmin(&c.min_t);
    let i_mout_t = tbl.intern_lmout(&c.mout_t);
    let i_min_e = tbl.intern_lmin(&c.min_e);
    let i_mout_e = tbl.intern_lmout(&c.mout_e);
    write_usize(out, i_min_c);
    write_usize(out, i_mout_c);
    write_usize(out, i_min_t);
    write_usize(out, i_mout_t);
    write_usize(out, i_min_e);
    write_usize(out, i_mout_e);
    enc_exp_endpoint(&c.end_cert, out);
    write_bool(out, c.is_sharp);
}

fn enc_tail_le_dmax_row(tbl: &mut ShardTables, r: &Stage2LagrangeTailLeDmaxRow, out: &mut Vec<u8>) {
    write_rat(out, &r.lam_hi);
    write_rat(out, &r.lag_bound);
    enc_tail_le_cert(tbl, &r.cert, out);
    enc_rat_log_cert(&r.u_cert, out);
}

fn enc_tail_le_pdd_row(tbl: &mut ShardTables, r: &Stage2LagrangeTailLePddRow, out: &mut Vec<u8>) {
    write_u128(out, r.gp);
    enc_pdd_cert(r.pdd, out);
    write_rat(out, &r.lam_hi);
    write_rat(out, &r.lag_bound);
    enc_tail_le_cert(tbl, &r.cert, out);
    enc_rat_log_cert(&r.u_cert, out);
}

fn enc_witness_ign(tbl: &mut ShardTables, w: &QuarticStage2WitnessIgnition, out: &mut Vec<u8>) {
    match w {
        QuarticStage2WitnessIgnition::Dmax { m_grid, row } => {
            write_usize(out, 0);
            write_u64(out, *m_grid);
            enc_lagrange_dmax_row(tbl, row, out);
        }
        QuarticStage2WitnessIgnition::Pdd { m_grid, row } => {
            write_usize(out, 1);
            write_u64(out, *m_grid);
            enc_lagrange_pdd_row(tbl, row, out);
        }
        QuarticStage2WitnessIgnition::RhoT3wDmax { m_grid } => {
            write_usize(out, 2);
            write_u64(out, *m_grid);
        }
        QuarticStage2WitnessIgnition::RhoT3wPdd { m_grid, row } => {
            write_usize(out, 3);
            write_u64(out, *m_grid);
            enc_rho_t3w_pdd_row(row, out);
        }
        QuarticStage2WitnessIgnition::PddLadder { m_grid, row } => {
            write_usize(out, 4);
            write_u64(out, *m_grid);
            enc_lagrange_pdd_ladder_row(tbl, row, out);
        }
        QuarticStage2WitnessIgnition::WComplDmax { m_grid } => {
            write_usize(out, 5);
            write_u64(out, *m_grid);
        }
        QuarticStage2WitnessIgnition::WComplPdd { m_grid, row } => {
            write_usize(out, 6);
            write_u64(out, *m_grid);
            enc_rho_t3w_pdd_row(row, out);
        }
    }
}

fn enc_witness_boost(tbl: &mut ShardTables, w: &QuarticStage2WitnessBoost, out: &mut Vec<u8>) {
    match w {
        QuarticStage2WitnessBoost::Ign(inner) => {
            write_usize(out, 0);
            enc_witness_ign(tbl, inner, out);
        }
        QuarticStage2WitnessBoost::T3wBoost { cuts } => {
            write_usize(out, 1);
            write_usize(out, cuts.len());
            for c in cuts {
                write_rat(out, c);
            }
        }
        QuarticStage2WitnessBoost::RhoT3wBoostDmax { m_grid, cuts } => {
            write_usize(out, 2);
            write_u64(out, *m_grid);
            write_usize(out, cuts.len());
            for c in cuts {
                write_rat(out, c);
            }
        }
        QuarticStage2WitnessBoost::RhoT3wBoostPdd { m_grid, cuts, row } => {
            write_usize(out, 3);
            write_u64(out, *m_grid);
            write_usize(out, cuts.len());
            for c in cuts {
                write_rat(out, c);
            }
            enc_rho_t3w_pdd_row(row, out);
        }
    }
}

fn enc_advance_boost(tbl: &mut ShardTables, a: &QuarticLevelAdvanceBoost, out: &mut Vec<u8>) {
    write_usize(out, a.j_idx);
    write_usize(out, a.rpp_idx);
    write_usize(out, a.s2_certs.len());
    for (k, w) in &a.s2_certs {
        write_usize(out, *k);
        enc_witness_boost(tbl, w, out);
    }
}

fn enc_step_boost(tbl: &mut ShardTables, st: &QuarticStageStepBoost, out: &mut Vec<u8>) {
    enc_stage_row(&st.next, out);
    write_usize(out, st.advances.len());
    for a in &st.advances {
        enc_advance_boost(tbl, a, out);
    }
}

fn enc_ladder_round_boost(tbl: &mut ShardTables, rd: &QuarticLadderRoundBoost, out: &mut Vec<u8>) {
    write_rat(out, &rd.b_mid);
    write_usize(out, rd.steps.len());
    for st in &rd.steps {
        enc_step_boost(tbl, st, out);
    }
}

fn enc_cell_chain_boost(tbl: &mut ShardTables, c: &QuarticCellChainBoostCert, out: &mut Vec<u8>) {
    enc_pool_mode(c.mode, out);
    write_usize(out, c.r);
    write_usize(out, c.a);
    write_u128(out, c.d_cell);
    write_usize(out, c.s_max);
    write_usize(out, c.hw_idx);
    enc_stage_row(&c.init_stage, out);
    write_usize(out, c.rounds.len());
    for rd in &c.rounds {
        enc_ladder_round_boost(tbl, rd, out);
    }
    write_usize(out, c.steps.len());
    for st in &c.steps {
        enc_step_boost(tbl, st, out);
    }
}

fn enc_interval_boost(tbl: &mut ShardTables, iv: &WIntervalChainBoost, out: &mut Vec<u8>) {
    write_rat(out, &iv.lo);
    write_rat(out, &iv.hi);
    write_usize(out, iv.hw_table.len());
    for hw in &iv.hw_table {
        enc_hw_entry(tbl, hw, out);
    }
    write_usize(out, iv.rpp_table.len());
    for rpp in &iv.rpp_table {
        enc_rpp_entry_ign(rpp, out);
    }
    write_usize(out, iv.cells.len());
    for c in &iv.cells {
        enc_cell_chain_boost(tbl, c, out);
    }
    enc_cell_chain_boost(tbl, &iv.overflow_cell, out);
}

fn enc_region_boost(tbl: &mut ShardTables, reg: &WRegionBoost, out: &mut Vec<u8>) {
    write_rat(out, &reg.lo);
    write_rat(out, &reg.hi);
    write_usize(out, reg.chains.len());
    for iv in &reg.chains {
        enc_interval_boost(tbl, iv, out);
    }
}

fn enc_witness_n2(tbl: &mut ShardTables, w: &QuarticStage2WitnessN2, out: &mut Vec<u8>) {
    match w {
        QuarticStage2WitnessN2::Ign(inner) => {
            write_usize(out, 0);
            enc_witness_ign(tbl, inner, out);
        }
        QuarticStage2WitnessN2::TailGeDmax { m_grid, s_t, w_cut } => {
            write_usize(out, 1);
            write_u64(out, *m_grid);
            write_usize(out, *s_t);
            write_rat(out, w_cut);
        }
        QuarticStage2WitnessN2::TailGePdd { m_grid, s_t, w_cut, row } => {
            write_usize(out, 2);
            write_u64(out, *m_grid);
            write_usize(out, *s_t);
            write_rat(out, w_cut);
            enc_rho_t3w_pdd_row(row, out);
        }
        QuarticStage2WitnessN2::TailLeLagrangeDmax { m_grid, row } => {
            write_usize(out, 3);
            write_u64(out, *m_grid);
            enc_tail_le_dmax_row(tbl, row, out);
        }
        QuarticStage2WitnessN2::TailLeLagrangePdd { m_grid, row } => {
            write_usize(out, 4);
            write_u64(out, *m_grid);
            enc_tail_le_pdd_row(tbl, row, out);
        }
    }
}

fn enc_advance_n2(tbl: &mut ShardTables, a: &QuarticLevelAdvanceN2, out: &mut Vec<u8>) {
    write_usize(out, a.j_idx);
    write_usize(out, a.rpp_idx);
    write_usize(out, a.s2_certs.len());
    for (k, w) in &a.s2_certs {
        write_usize(out, *k);
        enc_witness_n2(tbl, w, out);
    }
}

fn enc_step_n2(tbl: &mut ShardTables, st: &QuarticStageStepN2, out: &mut Vec<u8>) {
    enc_stage_row(&st.next, out);
    write_usize(out, st.advances.len());
    for a in &st.advances {
        enc_advance_n2(tbl, a, out);
    }
}

fn enc_ladder_round_n2(tbl: &mut ShardTables, rd: &QuarticLadderRoundN2, out: &mut Vec<u8>) {
    write_rat(out, &rd.b_mid);
    write_usize(out, rd.steps.len());
    for st in &rd.steps {
        enc_step_n2(tbl, st, out);
    }
}

fn enc_cell_chain_n2(tbl: &mut ShardTables, c: &QuarticCellChainN2Cert, out: &mut Vec<u8>) {
    enc_pool_mode(c.mode, out);
    write_usize(out, c.r);
    write_usize(out, c.a);
    write_u128(out, c.d_cell);
    write_usize(out, c.s_max);
    write_usize(out, c.hw_idx);
    enc_stage_row(&c.init_stage, out);
    write_usize(out, c.rounds.len());
    for rd in &c.rounds {
        enc_ladder_round_n2(tbl, rd, out);
    }
    write_usize(out, c.steps.len());
    for st in &c.steps {
        enc_step_n2(tbl, st, out);
    }
}

fn enc_interval_n2(tbl: &mut ShardTables, iv: &WIntervalChainN2, out: &mut Vec<u8>) {
    write_rat(out, &iv.lo);
    write_rat(out, &iv.hi);
    write_usize(out, iv.hw_table.len());
    for hw in &iv.hw_table {
        enc_hw_entry(tbl, hw, out);
    }
    write_usize(out, iv.rpp_table.len());
    for rpp in &iv.rpp_table {
        enc_rpp_n2_entry(rpp, out);
    }
    write_usize(out, iv.cells.len());
    for c in &iv.cells {
        enc_cell_chain_n2(tbl, c, out);
    }
    enc_cell_chain_n2(tbl, &iv.overflow_cell, out);
}

fn enc_tail_layer_n2(tbl: &mut ShardTables, lay: &WTailLayerN2, out: &mut Vec<u8>) {
    write_usize(out, lay.s_cut);
    write_rat(out, &lay.w_cut);
    write_bool(out, lay.close_tail_le);
    write_usize(out, lay.chains.len());
    for iv in &lay.chains {
        enc_interval_n2(tbl, iv, out);
    }
}

fn enc_region_n2(tbl: &mut ShardTables, reg: &WRegionN2, out: &mut Vec<u8>) {
    write_rat(out, &reg.lo);
    write_rat(out, &reg.hi);
    write_usize(out, reg.layers.len());
    for lay in &reg.layers {
        enc_tail_layer_n2(tbl, lay, out);
    }
}

// ============================================================================
// 3. Shard & Chunk Blob Encoding + Direct Lean Emission
// ============================================================================

pub struct EncodedShard {
    pub bytes: Vec<u8>,
    pub bounds: Vec<(BigRat, BigRat)>,
}

pub fn encode_boost_shard(regions: &[&WRegionBoost]) -> EncodedShard {
    let mut tbl = ShardTables::default();
    let mut body = Vec::with_capacity(65536);
    let mut bounds = Vec::with_capacity(regions.len());
    write_usize(&mut body, regions.len());
    for reg in regions {
        bounds.push((reg.lo.clone(), reg.hi.clone()));
        enc_region_boost(&mut tbl, reg, &mut body);
    }
    let mut out = Vec::with_capacity(body.len() + 16384);
    tbl.write_tables(&mut out);
    out.extend_from_slice(&body);
    EncodedShard { bytes: out, bounds }
}

pub fn encode_n2_shard(regions: &[&WRegionN2]) -> EncodedShard {
    let mut tbl = ShardTables::default();
    let mut body = Vec::with_capacity(65536);
    let mut bounds = Vec::with_capacity(regions.len());
    write_usize(&mut body, regions.len());
    for reg in regions {
        bounds.push((reg.lo.clone(), reg.hi.clone()));
        enc_region_n2(&mut tbl, reg, &mut body);
    }
    let mut out = Vec::with_capacity(body.len() + 16384);
    tbl.write_tables(&mut out);
    out.extend_from_slice(&body);
    EncodedShard { bytes: out, bounds }
}

pub fn build_chunk_blob(shards: &[&EncodedShard]) -> (Vec<u8>, Vec<(BigRat, BigRat)>) {
    let mut blob = Vec::new();
    write_usize(&mut blob, shards.len());
    let mut bounds = Vec::new();
    for sh in shards {
        blob.extend_from_slice(&sh.bytes);
        bounds.extend_from_slice(&sh.bounds);
    }
    (blob, bounds)
}

fn format_bounds_lean(bounds: &[(BigRat, BigRat)]) -> String {
    let items: Vec<String> = bounds
        .iter()
        .map(|(a, b)| format!("({}, {})", a.to_lean_str(), b.to_lean_str()))
        .collect();
    format!("[{}]", items.join(", "))
}

pub struct SolvedRound {
    pub b_prior: Option<BigRat>,
    pub b_scen: BigRat,
    pub b_round: BigRat,
    pub is_boost: bool,
    pub regions: Vec<SolvedRegion>,
}

const MAX_CHUNK_CERT_BYTES: usize = 13_000_000; // <= 13 MB per .cert chunk

fn spec_cone_ns(v5_mod: &str) -> &'static str {
    if v5_mod == "SpecConeV6R6Ext" {
        "RelationCapsSpecConeV6Ext"
    } else if v5_mod.starts_with("SpecConeV6") {
        "RelationCapsSpecConeV6"
    } else {
        "RelationCapsSpecConeV5"
    }
}

fn chunk_suffix(gi: usize) -> String {
    if gi < 26 {
        ((b'a' + gi as u8) as char).to_string()
    } else {
        let a = (b'a' + ((gi / 26 - 1) as u8)) as char;
        let b = (b'a' + ((gi % 26) as u8)) as char;
        format!("{}{}", a, b)
    }
}

#[allow(clippy::too_many_arguments)]
pub fn emit_full_qcert1_suite(
    sieve_dir: &Path,
    cfg: &KConfig,
    suffix: &str,
    caps_mod: &str,
    caps_ident: &str,
    b_target: &BigRat,
    nq_floor: &BigUint,
    nq_cert: &RatLogCert,
    rounds: &[SolvedRound],
    prime_certs: &[PrimeCert],
) -> Result<(usize, usize), String> {
    let k = cfg.k;
    let n = cfg.n;
    let r_hi = cfg.r_hi;
    let d_base = cfg.d_base;
    let sfx = if suffix.is_empty() {
        String::new()
    } else {
        format!("_{}", suffix)
    };
    let mod_prefix = format!("StagedCellsN2Delta{}{}", k, sfx);
    let cert_dir_name = format!("CertData{}{}", k, sfx);
    let cert_dir = sieve_dir.join(&cert_dir_name);
    fs::create_dir_all(&cert_dir).map_err(|e| format!("mkdir {:?}: {}", cert_dir, e))?;

    // 1. Emit Base module
    let facs_s = format!(
        "[{}]",
        cfg.facs
            .iter()
            .map(|(p, e)| format!("({}, {})", p, e))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let extra_open = if caps_mod == "GenumCapsN2" {
        String::new()
    } else {
        format!(" LonelyRunner.{}", caps_mod)
    };
    let spec_ns = spec_cone_ns(&cfg.v5_mod);
    let base_lean = format!(
        r#"import LonelyRunner.Sieve.QuarticN2Kernel
import LonelyRunner.Sieve.QuarticStage0Boost
import LonelyRunner.Sieve.{v5_mod}
import LonelyRunner.Sieve.{caps_mod}

namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2{extra_open}
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.{spec_ns}
open LonelyRunner.QuarticStage0Boost

def capN2_{n} (r a : ℕ) : ℕ :=
  min ({spec_ns}.{v5_def} r a)
    (capFromList {caps_mod}.{caps_ident} {spec_ns}.{v5_def} r a)

theorem hasCapSound_capN2_{n}
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident}) :
    HasCapSound {n} capN2_{n} :=
  hasCapSound_min {spec_ns}.{v5_sound}
    (hasCapSound_of_hasRelationCellCaps hgen {spec_ns}.{v5_sound})

def B_target_n2_{n} : ℚ := {b_target}
def facs_n2_{n} : List (ℕ × ℕ) := {facs_s}
theorem facs_n2_{n}_ok : checkDvdFacs {d_base} facs_n2_{n} = true := by native_decide
def NQ_floor_n2_{n} : ℕ := {nq_floor}
def nqFloorCert_n2_{n} : RatLogCert := ⟨{nq_m}, {nq_t}, {nq_r}⟩
theorem nqFloorCert_n2_{n}_ok : checkRatLogCert 2 (({d_base} * NQ_floor_n2_{n} : ℕ) : ℚ) B_target_n2_{n} nqFloorCert_n2_{n} = true := by native_decide
def pddCtx_n2_{n} : Option (ℕ × List (ℕ × ℕ)) := some (NQ_floor_n2_{n}, facs_n2_{n})

end LonelyRunner.{mod_prefix}
"#,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        mod_prefix = mod_prefix,
        extra_open = extra_open,
        spec_ns = spec_ns,
        n = n,
        v5_mod = cfg.v5_mod,
        v5_def = cfg.v5_def,
        v5_sound = cfg.v5_sound,
        b_target = b_target.to_lean_str(),
        facs_s = facs_s,
        d_base = d_base,
        nq_floor = nq_floor.to_dec_string(),
        nq_m = nq_cert.m,
        nq_t = nq_cert.t,
        nq_r = nq_cert.r_rem.to_lean_str(),
    );
    fs::write(sieve_dir.join(format!("{}_Base.lean", mod_prefix)), base_lean)
        .map_err(|e| format!("write Base.lean: {}", e))?;

    // 2. Encode shards & emit <= 13 MB .cert chunks + thin Lean chunk wrappers
    let mut all_chunk_names: Vec<String> = Vec::new();
    let mut chunks_by_round: Vec<Vec<String>> = vec![Vec::new(); rounds.len()];
    let mut total_cert_bytes = 0usize;

    for (r_idx, rd) in rounds.iter().enumerate() {
        let pfx = if rd.is_boost { "B" } else { "N" };
        // Encode 1 shard per region
        let shards: Vec<EncodedShard> = rd
            .regions
            .iter()
            .map(|reg| match reg {
                SolvedRegion::Boost(rb) => encode_boost_shard(&[rb]),
                SolvedRegion::N2(rn) => encode_n2_shard(&[rn]),
                SolvedRegion::N3(r3) => encode_n3_shard(&[r3]),
                SolvedRegion::N3Deep(r3d) => encode_n3_deep_shard(&[r3d]),
                SolvedRegion::N3DeepW3(r3w3) => encode_n3_deep_w3_shard(&[r3w3]),
                SolvedRegion::N3DeepHkz3(r4) => encode_n3_deep_hkz3_shard(&[r4]),
            })
            .collect();

        // Group shards into chunks <= MAX_CHUNK_CERT_BYTES
        let mut groups: Vec<Vec<usize>> = Vec::new();
        let mut cur: Vec<usize> = Vec::new();
        let mut cur_bytes = 0usize;
        for (si, sh) in shards.iter().enumerate() {
            if !cur.is_empty() && cur_bytes + sh.bytes.len() > MAX_CHUNK_CERT_BYTES {
                groups.push(cur);
                cur = Vec::new();
                cur_bytes = 0;
            }
            cur.push(si);
            cur_bytes += sh.bytes.len();
        }
        if !cur.is_empty() {
            groups.push(cur);
        }

        let multi = groups.len() > 1;
        let bp_s = match &rd.b_prior {
            None => "none".to_string(),
            Some(b) => format!("(some {})", b.to_lean_str()),
        };
        let bs_s = rd.b_scen.to_lean_str();
        let br_s = rd.b_round.to_lean_str();
        let (shard_ty, sound_fn) = if rd.is_boost {
            ("BoostedShard", "checkDecodedBoostedShards_sound")
        } else {
            ("N2Shard", "checkDecodedN2Shards_sound")
        };

        for (gi, grp) in groups.into_iter().enumerate() {
            let cname = if multi {
                format!("{}{:02}{}", pfx, r_idx, chunk_suffix(gi))
            } else {
                format!("{}{:02}", pfx, r_idx)
            };
            let sh_refs: Vec<&EncodedShard> = grp.iter().map(|&i| &shards[i]).collect();
            let (blob, bounds) = build_chunk_blob(&sh_refs);
            total_cert_bytes += blob.len();

            let cert_rel = format!("{}/{}.cert", cert_dir_name, cname);
            fs::write(sieve_dir.join(&cert_rel), &blob)
                .map_err(|e| format!("write {}: {}", cert_rel, e))?;

            let h = fnv1a_64(&blob);
            let lean = format!(
                r#"import LonelyRunner.Sieve.{mod_prefix}_Base
import LonelyRunner.Sieve.QuarticCertCodec

-- cert-hash: {cname}={h:016x}

namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_{cname} : String := include_str "{cert_rel}"
def bounds_{cname} : List (ℚ × ℚ) := {bounds}

theorem chunk_{cname}_valid :
    ∃ shards : List {shard_ty},
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_{cname} ∧
      ∀ sh ∈ shards, sh.check {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} = true :=
  {sound_fn} (blob := blob_{cname}) (by native_decide)

end LonelyRunner.{mod_prefix}
"#,
                mod_prefix = mod_prefix,
                cname = cname,
                h = h,
                cert_rel = cert_rel,
                bounds = format_bounds_lean(&bounds),
                shard_ty = shard_ty,
                sound_fn = sound_fn,
                n = n,
                r_hi = r_hi,
                bp_s = bp_s,
                bs_s = bs_s,
                br_s = br_s,
            );
            fs::write(sieve_dir.join(format!("{}_{}.lean", mod_prefix, cname)), lean)
                .map_err(|e| format!("write chunk {}.lean: {}", cname, e))?;
            all_chunk_names.push(cname.clone());
            chunks_by_round[r_idx].push(cname);
        }
    }

    // 3. Emit Aggregator module
    let mut agg = String::new();
    agg.push_str(&format!("import LonelyRunner.Sieve.{}_Base\n", mod_prefix));
    agg.push_str("import LonelyRunner.Sieve.QuarticCertCodec\n");
    for cn in &all_chunk_names {
        agg.push_str(&format!("import LonelyRunner.Sieve.{}_{}\n", mod_prefix, cn));
    }
    agg.push_str(&format!(
        r#"
namespace LonelyRunner.{mod_prefix}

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
        mod_prefix = mod_prefix
    ));

    let mut boost_idxs = Vec::new();
    let mut n2_idxs = Vec::new();
    for (r_idx, rd) in rounds.iter().enumerate() {
        if rd.is_boost {
            boost_idxs.push(r_idx);
        } else {
            n2_idxs.push(r_idx);
        }
        let cnames = &chunks_by_round[r_idx];
        let bounds_expr = cnames
            .iter()
            .map(|c| format!("bounds_{}", c))
            .collect::<Vec<_>>()
            .join(" ++ ");
        let (round_ty, valid_ty, append_fn, build_fn) = if rd.is_boost {
            (
                "BoostedShardedRound",
                "BoostedShardedRoundValid",
                "exists_boostedShards_append",
                "exists_boostedShardedRound_of_shards",
            )
        } else {
            (
                "N2ShardedRound",
                "N2ShardedRoundValid",
                "exists_n2Shards_append",
                "exists_n2ShardedRound_of_shards",
            )
        };
        let mut proof_expr = format!("chunk_{}_valid", cnames[0]);
        for c in &cnames[1..] {
            proof_expr = format!("{} ({}) chunk_{}_valid", append_fn, proof_expr, c);
        }
        let bp_s = match &rd.b_prior {
            None => "none".to_string(),
            Some(b) => format!("(some {})", b.to_lean_str()),
        };
        agg.push_str(&format!(
            "def bounds_r{idx} : List (ℚ × ℚ) := {bexpr}\n\
             theorem cover_r{idx}_ok : checkWCoverQuartic {n} bounds_r{idx} = true := by native_decide\n\
             theorem round_r{idx}_exists : ∃ rd : {rty}, rd.B_round = {br} ∧ {vty} {n} capN2_{n} pddCtx_n2_{n} {bp} rd :=\n  \
               {bfn} (by decide) (by decide) (by native_decide) cover_r{idx}_ok ({pexpr})\n\n",
            n = n,
            idx = r_idx,
            bexpr = bounds_expr,
            rty = round_ty,
            br = rd.b_round.to_lean_str(),
            vty = valid_ty,
            bp = bp_s,
            bfn = build_fn,
            pexpr = proof_expr,
        ));
    }

    let has_boost = !boost_idxs.is_empty();
    if has_boost {
        let b_ign_val = &rounds[*boost_idxs.last().unwrap()].b_round;
        agg.push_str(&format!("def B_ign_n2_{} : ℚ := {}\n\n", n, b_ign_val.to_lean_str()));
        agg.push_str(&format!(
            "theorem rounds_boost_{n}_exists :\n    ∃ rds : List BoostedShardedRound,\n      BoostedLadderValid {n} capN2_{n} pddCtx_n2_{n} B_ign_n2_{n} none rds := by\n",
            n = n
        ));
        for &i in &boost_idxs {
            agg.push_str(&format!("  rcases round_r{i}_exists with ⟨r{i}, hr{i}, hv{i}⟩\n", i = i));
        }
        let blist = boost_idxs.iter().map(|i| format!("r{}", i)).collect::<Vec<_>>().join(", ");
        agg.push_str(&format!("  refine ⟨[{}], hv{}, ?_⟩\n", blist, boost_idxs[0]));
        for w in boost_idxs.windows(2) {
            agg.push_str(&format!("  rw [hr{}]; refine ⟨hv{}, ?_⟩\n", w[0], w[1]));
        }
        agg.push_str(&format!("  rw [hr{}]; first | exact le_rfl | decide\n\n", boost_idxs.last().unwrap()));
    }

    if !n2_idxs.is_empty() {
        let start_opt = if has_boost {
            format!("(some B_ign_n2_{})", n)
        } else {
            "none".to_string()
        };
        agg.push_str(&format!(
            "theorem rounds_n2_{n}_exists :\n    ∃ rds : List N2ShardedRound,\n      N2ShardedLadderValid {n} capN2_{n} pddCtx_n2_{n} B_target_n2_{n} {start_opt} rds := by\n",
            n = n,
            start_opt = start_opt
        ));
        for &i in &n2_idxs {
            agg.push_str(&format!("  rcases round_r{i}_exists with ⟨r{i}, hr{i}, hv{i}⟩\n", i = i));
        }
        let nlist = n2_idxs.iter().map(|i| format!("r{}", i)).collect::<Vec<_>>().join(", ");
        agg.push_str(&format!("  refine ⟨[{}], hv{}, ?_⟩\n", nlist, n2_idxs[0]));
        for w in n2_idxs.windows(2) {
            agg.push_str(&format!("  rw [hr{}]; refine ⟨hv{}, ?_⟩\n", w[0], w[1]));
        }
        agg.push_str(&format!("  rw [hr{}]; first | exact le_rfl | decide\n\n", n2_idxs.last().unwrap()));
    }

    // NQ floor lemma & generic of_primeCert endpoints
    agg.push_str(&format!(
        r#"private theorem nqFloor_n2_{n}_le_prod (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base}) (hB : B_target_n2_{n} ≤ pc.B_cert) (hchk : pc.check = true) :
    NQ_floor_n2_{n} ≤ pc.primes.prod := by
  have hlt1 : Real.log (({d_base} * NQ_floor_n2_{n} : ℕ) : ℝ) < (B_target_n2_{n} : ℝ) := by
    have h := Staged.half_mul_log_lt_of_checkRatLogCert nqFloorCert_n2_{n}_ok; simpa using h
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hchk
  have hprod : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by simpa using List.prod_toFinset id hpc.1
  have hgt : (B_target_n2_{n} : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB) hpc.2.2.2; rwa [hpcD, hprod] at h1
  have hlog_lt : Real.log (({d_base} * NQ_floor_n2_{n} : ℕ) : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := lt_trans hlt1 hgt
  have hpos1 : (0 : ℝ) < (({d_base} * NQ_floor_n2_{n} : ℕ) : ℝ) := by unfold NQ_floor_n2_{n}; positivity
  have hpos2 : (0 : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (({d_base} * pc.primes.prod : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, Real.log_zero] at hgt; have hbp : (0 : ℝ) < (B_target_n2_{n} : ℝ) := by unfold B_target_n2_{n}; norm_num
    linarith
  have hmul_lt : (({d_base} * NQ_floor_n2_{n} : ℕ) : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle; linarith [Real.log_le_log hpos2 hle]
  have hmul_nat : {d_base} * NQ_floor_n2_{n} < {d_base} * pc.primes.prod := by exact_mod_cast hmul_lt
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_nat)

"#,
        n = n,
        d_base = d_base
    ));

    if has_boost && !n2_idxs.is_empty() {
        agg.push_str(&format!(
            r#"theorem lonelyRunnerPosInt_N2_{n}_of_primeCert
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base})
    (hB_cert : B_target_n2_{n} ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by
  rcases rounds_boost_{n}_exists with ⟨rb, hrb⟩
  rcases rounds_n2_{n}_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert (by omega) hprev capN2_{n} (hasCapSound_capN2_{n} hgen)
    rb rn B_ign_n2_{n} B_target_n2_{n} pc facs_n2_{n} hprime (hpcD ▸ facs_n2_{n}_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) hrn)
    hD hq

theorem lonelyRunnerPosInt_N2_{n}_of_primeCert_noImproper
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base})
    (hB_cert : B_target_n2_{n} ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin {n} → ℕ, ¬ isImproper ({n} + 1) q w) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by
  rcases rounds_boost_{n}_exists with ⟨rb, hrb⟩
  rcases rounds_n2_{n}_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_boost_then_n2_primeCert_noImproper (by omega) hprev capN2_{n} (hasCapSound_capN2_{n} hgen)
    rb rn B_ign_n2_{n} B_target_n2_{n} pc facs_n2_{n} hprime (hpcD ▸ facs_n2_{n}_ok) hB_cert
    (boostedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) hrb)
    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) hrn)
    hD hnoImp

"#,
            n = n,
            caps_mod = caps_mod,
            caps_ident = caps_ident,
            d_base = d_base,
        ));
    }

    for pcd in prime_certs {
        let ps_s = format!(
            "[{}]",
            pcd.primes.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(", ")
        );
        agg.push_str(&format!(
            r#"def primes_n2_{n}_{lbl} : List ℕ := {ps_s}
def primeCert_n2_{n}_{lbl} : W17QuarticPrimeCert :=
  ⟨{d_base}, {b_cert}, primes_n2_{n}_{lbl}, {mc}, {kc}, {cc}, {dc}, {modulus}⟩
theorem primeCert_n2_{n}_{lbl}_ok : primeCert_n2_{n}_{lbl}.check = true := by native_decide
theorem lonelyRunnerPosInt_N2_{n}_{lbl}
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → {d_base} ∣ speedProd v)
    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n2_{n}_{lbl}.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
  lonelyRunnerPosInt_N2_{n}_of_primeCert hprev hgen primeCert_n2_{n}_{lbl} rfl le_rfl primeCert_n2_{n}_{lbl}_ok hD hq

"#,
            n = n,
            lbl = pcd.label,
            ps_s = ps_s,
            d_base = pcd.d_base,
            b_cert = pcd.b_cert.to_lean_str(),
            mc = pcd.pdd.m_c,
            kc = pcd.pdd.k_c,
            cc = pcd.pdd.c_c,
            dc = pcd.pdd.d_c,
            modulus = pcd.modulus.to_dec_string(),
            caps_mod = caps_mod,
            caps_ident = caps_ident,
        ));
    }

    agg.push_str(&format!("end LonelyRunner.{}\n", mod_prefix));
    fs::write(sieve_dir.join(format!("{}.lean", mod_prefix)), agg)
        .map_err(|e| format!("write aggregator: {}", e))?;

    Ok((all_chunk_names.len(), total_cert_bytes))
}

#[allow(clippy::too_many_arguments)]
pub fn emit_single_region_test(
    out_dir: &Path,
    cfg: &KConfig,
    caps_mod: &str,
    caps_ident: &str,
    b_prior: Option<&BigRat>,
    b_scen: &BigRat,
    b_round: &BigRat,
    nq_floor: &BigUint,
    reg: &SolvedRegion,
    base_lcm_pdd: bool,
) -> Result<(String, usize), String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir {:?}: {}", out_dir, e))?;
    let (sh, is_boost) = match reg {
        SolvedRegion::Boost(rb) => (encode_boost_shard(&[rb]), true),
        SolvedRegion::N2(rn) => (encode_n2_shard(&[rn]), false),
        SolvedRegion::N3(_) => {
            return emit_single_region_test_n3(
                out_dir, cfg, caps_mod, caps_ident, b_prior, b_scen, b_round, nq_floor, reg,
            );
        }
        SolvedRegion::N3Deep(_) => {
            return emit_single_region_test_n3_deep(
                out_dir, cfg, caps_mod, caps_ident, b_prior, b_scen, b_round, nq_floor, reg,
                base_lcm_pdd,
            );
        }
        SolvedRegion::N3DeepW3(_) => {
            return emit_single_region_test_n3_deep_w3(
                out_dir, cfg, caps_mod, caps_ident, b_prior, b_scen, b_round, nq_floor, reg,
                base_lcm_pdd,
            );
        }
        SolvedRegion::N3DeepHkz3(_) => {
            return emit_single_region_test_n3_w4(
                out_dir, cfg, caps_mod, caps_ident, b_prior, b_scen, b_round, nq_floor, reg,
                base_lcm_pdd,
            );
        }
    };
    let (blob, bounds) = build_chunk_blob(&[&sh]);
    let cert_path = out_dir.join("test_region.cert");
    fs::write(&cert_path, &blob).map_err(|e| format!("write {:?}: {}", cert_path, e))?;

    let n = cfg.n;
    let r_hi = cfg.r_hi;
    let facs_s = format!(
        "[{}]",
        cfg.facs
            .iter()
            .map(|(p, e)| format!("({}, {})", p, e))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let bp_s = match b_prior {
        None => "none".to_string(),
        Some(b) => format!("(some {})", b.to_lean_str()),
    };
    let (shard_ty, sound_fn) = if is_boost {
        ("BoostedShard", "checkDecodedBoostedShards_sound")
    } else {
        ("N2Shard", "checkDecodedN2Shards_sound")
    };
    let extra_open = if caps_mod == "GenumCapsN2" {
        String::new()
    } else {
        format!(" LonelyRunner.{}", caps_mod)
    };
    let spec_ns = spec_cone_ns(&cfg.v5_mod);
    let lean = format!(
        r#"import LonelyRunner.Sieve.QuarticN2Kernel
import LonelyRunner.Sieve.QuarticStage0Boost
import LonelyRunner.Sieve.{v5_mod}
import LonelyRunner.Sieve.{caps_mod}
import LonelyRunner.Sieve.QuarticCertCodec

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2{extra_open}
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.{spec_ns}
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticCertCodec

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def capN2_test (r a : ℕ) : ℕ :=
  min ({spec_ns}.{v5_def} r a)
    (capFromList {caps_mod}.{caps_ident} {spec_ns}.{v5_def} r a)

private def pddCtx_test : Option (ℕ × List (ℕ × ℕ)) :=
  some ({nq_floor}, {facs_s})

private def blob_test : String := include_str "test_region.cert"
def bounds_test : List (ℚ × ℚ) := {bounds}

theorem test_region_valid :
    ∃ shards : List {shard_ty},
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_test ∧
      ∀ sh ∈ shards, sh.check {n} {r_hi} capN2_test {bp_s} {bs_s} {br_s} pddCtx_test = true :=
  {sound_fn} (blob := blob_test) (by native_decide)
"#,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        extra_open = extra_open,
        spec_ns = spec_ns,
        v5_mod = cfg.v5_mod,
        v5_def = cfg.v5_def,
        nq_floor = nq_floor.to_dec_string(),
        facs_s = facs_s,
        bounds = format_bounds_lean(&bounds),
        shard_ty = shard_ty,
        sound_fn = sound_fn,
        n = n,
        r_hi = r_hi,
        bp_s = bp_s,
        bs_s = b_scen.to_lean_str(),
        br_s = b_round.to_lean_str(),
    );
    let lean_path = out_dir.join("TestRegion.lean");
    fs::write(&lean_path, lean).map_err(|e| format!("write {:?}: {}", lean_path, e))?;
    Ok((lean_path.to_string_lossy().to_string(), blob.len()))
}

// ============================================================================
// 4. QCert3 Wire-Format Encoder & Direct Lean Emitters (`QuarticCertCodecN3`)
// ============================================================================

#[derive(Default)]
struct ShardTablesN3 {
    base: ShardTables,
    coupled: Vec<Vec<u8>>,
    coupled_map: HashMap<Vec<u8>, usize>,
}

impl ShardTablesN3 {
    fn write_tables(&self, out: &mut Vec<u8>) {
        self.base.write_tables(out);
        write_usize(out, self.coupled.len());
        for b in &self.coupled {
            out.extend_from_slice(b);
        }
    }

    fn intern_coupled(&mut self, c: &Stage2LagrangeCoupledCert) -> usize {
        let i_min_c = self.base.intern_lmin(&c.min_c);
        let i_mout_c = self.base.intern_lmout(&c.mout_c);
        let i_min_e = self.base.intern_lmin(&c.min_e);
        let i_mout_e = self.base.intern_lmout(&c.mout_e);
        let mut buf = Vec::with_capacity(48);
        write_usize(&mut buf, i_min_c);
        write_usize(&mut buf, i_mout_c);
        write_usize(&mut buf, i_min_e);
        write_usize(&mut buf, i_mout_e);
        enc_exp_endpoint(&c.end_cert, &mut buf);
        ShardTables::intern(&mut self.coupled, &mut self.coupled_map, buf)
    }
}

fn enc_coupled_d1_cell(c: &CoupledD1CellQ, out: &mut Vec<u8>) {
    write_rat(out, &c.q_lo);
    write_rat(out, &c.q_hi);
    write_rat(out, &c.s_prev_lb);
}

fn enc_coupled_j2_cell(c: &CoupledJ2CellQ, out: &mut Vec<u8>) {
    write_rat(out, &c.p_lo);
    write_rat(out, &c.p_hi);
    write_rat(out, &c.m_hi);
    write_rat(out, &c.u_hi);
}

fn enc_coupled_j3_d2_cell(c: &CoupledJ3D2CellQ, out: &mut Vec<u8>) {
    write_rat(out, &c.p_lo);
    write_rat(out, &c.p_hi);
    write_rat(out, &c.t0_lb);
}

fn enc_rpp_n3_wf_cell(c: &RppN3WfCell, out: &mut Vec<u8>) {
    match c {
        RppN3WfCell::Iso { w_lo, w_hi, lam } => {
            write_u64(out, 0);
            write_rat(out, w_lo);
            write_rat(out, w_hi);
            write_rat(out, lam);
        }
        RppN3WfCell::Aniso1(cell) => {
            write_u64(out, 1);
            enc_rpp_n2_cell(cell, out);
        }
        RppN3WfCell::Aniso2(cell) => {
            write_u64(out, 2);
            enc_rpp_n2_cell(cell, out);
        }
        RppN3WfCell::Aniso3(cell) => {
            write_u64(out, 3);
            enc_rpp_n2_cell(cell, out);
        }
        RppN3WfCell::Aniso1Coupled { c, cells } => {
            write_u64(out, 4);
            enc_rpp_n2_cell(c, out);
            write_usize(out, cells.len());
            for cl in cells {
                enc_coupled_d1_cell(cl, out);
            }
        }
        RppN3WfCell::Aniso1CoupledJ2 { c, a1, b1, cells } => {
            write_u64(out, 5);
            enc_rpp_n2_cell(c, out);
            write_rat(out, a1);
            write_rat(out, b1);
            write_usize(out, cells.len());
            for cl in cells {
                enc_coupled_j2_cell(cl, out);
            }
        }
        RppN3WfCell::Aniso2CoupledJ3 { c, cells } => {
            write_u64(out, 6);
            enc_rpp_n2_cell(c, out);
            write_usize(out, cells.len());
            for cl in cells {
                enc_coupled_j3_d2_cell(cl, out);
            }
        }
    }
}

fn enc_rpp_n3_wf_pair(p: &RppN3WfPair, out: &mut Vec<u8>) {
    write_usize(out, p.0.len());
    for c in &p.0 {
        enc_rpp_n3_wf_cell(c, out);
    }
    write_usize(out, p.1.len());
    for c in &p.1 {
        enc_rpp_n3_wf_cell(c, out);
    }
}

fn enc_rpp_n3_entry(e: &QuarticRppN3Entry, out: &mut Vec<u8>) {
    match e {
        QuarticRppN3Entry::Ign(ie) => {
            write_u64(out, 0);
            enc_rpp_entry_ign(ie, out);
        }
        QuarticRppN3Entry::N2(n2e) => {
            write_u64(out, 1);
            enc_rpp_n2_entry(n2e, out);
        }
        QuarticRppN3Entry::AnisoN3 {
            j,
            s_max,
            r_rad,
            r_t3w_sq,
            s0_skip,
            s0_rank2,
            coloop_rows,
            sjm2_row,
            sjm1_row,
        } => {
            write_u64(out, 2);
            write_usize(out, *j);
            write_usize(out, *s_max);
            write_rat(out, r_rad);
            write_rat(out, r_t3w_sq);
            write_usize(out, *s0_skip);
            write_usize(out, s0_rank2.len());
            for r2 in s0_rank2 {
                enc_rpp_n2_rank2(r2, out);
            }
            write_usize(out, coloop_rows.len());
            for (cr, sk, r2s) in coloop_rows {
                enc_coloop_row(cr, out);
                write_usize(out, *sk);
                write_usize(out, r2s.len());
                for r2 in r2s {
                    enc_rpp_n2_rank2(r2, out);
                }
            }
            match sjm2_row {
                None => write_u64(out, 0),
                Some((wp, sk, r2s)) => {
                    write_u64(out, 1);
                    enc_rpp_n3_wf_pair(wp, out);
                    write_usize(out, *sk);
                    write_usize(out, r2s.len());
                    for r2 in r2s {
                        enc_rpp_n2_rank2(r2, out);
                    }
                }
            }
            match sjm1_row {
                None => write_u64(out, 0),
                Some(wp) => {
                    write_u64(out, 1);
                    enc_rpp_n3_wf_pair(wp, out);
                }
            }
        }
    }
}

fn enc_branch_a_closure(tbl: &mut ShardTablesN3, b: &BranchAClosure, out: &mut Vec<u8>) {
    match b {
        BranchAClosure::RhoLtHalf => write_u64(out, 0),
        BranchAClosure::BoostSharp(cuts_a) => {
            write_u64(out, 1);
            write_usize(out, cuts_a.len());
            for c in cuts_a {
                write_rat(out, c);
            }
        }
        BranchAClosure::LagMemC {
            lag_bound,
            cert,
            lam_hi,
            u_cert,
        } => {
            write_u64(out, 2);
            write_rat(out, lag_bound);
            let idx = tbl.intern_coupled(cert);
            write_usize(out, idx);
            write_rat(out, lam_hi);
            enc_rat_log_cert(u_cert, out);
        }
    }
}

fn enc_branch_coupled_row(tbl: &mut ShardTablesN3, row: &Stage2BranchCoupledRow, out: &mut Vec<u8>) {
    enc_branch_a_closure(tbl, &row.branch_a, out);
    write_rat(out, &row.x_cut);
    write_usize(out, row.cuts_b.len());
    for c in &row.cuts_b {
        write_rat(out, c);
    }
    match &row.lag_not_c {
        None => write_u64(out, 0),
        Some((lag_bound, cert, lam_hi, u_cert)) => {
            write_u64(out, 1);
            write_rat(out, lag_bound);
            let idx = tbl.intern_coupled(cert);
            write_usize(out, idx);
            write_rat(out, lam_hi);
            enc_rat_log_cert(u_cert, out);
        }
    }
}

fn enc_branch_coupled_pdd_row(tbl: &mut ShardTablesN3, row: &Stage2BranchCoupledPddRow, out: &mut Vec<u8>) {
    write_u128(out, row.gp);
    enc_pdd_cert(row.pdd, out);
    enc_branch_coupled_row(tbl, &row.core, out);
}

fn enc_witness_fused(tbl: &mut ShardTablesN3, w: &QuarticStage2WitnessFused, out: &mut Vec<u8>) {
    match w {
        QuarticStage2WitnessFused::N2(wn2) => {
            write_u64(out, 0);
            enc_witness_n2(&mut tbl.base, wn2, out);
        }
        QuarticStage2WitnessFused::T3wBoostUncond { cuts } => {
            write_u64(out, 1);
            write_usize(out, cuts.len());
            for c in cuts {
                write_rat(out, c);
            }
        }
        QuarticStage2WitnessFused::T3wBoostSharp { cuts_a, cuts_b } => {
            write_u64(out, 2);
            write_usize(out, cuts_a.len());
            for c in cuts_a {
                write_rat(out, c);
            }
            write_usize(out, cuts_b.len());
            for c in cuts_b {
                write_rat(out, c);
            }
        }
        QuarticStage2WitnessFused::RhoT3wBoostSharpDmax { m_grid, cuts_a, cuts_b } => {
            write_u64(out, 3);
            write_u64(out, *m_grid);
            write_usize(out, cuts_a.len());
            for c in cuts_a {
                write_rat(out, c);
            }
            write_usize(out, cuts_b.len());
            for c in cuts_b {
                write_rat(out, c);
            }
        }
        QuarticStage2WitnessFused::RhoT3wBoostSharpPdd { m_grid, cuts_a, cuts_b, row } => {
            write_u64(out, 4);
            write_u64(out, *m_grid);
            write_usize(out, cuts_a.len());
            for c in cuts_a {
                write_rat(out, c);
            }
            write_usize(out, cuts_b.len());
            for c in cuts_b {
                write_rat(out, c);
            }
            enc_rho_t3w_pdd_row(row, out);
        }
        QuarticStage2WitnessFused::BranchCoupledDmax { m_grid, row } => {
            write_u64(out, 5);
            write_u64(out, *m_grid);
            enc_branch_coupled_row(tbl, row, out);
        }
        QuarticStage2WitnessFused::BranchCoupledPdd { m_grid, row } => {
            write_u64(out, 6);
            write_u64(out, *m_grid);
            enc_branch_coupled_pdd_row(tbl, row, out);
        }
        QuarticStage2WitnessFused::TailLeLagrangeCoupledDmax { m_grid, row } => {
            write_u64(out, 7);
            write_u64(out, *m_grid);
            enc_tail_le_dmax_row(&mut tbl.base, row, out);
        }
        QuarticStage2WitnessFused::TailLeLagrangeCoupledPdd { m_grid, row } => {
            write_u64(out, 8);
            write_u64(out, *m_grid);
            enc_tail_le_pdd_row(&mut tbl.base, row, out);
        }
    }
}

fn enc_advance_n3(tbl: &mut ShardTablesN3, a: &QuarticLevelAdvanceN3, out: &mut Vec<u8>) {
    write_usize(out, a.j_idx);
    write_usize(out, a.rpp_idx);
    write_usize(out, a.s2_certs.len());
    for (k, w) in &a.s2_certs {
        write_usize(out, *k);
        enc_witness_fused(tbl, w, out);
    }
}

fn enc_step_n3(tbl: &mut ShardTablesN3, st: &QuarticStageStepN3, out: &mut Vec<u8>) {
    enc_stage_row(&st.next, out);
    write_usize(out, st.advances.len());
    for a in &st.advances {
        enc_advance_n3(tbl, a, out);
    }
}

fn enc_ladder_round_n3(tbl: &mut ShardTablesN3, rd: &QuarticLadderRoundN3, out: &mut Vec<u8>) {
    write_rat(out, &rd.b_mid);
    write_usize(out, rd.steps.len());
    for st in &rd.steps {
        enc_step_n3(tbl, st, out);
    }
}

fn enc_cell_chain_n3(tbl: &mut ShardTablesN3, c: &QuarticCellChainN3Cert, out: &mut Vec<u8>) {
    enc_pool_mode(c.mode, out);
    write_usize(out, c.r);
    write_usize(out, c.a);
    write_u128(out, c.d_cell);
    write_usize(out, c.s_max);
    write_usize(out, c.hw_idx);
    enc_stage_row(&c.init_stage, out);
    write_usize(out, c.rounds.len());
    for rd in &c.rounds {
        enc_ladder_round_n3(tbl, rd, out);
    }
    write_usize(out, c.steps.len());
    for st in &c.steps {
        enc_step_n3(tbl, st, out);
    }
}

fn enc_interval_n3(tbl: &mut ShardTablesN3, iv: &WIntervalChainN3, out: &mut Vec<u8>) {
    write_rat(out, &iv.lo);
    write_rat(out, &iv.hi);
    write_usize(out, iv.hw_table.len());
    for hw in &iv.hw_table {
        enc_hw_entry(&mut tbl.base, hw, out);
    }
    write_usize(out, iv.rpp_table.len());
    for rpp in &iv.rpp_table {
        enc_rpp_n3_entry(rpp, out);
    }
    write_usize(out, iv.cells.len());
    for c in &iv.cells {
        enc_cell_chain_n3(tbl, c, out);
    }
    enc_cell_chain_n3(tbl, &iv.overflow_cell, out);
}

fn enc_tail_layer_n3(tbl: &mut ShardTablesN3, lay: &WTailLayerN3, out: &mut Vec<u8>) {
    write_usize(out, lay.s_cut);
    write_rat(out, &lay.w_cut);
    write_bool(out, lay.close_tail_le);
    write_usize(out, lay.chains.len());
    for iv in &lay.chains {
        enc_interval_n3(tbl, iv, out);
    }
}

fn enc_region_n3(tbl: &mut ShardTablesN3, reg: &WRegionN3, out: &mut Vec<u8>) {
    write_rat(out, &reg.lo);
    write_rat(out, &reg.hi);
    write_usize(out, reg.layers.len());
    for lay in &reg.layers {
        enc_tail_layer_n3(tbl, lay, out);
    }
}

pub fn encode_n3_shard(regions: &[&WRegionN3]) -> EncodedShard {
    let mut tbl = ShardTablesN3::default();
    let mut body = Vec::with_capacity(65536);
    let mut bounds = Vec::with_capacity(regions.len());
    write_usize(&mut body, regions.len());
    for reg in regions {
        bounds.push((reg.lo.clone(), reg.hi.clone()));
        enc_region_n3(&mut tbl, reg, &mut body);
    }
    let mut out = Vec::with_capacity(body.len() + 16384);
    tbl.write_tables(&mut out);
    out.extend_from_slice(&body);
    EncodedShard { bytes: out, bounds }
}

/// Emit a complete Wave N3 `QCert3` suite (`StagedCellsN3Delta{k}{sfx}_*.lean` + `.cert` blobs)
/// targeting `QuarticN3Kernel` + `QuarticCertCodecN3`.
#[allow(clippy::too_many_arguments)]
pub fn emit_full_qcert3_suite(
    sieve_dir: &Path,
    cfg: &KConfig,
    caps_mod: &str,
    caps_ident: &str,
    suffix: &str,
    b_target: &BigRat,
    nq_floor: &BigUint,
    nq_cert: &RatLogCert,
    rounds: &[SolvedRound],
    prime_certs: &[PrimeCert],
) -> Result<(usize, usize), String> {
    let k = cfg.k;
    let n = cfg.n;
    let r_hi = cfg.r_hi;
    let d_base = cfg.d_base;
    let sfx = if suffix.is_empty() {
        String::new()
    } else if suffix.starts_with('_') {
        suffix.to_string()
    } else {
        format!("_{}", suffix)
    };
    let mod_prefix = format!("StagedCellsN3Delta{}{}", k, sfx);
    let cert_dir_name = format!("CertDataN3_{}{}", k, sfx);
    let cert_dir = sieve_dir.join(&cert_dir_name);
    fs::create_dir_all(&cert_dir).map_err(|e| format!("mkdir {:?}: {}", cert_dir, e))?;

    let facs_s = format!(
        "[{}]",
        cfg.facs
            .iter()
            .map(|(p, e)| format!("({}, {})", p, e))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let extra_open = if caps_mod == "GenumCapsN2" {
        String::new()
    } else {
        format!(" LonelyRunner.{}", caps_mod)
    };
    let spec_ns = spec_cone_ns(&cfg.v5_mod);
    let base_lean = format!(
        r#"import LonelyRunner.Sieve.QuarticN3Kernel
import LonelyRunner.Sieve.{v5_mod}
import LonelyRunner.Sieve.{caps_mod}

namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2{extra_open}
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.{spec_ns}
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticN3Kernel

def capN3_{n} (r a : ℕ) : ℕ :=
  min ({spec_ns}.{v5_def} r a)
    (capFromList {caps_mod}.{caps_ident} {spec_ns}.{v5_def} r a)

theorem hasCapSound_capN3_{n}
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident}) :
    HasCapSound {n} capN3_{n} :=
  hasCapSound_min {spec_ns}.{v5_sound}
    (hasCapSound_of_hasRelationCellCaps hgen {spec_ns}.{v5_sound})

def B_target_n3_{n} : ℚ := {b_target}
def facs_n3_{n} : List (ℕ × ℕ) := {facs_s}
theorem facs_n3_{n}_ok : checkDvdFacs {d_base} facs_n3_{n} = true := by native_decide
def NQ_floor_n3_{n} : ℕ := {nq_floor}
def nqFloorCert_n3_{n} : RatLogCert := ⟨{nq_m}, {nq_t}, {nq_r}⟩
theorem nqFloorCert_n3_{n}_ok : checkRatLogCert 2 (({d_base} * NQ_floor_n3_{n} : ℕ) : ℚ) B_target_n3_{n} nqFloorCert_n3_{n} = true := by native_decide
def pddCtx_n3_{n} : Option (ℕ × List (ℕ × ℕ)) := some (NQ_floor_n3_{n}, facs_n3_{n})

end LonelyRunner.{mod_prefix}
"#,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        mod_prefix = mod_prefix,
        extra_open = extra_open,
        spec_ns = spec_ns,
        n = n,
        v5_mod = cfg.v5_mod,
        v5_def = cfg.v5_def,
        v5_sound = cfg.v5_sound,
        b_target = b_target.to_lean_str(),
        facs_s = facs_s,
        d_base = d_base,
        nq_floor = nq_floor.to_dec_string(),
        nq_m = nq_cert.m,
        nq_t = nq_cert.t,
        nq_r = nq_cert.r_rem.to_lean_str(),
    );
    fs::write(sieve_dir.join(format!("{}_Base.lean", mod_prefix)), base_lean)
        .map_err(|e| format!("write Base.lean: {}", e))?;

    let mut all_chunk_names: Vec<String> = Vec::new();
    let mut chunks_by_round: Vec<Vec<String>> = vec![Vec::new(); rounds.len()];
    let mut total_cert_bytes = 0usize;

    for (r_idx, rd) in rounds.iter().enumerate() {
        let pfx = if rd.is_boost { "B" } else { "N" };
        let shards: Vec<EncodedShard> = rd
            .regions
            .iter()
            .map(|reg| match reg {
                SolvedRegion::N3(r3) => encode_n3_shard(&[r3]),
                _ => panic!("emit_full_qcert3_suite expects SolvedRegion::N3"),
            })
            .collect();

        let mut groups: Vec<Vec<usize>> = Vec::new();
        let mut cur: Vec<usize> = Vec::new();
        let mut cur_bytes = 0usize;
        for (si, sh) in shards.iter().enumerate() {
            if !cur.is_empty() && cur_bytes + sh.bytes.len() > MAX_CHUNK_CERT_BYTES {
                groups.push(cur);
                cur = Vec::new();
                cur_bytes = 0;
            }
            cur.push(si);
            cur_bytes += sh.bytes.len();
        }
        if !cur.is_empty() {
            groups.push(cur);
        }

        let multi = groups.len() > 1;
        let bp_s = match &rd.b_prior {
            None => "none".to_string(),
            Some(b) => format!("(some {})", b.to_lean_str()),
        };
        let bs_s = rd.b_scen.to_lean_str();
        let br_s = rd.b_round.to_lean_str();

        for (gi, grp) in groups.into_iter().enumerate() {
            let cname = if multi {
                format!("{}{:02}{}", pfx, r_idx, chunk_suffix(gi))
            } else {
                format!("{}{:02}", pfx, r_idx)
            };
            let sh_refs: Vec<&EncodedShard> = grp.iter().map(|&i| &shards[i]).collect();
            let (blob, bounds) = build_chunk_blob(&sh_refs);
            total_cert_bytes += blob.len();

            let cert_rel = format!("{}/{}.cert", cert_dir_name, cname);
            fs::write(sieve_dir.join(&cert_rel), &blob)
                .map_err(|e| format!("write {}: {}", cert_rel, e))?;

            let h = fnv1a_64(&blob);
            let lean = format!(
                r#"import LonelyRunner.Sieve.{mod_prefix}_Base
import LonelyRunner.Sieve.QuarticCertCodecN3

-- cert-hash: {cname}={h:016x}

namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_{cname} : String := include_str "{cert_rel}"
def bounds_{cname} : List (ℚ × ℚ) := {bounds}

theorem chunk_{cname}_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_{cname} ∧
      ∀ sh ∈ shards, sh.check {n} {r_hi} capN3_{n} {bp_s} {bs_s} {br_s} pddCtx_n3_{n} = true :=
  checkDecodedN3Shards_sound (blob := blob_{cname}) (by native_decide)

end LonelyRunner.{mod_prefix}
"#,
                mod_prefix = mod_prefix,
                cname = cname,
                h = h,
                cert_rel = cert_rel,
                bounds = format_bounds_lean(&bounds),
                n = n,
                r_hi = r_hi,
                bp_s = bp_s,
                bs_s = bs_s,
                br_s = br_s,
            );
            fs::write(sieve_dir.join(format!("{}_{}.lean", mod_prefix, cname)), lean)
                .map_err(|e| format!("write chunk {}.lean: {}", cname, e))?;
            all_chunk_names.push(cname.clone());
            chunks_by_round[r_idx].push(cname);
        }
    }

    // Aggregator module
    let mut agg = String::new();
    agg.push_str(&format!("import LonelyRunner.Sieve.{}_Base\n", mod_prefix));
    agg.push_str("import LonelyRunner.Sieve.QuarticCertCodecN3\n");
    for cn in &all_chunk_names {
        agg.push_str(&format!("import LonelyRunner.Sieve.{}_{}\n", mod_prefix, cn));
    }
    agg.push_str(&format!(
        r#"
namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

"#,
        mod_prefix = mod_prefix
    ));

    for (r_idx, rd) in rounds.iter().enumerate() {
        let cnames = &chunks_by_round[r_idx];
        let bounds_expr = cnames
            .iter()
            .map(|c| format!("bounds_{}", c))
            .collect::<Vec<_>>()
            .join(" ++ ");
        let mut proof_expr = format!("chunk_{}_valid", cnames[0]);
        for c in &cnames[1..] {
            proof_expr = format!("exists_n3Shards_append ({}) chunk_{}_valid", proof_expr, c);
        }
        let bp_s = match &rd.b_prior {
            None => "none".to_string(),
            Some(b) => format!("(some {})", b.to_lean_str()),
        };
        agg.push_str(&format!(
            "def bounds_r{idx} : List (ℚ × ℚ) := {bexpr}\n\
             theorem cover_r{idx}_ok : checkWCoverQuartic {n} bounds_r{idx} = true := by native_decide\n\
             theorem round_r{idx}_exists : ∃ rd : N3ShardedRound, rd.B_round = {br} ∧ N3ShardedRoundValid {n} capN3_{n} pddCtx_n3_{n} {bp} rd :=\n  \
               exists_n3ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r{idx}_ok ({pexpr})\n\n",
            n = n,
            idx = r_idx,
            bexpr = bounds_expr,
            br = rd.b_round.to_lean_str(),
            bp = bp_s,
            pexpr = proof_expr,
        ));
    }

    if !rounds.is_empty() {
        agg.push_str(&format!(
            "theorem rounds_n3_{n}_exists :\n    ∃ rds : List N3ShardedRound,\n      N3ShardedLadderValid {n} capN3_{n} pddCtx_n3_{n} B_target_n3_{n} none rds := by\n",
            n = n
        ));
        for i in 0..rounds.len() {
            agg.push_str(&format!("  rcases round_r{i}_exists with ⟨r{i}, hr{i}, hv{i}⟩\n", i = i));
        }
        let rlist = (0..rounds.len()).map(|i| format!("r{}", i)).collect::<Vec<_>>().join(", ");
        agg.push_str(&format!("  refine ⟨[{}], hv0, ?_⟩\n", rlist));
        for i in 0..(rounds.len() - 1) {
            agg.push_str(&format!("  rw [hr{}]; refine ⟨hv{}, ?_⟩\n", i, i + 1));
        }
        agg.push_str(&format!("  rw [hr{}]; first | exact le_rfl | decide\n\n", rounds.len() - 1));
    }

    agg.push_str(&format!(
        r#"private theorem nqFloor_n3_{n}_le_prod (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base}) (hB : B_target_n3_{n} ≤ pc.B_cert) (hchk : pc.check = true) :
    NQ_floor_n3_{n} ≤ pc.primes.prod := by
  have hlt1 : Real.log (({d_base} * NQ_floor_n3_{n} : ℕ) : ℝ) < (B_target_n3_{n} : ℝ) := by
    have h := Staged.half_mul_log_lt_of_checkRatLogCert nqFloorCert_n3_{n}_ok; simpa using h
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hchk
  have hprod : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by simpa using List.prod_toFinset id hpc.1
  have hgt : (B_target_n3_{n} : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB) hpc.2.2.2; rwa [hpcD, hprod] at h1
  have hlog_lt : Real.log (({d_base} * NQ_floor_n3_{n} : ℕ) : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := lt_trans hlt1 hgt
  have hpos1 : (0 : ℝ) < (({d_base} * NQ_floor_n3_{n} : ℕ) : ℝ) := by unfold NQ_floor_n3_{n}; positivity
  have hpos2 : (0 : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (({d_base} * pc.primes.prod : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, Real.log_zero] at hgt; have hbp : (0 : ℝ) < (B_target_n3_{n} : ℝ) := by unfold B_target_n3_{n}; norm_num
    linarith
  have hmul_lt : (({d_base} * NQ_floor_n3_{n} : ℕ) : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle; linarith [Real.log_le_log hpos2 hle]
  have hmul_nat : {d_base} * NQ_floor_n3_{n} < {d_base} * pc.primes.prod := by exact_mod_cast hmul_lt
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_nat)

theorem lonelyRunnerPosInt_N3_{n}_of_primeCert
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base})
    (hB_cert : B_target_n3_{n} ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by
  rcases rounds_n3_{n}_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_n3_ladder_primeCert (by omega) hprev capN3_{n} (hasCapSound_capN3_{n} hgen)
    rn B_target_n3_{n} pc facs_n3_{n} hprime (hpcD ▸ facs_n3_{n}_ok) hB_cert
    (n3ShardedLadderValid_mono_pdd (nqFloor_n3_{n}_le_prod pc hpcD hB_cert hprime) hrn)
    hD hq

theorem lonelyRunnerPosInt_N3_{n}_of_primeCert_noImproper
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base})
    (hB_cert : B_target_n3_{n} ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin {n} → ℕ, ¬ isImproper ({n} + 1) q w) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by
  rcases rounds_n3_{n}_exists with ⟨rn, hrn⟩
  exact lonelyRunnerPosInt_of_n3_ladder_primeCert_noImproper (by omega) hprev capN3_{n} (hasCapSound_capN3_{n} hgen)
    rn B_target_n3_{n} pc facs_n3_{n} hprime (hpcD ▸ facs_n3_{n}_ok) hB_cert
    (n3ShardedLadderValid_mono_pdd (nqFloor_n3_{n}_le_prod pc hpcD hB_cert hprime) hrn)
    hD hnoImp

"#,
        n = n,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        d_base = d_base,
    ));

    for pcd in prime_certs {
        let ps_s = format!(
            "[{}]",
            pcd.primes.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(", ")
        );
        agg.push_str(&format!(
            r#"def primes_n3_{n}_{lbl} : List ℕ := {ps_s}
def primeCert_n3_{n}_{lbl} : W17QuarticPrimeCert :=
  ⟨{d_base}, {b_cert}, primes_n3_{n}_{lbl}, {mc}, {kc}, {cc}, {dc}, {modulus}⟩
theorem primeCert_n3_{n}_{lbl}_ok : primeCert_n3_{n}_{lbl}.check = true := by native_decide
theorem lonelyRunnerPosInt_N3_{n}_{lbl}
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → {d_base} ∣ speedProd v)
    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n3_{n}_{lbl}.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
  lonelyRunnerPosInt_N3_{n}_of_primeCert hprev hgen primeCert_n3_{n}_{lbl} rfl le_rfl primeCert_n3_{n}_{lbl}_ok hD hq

"#,
            n = n,
            lbl = pcd.label,
            ps_s = ps_s,
            d_base = pcd.d_base,
            b_cert = pcd.b_cert.to_lean_str(),
            mc = pcd.pdd.m_c,
            kc = pcd.pdd.k_c,
            cc = pcd.pdd.c_c,
            dc = pcd.pdd.d_c,
            modulus = pcd.modulus.to_dec_string(),
            caps_mod = caps_mod,
            caps_ident = caps_ident,
        ));
    }

    agg.push_str(&format!("end LonelyRunner.{}\n", mod_prefix));
    fs::write(sieve_dir.join(format!("{}.lean", mod_prefix)), agg)
        .map_err(|e| format!("write aggregator: {}", e))?;

    Ok((all_chunk_names.len(), total_cert_bytes))
}

#[allow(clippy::too_many_arguments)]
pub fn emit_single_region_test_n3(
    out_dir: &Path,
    cfg: &KConfig,
    caps_mod: &str,
    caps_ident: &str,
    b_prior: Option<&BigRat>,
    b_scen: &BigRat,
    b_round: &BigRat,
    nq_floor: &BigUint,
    reg: &SolvedRegion,
) -> Result<(String, usize), String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir {:?}: {}", out_dir, e))?;
    let sh = match reg {
        SolvedRegion::N3(r3) => encode_n3_shard(&[r3]),
        _ => return Err("emit_single_region_test_n3 expects SolvedRegion::N3".to_string()),
    };
    let (blob, bounds) = build_chunk_blob(&[&sh]);
    let cert_path = out_dir.join("test_region.cert");
    fs::write(&cert_path, &blob).map_err(|e| format!("write {:?}: {}", cert_path, e))?;

    let n = cfg.n;
    let r_hi = cfg.r_hi;
    let facs_s = format!(
        "[{}]",
        cfg.facs
            .iter()
            .map(|(p, e)| format!("({}, {})", p, e))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let bp_s = match b_prior {
        None => "none".to_string(),
        Some(b) => format!("(some {})", b.to_lean_str()),
    };
    let extra_open = if caps_mod == "GenumCapsN2" {
        String::new()
    } else {
        format!(" LonelyRunner.{}", caps_mod)
    };
    let spec_ns = spec_cone_ns(&cfg.v5_mod);
    let lean = format!(
        r#"import LonelyRunner.Sieve.QuarticN3Kernel
import LonelyRunner.Sieve.{v5_mod}
import LonelyRunner.Sieve.{caps_mod}
import LonelyRunner.Sieve.QuarticCertCodecN3

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2{extra_open}
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.{spec_ns}
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticN3Kernel
open LonelyRunner.QuarticCertCodecN3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def capN3_test (r a : ℕ) : ℕ :=
  min ({spec_ns}.{v5_def} r a)
    (capFromList {caps_mod}.{caps_ident} {spec_ns}.{v5_def} r a)

private def pddCtx_test : Option (ℕ × List (ℕ × ℕ)) :=
  some ({nq_floor}, {facs_s})

private def blob_test : String := include_str "test_region.cert"
def bounds_test : List (ℚ × ℚ) := {bounds}

theorem test_region_valid :
    ∃ shards : List N3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_test ∧
      ∀ sh ∈ shards, sh.check {n} {r_hi} capN3_test {bp_s} {bs_s} {br_s} pddCtx_test = true :=
  checkDecodedN3Shards_sound (blob := blob_test) (by native_decide)
"#,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        extra_open = extra_open,
        spec_ns = spec_ns,
        v5_mod = cfg.v5_mod,
        v5_def = cfg.v5_def,
        nq_floor = nq_floor.to_dec_string(),
        facs_s = facs_s,
        bounds = format_bounds_lean(&bounds),
        n = n,
        r_hi = r_hi,
        bp_s = bp_s,
        bs_s = b_scen.to_lean_str(),
        br_s = b_round.to_lean_str(),
    );
    let lean_path = out_dir.join("TestRegion.lean");
    fs::write(&lean_path, lean).map_err(|e| format!("write {:?}: {}", lean_path, e))?;
    Ok((lean_path.to_string_lossy().to_string(), blob.len()))
}

// ============================================================================
// 5. QCert3Deep Wire-Format Encoder & Direct Lean Emitters (`QuarticCertCodecN3Deep`)
// ============================================================================

fn enc_rpp_n3_rank2_cell_deep(c: &RppN3Rank2CellDeep, out: &mut Vec<u8>) {
    match c {
        RppN3Rank2CellDeep::Base(cell) => {
            write_u64(out, 0);
            enc_rpp_n2_cell(cell, out);
        }
        RppN3Rank2CellDeep::Sharp {
            c: cell,
            m1_drop,
            use_max_card,
        } => {
            write_u64(out, 1);
            enc_rpp_n2_cell(cell, out);
            write_rat(out, m1_drop);
            write_bool(out, *use_max_card);
        }
    }
}

fn enc_rpp_n3_rank2_entry_deep(e: &RppN3Rank2EntryDeep, out: &mut Vec<u8>) {
    write_usize(out, e.k_g);
    write_usize(out, e.cells_a.len());
    for c in &e.cells_a {
        enc_rpp_n3_rank2_cell_deep(c, out);
    }
    write_usize(out, e.cells_b.len());
    for c in &e.cells_b {
        enc_rpp_n3_rank2_cell_deep(c, out);
    }
}

fn enc_rpp_n3_rank3_cell_deep(c: &RppN3Rank3CellDeep, out: &mut Vec<u8>) {
    match c {
        RppN3Rank3CellDeep::Base(cell) => {
            write_u64(out, 0);
            enc_rpp_n2_cell(cell, out);
        }
        RppN3Rank3CellDeep::Sharp {
            c: cell,
            m1_drop,
            use_max_card,
        } => {
            write_u64(out, 1);
            enc_rpp_n2_cell(cell, out);
            write_rat(out, m1_drop);
            write_bool(out, *use_max_card);
        }
    }
}

fn enc_rpp_n3_rank3_entry_deep(e: &RppN3Rank3EntryDeep, out: &mut Vec<u8>) {
    write_usize(out, e.k_h);
    write_usize(out, e.cells_a.len());
    for c in &e.cells_a {
        enc_rpp_n3_rank3_cell_deep(c, out);
    }
    write_usize(out, e.cells_b.len());
    for c in &e.cells_b {
        enc_rpp_n3_rank3_cell_deep(c, out);
    }
}

fn enc_rpp_n3_sjm3_wf_cell(c: &RppN3Sjm3WfCell, out: &mut Vec<u8>) {
    match c {
        RppN3Sjm3WfCell::Iso { w_lo, w_hi, lam } => {
            write_u64(out, 0);
            write_rat(out, w_lo);
            write_rat(out, w_hi);
            write_rat(out, lam);
        }
        RppN3Sjm3WfCell::Aniso3Sjm3(cell) => {
            write_u64(out, 1);
            enc_rpp_n2_cell(cell, out);
        }
    }
}

fn enc_rpp_n3_deep_coloop_row(r: &RppN3DeepColoopRow, out: &mut Vec<u8>) {
    write_usize(out, r.cells_a.len());
    for c in &r.cells_a {
        enc_coloop_wf_cell(c, out);
    }
    write_usize(out, r.cells_b.len());
    for c in &r.cells_b {
        enc_coloop_wf_cell(c, out);
    }
    write_usize(out, r.s2_skip);
    write_usize(out, r.s2_rank2.len());
    for r2 in &r.s2_rank2 {
        enc_rpp_n3_rank2_entry_deep(r2, out);
    }
    write_usize(out, r.s3_skip);
    write_usize(out, r.s3_rank3.len());
    for r3 in &r.s3_rank3 {
        enc_rpp_n3_rank3_entry_deep(r3, out);
    }
    write_bool(out, r.rank3_first);
}

fn enc_rpp_n3_deep_sjm3_row(r: &RppN3DeepSjm3Row, out: &mut Vec<u8>) {
    write_usize(out, r.cells_a.len());
    for c in &r.cells_a {
        enc_rpp_n3_sjm3_wf_cell(c, out);
    }
    write_usize(out, r.cells_b.len());
    for c in &r.cells_b {
        enc_rpp_n3_sjm3_wf_cell(c, out);
    }
    write_usize(out, r.s2_skip);
    write_usize(out, r.s2_rank2.len());
    for r2 in &r.s2_rank2 {
        enc_rpp_n3_rank2_entry_deep(r2, out);
    }
    write_usize(out, r.s3_skip);
    write_usize(out, r.s3_rank3.len());
    for r3 in &r.s3_rank3 {
        enc_rpp_n3_rank3_entry_deep(r3, out);
    }
    write_bool(out, r.rank3_first);
}

fn enc_rpp_n3_deep_sjm2_row(r: &RppN3DeepSjm2Row, out: &mut Vec<u8>) {
    write_usize(out, r.cells_a.len());
    for c in &r.cells_a {
        enc_rpp_n3_wf_cell(c, out);
    }
    write_usize(out, r.cells_b.len());
    for c in &r.cells_b {
        enc_rpp_n3_wf_cell(c, out);
    }
    write_usize(out, r.s2_skip);
    write_usize(out, r.s2_rank2.len());
    for r2 in &r.s2_rank2 {
        enc_rpp_n3_rank2_entry_deep(r2, out);
    }
}

fn enc_rpp_n3_deep_entry(e: &QuarticRppN3DeepEntry, out: &mut Vec<u8>) {
    match e {
        QuarticRppN3DeepEntry::N3(n3e) => enc_rpp_n3_entry(n3e, out),
        QuarticRppN3DeepEntry::AnisoN3Deep {
            j,
            s_max,
            r_rad,
            r_t3w_sq,
            s0_skip2,
            s0_rank2,
            s0_skip3,
            s0_rank3,
            s0_rank3_first,
            coloop_rows,
            sjm3_row,
            sjm2_row,
            sjm1_row,
        } => {
            write_u64(out, 3);
            write_usize(out, *j);
            write_usize(out, *s_max);
            write_rat(out, r_rad);
            write_rat(out, r_t3w_sq);
            write_usize(out, *s0_skip2);
            write_usize(out, s0_rank2.len());
            for r2 in s0_rank2 {
                enc_rpp_n3_rank2_entry_deep(r2, out);
            }
            write_usize(out, *s0_skip3);
            write_usize(out, s0_rank3.len());
            for r3 in s0_rank3 {
                enc_rpp_n3_rank3_entry_deep(r3, out);
            }
            write_bool(out, *s0_rank3_first);
            write_usize(out, coloop_rows.len());
            for cr in coloop_rows {
                enc_rpp_n3_deep_coloop_row(cr, out);
            }
            match sjm3_row {
                None => write_u64(out, 0),
                Some(r) => {
                    write_u64(out, 1);
                    enc_rpp_n3_deep_sjm3_row(r, out);
                }
            }
            match sjm2_row {
                None => write_u64(out, 0),
                Some(r) => {
                    write_u64(out, 1);
                    enc_rpp_n3_deep_sjm2_row(r, out);
                }
            }
            match sjm1_row {
                None => write_u64(out, 0),
                Some(wp) => {
                    write_u64(out, 1);
                    enc_rpp_n3_wf_pair(wp, out);
                }
            }
        }
    }
}

fn enc_interval_n3_deep(tbl: &mut ShardTablesN3, iv: &WIntervalChainN3Deep, out: &mut Vec<u8>) {
    write_rat(out, &iv.lo);
    write_rat(out, &iv.hi);
    write_usize(out, iv.hw_table.len());
    for hw in &iv.hw_table {
        enc_hw_entry(&mut tbl.base, hw, out);
    }
    write_usize(out, iv.rpp_table.len());
    for rpp in &iv.rpp_table {
        enc_rpp_n3_deep_entry(rpp, out);
    }
    write_usize(out, iv.cells.len());
    for c in &iv.cells {
        enc_cell_chain_n3(tbl, c, out);
    }
    enc_cell_chain_n3(tbl, &iv.overflow_cell, out);
}

fn enc_tail_layer_n3_deep(tbl: &mut ShardTablesN3, lay: &WTailLayerN3Deep, out: &mut Vec<u8>) {
    write_usize(out, lay.s_cut);
    write_rat(out, &lay.w_cut);
    write_bool(out, lay.close_tail_le);
    write_usize(out, lay.chains.len());
    for iv in &lay.chains {
        enc_interval_n3_deep(tbl, iv, out);
    }
}

fn enc_region_n3_deep(tbl: &mut ShardTablesN3, reg: &WRegionN3Deep, out: &mut Vec<u8>) {
    write_rat(out, &reg.lo);
    write_rat(out, &reg.hi);
    write_usize(out, reg.layers.len());
    for lay in &reg.layers {
        enc_tail_layer_n3_deep(tbl, lay, out);
    }
}

pub fn encode_n3_deep_shard(regions: &[&WRegionN3Deep]) -> EncodedShard {
    let mut tbl = ShardTablesN3::default();
    let mut body = Vec::with_capacity(65536);
    let mut bounds = Vec::with_capacity(regions.len());
    write_usize(&mut body, regions.len());
    for reg in regions {
        bounds.push((reg.lo.clone(), reg.hi.clone()));
        enc_region_n3_deep(&mut tbl, reg, &mut body);
    }
    let mut out = Vec::with_capacity(body.len() + 16384);
    tbl.write_tables(&mut out);
    out.extend_from_slice(&body);
    EncodedShard { bytes: out, bounds }
}

/// Emit a complete Wave N3-W2 `QCert3Deep` suite (`StagedCellsN3DeepDelta{k}{sfx}_*.lean` + `.cert` blobs)
/// targeting `QuarticN3DeepKernel` + `QuarticCertCodecN3Deep`.
#[allow(clippy::too_many_arguments)]
pub fn emit_full_qcert3_deep_suite(
    sieve_dir: &Path,
    cfg: &KConfig,
    caps_mod: &str,
    caps_ident: &str,
    suffix: &str,
    b_target: &BigRat,
    nq_floor: &BigUint,
    nq_cert: &RatLogCert,
    rounds: &[SolvedRound],
    prime_certs: &[PrimeCert],
    base_lcm_pdd: bool,
) -> Result<(usize, usize), String> {
    let k = cfg.k;
    let n = cfg.n;
    let r_hi = cfg.r_hi;
    let d_base = cfg.d_base;
    let sfx = if suffix.is_empty() {
        String::new()
    } else if suffix.starts_with('_') {
        suffix.to_string()
    } else {
        format!("_{}", suffix)
    };
    let mod_prefix = format!("StagedCellsN3DeepDelta{}{}", k, sfx);
    let cert_dir_name = format!("CertDataN3Deep_{}{}", k, sfx);
    let cert_dir = sieve_dir.join(&cert_dir_name);
    fs::create_dir_all(&cert_dir).map_err(|e| format!("mkdir {:?}: {}", cert_dir, e))?;

    let facs_s = format!(
        "[{}]",
        cfg.facs
            .iter()
            .map(|(p, e)| format!("({}, {})", p, e))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let extra_open = if caps_mod == "GenumCapsN2" {
        String::new()
    } else {
        format!(" LonelyRunner.{}", caps_mod)
    };
    let d0_base = base_lcm_for_n(n);
    let pdd_ctx_def = if base_lcm_pdd {
        format!("some (NQ_floor_n3deep_{n} * {d0_base}, [])", n = n, d0_base = d0_base)
    } else {
        format!("some (NQ_floor_n3deep_{n}, facs_n3deep_{n})", n = n)
    };
    let spec_ns = spec_cone_ns(&cfg.v5_mod);
    let base_lean = format!(
        r#"import LonelyRunner.Sieve.QuarticN3DeepKernel
import LonelyRunner.Sieve.{v5_mod}
import LonelyRunner.Sieve.{caps_mod}

namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2{extra_open}
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.{spec_ns}
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticN3Kernel
open LonelyRunner.QuarticN3DeepKernel

def capN3Deep_{n} (r a : ℕ) : ℕ :=
  min ({spec_ns}.{v5_def} r a)
    (capFromList {caps_mod}.{caps_ident} {spec_ns}.{v5_def} r a)

theorem hasCapSound_capN3Deep_{n}
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident}) :
    HasCapSound {n} capN3Deep_{n} :=
  hasCapSound_min {spec_ns}.{v5_sound}
    (hasCapSound_of_hasRelationCellCaps hgen {spec_ns}.{v5_sound})

def B_target_n3deep_{n} : ℚ := {b_target}
def facs_n3deep_{n} : List (ℕ × ℕ) := {facs_s}
theorem facs_n3deep_{n}_ok : checkDvdFacs {d_base} facs_n3deep_{n} = true := by native_decide
def NQ_floor_n3deep_{n} : ℕ := {nq_floor}
def nqFloorCert_n3deep_{n} : RatLogCert := ⟨{nq_m}, {nq_t}, {nq_r}⟩
theorem nqFloorCert_n3deep_{n}_ok : checkRatLogCert 2 (({d_base} * NQ_floor_n3deep_{n} : ℕ) : ℚ) B_target_n3deep_{n} nqFloorCert_n3deep_{n} = true := by native_decide
def pddCtx_n3deep_{n} : Option (ℕ × List (ℕ × ℕ)) := {pdd_ctx_def}

end LonelyRunner.{mod_prefix}
"#,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        mod_prefix = mod_prefix,
        extra_open = extra_open,
        spec_ns = spec_ns,
        n = n,
        v5_mod = cfg.v5_mod,
        v5_def = cfg.v5_def,
        v5_sound = cfg.v5_sound,
        b_target = b_target.to_lean_str(),
        facs_s = facs_s,
        d_base = d_base,
        nq_floor = nq_floor.to_dec_string(),
        nq_m = nq_cert.m,
        nq_t = nq_cert.t,
        nq_r = nq_cert.r_rem.to_lean_str(),
        pdd_ctx_def = pdd_ctx_def,
    );
    fs::write(sieve_dir.join(format!("{}_Base.lean", mod_prefix)), base_lean)
        .map_err(|e| format!("write Base.lean: {}", e))?;

    let mut all_chunk_names: Vec<String> = Vec::new();
    let mut chunks_by_round: Vec<Vec<String>> = vec![Vec::new(); rounds.len()];
    let mut total_cert_bytes = 0usize;

    for (r_idx, rd) in rounds.iter().enumerate() {
        let pfx = if rd.is_boost { "B" } else { "N" };
        let shards: Vec<EncodedShard> = rd
            .regions
            .iter()
            .map(|reg| match reg {
                SolvedRegion::N3Deep(r3d) => encode_n3_deep_shard(&[r3d]),
                _ => panic!("emit_full_qcert3_deep_suite expects SolvedRegion::N3Deep"),
            })
            .collect();

        let mut groups: Vec<Vec<usize>> = Vec::new();
        let mut cur: Vec<usize> = Vec::new();
        let mut cur_bytes = 0usize;
        for (si, sh) in shards.iter().enumerate() {
            if !cur.is_empty() && cur_bytes + sh.bytes.len() > MAX_CHUNK_CERT_BYTES {
                groups.push(cur);
                cur = Vec::new();
                cur_bytes = 0;
            }
            cur.push(si);
            cur_bytes += sh.bytes.len();
        }
        if !cur.is_empty() {
            groups.push(cur);
        }

        let multi = groups.len() > 1;
        let bp_s = match &rd.b_prior {
            None => "none".to_string(),
            Some(b) => format!("(some {})", b.to_lean_str()),
        };
        let bs_s = rd.b_scen.to_lean_str();
        let br_s = rd.b_round.to_lean_str();

        for (gi, grp) in groups.into_iter().enumerate() {
            let cname = if multi {
                format!("{}{:02}{}", pfx, r_idx, chunk_suffix(gi))
            } else {
                format!("{}{:02}", pfx, r_idx)
            };
            let sh_refs: Vec<&EncodedShard> = grp.iter().map(|&i| &shards[i]).collect();
            let (blob, bounds) = build_chunk_blob(&sh_refs);
            total_cert_bytes += blob.len();

            let cert_rel = format!("{}/{}.cert", cert_dir_name, cname);
            fs::write(sieve_dir.join(&cert_rel), &blob)
                .map_err(|e| format!("write {}: {}", cert_rel, e))?;

            let h = fnv1a_64(&blob);
            let lean = format!(
                r#"import LonelyRunner.Sieve.{mod_prefix}_Base
import LonelyRunner.Sieve.QuarticCertCodecN3Deep

-- cert-hash: {cname}={h:016x}

namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.QuarticN3DeepKernel LonelyRunner.QuarticCertCodecN3Deep

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_{cname} : String := include_str "{cert_rel}"
def bounds_{cname} : List (ℚ × ℚ) := {bounds}

theorem chunk_{cname}_valid :
    ∃ shards : List N3DeepShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_{cname} ∧
      ∀ sh ∈ shards, sh.check {n} {r_hi} capN3Deep_{n} {bp_s} {bs_s} {br_s} pddCtx_n3deep_{n} = true :=
  checkDecodedN3DeepShards_sound (blob := blob_{cname}) (by native_decide)

end LonelyRunner.{mod_prefix}
"#,
                mod_prefix = mod_prefix,
                cname = cname,
                h = h,
                cert_rel = cert_rel,
                bounds = format_bounds_lean(&bounds),
                n = n,
                r_hi = r_hi,
                bp_s = bp_s,
                bs_s = bs_s,
                br_s = br_s,
            );
            fs::write(sieve_dir.join(format!("{}_{}.lean", mod_prefix, cname)), lean)
                .map_err(|e| format!("write chunk {}.lean: {}", cname, e))?;
            all_chunk_names.push(cname.clone());
            chunks_by_round[r_idx].push(cname);
        }
    }

    // Aggregator module
    let mut agg = String::new();
    agg.push_str(&format!("import LonelyRunner.Sieve.{}_Base\n", mod_prefix));
    agg.push_str("import LonelyRunner.Sieve.QuarticCertCodecN3Deep\n");
    if base_lcm_pdd {
        agg.push_str("import LonelyRunner.Sieve.BaseLcmPddN3\n");
    }
    for cn in &all_chunk_names {
        agg.push_str(&format!("import LonelyRunner.Sieve.{}_{}\n", mod_prefix, cn));
    }
    let extra_base_open = if base_lcm_pdd { " LonelyRunner.BaseLcmPddN3" } else { "" };
    agg.push_str(&format!(
        r#"
namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticN3DeepKernel
open LonelyRunner.QuarticCertCodecN3Deep{extra_base_open}

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

"#,
        mod_prefix = mod_prefix,
        extra_base_open = extra_base_open
    ));

    for (r_idx, rd) in rounds.iter().enumerate() {
        let cnames = &chunks_by_round[r_idx];
        let bounds_expr = cnames
            .iter()
            .map(|c| format!("bounds_{}", c))
            .collect::<Vec<_>>()
            .join(" ++ ");
        let mut proof_expr = format!("chunk_{}_valid", cnames[0]);
        for c in &cnames[1..] {
            proof_expr = format!("exists_n3DeepShards_append ({}) chunk_{}_valid", proof_expr, c);
        }
        let bp_s = match &rd.b_prior {
            None => "none".to_string(),
            Some(b) => format!("(some {})", b.to_lean_str()),
        };
        agg.push_str(&format!(
            "def bounds_r{idx} : List (ℚ × ℚ) := {bexpr}\n\
             theorem cover_r{idx}_ok : checkWCoverQuartic {n} bounds_r{idx} = true := by native_decide\n\
             theorem round_r{idx}_exists : ∃ rd : N3DeepShardedRound, rd.B_round = {br} ∧ N3DeepShardedRoundValid {n} capN3Deep_{n} pddCtx_n3deep_{n} {bp} rd :=\n  \
               exists_n3DeepShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r{idx}_ok ({pexpr})\n\n",
            n = n,
            idx = r_idx,
            bexpr = bounds_expr,
            br = rd.b_round.to_lean_str(),
            bp = bp_s,
            pexpr = proof_expr,
        ));
    }

    if !rounds.is_empty() {
        agg.push_str(&format!(
            "theorem rounds_n3deep_{n}_exists :\n    ∃ rds : List N3DeepShardedRound,\n      N3DeepShardedLadderValid {n} capN3Deep_{n} pddCtx_n3deep_{n} B_target_n3deep_{n} none rds := by\n",
            n = n
        ));
        for i in 0..rounds.len() {
            agg.push_str(&format!("  rcases round_r{i}_exists with ⟨r{i}, hr{i}, hv{i}⟩\n", i = i));
        }
        let rlist = (0..rounds.len()).map(|i| format!("r{}", i)).collect::<Vec<_>>().join(", ");
        agg.push_str(&format!("  refine ⟨[{}], hv0, ?_⟩\n", rlist));
        for i in 0..(rounds.len() - 1) {
            agg.push_str(&format!("  rw [hr{}]; refine ⟨hv{}, ?_⟩\n", i, i + 1));
        }
        agg.push_str(&format!("  rw [hr{}]; first | exact le_rfl | decide\n\n", rounds.len() - 1));
    }

    let prime_cert_call = if base_lcm_pdd {
        format!(
            "  exact lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_baseLcmPdd (by omega) hprev capN3Deep_{n} (hasCapSound_capN3Deep_{n} hgen)\n    rn B_target_n3deep_{n} pc {d0_base} hprime (by rw [baseLcm_{n}_eq]) (by rw [hpcD]; decide) hB_cert\n    (n3DeepShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nqFloor_n3deep_{n}_le_prod pc hpcD hB_cert hprime))) hrn)\n    hD hq",
            n = n, d0_base = d0_base
        )
    } else {
        format!(
            "  exact lonelyRunnerPosInt_of_n3Deep_ladder_primeCert (by omega) hprev capN3Deep_{n} (hasCapSound_capN3Deep_{n} hgen)\n    rn B_target_n3deep_{n} pc facs_n3deep_{n} hprime (hpcD ▸ facs_n3deep_{n}_ok) hB_cert\n    (n3DeepShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (nqFloor_n3deep_{n}_le_prod pc hpcD hB_cert hprime)) hrn)\n    hD hq",
            n = n
        )
    };
    let no_imp_call = if base_lcm_pdd {
        format!(
            "  exact lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_noImproper_baseLcmPdd (by omega) hprev capN3Deep_{n} (hasCapSound_capN3Deep_{n} hgen)\n    rn B_target_n3deep_{n} pc {d0_base} hprime (by rw [baseLcm_{n}_eq]) (by rw [hpcD]; decide) hB_cert\n    (n3DeepShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nqFloor_n3deep_{n}_le_prod pc hpcD hB_cert hprime))) hrn)\n    hD hnoImp",
            n = n, d0_base = d0_base
        )
    } else {
        format!(
            "  exact lonelyRunnerPosInt_of_n3Deep_ladder_primeCert_noImproper (by omega) hprev capN3Deep_{n} (hasCapSound_capN3Deep_{n} hgen)\n    rn B_target_n3deep_{n} pc facs_n3deep_{n} hprime (hpcD ▸ facs_n3deep_{n}_ok) hB_cert\n    (n3DeepShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (nqFloor_n3deep_{n}_le_prod pc hpcD hB_cert hprime)) hrn)\n    hD hnoImp",
            n = n
        )
    };
    agg.push_str(&format!(
        r#"private theorem nqFloor_n3deep_{n}_le_prod (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base}) (hB : B_target_n3deep_{n} ≤ pc.B_cert) (hchk : pc.check = true) :
    NQ_floor_n3deep_{n} ≤ pc.primes.prod := by
  have hlt1 : Real.log (({d_base} * NQ_floor_n3deep_{n} : ℕ) : ℝ) < (B_target_n3deep_{n} : ℝ) := by
    have h := Staged.half_mul_log_lt_of_checkRatLogCert nqFloorCert_n3deep_{n}_ok; simpa using h
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hchk
  have hprod : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by simpa using List.prod_toFinset id hpc.1
  have hgt : (B_target_n3deep_{n} : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB) hpc.2.2.2; rwa [hpcD, hprod] at h1
  have hlog_lt : Real.log (({d_base} * NQ_floor_n3deep_{n} : ℕ) : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := lt_trans hlt1 hgt
  have hpos1 : (0 : ℝ) < (({d_base} * NQ_floor_n3deep_{n} : ℕ) : ℝ) := by unfold NQ_floor_n3deep_{n}; positivity
  have hpos2 : (0 : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (({d_base} * pc.primes.prod : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, Real.log_zero] at hgt; have hbp : (0 : ℝ) < (B_target_n3deep_{n} : ℝ) := by unfold B_target_n3deep_{n}; norm_num
    linarith
  have hmul_lt : (({d_base} * NQ_floor_n3deep_{n} : ℕ) : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle; linarith [Real.log_le_log hpos2 hle]
  have hmul_nat : {d_base} * NQ_floor_n3deep_{n} < {d_base} * pc.primes.prod := by exact_mod_cast hmul_lt
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_nat)

theorem lonelyRunnerPosInt_N3Deep_{n}_of_primeCert
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base})
    (hB_cert : B_target_n3deep_{n} ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by
  rcases rounds_n3deep_{n}_exists with ⟨rn, hrn⟩
{prime_cert_call}

theorem lonelyRunnerPosInt_N3Deep_{n}_of_primeCert_noImproper
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base})
    (hB_cert : B_target_n3deep_{n} ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin {n} → ℕ, ¬ isImproper ({n} + 1) q w) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by
  rcases rounds_n3deep_{n}_exists with ⟨rn, hrn⟩
{no_imp_call}

"#,
        n = n,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        d_base = d_base,
        prime_cert_call = prime_cert_call,
        no_imp_call = no_imp_call,
    ));

    for pcd in prime_certs {
        let ps_s = format!(
            "[{}]",
            pcd.primes.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(", ")
        );
        agg.push_str(&format!(
            r#"def primes_n3deep_{n}_{lbl} : List ℕ := {ps_s}
def primeCert_n3deep_{n}_{lbl} : W17QuarticPrimeCert :=
  ⟨{d_base}, {b_cert}, primes_n3deep_{n}_{lbl}, {mc}, {kc}, {cc}, {dc}, {modulus}⟩
theorem primeCert_n3deep_{n}_{lbl}_ok : primeCert_n3deep_{n}_{lbl}.check = true := by native_decide
theorem lonelyRunnerPosInt_N3Deep_{n}_{lbl}
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → {d_base} ∣ speedProd v)
    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n3deep_{n}_{lbl}.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
  lonelyRunnerPosInt_N3Deep_{n}_of_primeCert hprev hgen primeCert_n3deep_{n}_{lbl} rfl le_rfl primeCert_n3deep_{n}_{lbl}_ok hD hq

"#,
            n = n,
            lbl = pcd.label,
            ps_s = ps_s,
            d_base = pcd.d_base,
            b_cert = pcd.b_cert.to_lean_str(),
            mc = pcd.pdd.m_c,
            kc = pcd.pdd.k_c,
            cc = pcd.pdd.c_c,
            dc = pcd.pdd.d_c,
            modulus = pcd.modulus.to_dec_string(),
            caps_mod = caps_mod,
            caps_ident = caps_ident,
        ));
    }

    agg.push_str(&format!("end LonelyRunner.{}\n", mod_prefix));
    fs::write(sieve_dir.join(format!("{}.lean", mod_prefix)), agg)
        .map_err(|e| format!("write aggregator: {}", e))?;

    Ok((all_chunk_names.len(), total_cert_bytes))
}

#[allow(clippy::too_many_arguments)]
pub fn emit_single_region_test_n3_deep(
    out_dir: &Path,
    cfg: &KConfig,
    caps_mod: &str,
    caps_ident: &str,
    b_prior: Option<&BigRat>,
    b_scen: &BigRat,
    b_round: &BigRat,
    nq_floor: &BigUint,
    reg: &SolvedRegion,
    base_lcm_pdd: bool,
) -> Result<(String, usize), String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir {:?}: {}", out_dir, e))?;
    let sh = match reg {
        SolvedRegion::N3Deep(r3d) => encode_n3_deep_shard(&[r3d]),
        _ => return Err("emit_single_region_test_n3_deep expects SolvedRegion::N3Deep".to_string()),
    };
    let (blob, bounds) = build_chunk_blob(&[&sh]);
    let cert_path = out_dir.join("test_region.cert");
    fs::write(&cert_path, &blob).map_err(|e| format!("write {:?}: {}", cert_path, e))?;

    let n = cfg.n;
    let r_hi = cfg.r_hi;
    let (pdd_nq_s, facs_s) = if base_lcm_pdd {
        (nq_floor.mul_u64(base_lcm_for_n(n)).to_dec_string(), "[]".to_string())
    } else {
        (
            nq_floor.to_dec_string(),
            format!(
                "[{}]",
                cfg.facs
                    .iter()
                    .map(|(p, e)| format!("({}, {})", p, e))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        )
    };
    let bp_s = match b_prior {
        None => "none".to_string(),
        Some(b) => format!("(some {})", b.to_lean_str()),
    };
    let extra_open = if caps_mod == "GenumCapsN2" {
        String::new()
    } else {
        format!(" LonelyRunner.{}", caps_mod)
    };
    let spec_ns = spec_cone_ns(&cfg.v5_mod);
    let lean = format!(
        r#"import LonelyRunner.Sieve.QuarticN3DeepKernel
import LonelyRunner.Sieve.{v5_mod}
import LonelyRunner.Sieve.{caps_mod}
import LonelyRunner.Sieve.QuarticCertCodecN3Deep

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2{extra_open}
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.{spec_ns}
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticN3Kernel
open LonelyRunner.QuarticN3DeepKernel LonelyRunner.QuarticCertCodecN3Deep

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def capN3Deep_test (r a : ℕ) : ℕ :=
  min ({spec_ns}.{v5_def} r a)
    (capFromList {caps_mod}.{caps_ident} {spec_ns}.{v5_def} r a)

private def pddCtx_test : Option (ℕ × List (ℕ × ℕ)) :=
  some ({nq_floor}, {facs_s})

private def blob_test : String := include_str "test_region.cert"
def bounds_test : List (ℚ × ℚ) := {bounds}

theorem test_region_valid :
    ∃ shards : List N3DeepShard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_test ∧
      ∀ sh ∈ shards, sh.check {n} {r_hi} capN3Deep_test {bp_s} {bs_s} {br_s} pddCtx_test = true :=
  checkDecodedN3DeepShards_sound (blob := blob_test) (by native_decide)
"#,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        extra_open = extra_open,
        spec_ns = spec_ns,
        v5_mod = cfg.v5_mod,
        v5_def = cfg.v5_def,
        nq_floor = pdd_nq_s,
        facs_s = facs_s,
        bounds = format_bounds_lean(&bounds),
        n = n,
        r_hi = r_hi,
        bp_s = bp_s,
        bs_s = b_scen.to_lean_str(),
        br_s = b_round.to_lean_str(),
    );
    let lean_path = out_dir.join("TestRegion.lean");
    fs::write(&lean_path, lean).map_err(|e| format!("write {:?}: {}", lean_path, e))?;
    Ok((lean_path.to_string_lossy().to_string(), blob.len()))
}

// ============================================================================
// 6. QCert3DeepW3 Wire-Format Encoder & Direct Lean Emitters (`QuarticCertCodecN3DeepW3`)
// ============================================================================

fn enc_rpp_n3_deep_w3_entry(e: &QuarticRppN3DeepW3Entry, out: &mut Vec<u8>) {
    match e {
        QuarticRppN3DeepW3Entry::Deep(de) => enc_rpp_n3_deep_entry(de, out),
        QuarticRppN3DeepW3Entry::AnisoN3DeepW3 {
            j,
            s_max,
            r_rad,
            r_t3w_sq,
            s0_skip2,
            s0_rank2,
            s0_skip3,
            s0_rank3,
            s0_rank3_first,
            coloop_rows,
            sjm3_row,
            sjm2_row,
            sjm1_row,
        } => {
            write_u64(out, 4);
            write_usize(out, *j);
            write_usize(out, *s_max);
            write_rat(out, r_rad);
            write_rat(out, r_t3w_sq);
            write_usize(out, *s0_skip2);
            write_usize(out, s0_rank2.len());
            for r2 in s0_rank2 {
                enc_rpp_n3_rank2_entry_deep(r2, out);
            }
            write_usize(out, *s0_skip3);
            write_usize(out, s0_rank3.len());
            for r3 in s0_rank3 {
                enc_rpp_n3_rank3_entry_deep(r3, out);
            }
            write_bool(out, *s0_rank3_first);
            write_usize(out, coloop_rows.len());
            for cr in coloop_rows {
                enc_rpp_n3_deep_coloop_row(cr, out);
            }
            match sjm3_row {
                None => write_u64(out, 0),
                Some(r) => {
                    write_u64(out, 1);
                    enc_rpp_n3_deep_sjm3_row(r, out);
                }
            }
            match sjm2_row {
                None => write_u64(out, 0),
                Some(r) => {
                    write_u64(out, 1);
                    enc_rpp_n3_deep_sjm2_row(r, out);
                }
            }
            match sjm1_row {
                None => write_u64(out, 0),
                Some(wp) => {
                    write_u64(out, 1);
                    enc_rpp_n3_wf_pair(wp, out);
                }
            }
        }
    }
}

fn enc_interval_n3_deep_w3(tbl: &mut ShardTablesN3, iv: &WIntervalChainN3DeepW3, out: &mut Vec<u8>) {
    write_rat(out, &iv.lo);
    write_rat(out, &iv.hi);
    write_usize(out, iv.hw_table.len());
    for hw in &iv.hw_table {
        enc_hw_entry(&mut tbl.base, hw, out);
    }
    write_usize(out, iv.rpp_table.len());
    for rpp in &iv.rpp_table {
        enc_rpp_n3_deep_w3_entry(rpp, out);
    }
    write_usize(out, iv.cells.len());
    for c in &iv.cells {
        enc_cell_chain_n3(tbl, c, out);
    }
    enc_cell_chain_n3(tbl, &iv.overflow_cell, out);
}

fn enc_tail_layer_n3_deep_w3(tbl: &mut ShardTablesN3, lay: &WTailLayerN3DeepW3, out: &mut Vec<u8>) {
    write_usize(out, lay.s_cut);
    write_rat(out, &lay.w_cut);
    write_bool(out, lay.close_tail_le);
    write_usize(out, lay.chains.len());
    for iv in &lay.chains {
        enc_interval_n3_deep_w3(tbl, iv, out);
    }
}

fn enc_region_n3_deep_w3(tbl: &mut ShardTablesN3, reg: &WRegionN3DeepW3, out: &mut Vec<u8>) {
    write_rat(out, &reg.lo);
    write_rat(out, &reg.hi);
    write_usize(out, reg.layers.len());
    for lay in &reg.layers {
        enc_tail_layer_n3_deep_w3(tbl, lay, out);
    }
}

pub fn encode_n3_deep_w3_shard(regions: &[&WRegionN3DeepW3]) -> EncodedShard {
    let mut tbl = ShardTablesN3::default();
    let mut body = Vec::with_capacity(65536);
    let mut bounds = Vec::with_capacity(regions.len());
    write_usize(&mut body, regions.len());
    for reg in regions {
        bounds.push((reg.lo.clone(), reg.hi.clone()));
        enc_region_n3_deep_w3(&mut tbl, reg, &mut body);
    }
    let mut out = Vec::with_capacity(body.len() + 16384);
    tbl.write_tables(&mut out);
    out.extend_from_slice(&body);
    EncodedShard { bytes: out, bounds }
}

/// Emit a complete Wave N3-W3 `QCert3DeepW3` suite (`StagedCellsN3W3Delta{k}{sfx}_*.lean` + `.cert` blobs)
/// targeting `QuarticN3DeepKernelW3` + `QuarticCertCodecN3DeepW3`.
#[allow(clippy::too_many_arguments)]
pub fn emit_full_qcert3_deep_w3_suite(
    sieve_dir: &Path,
    cfg: &KConfig,
    caps_mod: &str,
    caps_ident: &str,
    suffix: &str,
    b_target: &BigRat,
    nq_floor: &BigUint,
    nq_cert: &RatLogCert,
    rounds: &[SolvedRound],
    prime_certs: &[PrimeCert],
    base_lcm_pdd: bool,
) -> Result<(usize, usize), String> {
    let k = cfg.k;
    let n = cfg.n;
    let r_hi = cfg.r_hi;
    let d_base = cfg.d_base;
    let sfx = if suffix.is_empty() {
        String::new()
    } else if suffix.starts_with('_') {
        suffix.to_string()
    } else {
        format!("_{}", suffix)
    };
    let mod_prefix = format!("StagedCellsN3W3Delta{}{}", k, sfx);
    let cert_dir_name = format!("CertDataN3W3_{}{}", k, sfx);
    let cert_dir = sieve_dir.join(&cert_dir_name);
    fs::create_dir_all(&cert_dir).map_err(|e| format!("mkdir {:?}: {}", cert_dir, e))?;

    let facs_s = format!(
        "[{}]",
        cfg.facs
            .iter()
            .map(|(p, e)| format!("({}, {})", p, e))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let extra_open = if caps_mod == "GenumCapsN2" {
        String::new()
    } else {
        format!(" LonelyRunner.{}", caps_mod)
    };
    let d0_base = base_lcm_for_n(n);
    let pdd_ctx_def = if base_lcm_pdd {
        format!("some (NQ_floor_n3w3_{n} * {d0_base}, [])", n = n, d0_base = d0_base)
    } else {
        format!("some (NQ_floor_n3w3_{n}, facs_n3w3_{n})", n = n)
    };
    let spec_ns = spec_cone_ns(&cfg.v5_mod);
    let base_lean = format!(
        r#"import LonelyRunner.Sieve.QuarticN3DeepKernelW3
import LonelyRunner.Sieve.{v5_mod}
import LonelyRunner.Sieve.{caps_mod}

namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2{extra_open}
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.{spec_ns}
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticN3Kernel
open LonelyRunner.QuarticN3DeepKernel LonelyRunner.QuarticN3DeepKernelW3

def capN3W3_{n} (r a : ℕ) : ℕ :=
  min ({spec_ns}.{v5_def} r a)
    (capFromList {caps_mod}.{caps_ident} {spec_ns}.{v5_def} r a)

theorem hasCapSound_capN3W3_{n}
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident}) :
    HasCapSound {n} capN3W3_{n} :=
  hasCapSound_min {spec_ns}.{v5_sound}
    (hasCapSound_of_hasRelationCellCaps hgen {spec_ns}.{v5_sound})

def B_target_n3w3_{n} : ℚ := {b_target}
def facs_n3w3_{n} : List (ℕ × ℕ) := {facs_s}
theorem facs_n3w3_{n}_ok : checkDvdFacs {d_base} facs_n3w3_{n} = true := by native_decide
def NQ_floor_n3w3_{n} : ℕ := {nq_floor}
def nqFloorCert_n3w3_{n} : RatLogCert := ⟨{nq_m}, {nq_t}, {nq_r}⟩
theorem nqFloorCert_n3w3_{n}_ok : checkRatLogCert 2 (({d_base} * NQ_floor_n3w3_{n} : ℕ) : ℚ) B_target_n3w3_{n} nqFloorCert_n3w3_{n} = true := by native_decide
def pddCtx_n3w3_{n} : Option (ℕ × List (ℕ × ℕ)) := {pdd_ctx_def}

end LonelyRunner.{mod_prefix}
"#,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        mod_prefix = mod_prefix,
        extra_open = extra_open,
        spec_ns = spec_ns,
        n = n,
        v5_mod = cfg.v5_mod,
        v5_def = cfg.v5_def,
        v5_sound = cfg.v5_sound,
        b_target = b_target.to_lean_str(),
        facs_s = facs_s,
        d_base = d_base,
        nq_floor = nq_floor.to_dec_string(),
        nq_m = nq_cert.m,
        nq_t = nq_cert.t,
        nq_r = nq_cert.r_rem.to_lean_str(),
        pdd_ctx_def = pdd_ctx_def,
    );
    fs::write(sieve_dir.join(format!("{}_Base.lean", mod_prefix)), base_lean)
        .map_err(|e| format!("write Base.lean: {}", e))?;

    let mut all_chunk_names: Vec<String> = Vec::new();
    let mut chunks_by_round: Vec<Vec<String>> = vec![Vec::new(); rounds.len()];
    let mut total_cert_bytes = 0usize;

    for (r_idx, rd) in rounds.iter().enumerate() {
        let pfx = if rd.is_boost { "B" } else { "N" };
        let shards: Vec<EncodedShard> = rd
            .regions
            .iter()
            .map(|reg| match reg {
                SolvedRegion::N3DeepW3(r3w3) => encode_n3_deep_w3_shard(&[r3w3]),
                SolvedRegion::N3DeepHkz3(r4) => encode_n3_deep_hkz3_shard(&[r4]),
                _ => panic!("emit_full_qcert3_deep_w3_suite expects SolvedRegion::N3DeepW3"),
            })
            .collect();

        let mut groups: Vec<Vec<usize>> = Vec::new();
        let mut cur: Vec<usize> = Vec::new();
        let mut cur_bytes = 0usize;
        for (si, sh) in shards.iter().enumerate() {
            if !cur.is_empty() && cur_bytes + sh.bytes.len() > MAX_CHUNK_CERT_BYTES {
                groups.push(cur);
                cur = Vec::new();
                cur_bytes = 0;
            }
            cur.push(si);
            cur_bytes += sh.bytes.len();
        }
        if !cur.is_empty() {
            groups.push(cur);
        }

        let multi = groups.len() > 1;
        let bp_s = match &rd.b_prior {
            None => "none".to_string(),
            Some(b) => format!("(some {})", b.to_lean_str()),
        };
        let bs_s = rd.b_scen.to_lean_str();
        let br_s = rd.b_round.to_lean_str();

        for (gi, grp) in groups.into_iter().enumerate() {
            let cname = if multi {
                format!("{}{:02}{}", pfx, r_idx, chunk_suffix(gi))
            } else {
                format!("{}{:02}", pfx, r_idx)
            };
            let sh_refs: Vec<&EncodedShard> = grp.iter().map(|&i| &shards[i]).collect();
            let (blob, bounds) = build_chunk_blob(&sh_refs);
            total_cert_bytes += blob.len();

            let cert_rel = format!("{}/{}.cert", cert_dir_name, cname);
            fs::write(sieve_dir.join(&cert_rel), &blob)
                .map_err(|e| format!("write {}: {}", cert_rel, e))?;

            let h = fnv1a_64(&blob);
            let lean = format!(
                r#"import LonelyRunner.Sieve.{mod_prefix}_Base
import LonelyRunner.Sieve.QuarticCertCodecN3DeepW3

-- cert-hash: {cname}={h:016x}

namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.QuarticN3DeepKernelW3 LonelyRunner.QuarticCertCodecN3DeepW3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def blob_{cname} : String := include_str "{cert_rel}"
def bounds_{cname} : List (ℚ × ℚ) := {bounds}

theorem chunk_{cname}_valid :
    ∃ shards : List N3DeepW3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_{cname} ∧
      ∀ sh ∈ shards, sh.check {n} {r_hi} capN3W3_{n} {bp_s} {bs_s} {br_s} pddCtx_n3w3_{n} = true :=
  checkDecodedN3DeepW3Shards_sound (blob := blob_{cname}) (by native_decide)

end LonelyRunner.{mod_prefix}
"#,
                mod_prefix = mod_prefix,
                cname = cname,
                h = h,
                cert_rel = cert_rel,
                bounds = format_bounds_lean(&bounds),
                n = n,
                r_hi = r_hi,
                bp_s = bp_s,
                bs_s = bs_s,
                br_s = br_s,
            );
            fs::write(sieve_dir.join(format!("{}_{}.lean", mod_prefix, cname)), lean)
                .map_err(|e| format!("write chunk {}.lean: {}", cname, e))?;
            all_chunk_names.push(cname.clone());
            chunks_by_round[r_idx].push(cname);
        }
    }

    // Aggregator module
    let mut agg = String::new();
    agg.push_str(&format!("import LonelyRunner.Sieve.{}_Base\n", mod_prefix));
    agg.push_str("import LonelyRunner.Sieve.QuarticCertCodecN3DeepW3\n");
    if base_lcm_pdd {
        agg.push_str("import LonelyRunner.Sieve.BaseLcmPddN3\n");
    }
    for cn in &all_chunk_names {
        agg.push_str(&format!("import LonelyRunner.Sieve.{}_{}\n", mod_prefix, cn));
    }
    let extra_base_open = if base_lcm_pdd { " LonelyRunner.BaseLcmPddN3" } else { "" };
    agg.push_str(&format!(
        r#"
namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticN3DeepKernel
open LonelyRunner.QuarticN3DeepKernelW3 LonelyRunner.QuarticCertCodecN3DeepW3{extra_base_open}

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

"#,
        mod_prefix = mod_prefix,
        extra_base_open = extra_base_open
    ));

    for (r_idx, rd) in rounds.iter().enumerate() {
        let cnames = &chunks_by_round[r_idx];
        let bounds_expr = cnames
            .iter()
            .map(|c| format!("bounds_{}", c))
            .collect::<Vec<_>>()
            .join(" ++ ");
        let mut proof_expr = format!("chunk_{}_valid", cnames[0]);
        for c in &cnames[1..] {
            proof_expr = format!("exists_n3DeepW3Shards_append ({}) chunk_{}_valid", proof_expr, c);
        }
        let bp_s = match &rd.b_prior {
            None => "none".to_string(),
            Some(b) => format!("(some {})", b.to_lean_str()),
        };
        agg.push_str(&format!(
            "def bounds_r{idx} : List (ℚ × ℚ) := {bexpr}\n\
             theorem cover_r{idx}_ok : checkWCoverQuartic {n} bounds_r{idx} = true := by native_decide\n\
             theorem round_r{idx}_exists : ∃ rd : N3DeepW3ShardedRound, rd.B_round = {br} ∧ N3DeepW3ShardedRoundValid {n} capN3W3_{n} pddCtx_n3w3_{n} {bp} rd :=\n  \
               exists_n3DeepW3ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r{idx}_ok ({pexpr})\n\n",
            n = n,
            idx = r_idx,
            bexpr = bounds_expr,
            br = rd.b_round.to_lean_str(),
            bp = bp_s,
            pexpr = proof_expr,
        ));
    }

    if !rounds.is_empty() {
        agg.push_str(&format!(
            "theorem rounds_n3w3_{n}_exists :\n    ∃ rds : List N3DeepW3ShardedRound,\n      N3DeepW3ShardedLadderValid {n} capN3W3_{n} pddCtx_n3w3_{n} B_target_n3w3_{n} none rds := by\n",
            n = n
        ));
        for i in 0..rounds.len() {
            agg.push_str(&format!("  rcases round_r{i}_exists with ⟨r{i}, hr{i}, hv{i}⟩\n", i = i));
        }
        let rlist = (0..rounds.len()).map(|i| format!("r{}", i)).collect::<Vec<_>>().join(", ");
        agg.push_str(&format!("  refine ⟨[{}], hv0, ?_⟩\n", rlist));
        for i in 0..(rounds.len() - 1) {
            agg.push_str(&format!("  rw [hr{}]; refine ⟨hv{}, ?_⟩\n", i, i + 1));
        }
        agg.push_str(&format!("  rw [hr{}]; first | exact le_rfl | decide\n\n", rounds.len() - 1));
    }

    let prime_cert_call = if base_lcm_pdd {
        format!(
            "  exact lonelyRunnerPosInt_of_n3DeepW3_ladder_primeCert_baseLcmPdd (by omega) hprev capN3W3_{n} (hasCapSound_capN3W3_{n} hgen)\n    rn B_target_n3w3_{n} pc {d0_base} hprime (by rw [baseLcm_{n}_eq]) (by rw [hpcD]; decide) hB_cert\n    (n3DeepW3ShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nqFloor_n3w3_{n}_le_prod pc hpcD hB_cert hprime))) hrn)\n    hD hq",
            n = n, d0_base = d0_base
        )
    } else {
        format!(
            "  exact lonelyRunnerPosInt_of_n3DeepW3_ladder_primeCert (by omega) hprev capN3W3_{n} (hasCapSound_capN3W3_{n} hgen)\n    rn B_target_n3w3_{n} pc facs_n3w3_{n} hprime (hpcD ▸ facs_n3w3_{n}_ok) hB_cert\n    (n3DeepW3ShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (nqFloor_n3w3_{n}_le_prod pc hpcD hB_cert hprime)) hrn)\n    hD hq",
            n = n
        )
    };
    let no_imp_call = if base_lcm_pdd {
        format!(
            "  exact lonelyRunnerPosInt_of_n3DeepW3_ladder_primeCert_noImproper_baseLcmPdd (by omega) hprev capN3W3_{n} (hasCapSound_capN3W3_{n} hgen)\n    rn B_target_n3w3_{n} pc {d0_base} hprime (by rw [baseLcm_{n}_eq]) (by rw [hpcD]; decide) hB_cert\n    (n3DeepW3ShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nqFloor_n3w3_{n}_le_prod pc hpcD hB_cert hprime))) hrn)\n    hD hnoImp",
            n = n, d0_base = d0_base
        )
    } else {
        format!(
            "  exact lonelyRunnerPosInt_of_n3DeepW3_ladder_primeCert_noImproper (by omega) hprev capN3W3_{n} (hasCapSound_capN3W3_{n} hgen)\n    rn B_target_n3w3_{n} pc facs_n3w3_{n} hprime (hpcD ▸ facs_n3w3_{n}_ok) hB_cert\n    (n3DeepW3ShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (nqFloor_n3w3_{n}_le_prod pc hpcD hB_cert hprime)) hrn)\n    hD hnoImp",
            n = n
        )
    };
    agg.push_str(&format!(
        r#"private theorem nqFloor_n3w3_{n}_le_prod (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base}) (hB : B_target_n3w3_{n} ≤ pc.B_cert) (hchk : pc.check = true) :
    NQ_floor_n3w3_{n} ≤ pc.primes.prod := by
  have hlt1 : Real.log (({d_base} * NQ_floor_n3w3_{n} : ℕ) : ℝ) < (B_target_n3w3_{n} : ℝ) := by
    have h := Staged.half_mul_log_lt_of_checkRatLogCert nqFloorCert_n3w3_{n}_ok; simpa using h
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hchk
  have hprod : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by simpa using List.prod_toFinset id hpc.1
  have hgt : (B_target_n3w3_{n} : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB) hpc.2.2.2; rwa [hpcD, hprod] at h1
  have hlog_lt : Real.log (({d_base} * NQ_floor_n3w3_{n} : ℕ) : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := lt_trans hlt1 hgt
  have hpos1 : (0 : ℝ) < (({d_base} * NQ_floor_n3w3_{n} : ℕ) : ℝ) := by unfold NQ_floor_n3w3_{n}; positivity
  have hpos2 : (0 : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (({d_base} * pc.primes.prod : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, Real.log_zero] at hgt; have hbp : (0 : ℝ) < (B_target_n3w3_{n} : ℝ) := by unfold B_target_n3w3_{n}; norm_num
    linarith
  have hmul_lt : (({d_base} * NQ_floor_n3w3_{n} : ℕ) : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle; linarith [Real.log_le_log hpos2 hle]
  have hmul_nat : {d_base} * NQ_floor_n3w3_{n} < {d_base} * pc.primes.prod := by exact_mod_cast hmul_lt
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_nat)

theorem lonelyRunnerPosInt_N3W3_{n}_of_primeCert
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base})
    (hB_cert : B_target_n3w3_{n} ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by
  rcases rounds_n3w3_{n}_exists with ⟨rn, hrn⟩
{prime_cert_call}

theorem lonelyRunnerPosInt_N3W3_{n}_of_primeCert_noImproper
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base})
    (hB_cert : B_target_n3w3_{n} ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin {n} → ℕ, ¬ isImproper ({n} + 1) q w) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by
  rcases rounds_n3w3_{n}_exists with ⟨rn, hrn⟩
{no_imp_call}

"#,
        n = n,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        d_base = d_base,
        prime_cert_call = prime_cert_call,
        no_imp_call = no_imp_call,
    ));

    for pcd in prime_certs {
        let ps_s = format!(
            "[{}]",
            pcd.primes.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(", ")
        );
        agg.push_str(&format!(
            r#"def primes_n3w3_{n}_{lbl} : List ℕ := {ps_s}
def primeCert_n3w3_{n}_{lbl} : W17QuarticPrimeCert :=
  ⟨{d_base}, {b_cert}, primes_n3w3_{n}_{lbl}, {mc}, {kc}, {cc}, {dc}, {modulus}⟩
theorem primeCert_n3w3_{n}_{lbl}_ok : primeCert_n3w3_{n}_{lbl}.check = true := by native_decide
theorem lonelyRunnerPosInt_N3W3_{n}_{lbl}
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → {d_base} ∣ speedProd v)
    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n3w3_{n}_{lbl}.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
  lonelyRunnerPosInt_N3W3_{n}_of_primeCert hprev hgen primeCert_n3w3_{n}_{lbl} rfl le_rfl primeCert_n3w3_{n}_{lbl}_ok hD hq

"#,
            n = n,
            lbl = pcd.label,
            ps_s = ps_s,
            d_base = pcd.d_base,
            b_cert = pcd.b_cert.to_lean_str(),
            mc = pcd.pdd.m_c,
            kc = pcd.pdd.k_c,
            cc = pcd.pdd.c_c,
            dc = pcd.pdd.d_c,
            modulus = pcd.modulus.to_dec_string(),
            caps_mod = caps_mod,
            caps_ident = caps_ident,
        ));
    }

    agg.push_str(&format!("end LonelyRunner.{}\n", mod_prefix));
    fs::write(sieve_dir.join(format!("{}.lean", mod_prefix)), agg)
        .map_err(|e| format!("write aggregator: {}", e))?;

    Ok((all_chunk_names.len(), total_cert_bytes))
}

#[allow(clippy::too_many_arguments)]
pub fn emit_single_region_test_n3_deep_w3(
    out_dir: &Path,
    cfg: &KConfig,
    caps_mod: &str,
    caps_ident: &str,
    b_prior: Option<&BigRat>,
    b_scen: &BigRat,
    b_round: &BigRat,
    nq_floor: &BigUint,
    reg: &SolvedRegion,
    base_lcm_pdd: bool,
) -> Result<(String, usize), String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir {:?}: {}", out_dir, e))?;
    let sh = match reg {
        SolvedRegion::N3DeepW3(r3w3) => encode_n3_deep_w3_shard(&[r3w3]),
        _ => return Err("emit_single_region_test_n3_deep_w3 expects SolvedRegion::N3DeepW3".to_string()),
    };
    let (blob, bounds) = build_chunk_blob(&[&sh]);
    let cert_path = out_dir.join("test_region.cert");
    fs::write(&cert_path, &blob).map_err(|e| format!("write {:?}: {}", cert_path, e))?;

    let n = cfg.n;
    let r_hi = cfg.r_hi;
    let (pdd_nq_s, facs_s) = if base_lcm_pdd {
        (nq_floor.mul_u64(base_lcm_for_n(n)).to_dec_string(), "[]".to_string())
    } else {
        (
            nq_floor.to_dec_string(),
            format!(
                "[{}]",
                cfg.facs
                    .iter()
                    .map(|(p, e)| format!("({}, {})", p, e))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        )
    };
    let bp_s = match b_prior {
        None => "none".to_string(),
        Some(b) => format!("(some {})", b.to_lean_str()),
    };
    let extra_open = if caps_mod == "GenumCapsN2" {
        String::new()
    } else {
        format!(" LonelyRunner.{}", caps_mod)
    };
    let spec_ns = spec_cone_ns(&cfg.v5_mod);
    let lean = format!(
        r#"import LonelyRunner.Sieve.QuarticN3DeepKernelW3
import LonelyRunner.Sieve.{v5_mod}
import LonelyRunner.Sieve.{caps_mod}
import LonelyRunner.Sieve.QuarticCertCodecN3DeepW3

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2{extra_open}
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.{spec_ns}
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticN3Kernel
open LonelyRunner.QuarticN3DeepKernel LonelyRunner.QuarticN3DeepKernelW3
open LonelyRunner.QuarticCertCodecN3DeepW3

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def capN3W3_test (r a : ℕ) : ℕ :=
  min ({spec_ns}.{v5_def} r a)
    (capFromList {caps_mod}.{caps_ident} {spec_ns}.{v5_def} r a)

private def pddCtx_test : Option (ℕ × List (ℕ × ℕ)) :=
  some ({nq_floor}, {facs_s})

private def blob_test : String := include_str "test_region.cert"
def bounds_test : List (ℚ × ℚ) := {bounds}

theorem test_region_valid :
    ∃ shards : List N3DeepW3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_test ∧
      ∀ sh ∈ shards, sh.check {n} {r_hi} capN3W3_test {bp_s} {bs_s} {br_s} pddCtx_test = true :=
  checkDecodedN3DeepW3Shards_sound (blob := blob_test) (by native_decide)
"#,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        extra_open = extra_open,
        spec_ns = spec_ns,
        v5_mod = cfg.v5_mod,
        v5_def = cfg.v5_def,
        nq_floor = pdd_nq_s,
        facs_s = facs_s,
        bounds = format_bounds_lean(&bounds),
        n = n,
        r_hi = r_hi,
        bp_s = bp_s,
        bs_s = b_scen.to_lean_str(),
        br_s = b_round.to_lean_str(),
    );
    let lean_path = out_dir.join("TestRegion.lean");
    fs::write(&lean_path, lean).map_err(|e| format!("write {:?}: {}", lean_path, e))?;
    Ok((lean_path.to_string_lossy().to_string(), blob.len()))
}

// ============================================================================
// 7. QCert3DeepHkz3 Wire-Format Encoder & Direct Lean Emitters (`QuarticCertCodecN3DeepHkz3Lift`)
// ============================================================================

fn enc_rpp_n3_deep_hkz3_entry(e: &QuarticRppN3DeepHkz3Entry, out: &mut Vec<u8>) {
    match e {
        QuarticRppN3DeepHkz3Entry::Deep(de) => enc_rpp_n3_deep_entry(de, out),
        QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 {
            j,
            s_max,
            r_rad,
            r_t3w_sq,
            s0_skip2,
            s0_rank2,
            s0_skip3,
            s0_rank3,
            s0_rank3_first,
            coloop_rows,
            sjm3_row,
            sjm2_row,
            sjm1_row,
        } => {
            write_u64(out, 4);
            write_usize(out, *j);
            write_usize(out, *s_max);
            write_rat(out, r_rad);
            write_rat(out, r_t3w_sq);
            write_usize(out, *s0_skip2);
            write_usize(out, s0_rank2.len());
            for r2 in s0_rank2 {
                enc_rpp_n3_rank2_entry_deep(r2, out);
            }
            write_usize(out, *s0_skip3);
            write_usize(out, s0_rank3.len());
            for r3 in s0_rank3 {
                enc_rpp_n3_rank3_entry_deep(r3, out);
            }
            write_bool(out, *s0_rank3_first);
            write_usize(out, coloop_rows.len());
            for cr in coloop_rows {
                enc_rpp_n3_deep_coloop_row(cr, out);
            }
            match sjm3_row {
                None => write_u64(out, 0),
                Some(r) => {
                    write_u64(out, 1);
                    enc_rpp_n3_deep_sjm3_row(r, out);
                }
            }
            match sjm2_row {
                None => write_u64(out, 0),
                Some(r) => {
                    write_u64(out, 1);
                    enc_rpp_n3_deep_sjm2_row(r, out);
                }
            }
            match sjm1_row {
                None => write_u64(out, 0),
                Some(wp) => {
                    write_u64(out, 1);
                    enc_rpp_n3_wf_pair(wp, out);
                }
            }
        }
    }
}

fn enc_interval_n3_deep_hkz3(
    tbl: &mut ShardTablesN3,
    iv: &WIntervalChainN3DeepHkz3,
    out: &mut Vec<u8>,
) {
    write_rat(out, &iv.lo);
    write_rat(out, &iv.hi);
    write_usize(out, iv.hw_table.len());
    for hw in &iv.hw_table {
        enc_hw_entry(&mut tbl.base, hw, out);
    }
    write_usize(out, iv.rpp_table.len());
    for rpp in &iv.rpp_table {
        enc_rpp_n3_deep_hkz3_entry(rpp, out);
    }
    write_usize(out, iv.cells.len());
    for c in &iv.cells {
        enc_cell_chain_n3(tbl, c, out);
    }
    enc_cell_chain_n3(tbl, &iv.overflow_cell, out);
}

fn enc_tail_layer_n3_deep_hkz3(
    tbl: &mut ShardTablesN3,
    lay: &WTailLayerN3DeepHkz3,
    out: &mut Vec<u8>,
) {
    write_usize(out, lay.s_cut);
    write_rat(out, &lay.w_cut);
    write_bool(out, lay.close_tail_le);
    write_usize(out, lay.chains.len());
    for iv in &lay.chains {
        enc_interval_n3_deep_hkz3(tbl, iv, out);
    }
}

fn enc_region_n3_deep_hkz3(tbl: &mut ShardTablesN3, reg: &WRegionN3DeepHkz3, out: &mut Vec<u8>) {
    write_rat(out, &reg.lo);
    write_rat(out, &reg.hi);
    write_usize(out, reg.layers.len());
    for lay in &reg.layers {
        enc_tail_layer_n3_deep_hkz3(tbl, lay, out);
    }
}

pub fn encode_n3_deep_hkz3_shard(regions: &[&WRegionN3DeepHkz3]) -> EncodedShard {
    let mut tbl = ShardTablesN3::default();
    let mut body = Vec::with_capacity(65536);
    let mut bounds = Vec::with_capacity(regions.len());
    write_usize(&mut body, regions.len());
    for reg in regions {
        bounds.push((reg.lo.clone(), reg.hi.clone()));
        enc_region_n3_deep_hkz3(&mut tbl, reg, &mut body);
    }
    let mut out = Vec::with_capacity(body.len() + 16384);
    tbl.write_tables(&mut out);
    out.extend_from_slice(&body);
    EncodedShard { bytes: out, bounds }
}

/// Emit a complete Wave N3-W4 `QCert3DeepHkz3` suite (`StagedCellsN3W4Delta{k}{sfx}_*.lean` + `.cert` blobs)
/// targeting `QuarticN3DeepHkz3LiftKernel` + `QuarticCertCodecN3DeepHkz3Lift` (+ `BaseLcmPddHkz3Bridge` when `base_lcm_pdd = true`).
#[allow(clippy::too_many_arguments)]
pub fn emit_full_qcert3_w4_suite(
    sieve_dir: &Path,
    cfg: &KConfig,
    caps_mod: &str,
    caps_ident: &str,
    suffix: &str,
    b_target: &BigRat,
    nq_floor: &BigUint,
    nq_cert: &RatLogCert,
    rounds: &[SolvedRound],
    prime_certs: &[PrimeCert],
    base_lcm_pdd: bool,
) -> Result<(usize, usize), String> {
    let k = cfg.k;
    let n = cfg.n;
    let r_hi = cfg.r_hi;
    let d_base = cfg.d_base;
    let d0_base = base_lcm_for_n(n);
    let sfx = if suffix.is_empty() {
        String::new()
    } else if suffix.starts_with('_') {
        suffix.to_string()
    } else {
        format!("_{}", suffix)
    };
    let mod_prefix = format!("StagedCellsN3W4Delta{}{}", k, sfx);
    let cert_dir_name = format!("CertDataN3W4_{}{}", k, sfx);
    let cert_dir = sieve_dir.join(&cert_dir_name);
    fs::create_dir_all(&cert_dir).map_err(|e| format!("mkdir {:?}: {}", cert_dir, e))?;

    let facs_s = format!(
        "[{}]",
        cfg.facs
            .iter()
            .map(|(p, e)| format!("({}, {})", p, e))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let pdd_ctx_def = if base_lcm_pdd {
        format!("some (NQ_floor_n3w4_{n} * {d0_base}, [])", n = n, d0_base = d0_base)
    } else {
        format!("some (NQ_floor_n3w4_{n}, facs_n3w4_{n})", n = n)
    };
    let extra_open = if caps_mod == "GenumCapsN2" {
        String::new()
    } else {
        format!(" LonelyRunner.{}", caps_mod)
    };
    let spec_ns = spec_cone_ns(&cfg.v5_mod);
    let base_lean = format!(
        r#"import LonelyRunner.Sieve.QuarticN3DeepHkz3LiftKernel
import LonelyRunner.Sieve.{v5_mod}
import LonelyRunner.Sieve.{caps_mod}

namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2{extra_open}
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.{spec_ns}
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticN3Kernel
open LonelyRunner.QuarticN3DeepKernel LonelyRunner.QuarticN3DeepHkz3LiftKernel

def capN3W4_{n} (r a : ℕ) : ℕ :=
  min ({spec_ns}.{v5_def} r a)
    (capFromList {caps_mod}.{caps_ident} {spec_ns}.{v5_def} r a)

theorem hasCapSound_capN3W4_{n}
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident}) :
    HasCapSound {n} capN3W4_{n} :=
  hasCapSound_min {spec_ns}.{v5_sound}
    (hasCapSound_of_hasRelationCellCaps hgen {spec_ns}.{v5_sound})

def B_target_n3w4_{n} : ℚ := {b_target}
def facs_n3w4_{n} : List (ℕ × ℕ) := {facs_s}
theorem facs_n3w4_{n}_ok : checkDvdFacs {d_base} facs_n3w4_{n} = true := by native_decide
def NQ_floor_n3w4_{n} : ℕ := {nq_floor}
def nqFloorCert_n3w4_{n} : RatLogCert := ⟨{nq_m}, {nq_t}, {nq_r}⟩
theorem nqFloorCert_n3w4_{n}_ok : checkRatLogCert 2 (({d_base} * NQ_floor_n3w4_{n} : ℕ) : ℚ) B_target_n3w4_{n} nqFloorCert_n3w4_{n} = true := by native_decide
def pddCtx_n3w4_{n} : Option (ℕ × List (ℕ × ℕ)) := {pdd_ctx_def}

end LonelyRunner.{mod_prefix}
"#,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        mod_prefix = mod_prefix,
        extra_open = extra_open,
        spec_ns = spec_ns,
        n = n,
        v5_mod = cfg.v5_mod,
        v5_def = cfg.v5_def,
        v5_sound = cfg.v5_sound,
        b_target = b_target.to_lean_str(),
        facs_s = facs_s,
        d_base = d_base,
        nq_floor = nq_floor.to_dec_string(),
        nq_m = nq_cert.m,
        nq_t = nq_cert.t,
        nq_r = nq_cert.r_rem.to_lean_str(),
        pdd_ctx_def = pdd_ctx_def,
    );
    fs::write(sieve_dir.join(format!("{}_Base.lean", mod_prefix)), base_lean)
        .map_err(|e| format!("write Base.lean: {}", e))?;

    let mut all_chunk_names: Vec<String> = Vec::new();
    let mut chunks_by_round: Vec<Vec<String>> = vec![Vec::new(); rounds.len()];
    let mut total_cert_bytes = 0usize;

    for (r_idx, rd) in rounds.iter().enumerate() {
        let pfx = if rd.is_boost { "B" } else { "N" };
        let bp_s = match &rd.b_prior {
            None => "none".to_string(),
            Some(b) => format!("(some {})", b.to_lean_str()),
        };
        let bs_s = rd.b_scen.to_lean_str();
        let br_s = rd.b_round.to_lean_str();

        let mut encoded: Vec<EncodedShard> = Vec::with_capacity(rd.regions.len());
        for reg in &rd.regions {
            match reg {
                SolvedRegion::N3DeepHkz3(r4) => encoded.push(encode_n3_deep_hkz3_shard(&[r4])),
                _ => {
                    return Err(
                        "emit_full_qcert3_w4_suite expects SolvedRegion::N3DeepHkz3 regions".to_string(),
                    )
                }
            }
        }
        let mut groups: Vec<Vec<&EncodedShard>> = Vec::new();
        let mut cur_grp: Vec<&EncodedShard> = Vec::new();
        let mut cur_bytes = 0usize;
        for sh in &encoded {
            if !cur_grp.is_empty() && cur_bytes + sh.bytes.len() > MAX_CHUNK_CERT_BYTES {
                groups.push(cur_grp);
                cur_grp = Vec::new();
                cur_bytes = 0;
            }
            cur_bytes += sh.bytes.len();
            cur_grp.push(sh);
        }
        if !cur_grp.is_empty() {
            groups.push(cur_grp);
        }

        for (gi, grp) in groups.iter().enumerate() {
            let cname = format!("{}R{}_{}", pfx, r_idx, chunk_suffix(gi));
            let (blob, bounds) = build_chunk_blob(grp);
            let cert_filename = format!("{}.cert", cname);
            let cert_path = cert_dir.join(&cert_filename);
            fs::write(&cert_path, &blob).map_err(|e| format!("write {:?}: {}", cert_path, e))?;
            total_cert_bytes += blob.len();

            let cert_rel = format!("{}/{}", cert_dir_name, cert_filename);
            let h = if r_idx == 0 && !rd.is_boost { 0 } else { 0 };
            let lean = format!(
                r#"import LonelyRunner.Sieve.{mod_prefix}_Base
import LonelyRunner.Sieve.QuarticCertCodecN3DeepHkz3Lift

namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticN3DeepKernel
open LonelyRunner.QuarticN3DeepHkz3LiftKernel LonelyRunner.QuarticCertCodecN3DeepHkz3Lift

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats {h}
set_option Elab.async false

private def blob_{cname} : String := include_str "{cert_rel}"
def bounds_{cname} : List (ℚ × ℚ) := {bounds}

theorem chunk_{cname}_valid :
    ∃ shards : List N3DeepHkz3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_{cname} ∧
      ∀ sh ∈ shards, sh.check {n} {r_hi} capN3W4_{n} {bp_s} {bs_s} {br_s} pddCtx_n3w4_{n} = true :=
  checkDecodedN3DeepHkz3Shards_sound (blob := blob_{cname}) (by native_decide)

end LonelyRunner.{mod_prefix}
"#,
                mod_prefix = mod_prefix,
                cname = cname,
                h = h,
                cert_rel = cert_rel,
                bounds = format_bounds_lean(&bounds),
                n = n,
                r_hi = r_hi,
                bp_s = bp_s,
                bs_s = bs_s,
                br_s = br_s,
            );
            fs::write(sieve_dir.join(format!("{}_{}.lean", mod_prefix, cname)), lean)
                .map_err(|e| format!("write chunk {}.lean: {}", cname, e))?;
            all_chunk_names.push(cname.clone());
            chunks_by_round[r_idx].push(cname);
        }
    }

    // Aggregator module
    let mut agg = String::new();
    agg.push_str(&format!("import LonelyRunner.Sieve.{}_Base\n", mod_prefix));
    agg.push_str("import LonelyRunner.Sieve.QuarticCertCodecN3DeepHkz3Lift\n");
    if base_lcm_pdd {
        agg.push_str("import LonelyRunner.Sieve.BaseLcmPddHkz3Bridge\n");
    }
    for cn in &all_chunk_names {
        agg.push_str(&format!("import LonelyRunner.Sieve.{}_{}\n", mod_prefix, cn));
    }
    let extra_base_open = if base_lcm_pdd {
        " LonelyRunner.BaseLcmPddN3 LonelyRunner.BaseLcmPddHkz3Bridge"
    } else {
        ""
    };
    agg.push_str(&format!(
        r#"
namespace LonelyRunner.{mod_prefix}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.QuarticStage0Boost
open LonelyRunner.QuarticN3Kernel LonelyRunner.QuarticN3DeepKernel
open LonelyRunner.QuarticN3DeepHkz3LiftKernel LonelyRunner.QuarticCertCodecN3DeepHkz3Lift{extra_base_open}

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

"#,
        mod_prefix = mod_prefix,
        extra_base_open = extra_base_open
    ));

    for (r_idx, rd) in rounds.iter().enumerate() {
        let cnames = &chunks_by_round[r_idx];
        let bounds_expr = cnames
            .iter()
            .map(|c| format!("bounds_{}", c))
            .collect::<Vec<_>>()
            .join(" ++ ");
        let mut proof_expr = format!("chunk_{}_valid", cnames[0]);
        for c in &cnames[1..] {
            proof_expr = format!("exists_n3DeepHkz3Shards_append ({}) chunk_{}_valid", proof_expr, c);
        }
        let bp_s = match &rd.b_prior {
            None => "none".to_string(),
            Some(b) => format!("(some {})", b.to_lean_str()),
        };
        agg.push_str(&format!(
            "def bounds_r{idx} : List (ℚ × ℚ) := {bexpr}\n\
             theorem cover_r{idx}_ok : checkWCoverQuartic {n} bounds_r{idx} = true := by native_decide\n\
             theorem round_r{idx}_exists : ∃ rd : N3DeepHkz3ShardedRound, rd.B_round = {br} ∧ N3DeepHkz3ShardedRoundValid {n} capN3W4_{n} pddCtx_n3w4_{n} {bp} rd :=\n  \
               exists_n3DeepHkz3ShardedRound_of_shards (by decide) (by decide) (by native_decide) cover_r{idx}_ok ({pexpr})\n\n",
            n = n,
            idx = r_idx,
            bexpr = bounds_expr,
            br = rd.b_round.to_lean_str(),
            bp = bp_s,
            pexpr = proof_expr,
        ));
    }

    if !rounds.is_empty() {
        agg.push_str(&format!(
            "theorem rounds_n3w4_{n}_exists :\n    ∃ rds : List N3DeepHkz3ShardedRound,\n      N3DeepHkz3ShardedLadderValid {n} capN3W4_{n} pddCtx_n3w4_{n} B_target_n3w4_{n} none rds := by\n",
            n = n
        ));
        for i in 0..rounds.len() {
            agg.push_str(&format!("  rcases round_r{i}_exists with ⟨r{i}, hr{i}, hv{i}⟩\n", i = i));
        }
        let rlist = (0..rounds.len()).map(|i| format!("r{}", i)).collect::<Vec<_>>().join(", ");
        agg.push_str(&format!("  refine ⟨[{}], hv0, ?_⟩\n", rlist));
        for i in 0..(rounds.len() - 1) {
            agg.push_str(&format!("  rw [hr{}]; refine ⟨hv{}, ?_⟩\n", i, i + 1));
        }
        agg.push_str(&format!("  rw [hr{}]; first | exact le_rfl | decide\n\n", rounds.len() - 1));
    }

    let prime_cert_call = if base_lcm_pdd {
        format!(
            "  exact lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_baseLcmPdd (by omega) hprev capN3W4_{n} (hasCapSound_capN3W4_{n} hgen)\n    rn B_target_n3w4_{n} pc {d0_base} hprime (by rw [baseLcm_{n}_eq]) (by rw [hpcD]; decide) hB_cert\n    (n3DeepHkz3ShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nqFloor_n3w4_{n}_le_prod pc hpcD hB_cert hprime))) hrn)\n    hD hq",
            n = n, d0_base = d0_base
        )
    } else {
        format!(
            "  exact lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert (by omega) hprev capN3W4_{n} (hasCapSound_capN3W4_{n} hgen)\n    rn B_target_n3w4_{n} pc facs_n3w4_{n} hprime (hpcD ▸ facs_n3w4_{n}_ok) hB_cert\n    (n3DeepHkz3ShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (nqFloor_n3w4_{n}_le_prod pc hpcD hB_cert hprime)) hrn)\n    hD hq",
            n = n
        )
    };
    let no_imp_call = if base_lcm_pdd {
        format!(
            "  exact lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper_baseLcmPdd (by omega) hprev capN3W4_{n} (hasCapSound_capN3W4_{n} hgen)\n    rn B_target_n3w4_{n} pc {d0_base} hprime (by rw [baseLcm_{n}_eq]) (by rw [hpcD]; decide) hB_cert\n    (n3DeepHkz3ShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nqFloor_n3w4_{n}_le_prod pc hpcD hB_cert hprime))) hrn)\n    hD hnoImp",
            n = n, d0_base = d0_base
        )
    } else {
        format!(
            "  exact lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper (by omega) hprev capN3W4_{n} (hasCapSound_capN3W4_{n} hgen)\n    rn B_target_n3w4_{n} pc facs_n3w4_{n} hprime (hpcD ▸ facs_n3w4_{n}_ok) hB_cert\n    (n3DeepHkz3ShardedLadderValid_mono_pdd (fun _ => Nat.mul_le_mul_right _ (nqFloor_n3w4_{n}_le_prod pc hpcD hB_cert hprime)) hrn)\n    hD hnoImp",
            n = n
        )
    };
    agg.push_str(&format!(
        r#"private theorem nqFloor_n3w4_{n}_le_prod (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base}) (hB : B_target_n3w4_{n} ≤ pc.B_cert) (hchk : pc.check = true) :
    NQ_floor_n3w4_{n} ≤ pc.primes.prod := by
  have hlt1 : Real.log (({d_base} * NQ_floor_n3w4_{n} : ℕ) : ℝ) < (B_target_n3w4_{n} : ℝ) := by
    have h := Staged.half_mul_log_lt_of_checkRatLogCert nqFloorCert_n3w4_{n}_ok; simpa using h
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hchk
  have hprod : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by simpa using List.prod_toFinset id hpc.1
  have hgt : (B_target_n3w4_{n} : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB) hpc.2.2.2; rwa [hpcD, hprod] at h1
  have hlog_lt : Real.log (({d_base} * NQ_floor_n3w4_{n} : ℕ) : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := lt_trans hlt1 hgt
  have hpos1 : (0 : ℝ) < (({d_base} * NQ_floor_n3w4_{n} : ℕ) : ℝ) := by unfold NQ_floor_n3w4_{n}; positivity
  have hpos2 : (0 : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (({d_base} * pc.primes.prod : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, Real.log_zero] at hgt; have hbp : (0 : ℝ) < (B_target_n3w4_{n} : ℝ) := by unfold B_target_n3w4_{n}; norm_num
    linarith
  have hmul_lt : (({d_base} * NQ_floor_n3w4_{n} : ℕ) : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by
    by_contra hle; push Not at hle; linarith [Real.log_le_log hpos2 hle]
  have hmul_nat : {d_base} * NQ_floor_n3w4_{n} < {d_base} * pc.primes.prod := by exact_mod_cast hmul_lt
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_nat)

theorem lonelyRunnerPosInt_N3W4_{n}_of_primeCert
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base})
    (hB_cert : B_target_n3w4_{n} ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by
  rcases rounds_n3w4_{n}_exists with ⟨rn, hrn⟩
{prime_cert_call}

theorem lonelyRunnerPosInt_N3W4_{n}_of_primeCert_noImproper
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = {d_base})
    (hB_cert : B_target_n3w4_{n} ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin {n} → ℕ, ¬ isImproper ({n} + 1) q w) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by
  rcases rounds_n3w4_{n}_exists with ⟨rn, hrn⟩
{no_imp_call}

"#,
        n = n,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        d_base = d_base,
        prime_cert_call = prime_cert_call,
        no_imp_call = no_imp_call,
    ));

    for pcd in prime_certs {
        let ps_s = format!(
            "[{}]",
            pcd.primes.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(", ")
        );
        agg.push_str(&format!(
            r#"def primes_n3w4_{n}_{lbl} : List ℕ := {ps_s}
def primeCert_n3w4_{n}_{lbl} : W17QuarticPrimeCert :=
  ⟨{d_base}, {b_cert}, primes_n3w4_{n}_{lbl}, {mc}, {kc}, {cc}, {dc}, {modulus}⟩
theorem primeCert_n3w4_{n}_{lbl}_ok : primeCert_n3w4_{n}_{lbl}.check = true := by native_decide
theorem lonelyRunnerPosInt_N3W4_{n}_{lbl}
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {caps_mod}.{caps_ident})
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → {d_base} ∣ speedProd v)
    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_n3w4_{n}_{lbl}.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
  lonelyRunnerPosInt_N3W4_{n}_of_primeCert hprev hgen primeCert_n3w4_{n}_{lbl} rfl le_rfl primeCert_n3w4_{n}_{lbl}_ok hD hq

"#,
            n = n,
            lbl = pcd.label,
            ps_s = ps_s,
            d_base = pcd.d_base,
            b_cert = pcd.b_cert.to_lean_str(),
            mc = pcd.pdd.m_c,
            kc = pcd.pdd.k_c,
            cc = pcd.pdd.c_c,
            dc = pcd.pdd.d_c,
            modulus = pcd.modulus.to_dec_string(),
            caps_mod = caps_mod,
            caps_ident = caps_ident,
        ));
    }

    agg.push_str(&format!("end LonelyRunner.{}\n", mod_prefix));
    fs::write(sieve_dir.join(format!("{}.lean", mod_prefix)), agg)
        .map_err(|e| format!("write aggregator: {}", e))?;

    Ok((all_chunk_names.len(), total_cert_bytes))
}

#[allow(clippy::too_many_arguments)]
pub fn emit_single_region_test_n3_w4(
    out_dir: &Path,
    cfg: &KConfig,
    caps_mod: &str,
    caps_ident: &str,
    b_prior: Option<&BigRat>,
    b_scen: &BigRat,
    b_round: &BigRat,
    nq_floor: &BigUint,
    reg: &SolvedRegion,
    base_lcm_pdd: bool,
) -> Result<(String, usize), String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir {:?}: {}", out_dir, e))?;
    let sh = match reg {
        SolvedRegion::N3DeepHkz3(r4) => encode_n3_deep_hkz3_shard(&[r4]),
        _ => return Err("emit_single_region_test_n3_w4 expects SolvedRegion::N3DeepHkz3".to_string()),
    };
    let (blob, bounds) = build_chunk_blob(&[&sh]);
    let cert_path = out_dir.join("test_region.cert");
    fs::write(&cert_path, &blob).map_err(|e| format!("write {:?}: {}", cert_path, e))?;

    let n = cfg.n;
    let r_hi = cfg.r_hi;
    let (pdd_nq_s, facs_s) = if base_lcm_pdd {
        (nq_floor.mul_u64(base_lcm_for_n(n)).to_dec_string(), "[]".to_string())
    } else {
        (
            nq_floor.to_dec_string(),
            format!(
                "[{}]",
                cfg.facs
                    .iter()
                    .map(|(p, e)| format!("({}, {})", p, e))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        )
    };
    let bp_s = match b_prior {
        None => "none".to_string(),
        Some(b) => format!("(some {})", b.to_lean_str()),
    };
    let extra_open = if caps_mod == "GenumCapsN2" {
        String::new()
    } else {
        format!(" LonelyRunner.{}", caps_mod)
    };
    let spec_ns = spec_cone_ns(&cfg.v5_mod);
    let lean = format!(
        r#"import LonelyRunner.Sieve.QuarticN3DeepHkz3LiftKernel
import LonelyRunner.Sieve.{v5_mod}
import LonelyRunner.Sieve.{caps_mod}
import LonelyRunner.Sieve.QuarticCertCodecN3DeepHkz3Lift

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2{extra_open}
open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt
open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel LonelyRunner.{spec_ns}
open LonelyRunner.QuarticStage0Boost LonelyRunner.QuarticN3Kernel
open LonelyRunner.QuarticN3DeepKernel LonelyRunner.QuarticN3DeepHkz3LiftKernel
open LonelyRunner.QuarticCertCodecN3DeepHkz3Lift

set_option linter.all false
set_option exponentiation.threshold 8192
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def capN3W4_test (r a : ℕ) : ℕ :=
  min ({spec_ns}.{v5_def} r a)
    (capFromList {caps_mod}.{caps_ident} {spec_ns}.{v5_def} r a)

private def pddCtx_test : Option (ℕ × List (ℕ × ℕ)) :=
  some ({nq_floor}, {facs_s})

private def blob_test : String := include_str "test_region.cert"
def bounds_test : List (ℚ × ℚ) := {bounds}

theorem test_region_valid :
    ∃ shards : List N3DeepHkz3Shard,
      (shards.flatMap (·.regions)).map (fun reg => (reg.lo, reg.hi)) = bounds_test ∧
      ∀ sh ∈ shards, sh.check {n} {r_hi} capN3W4_test {bp_s} {bs_s} {br_s} pddCtx_test = true :=
  checkDecodedN3DeepHkz3Shards_sound (blob := blob_test) (by native_decide)
"#,
        caps_mod = caps_mod,
        caps_ident = caps_ident,
        extra_open = extra_open,
        spec_ns = spec_ns,
        v5_mod = cfg.v5_mod,
        v5_def = cfg.v5_def,
        nq_floor = pdd_nq_s,
        facs_s = facs_s,
        bounds = format_bounds_lean(&bounds),
        n = n,
        r_hi = r_hi,
        bp_s = bp_s,
        bs_s = b_scen.to_lean_str(),
        br_s = b_round.to_lean_str(),
    );
    let lean_path = out_dir.join("TestRegion.lean");
    fs::write(&lean_path, lean).map_err(|e| format!("write {:?}: {}", lean_path, e))?;
    Ok((lean_path.to_string_lossy().to_string(), blob.len()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hw_rpp::{
        build_coupled_d1_cells, build_coupled_j2_cells, build_coupled_j3_d2_cells,
        compute_vor2d_ps_nat, compute_vor2d_ps_nat_n3,
    };
    use crate::qmath::{
        check_t3w_boost_branch_a_sharp, check_t3w_boost_branch_b_range, check_t3w_boost_sharp,
        lift_aniso3_f, lift_aniso3_ge,
    };

    #[test]
    fn spec_cone_ns_dispatches_v6_and_v5() {
        assert_eq!(spec_cone_ns("SpecConeV6R6Ext"), "RelationCapsSpecConeV6Ext");
        assert_eq!(spec_cone_ns("SpecConeV6R7"), "RelationCapsSpecConeV6");
        assert_eq!(spec_cone_ns("SpecConeV5R7"), "RelationCapsSpecConeV5");
    }

    #[test]
    fn qcert3_wire_encoding_matches_lean_smoke_tests() {
        let mut bs1 = Vec::new();
        enc_rpp_n3_wf_cell(
            &RppN3WfCell::Aniso3(RppN2CellQ {
                w_lo: BigRat::zero(),
                w_hi: BigRat::from_int(4),
                lam: BigRat::zero(),
                alpha_sq: BigRat::from_i128(1, 4),
                r1: BigRat::from_i128(1, 100),
                r2: BigRat::from_i128(1, 50),
            }),
            &mut bs1,
        );
        assert_eq!(String::from_utf8(bs1).unwrap(), "3 0 4 0 1/4 1/1T 1/b ");

        let mut bs2 = Vec::new();
        enc_rpp_n3_wf_cell(
            &RppN3WfCell::Aniso1Coupled {
                c: RppN2CellQ {
                    w_lo: BigRat::zero(),
                    w_hi: BigRat::from_int(4),
                    lam: BigRat::one(),
                    alpha_sq: BigRat::from_i128(1, 4),
                    r1: BigRat::from_i128(1, 100),
                    r2: BigRat::from_i128(1, 50),
                },
                cells: vec![CoupledD1CellQ {
                    q_lo: BigRat::zero(),
                    q_hi: BigRat::half(),
                    s_prev_lb: BigRat::from_i128(1, 10),
                }],
            },
            &mut bs2,
        );
        assert_eq!(String::from_utf8(bs2).unwrap(), "4 0 4 1 1/4 1/1T 1/b 1 0 1/2 1/: ");

        let mut tbl = ShardTablesN3::default();
        let mut bs_sharp = Vec::new();
        enc_witness_fused(
            &mut tbl,
            &QuarticStage2WitnessFused::T3wBoostSharp {
                cuts_a: vec![BigRat::half()],
                cuts_b: vec![BigRat::from_i128(1, 4), BigRat::one()],
            },
            &mut bs_sharp,
        );
        assert_eq!(String::from_utf8(bs_sharp).unwrap(), "2 1 1/2 2 1/4 1 ");

        let mut bs_br = Vec::new();
        enc_witness_fused(
            &mut tbl,
            &QuarticStage2WitnessFused::BranchCoupledDmax {
                m_grid: 16,
                row: Stage2BranchCoupledRow {
                    branch_a: BranchAClosure::RhoLtHalf,
                    x_cut: BigRat::zero(),
                    cuts_b: vec![BigRat::one()],
                    lag_not_c: None,
                },
            },
            &mut bs_br,
        );
        assert_eq!(String::from_utf8(bs_br).unwrap(), "5 @ 0 0 1 1 0 ");
    }

    #[test]
    fn n3_math_vor2d_aniso3_coupled_and_sharp_boost() {
        // 1. vor2dCert16N3 strictly improves L = 9..16 over VOR2D_CERT16
        let fs_nat: Vec<u64> = (1..=12).map(|i| i * 1_000_000).collect();
        let ps_n2 = compute_vor2d_ps_nat(&fs_nat).unwrap();
        let ps_n3 = compute_vor2d_ps_nat_n3(&fs_nat).unwrap();
        assert!(ps_n3[11] > ps_n2[11]);

        // 2. lift_aniso3_f and lift_aniso3_ge agree with QuarticN3Kernel smoke test
        let prev_fs = vec![
            BigRat::from_i128(1, 10000),
            BigRat::from_i128(1, 5000),
            BigRat::from_i128(3, 10000),
        ];
        let c3 = BigRat::from_i128(1, 2500);
        let a2 = BigRat::from_i128(1, 4);
        assert!(lift_aniso3_ge(4, &c3, &a2, &prev_fs, &c3));
        let f_est = lift_aniso3_f(4, c3.to_f64(), a2.to_f64(), &[1e-4, 2e-4, 3e-4]);
        assert!(f_est >= c3.to_f64() - 1e-12);

        // 3. Coupled prefix cell builders
        let f1 = BigRat::from_i128(1, 1000);
        let c1 = BigRat::from_i128(15, 10000);
        let s2 = BigRat::from_i128(17, 10000);
        assert!(build_coupled_j2_cells(&f1, &c1, &a2, &s2).is_some());
        assert!(build_coupled_d1_cells(3, &BigRat::from_i128(3, 1000), &a2, &BigRat::from_i128(31, 10000), &[f1.clone(), s2.clone()]).is_some());
        assert!(build_coupled_j3_d2_cells(&f1, &BigRat::from_i128(3, 1000), &a2, &BigRat::from_i128(31, 10000)).is_some());

        // 4. Sharp Branch A + Branch B Range matching QuarticBoostN2Fusion.lean smoke tests
        assert!(check_t3w_boost_branch_a_sharp(
            20,
            6,
            true,
            &BigRat::from_i128(38, 10),
            &BigRat::from_i128(38, 10),
            &BigRat::from_i128(1, 60),
            &[BigRat::from_i128(1, 5), BigRat::half(), BigRat::one()],
        ));
        assert!(check_t3w_boost_sharp(
            19,
            5,
            true,
            &BigRat::from_int(7),
            &BigRat::from_i128(1, 35),
            &[BigRat::half(), BigRat::from_int(2)],
            &[BigRat::from_i128(1, 20), BigRat::from_i128(1, 5), BigRat::one()],
        ));
        assert!(check_t3w_boost_branch_b_range(
            20,
            6,
            true,
            &BigRat::from_i128(38, 10),
            &BigRat::one(),
            &BigRat::from_i128(33, 10),
            &BigRat::from_i128(215, 10000),
            &[BigRat::from_i128(3, 2), BigRat::from_int(2)],
        ));
    }

    #[test]
    fn qcert3_deep_wire_encoding_matches_lean_smoke_tests() {
        // Exact byte-for-byte parity with `smoke_qcert3Deep_decode_new_tags`
        // in `LonelyRunner/Sieve/QuarticCertCodecN3Deep.lean`.
        let mut bs = Vec::new();
        enc_rpp_n3_rank2_cell_deep(
            &RppN3Rank2CellDeep::Base(RppN2CellQ {
                w_lo: BigRat::half(),
                w_hi: BigRat::from_int(2),
                lam: BigRat::zero(),
                alpha_sq: BigRat::from_i128(1, 4),
                r1: BigRat::from_i128(1, 100),
                r2: BigRat::from_i128(1, 50),
            }),
            &mut bs,
        );
        assert_eq!(String::from_utf8(bs).unwrap(), "0 1/2 2 0 1/4 1/1T 1/b ");

        let mut bs = Vec::new();
        enc_rpp_n3_rank2_cell_deep(
            &RppN3Rank2CellDeep::Sharp {
                c: RppN2CellQ {
                    w_lo: BigRat::half(),
                    w_hi: BigRat::from_int(2),
                    lam: BigRat::one(),
                    alpha_sq: BigRat::from_i128(1, 4),
                    r1: BigRat::from_i128(1, 100),
                    r2: BigRat::from_i128(1, 50),
                },
                m1_drop: BigRat::half(),
                use_max_card: true,
            },
            &mut bs,
        );
        assert_eq!(String::from_utf8(bs).unwrap(), "1 1/2 2 1 1/4 1/1T 1/b 1/2 1 ");

        let mut bs = Vec::new();
        enc_rpp_n3_rank3_cell_deep(
            &RppN3Rank3CellDeep::Base(RppN2CellQ {
                w_lo: BigRat::half(),
                w_hi: BigRat::from_int(3),
                lam: BigRat::zero(),
                alpha_sq: BigRat::from_i128(1, 4),
                r1: BigRat::from_i128(1, 100),
                r2: BigRat::from_i128(1, 50),
            }),
            &mut bs,
        );
        assert_eq!(String::from_utf8(bs).unwrap(), "0 1/2 3 0 1/4 1/1T 1/b ");

        let mut bs = Vec::new();
        enc_rpp_n3_rank3_cell_deep(
            &RppN3Rank3CellDeep::Sharp {
                c: RppN2CellQ {
                    w_lo: BigRat::half(),
                    w_hi: BigRat::from_int(3),
                    lam: BigRat::one(),
                    alpha_sq: BigRat::from_i128(1, 4),
                    r1: BigRat::from_i128(1, 100),
                    r2: BigRat::from_i128(1, 50),
                },
                m1_drop: BigRat::from_i128(3, 4),
                use_max_card: true,
            },
            &mut bs,
        );
        assert_eq!(String::from_utf8(bs).unwrap(), "1 1/2 3 1 1/4 1/1T 1/b 3/4 1 ");

        let mut bs = Vec::new();
        enc_rpp_n3_sjm3_wf_cell(
            &RppN3Sjm3WfCell::Iso {
                w_lo: BigRat::half(),
                w_hi: BigRat::from_int(4),
                lam: BigRat::half(),
            },
            &mut bs,
        );
        assert_eq!(String::from_utf8(bs).unwrap(), "0 1/2 4 1/2 ");

        let mut bs = Vec::new();
        enc_rpp_n3_sjm3_wf_cell(
            &RppN3Sjm3WfCell::Aniso3Sjm3(RppN2CellQ {
                w_lo: BigRat::half(),
                w_hi: BigRat::from_int(4),
                lam: BigRat::one(),
                alpha_sq: BigRat::from_i128(1, 4),
                r1: BigRat::from_i128(1, 100),
                r2: BigRat::from_i128(1, 50),
            }),
            &mut bs,
        );
        assert_eq!(String::from_utf8(bs).unwrap(), "1 1/2 4 1 1/4 1/1T 1/b ");

        // Exact byte-for-byte parity with `smoke_qcert3Deep_decode_and_check_entry`
        // in `LonelyRunner/Sieve/QuarticCertCodecN3Deep.lean`.
        let sjm3_cell = RppN3Sjm3WfCell::Aniso3Sjm3(RppN2CellQ {
            w_lo: BigRat::half(),
            w_hi: BigRat::from_int(2),
            lam: BigRat::one(),
            alpha_sq: BigRat::from_i128(1, 4),
            r1: BigRat::from_i128(1, 200),
            r2: BigRat::from_i128(1, 100),
        });
        let entry = QuarticRppN3DeepEntry::AnisoN3Deep {
            j: 4,
            s_max: 1,
            r_rad: BigRat::from_i128(1, 200),
            r_t3w_sq: BigRat::from_i128(1, 100),
            s0_skip2: 20,
            s0_rank2: vec![],
            s0_skip3: 20,
            s0_rank3: vec![],
            s0_rank3_first: false,
            coloop_rows: vec![],
            sjm3_row: Some(RppN3DeepSjm3Row {
                cells_a: vec![sjm3_cell.clone()],
                cells_b: vec![sjm3_cell],
                s2_skip: 20,
                s2_rank2: vec![],
                s3_skip: 20,
                s3_rank3: vec![],
                rank3_first: false,
            }),
            sjm2_row: None,
            sjm1_row: None,
        };
        let mut bs_entry = Vec::new();
        enc_rpp_n3_deep_entry(&entry, &mut bs_entry);
        assert_eq!(
            String::from_utf8(bs_entry).unwrap(),
            "3 4 1 1/38 1/1T D 0 D 0 0 0 1 1 1 1/2 2 1 1/4 1/38 1/1T 1 1 1/2 2 1 1/4 1/38 1/1T D 0 D 0 0 0 0 "
        );

        // Verify `QuarticRppN3DeepEntry::N3(...)` preserves QCert3 tags 0..2 byte-for-byte
        let n3_entry = QuarticRppN3Entry::AnisoN3 {
            j: 4,
            s_max: 1,
            r_rad: BigRat::from_i128(1, 200),
            r_t3w_sq: BigRat::from_i128(1, 100),
            s0_skip: 20,
            s0_rank2: vec![],
            coloop_rows: vec![],
            sjm2_row: None,
            sjm1_row: None,
        };
        let mut bs_n3 = Vec::new();
        enc_rpp_n3_entry(&n3_entry, &mut bs_n3);
        let mut bs_wrap = Vec::new();
        enc_rpp_n3_deep_entry(&QuarticRppN3DeepEntry::N3(n3_entry), &mut bs_wrap);
        assert_eq!(bs_n3, bs_wrap);
    }

    #[test]
    fn n3_deep_checkers_match_lean_specs() {
        use crate::hw_rpp::check_rpp_n3_deep_entry_fj_bound;
        use crate::qmath::{
            check_rpp_n2_cell_sharp, check_rpp_n3_rank3_cell_sharp, check_rpp_n3_sjm3_aniso3_skip,
            check_sharp_rk1_drop,
        };
        // Check `check_rpp_n3_deep_entry_fj_bound` matches Lean `smoke_qcert3Deep_decode_and_check_entry`
        let sjm3_cell = RppN3Sjm3WfCell::Aniso3Sjm3(RppN2CellQ {
            w_lo: BigRat::half(),
            w_hi: BigRat::from_int(2),
            lam: BigRat::one(),
            alpha_sq: BigRat::from_i128(1, 4),
            r1: BigRat::from_i128(1, 200),
            r2: BigRat::from_i128(1, 100),
        });
        let entry = QuarticRppN3DeepEntry::AnisoN3Deep {
            j: 4,
            s_max: 1,
            r_rad: BigRat::from_i128(1, 200),
            r_t3w_sq: BigRat::from_i128(1, 100),
            s0_skip2: 20,
            s0_rank2: vec![],
            s0_skip3: 20,
            s0_rank3: vec![],
            s0_rank3_first: false,
            coloop_rows: vec![],
            sjm3_row: Some(RppN3DeepSjm3Row {
                cells_a: vec![sjm3_cell.clone()],
                cells_b: vec![sjm3_cell],
                s2_skip: 20,
                s2_rank2: vec![],
                s3_skip: 20,
                s3_rank3: vec![],
                rank3_first: false,
            }),
            sjm2_row: None,
            sjm1_row: None,
        };
        let prev = vec![
            BigRat::from_i128(1, 100000),
            BigRat::from_i128(2, 100000),
            BigRat::from_i128(3, 100000),
        ];
        assert!(check_rpp_n3_deep_entry_fj_bound(
            &entry,
            &BigRat::from_i128(1, 10000),
            &prev
        ));
        assert!(check_rpp_n3_sjm3_aniso3_skip(
            19,
            4,
            20,
            20,
            &BigRat::from_i128(3, 2),
            true,
            &BigRat::half(),
            &BigRat::from_int(2),
            &BigRat::one(),
            &BigRat::from_i128(1, 4),
            &BigRat::from_i128(1, 200),
            &BigRat::from_i128(1, 100),
        ));
        // Sharp drop checker sanity: at n=19, r_t3w_sq=1/100, c=5 is active (rhs=7/60, rhs^2=49/3600 > 1/100),
        // so 2*5*g = 1/2 makes m1_drop=1/2 fail strictly, while m1_drop=3/5 passes!
        assert!(!check_sharp_rk1_drop(
            19,
            10,
            &BigRat::from_i128(1, 200),
            &BigRat::from_i128(1, 100),
            &BigRat::from_i128(1, 2),
        ));
        assert!(check_sharp_rk1_drop(
            19,
            10,
            &BigRat::from_i128(1, 200),
            &BigRat::from_i128(1, 100),
            &BigRat::from_i128(3, 5),
        ));
        assert!(check_rpp_n2_cell_sharp(
            19,
            5,
            1,
            5,
            20,
            &BigRat::from_i128(3, 2),
            &BigRat::from_i128(3, 4),
            true,
            true,
            &BigRat::half(),
            &BigRat::from_int(2),
            &BigRat::one(),
            &BigRat::from_i128(1, 4),
            &BigRat::from_i128(1, 200),
            &BigRat::from_i128(1, 100),
        ));
        assert!(check_rpp_n3_rank3_cell_sharp(
            19,
            5,
            1,
            6,
            20,
            &BigRat::from_i128(3, 2),
            &BigRat::from_i128(4, 5),
            true,
            true,
            &BigRat::half(),
            &BigRat::from_int(2),
            &BigRat::one(),
            &BigRat::from_i128(1, 4),
            &BigRat::from_i128(1, 200),
            &BigRat::from_i128(1, 100),
        ));
    }

    #[test]
    fn qcert3_deep_w3_wire_encoding_matches_lean_smoke_tests() {
        // 1. Exact byte-for-byte parity with `smoke_qcert3DeepW3_decode_and_check_entry`
        // in `LonelyRunner/Sieve/QuarticCertCodecN3DeepW3.lean` (both tag 3 passthrough & tag 4).
        let sjm3_cell = RppN3Sjm3WfCell::Aniso3Sjm3(RppN2CellQ {
            w_lo: BigRat::half(),
            w_hi: BigRat::from_int(2),
            lam: BigRat::one(),
            alpha_sq: BigRat::from_i128(1, 4),
            r1: BigRat::from_i128(1, 200),
            r2: BigRat::from_i128(1, 100),
        });
        let sjm3_row = RppN3DeepSjm3Row {
            cells_a: vec![sjm3_cell.clone()],
            cells_b: vec![sjm3_cell],
            s2_skip: 20,
            s2_rank2: vec![],
            s3_skip: 20,
            s3_rank3: vec![],
            rank3_first: false,
        };
        let entry_tag3 = QuarticRppN3DeepW3Entry::Deep(QuarticRppN3DeepEntry::AnisoN3Deep {
            j: 4,
            s_max: 1,
            r_rad: BigRat::from_i128(1, 200),
            r_t3w_sq: BigRat::from_i128(1, 100),
            s0_skip2: 20,
            s0_rank2: vec![],
            s0_skip3: 20,
            s0_rank3: vec![],
            s0_rank3_first: false,
            coloop_rows: vec![],
            sjm3_row: Some(sjm3_row.clone()),
            sjm2_row: None,
            sjm1_row: None,
        });
        let entry_tag4 = QuarticRppN3DeepW3Entry::AnisoN3DeepW3 {
            j: 4,
            s_max: 1,
            r_rad: BigRat::from_i128(1, 200),
            r_t3w_sq: BigRat::from_i128(1, 100),
            s0_skip2: 20,
            s0_rank2: vec![],
            s0_skip3: 20,
            s0_rank3: vec![],
            s0_rank3_first: false,
            coloop_rows: vec![],
            sjm3_row: Some(sjm3_row),
            sjm2_row: None,
            sjm1_row: None,
        };
        let mut bs3 = Vec::new();
        enc_rpp_n3_deep_w3_entry(&entry_tag3, &mut bs3);
        assert_eq!(
            String::from_utf8(bs3).unwrap(),
            "3 4 1 1/38 1/1T D 0 D 0 0 0 1 1 1 1/2 2 1 1/4 1/38 1/1T 1 1 1/2 2 1 1/4 1/38 1/1T D 0 D 0 0 0 0 "
        );
        let mut bs4 = Vec::new();
        enc_rpp_n3_deep_w3_entry(&entry_tag4, &mut bs4);
        assert_eq!(
            String::from_utf8(bs4).unwrap(),
            "4 4 1 1/38 1/1T D 0 D 0 0 0 1 1 1 1/2 2 1 1/4 1/38 1/1T 1 1 1/2 2 1 1/4 1/38 1/1T D 0 D 0 0 0 0 "
        );

        // 2. Exact byte-for-byte parity with `smoke_qcert3DeepW3_tag4_strictly_beats_tag3` (`bsColoopTag4`)
        let entry_coloop = QuarticRppN3DeepW3Entry::AnisoN3DeepW3 {
            j: 8,
            s_max: 1,
            r_rad: BigRat::from_i128(13, 100),
            r_t3w_sq: BigRat::from_i128(1, 100),
            s0_skip2: 8,
            s0_rank2: vec![],
            s0_skip3: 10,
            s0_rank3: vec![],
            s0_rank3_first: false,
            coloop_rows: vec![RppN3DeepColoopRow {
                cells_a: vec![ColoopWfCell {
                    wf_lo: BigRat::half(),
                    wf_hi: BigRat::from_i128(29, 20),
                    lam: BigRat::zero(),
                }],
                cells_b: vec![ColoopWfCell {
                    wf_lo: BigRat::zero(),
                    wf_hi: BigRat::from_i128(19, 20),
                    lam: BigRat::zero(),
                }],
                s2_skip: 8,
                s2_rank2: vec![],
                s3_skip: 10,
                s3_rank3: vec![],
                rank3_first: false,
            }],
            sjm3_row: None,
            sjm2_row: None,
            sjm1_row: None,
        };
        let mut bs_col = Vec::new();
        enc_rpp_n3_deep_w3_entry(&entry_coloop, &mut bs_col);
        assert_eq!(
            String::from_utf8(bs_col).unwrap(),
            "4 8 1 =/1T 1/1T 8 0 : 0 0 1 1 1/2 M/D 0 1 0 C/D 0 8 0 : 0 0 0 0 0 "
        );
    }

    #[test]
    fn n3_deep_w3_checkers_match_lean_smoke_tests() {
        use crate::hw_rpp::check_rpp_n3_deep_w3_entry_fj_bound;
        use crate::qmath::{
            check_coloop_lambda_tang_cell_skip, check_coloop_lambda_tang_row_skip3,
            check_rpp_n3_sjm3_wf_cell_w3, check_rpp_s0_tang_skip, check_rpp_s0_tang_skip3,
        };
        // Exact parity with `smoke_qcert3DeepW3_tag4_strictly_beats_tag3`
        // in `LonelyRunner/Sieve/QuarticCertCodecN3DeepW3.lean`:
        // k = 19 (n = 18), j = 8, W in [32/25, 29/20], r = 13/100, s2Skip = 8, s3Skip = 10.
        let g = BigRat::from_i128(1, 19);
        let r = BigRat::from_i128(13, 100);
        let w_lo = BigRat::from_i128(32, 25);
        let w_hi = BigRat::from_i128(29, 20);
        let zero = BigRat::zero();
        let half = BigRat::half();

        assert!(!check_rpp_s0_tang_skip(18, 8, &g, &r, &w_lo, &w_hi, 8));
        assert!(check_rpp_s0_tang_skip3(18, 8, &g, &r, &w_lo, &w_hi, 8, 10));

        let cells_a = vec![ColoopWfCell {
            wf_lo: half.clone(),
            wf_hi: w_hi.clone(),
            lam: zero.clone(),
        }];
        let cells_b = vec![ColoopWfCell {
            wf_lo: zero.clone(),
            wf_hi: BigRat::from_i128(19, 20),
            lam: zero.clone(),
        }];
        // s3Skip = 19 (disabled) matches checkColoopLambdaTangRowSkipQ = false; s3Skip = 10 = true!
        assert!(!check_coloop_lambda_tang_row_skip3(
            18, 8, 1, &g, &r, &w_lo, &w_hi, &zero, 8, 19, &cells_a, &cells_b
        ));
        assert!(check_coloop_lambda_tang_row_skip3(
            18, 8, 1, &g, &r, &w_lo, &w_hi, &zero, 8, 10, &cells_a, &cells_b
        ));

        // s = j - 3 = 5 .iso cell: skip2-only fails, dual (s2=8, s3=10) passes!
        assert!(!check_coloop_lambda_tang_cell_skip(
            18, 8, 5, &g, &r, &w_hi, 8, true, &half, &w_hi, &zero
        ));
        assert!(check_rpp_n3_sjm3_wf_cell_w3(
            18,
            8,
            8,
            10,
            &g,
            &r,
            &w_hi,
            true,
            &RppN3Sjm3WfCell::Iso {
                w_lo: half.clone(),
                w_hi: w_hi.clone(),
                lam: zero.clone(),
            },
        ));

        // Exact parity with `smoke_n3DeepW3_sjm3_iso_skip3` in `QuarticN3DeepKernelW3.lean`:
        assert!(check_rpp_n3_sjm3_wf_cell_w3(
            19,
            4,
            20,
            20,
            &BigRat::from_i128(1, 20),
            &BigRat::from_i128(1, 200),
            &BigRat::from_int(2),
            true,
            &RppN3Sjm3WfCell::Aniso3Sjm3(RppN2CellQ {
                w_lo: half.clone(),
                w_hi: BigRat::from_int(2),
                lam: BigRat::one(),
                alpha_sq: BigRat::from_i128(1, 4),
                r1: BigRat::from_i128(1, 200),
                r2: BigRat::from_i128(1, 100),
            }),
        ));
        assert!(check_rpp_n3_sjm3_wf_cell_w3(
            19,
            4,
            20,
            20,
            &BigRat::from_i128(1, 20),
            &BigRat::from_i128(1, 200),
            &BigRat::from_int(2),
            true,
            &RppN3Sjm3WfCell::Iso {
                w_lo: half.clone(),
                w_hi: BigRat::from_int(2),
                lam: half.clone(),
            },
        ));

        // Check `check_rpp_n3_deep_w3_entry_fj_bound` on tag-4 entry
        let sjm3_cell = RppN3Sjm3WfCell::Aniso3Sjm3(RppN2CellQ {
            w_lo: half,
            w_hi: BigRat::from_int(2),
            lam: BigRat::one(),
            alpha_sq: BigRat::from_i128(1, 4),
            r1: BigRat::from_i128(1, 200),
            r2: BigRat::from_i128(1, 100),
        });
        let entry4 = QuarticRppN3DeepW3Entry::AnisoN3DeepW3 {
            j: 4,
            s_max: 1,
            r_rad: BigRat::from_i128(1, 200),
            r_t3w_sq: BigRat::from_i128(1, 100),
            s0_skip2: 20,
            s0_rank2: vec![],
            s0_skip3: 20,
            s0_rank3: vec![],
            s0_rank3_first: false,
            coloop_rows: vec![],
            sjm3_row: Some(RppN3DeepSjm3Row {
                cells_a: vec![sjm3_cell.clone()],
                cells_b: vec![sjm3_cell],
                s2_skip: 20,
                s2_rank2: vec![],
                s3_skip: 20,
                s3_rank3: vec![],
                rank3_first: false,
            }),
            sjm2_row: None,
            sjm1_row: None,
        };
        let prev = vec![
            BigRat::from_i128(1, 100000),
            BigRat::from_i128(2, 100000),
            BigRat::from_i128(3, 100000),
        ];
        assert!(check_rpp_n3_deep_w3_entry_fj_bound(
            &entry4,
            &BigRat::from_i128(1, 10000),
            &prev
        ));
    }

    #[test]
    fn qcert3_deep_hkz3_tag4_wire_encoding_matches_lean_smoke_tests() {
        // Matches `QuarticCertCodecN3DeepHkz3Lift.lean` Unit Test 1 byte-for-byte!
        let iso_row = RppN3DeepColoopRow {
            cells_a: vec![ColoopWfCell {
                wf_lo: BigRat::half(),
                wf_hi: BigRat::from_int(2),
                lam: BigRat::zero(),
            }],
            cells_b: vec![ColoopWfCell {
                wf_lo: BigRat::from_i128(1, 4),
                wf_hi: BigRat::from_int(2),
                lam: BigRat::zero(),
            }],
            s2_skip: 20,
            s2_rank2: vec![],
            s3_skip: 20,
            s3_rank3: vec![],
            rank3_first: false,
        };
        let c1 = RppN2CellQ {
            w_lo: BigRat::from_i128(1, 4),
            w_hi: BigRat::from_int(2),
            lam: BigRat::one(),
            alpha_sq: BigRat::from_i128(1, 10),
            r1: BigRat::from_i128(1, 200),
            r2: BigRat::from_i128(1, 50),
        };
        let ent4 = QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 {
            j: 4,
            s_max: 3,
            r_rad: BigRat::from_i128(1, 100),
            r_t3w_sq: BigRat::from_i128(1, 10000),
            s0_skip2: 20,
            s0_rank2: vec![],
            s0_skip3: 20,
            s0_rank3: vec![],
            s0_rank3_first: false,
            coloop_rows: vec![iso_row.clone(), iso_row],
            sjm3_row: None,
            sjm2_row: None,
            sjm1_row: Some((
                vec![RppN3WfCell::Aniso1(c1.clone())],
                vec![RppN3WfCell::Aniso1(c1)],
            )),
        };
        let mut bs4 = Vec::new();
        enc_rpp_n3_deep_hkz3_entry(&ent4, &mut bs4);
        assert_eq!(
            String::from_utf8(bs4).unwrap(),
            "4 4 3 1/1T 1/2L@ D 0 D 0 0 2 1 1/2 2 0 1 1/4 2 0 D 0 D 0 0 1 1/2 2 0 1 1/4 2 0 D 0 D 0 0 0 0 1 1 1 1/4 2 1 1/: 1/38 1/b 1 1 1/4 2 1 1/: 1/38 1/b "
        );

        // Matches `QuarticCertCodecN3DeepHkz3Lift.lean` Unit Test 2 byte-for-byte!
        let ent_iso = QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 {
            j: 2,
            s_max: 0,
            r_rad: BigRat::from_i128(1, 200),
            r_t3w_sq: BigRat::zero(),
            s0_skip2: 20,
            s0_rank2: vec![],
            s0_skip3: 20,
            s0_rank3: vec![],
            s0_rank3_first: false,
            coloop_rows: vec![],
            sjm3_row: None,
            sjm2_row: None,
            sjm1_row: None,
        };
        let mut bs_iso = Vec::new();
        enc_rpp_n3_deep_hkz3_entry(&ent_iso, &mut bs_iso);
        assert_eq!(
            String::from_utf8(bs_iso).unwrap(),
            "4 2 0 1/38 0 D 0 D 0 0 0 0 0 0 "
        );
    }

    #[test]
    fn qcert3_deep_hkz3_lift_and_pure_iso_parity_with_lean() {
        use crate::hw_rpp::{
            check_rpp_n3_deep_entry_fj_bound, check_rpp_n3_deep_hkz3_entry_fj_bound,
            is_pure_iso_rpp_n3_deep_hkz3,
        };
        use crate::qmath::{
            hkz3_adj3_const_n3_big, hkz3_adj_const_n3_exact_big, hkz3_tail_const_n3_big,
            lift_aniso1_ge, lift_aniso1_n3_ge,
        };

        // Verify exact 3-step HKZ-3 lift constant table entries match `QuarticN3DeepHkz3LiftKernel.lean`
        assert_eq!(hkz3_tail_const_n3_big(3), BigRat::from_i128(29, 12));
        assert_eq!(hkz3_tail_const_n3_big(4), BigRat::from_i128(2899, 1000));
        assert_eq!(hkz3_adj_const_n3_exact_big(4), BigRat::from_i128(1623, 1000));
        assert_eq!(hkz3_adj3_const_n3_big(4), BigRat::from_i128(19, 16));
        assert_eq!(hkz3_adj3_const_n3_big(6), BigRat::from_i128(5899, 4000));

        // Strict tag-4 win over tag-3 at j = 4, Fj = 6/25000, prevFs = [1/5000, 1/4000, 1/3500]!
        let prev_fs = vec![
            BigRat::from_i128(1, 5000),
            BigRat::from_i128(1, 4000),
            BigRat::from_i128(1, 3500),
        ];
        let fj = BigRat::from_i128(6, 25000);
        let c1 = BigRat::from_i128(4, 40000); // 4 * (1/200)^2 = 1/10000
        let a2 = BigRat::from_i128(1, 10);
        assert!(!lift_aniso1_ge(4, &c1, &a2, &prev_fs, &fj));
        assert!(lift_aniso1_n3_ge(4, &c1, &a2, &prev_fs, &fj));

        let c_cell = RppN2CellQ {
            w_lo: BigRat::from_i128(1, 4),
            w_hi: BigRat::from_int(2),
            lam: BigRat::one(),
            alpha_sq: a2,
            r1: BigRat::from_i128(1, 200),
            r2: BigRat::from_i128(1, 50),
        };
        let ent_tag3 = QuarticRppN3DeepEntry::AnisoN3Deep {
            j: 4,
            s_max: 3,
            r_rad: BigRat::from_i128(1, 100),
            r_t3w_sq: BigRat::from_i128(1, 10000),
            s0_skip2: 20,
            s0_rank2: vec![],
            s0_skip3: 20,
            s0_rank3: vec![],
            s0_rank3_first: false,
            coloop_rows: vec![],
            sjm3_row: None,
            sjm2_row: None,
            sjm1_row: Some((
                vec![RppN3WfCell::Aniso1(c_cell.clone())],
                vec![RppN3WfCell::Aniso1(c_cell.clone())],
            )),
        };
        let ent_tag4 = QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 {
            j: 4,
            s_max: 3,
            r_rad: BigRat::from_i128(1, 100),
            r_t3w_sq: BigRat::from_i128(1, 10000),
            s0_skip2: 20,
            s0_rank2: vec![],
            s0_skip3: 20,
            s0_rank3: vec![],
            s0_rank3_first: false,
            coloop_rows: vec![],
            sjm3_row: None,
            sjm2_row: None,
            sjm1_row: Some((
                vec![RppN3WfCell::Aniso1(c_cell.clone())],
                vec![RppN3WfCell::Aniso1(c_cell)],
            )),
        };
        assert!(!check_rpp_n3_deep_entry_fj_bound(&ent_tag3, &fj, &prev_fs));
        assert!(check_rpp_n3_deep_hkz3_entry_fj_bound(&ent_tag4, &fj, &prev_fs));
        assert!(!is_pure_iso_rpp_n3_deep_hkz3(19, &ent_tag4));

        let ent_iso = QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 {
            j: 2,
            s_max: 0,
            r_rad: BigRat::from_i128(1, 200),
            r_t3w_sq: BigRat::zero(),
            s0_skip2: 20,
            s0_rank2: vec![],
            s0_skip3: 20,
            s0_rank3: vec![],
            s0_rank3_first: false,
            coloop_rows: vec![],
            sjm3_row: None,
            sjm2_row: None,
            sjm1_row: None,
        };
        assert!(is_pure_iso_rpp_n3_deep_hkz3(19, &ent_iso));
    }
}
