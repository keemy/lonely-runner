//! Strongly-typed Rust AST for Wave N2 & Stage-0 Boost certificates,
//! matching `QuarticN2Kernel.lean`, `QuarticStage0Boost.lean`, and `QuarticCertCodec.lean` bit-for-bit.

use crate::bigint::{BigRat, BigUint};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// Fast, zero-dependency non-cryptographic hasher for internal synthesis caches.
#[derive(Default)]
pub struct FxHasher {
    hash: u64,
}

impl FxHasher {
    #[inline]
    fn add(&mut self, v: u64) {
        self.hash = (self.hash.rotate_left(5) ^ v).wrapping_mul(0x517cc1b727220a95);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut i = 0;
        while i + 8 <= bytes.len() {
            let chunk = u64::from_ne_bytes([
                bytes[i], bytes[i + 1], bytes[i + 2], bytes[i + 3],
                bytes[i + 4], bytes[i + 5], bytes[i + 6], bytes[i + 7],
            ]);
            self.add(chunk);
            i += 8;
        }
        while i < bytes.len() {
            self.add(bytes[i] as u64);
            i += 1;
        }
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add(i as u64);
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add(i as u64);
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add(i);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add(i as u64);
    }
    #[inline]
    fn write_i32(&mut self, i: i32) {
        self.add(i as u64);
    }
    #[inline]
    fn write_i128(&mut self, i: i128) {
        self.add(i as u64);
        self.add((i >> 64) as u64);
    }
}

pub type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CalcPosCert {
    pub lam_lo: BigRat,
    pub lam_hi: BigRat,
    pub k_lam: u32,
    pub is_mono_dec: bool,
    pub t_l: BigRat,
    pub t_r: BigRat,
    pub k_b: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CalcNegCert {
    pub mu_lo: BigRat,
    pub mu_hi: BigRat,
    pub k_mu: u32,
    pub tb_l: BigRat,
    pub tb_r: BigRat,
    pub k_b: u32,
    pub ti_l: BigRat,
    pub ti_r: BigRat,
    pub k_i: u32,
}

#[derive(Clone, Debug)]
pub enum CalcCertKind {
    Pos(CalcPosCert),
    Neg(CalcNegCert),
}

#[derive(Clone, Debug)]
pub struct CalcEntry {
    pub is_pos: bool,
    pub b_num: u64,
    pub b_den: u64,
    pub cb_num: u64,
    pub cb_den: u64,
    pub ci_num: u64,
    pub ci_den: u64,
    pub cert: CalcCertKind,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LagrangeCert {
    pub mu: BigRat,
    pub t_l: BigRat,
    pub t_r: BigRat,
    pub k_exp: u32,
    pub bound: BigRat,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExpEndpointCert {
    pub k_lo: u32,
    pub k_hi: u32,
    pub bound: BigRat,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RatLogCert {
    pub m: u32,
    pub t: u32,
    pub r_rem: BigRat,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Stage2LagrangeSplitCert {
    pub min_c: LagrangeCert,
    pub mout_c: LagrangeCert,
    pub end_c: ExpEndpointCert,
    pub min_e: LagrangeCert,
    pub mout_e: LagrangeCert,
    pub end_e: ExpEndpointCert,
}

#[derive(Clone, Debug)]
pub enum QuarticHWCert {
    DirectPos {
        c_num: u64,
        c_den: u64,
        aux_num: u64,
        aux_den: u64,
        cb_num: u64,
        cb_den: u64,
        ci_num: u64,
        ci_den: u64,
        cert: CalcPosCert,
    },
    DirectNeg {
        d_num: u64,
        d_den: u64,
        aux_num: u64,
        aux_den: u64,
        cb_num: u64,
        cb_den: u64,
        ci_num: u64,
        ci_den: u64,
        cert: CalcNegCert,
    },
    SchurPos {
        t0_num: u64,
        t0_den: u64,
        s2_num: u64,
        s2_den: u64,
        c_num: u64,
        c_den: u64,
        aux_num: u64,
        aux_den: u64,
        cb_num: u64,
        cb_den: u64,
        ci_num: u64,
        ci_den: u64,
        cert: CalcPosCert,
    },
    SchurNeg {
        t0_num: u64,
        t0_den: u64,
        s2_num: u64,
        s2_den: u64,
        d_num: u64,
        d_den: u64,
        aux_num: u64,
        aux_den: u64,
        cb_num: u64,
        cb_den: u64,
        ci_num: u64,
        ci_den: u64,
        cert: CalcNegCert,
    },
}

#[derive(Clone, Debug)]
pub enum QuarticHWCertIgnition {
    Std(QuarticHWCert),
    TailCutDirectW2 {
        s: usize,
        k_exp1: u32,
        k_exp2: u32,
        w_cut: BigRat,
        mu1: BigRat,
        mu2: BigRat,
        e_cap1: BigRat,
        e_cap2: BigRat,
        cert_in1: LagrangeCert,
        cert_out1: LagrangeCert,
        cert_in2: LagrangeCert,
        cert_out2: LagrangeCert,
    },
}

#[derive(Clone, Debug)]
pub struct QuarticHWEntryIgnition {
    pub r: usize,
    pub h_val: BigRat,
    pub cert: QuarticHWCertIgnition,
}

#[derive(Clone, Debug)]
pub struct ColoopWfCell {
    pub wf_lo: BigRat,
    pub wf_hi: BigRat,
    pub lam: BigRat,
}

pub type ColoopRow = (Vec<ColoopWfCell>, Vec<ColoopWfCell>);

#[derive(Clone, Debug)]
pub struct QuarticRppEntryIgnition {
    pub j: usize,
    pub s_max: usize,
    pub r_rad: BigRat,
    pub rows: Vec<ColoopRow>,
}

#[derive(Clone, Debug)]
pub struct RppN2CellQ {
    pub w_lo: BigRat,
    pub w_hi: BigRat,
    pub lam: BigRat,
    pub alpha_sq: BigRat,
    pub r1: BigRat,
    pub r2: BigRat,
}

#[derive(Clone, Debug)]
pub struct RppN2Rank2Entry {
    pub k_g: usize,
    pub cells_a: Vec<RppN2CellQ>,
    pub cells_b: Vec<RppN2CellQ>,
}

#[derive(Clone, Debug)]
pub enum RppN2WfCell {
    Iso {
        w_lo: BigRat,
        w_hi: BigRat,
        lam: BigRat,
    },
    Aniso1(RppN2CellQ),
    Aniso2(RppN2CellQ),
}

impl RppN2WfCell {
    pub fn w_lo(&self) -> &BigRat {
        match self {
            RppN2WfCell::Iso { w_lo, .. } => w_lo,
            RppN2WfCell::Aniso1(c) | RppN2WfCell::Aniso2(c) => &c.w_lo,
        }
    }
    pub fn w_hi(&self) -> &BigRat {
        match self {
            RppN2WfCell::Iso { w_hi, .. } => w_hi,
            RppN2WfCell::Aniso1(c) | RppN2WfCell::Aniso2(c) => &c.w_hi,
        }
    }
}

pub type RppN2WfPair = (Vec<RppN2WfCell>, Vec<RppN2WfCell>);

#[derive(Clone, Debug)]
pub enum QuarticRppN2Entry {
    Ign(QuarticRppEntryIgnition),
    AnisoFull {
        j: usize,
        s_max: usize,
        r_rad: BigRat,
        r_t3w_sq: BigRat,
        s0_skip: usize,
        s0_rank2: Vec<RppN2Rank2Entry>,
        coloop_rows: Vec<(ColoopRow, usize, Vec<RppN2Rank2Entry>)>,
        sjm2_row: Option<(RppN2WfPair, usize, Vec<RppN2Rank2Entry>)>,
        sjm1_row: Option<RppN2WfPair>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PoolMode {
    Vor2D,
    Hkz3,
}

#[derive(Clone, Debug)]
pub struct CellRowHkz3 {
    pub r: usize,
    pub m: usize,
    pub d_cell: u128,
    pub x: BigRat,
    pub fs: Vec<BigRat>,
    pub fs_nat: Vec<u64>,
    pub ps_nat: Vec<BigUint>,
    pub b_prime: BigRat,
    pub cert: RatLogCert,
}

#[derive(Clone, Debug)]
pub struct QuarticStageRow {
    pub b_stage: BigRat,
    pub row: CellRowHkz3,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PddLogCert {
    pub m_c: u32,
    pub k_c: u32,
    pub c_c: u64,
    pub d_c: u64,
}

#[derive(Clone, Copy, Debug)]
pub struct Stage2RhoT3wPddRow {
    pub gp: u128,
    pub pdd: PddLogCert,
}

#[derive(Clone, Debug)]
pub struct Stage2LagrangeDmaxRow {
    pub lag_bound: BigRat,
    pub is_sharp: bool,
    pub split_certs: Vec<Stage2LagrangeSplitCert>,
    pub lam_hi: BigRat,
    pub u_cert: RatLogCert,
}

#[derive(Clone, Debug)]
pub struct Stage2LagrangePddRow {
    pub gp: u128,
    pub pdd: PddLogCert,
    pub lag_bound: BigRat,
    pub is_sharp: bool,
    pub split_certs: Vec<Stage2LagrangeSplitCert>,
    pub lam_hi: BigRat,
    pub u_cert: RatLogCert,
}

#[derive(Clone, Debug)]
pub struct Stage2LagrangePddBucket {
    pub d_lo: u128,
    pub d_hi: u128,
    pub b_lower: BigRat,
    pub pdd: PddLogCert,
    pub lag_bound: BigRat,
    pub is_sharp: bool,
    pub split_certs: Vec<Stage2LagrangeSplitCert>,
    pub lam_hi: BigRat,
    pub u_cert: RatLogCert,
}

#[derive(Clone, Debug)]
pub struct Stage2LagrangePddLadderRow {
    pub g_top: u128,
    pub top_pdd: Option<PddLogCert>,
    pub buckets: Vec<Stage2LagrangePddBucket>,
}

#[derive(Clone, Debug)]
pub struct Stage2LagrangeTailLeCert {
    pub s_t: usize,
    pub w_cut: BigRat,
    pub min_c: LagrangeCert,
    pub mout_c: LagrangeCert,
    pub min_t: LagrangeCert,
    pub mout_t: LagrangeCert,
    pub min_e: LagrangeCert,
    pub mout_e: LagrangeCert,
    pub end_cert: ExpEndpointCert,
    pub is_sharp: bool,
}

#[derive(Clone, Debug)]
pub struct Stage2LagrangeTailLeDmaxRow {
    pub lam_hi: BigRat,
    pub lag_bound: BigRat,
    pub cert: Stage2LagrangeTailLeCert,
    pub u_cert: RatLogCert,
}

#[derive(Clone, Debug)]
pub struct Stage2LagrangeTailLePddRow {
    pub gp: u128,
    pub pdd: PddLogCert,
    pub lam_hi: BigRat,
    pub lag_bound: BigRat,
    pub cert: Stage2LagrangeTailLeCert,
    pub u_cert: RatLogCert,
}

#[derive(Clone, Debug)]
pub enum QuarticStage2WitnessIgnition {
    Dmax { m_grid: u64, row: Stage2LagrangeDmaxRow },
    Pdd { m_grid: u64, row: Stage2LagrangePddRow },
    RhoT3wDmax { m_grid: u64 },
    RhoT3wPdd { m_grid: u64, row: Stage2RhoT3wPddRow },
    PddLadder { m_grid: u64, row: Stage2LagrangePddLadderRow },
    WComplDmax { m_grid: u64 },
    WComplPdd { m_grid: u64, row: Stage2RhoT3wPddRow },
}

#[derive(Clone, Debug)]
pub enum QuarticStage2WitnessBoost {
    Ign(QuarticStage2WitnessIgnition),
    T3wBoost { cuts: Vec<BigRat> },
    RhoT3wBoostDmax { m_grid: u64, cuts: Vec<BigRat> },
    RhoT3wBoostPdd { m_grid: u64, cuts: Vec<BigRat>, row: Stage2RhoT3wPddRow },
}

#[derive(Clone, Debug)]
pub enum QuarticStage2WitnessN2 {
    Ign(QuarticStage2WitnessIgnition),
    TailGeDmax { m_grid: u64, s_t: usize, w_cut: BigRat },
    TailGePdd { m_grid: u64, s_t: usize, w_cut: BigRat, row: Stage2RhoT3wPddRow },
    TailLeLagrangeDmax { m_grid: u64, row: Stage2LagrangeTailLeDmaxRow },
    TailLeLagrangePdd { m_grid: u64, row: Stage2LagrangeTailLePddRow },
}

#[derive(Clone, Debug)]
pub struct QuarticLevelAdvanceBoost {
    pub j_idx: usize,
    pub rpp_idx: usize,
    pub s2_certs: Vec<(usize, QuarticStage2WitnessBoost)>,
}

#[derive(Clone, Debug)]
pub struct QuarticStageStepBoost {
    pub next: QuarticStageRow,
    pub advances: Vec<QuarticLevelAdvanceBoost>,
}

#[derive(Clone, Debug)]
pub struct QuarticLadderRoundBoost {
    pub b_mid: BigRat,
    pub steps: Vec<QuarticStageStepBoost>,
}

#[derive(Clone, Debug)]
pub struct QuarticCellChainBoostCert {
    pub mode: PoolMode,
    pub r: usize,
    pub a: usize,
    pub d_cell: u128,
    pub s_max: usize,
    pub hw_idx: usize,
    pub init_stage: QuarticStageRow,
    pub rounds: Vec<QuarticLadderRoundBoost>,
    pub steps: Vec<QuarticStageStepBoost>,
}

#[derive(Clone, Debug)]
pub struct WIntervalChainBoost {
    pub lo: BigRat,
    pub hi: BigRat,
    pub hw_table: Vec<QuarticHWEntryIgnition>,
    pub rpp_table: Vec<QuarticRppEntryIgnition>,
    pub cells: Vec<QuarticCellChainBoostCert>,
    pub overflow_cell: QuarticCellChainBoostCert,
}

#[derive(Clone, Debug)]
pub struct WRegionBoost {
    pub lo: BigRat,
    pub hi: BigRat,
    pub chains: Vec<WIntervalChainBoost>,
}

#[derive(Clone, Debug)]
pub struct QuarticLevelAdvanceN2 {
    pub j_idx: usize,
    pub rpp_idx: usize,
    pub s2_certs: Vec<(usize, QuarticStage2WitnessN2)>,
}

#[derive(Clone, Debug)]
pub struct QuarticStageStepN2 {
    pub next: QuarticStageRow,
    pub advances: Vec<QuarticLevelAdvanceN2>,
}

#[derive(Clone, Debug)]
pub struct QuarticLadderRoundN2 {
    pub b_mid: BigRat,
    pub steps: Vec<QuarticStageStepN2>,
}

#[derive(Clone, Debug)]
pub struct QuarticCellChainN2Cert {
    pub mode: PoolMode,
    pub r: usize,
    pub a: usize,
    pub d_cell: u128,
    pub s_max: usize,
    pub hw_idx: usize,
    pub init_stage: QuarticStageRow,
    pub rounds: Vec<QuarticLadderRoundN2>,
    pub steps: Vec<QuarticStageStepN2>,
}

#[derive(Clone, Debug)]
pub struct WIntervalChainN2 {
    pub lo: BigRat,
    pub hi: BigRat,
    pub hw_table: Vec<QuarticHWEntryIgnition>,
    pub rpp_table: Vec<QuarticRppN2Entry>,
    pub cells: Vec<QuarticCellChainN2Cert>,
    pub overflow_cell: QuarticCellChainN2Cert,
}

#[derive(Clone, Debug)]
pub struct WTailLayerN2 {
    pub s_cut: usize,
    pub w_cut: BigRat,
    pub close_tail_le: bool,
    pub chains: Vec<WIntervalChainN2>,
}

#[derive(Clone, Debug)]
pub struct WRegionN2 {
    pub lo: BigRat,
    pub hi: BigRat,
    pub layers: Vec<WTailLayerN2>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SynthMode {
    N2,
    N3,
    N3Deep,
    N3W3,
    N3W4,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CoupledD1CellQ {
    pub q_lo: BigRat,
    pub q_hi: BigRat,
    pub s_prev_lb: BigRat,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CoupledJ2CellQ {
    pub p_lo: BigRat,
    pub p_hi: BigRat,
    pub m_hi: BigRat,
    pub u_hi: BigRat,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CoupledJ3D2CellQ {
    pub p_lo: BigRat,
    pub p_hi: BigRat,
    pub t0_lb: BigRat,
}

#[derive(Clone, Debug)]
pub enum RppN3WfCell {
    Iso {
        w_lo: BigRat,
        w_hi: BigRat,
        lam: BigRat,
    },
    Aniso1(RppN2CellQ),
    Aniso2(RppN2CellQ),
    Aniso3(RppN2CellQ),
    Aniso1Coupled {
        c: RppN2CellQ,
        cells: Vec<CoupledD1CellQ>,
    },
    Aniso1CoupledJ2 {
        c: RppN2CellQ,
        a1: BigRat,
        b1: BigRat,
        cells: Vec<CoupledJ2CellQ>,
    },
    Aniso2CoupledJ3 {
        c: RppN2CellQ,
        cells: Vec<CoupledJ3D2CellQ>,
    },
}

impl RppN3WfCell {
    pub fn w_lo(&self) -> &BigRat {
        match self {
            RppN3WfCell::Iso { w_lo, .. } => w_lo,
            RppN3WfCell::Aniso1(c)
            | RppN3WfCell::Aniso2(c)
            | RppN3WfCell::Aniso3(c)
            | RppN3WfCell::Aniso1Coupled { c, .. }
            | RppN3WfCell::Aniso1CoupledJ2 { c, .. }
            | RppN3WfCell::Aniso2CoupledJ3 { c, .. } => &c.w_lo,
        }
    }
    pub fn w_hi(&self) -> &BigRat {
        match self {
            RppN3WfCell::Iso { w_hi, .. } => w_hi,
            RppN3WfCell::Aniso1(c)
            | RppN3WfCell::Aniso2(c)
            | RppN3WfCell::Aniso3(c)
            | RppN3WfCell::Aniso1Coupled { c, .. }
            | RppN3WfCell::Aniso1CoupledJ2 { c, .. }
            | RppN3WfCell::Aniso2CoupledJ3 { c, .. } => &c.w_hi,
        }
    }
}

pub type RppN3WfPair = (Vec<RppN3WfCell>, Vec<RppN3WfCell>);

#[derive(Clone, Debug)]
pub enum QuarticRppN3Entry {
    Ign(QuarticRppEntryIgnition),
    #[allow(dead_code)]
    N2(QuarticRppN2Entry),
    AnisoN3 {
        j: usize,
        s_max: usize,
        r_rad: BigRat,
        r_t3w_sq: BigRat,
        s0_skip: usize,
        s0_rank2: Vec<RppN2Rank2Entry>,
        coloop_rows: Vec<(ColoopRow, usize, Vec<RppN2Rank2Entry>)>,
        sjm2_row: Option<(RppN3WfPair, usize, Vec<RppN2Rank2Entry>)>,
        sjm1_row: Option<RppN3WfPair>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Stage2LagrangeCoupledCert {
    pub min_c: LagrangeCert,
    pub mout_c: LagrangeCert,
    pub min_e: LagrangeCert,
    pub mout_e: LagrangeCert,
    pub end_cert: ExpEndpointCert,
}

#[derive(Clone, Debug)]
pub enum BranchAClosure {
    RhoLtHalf,
    BoostSharp(Vec<BigRat>),
    LagMemC {
        lag_bound: BigRat,
        cert: Stage2LagrangeCoupledCert,
        lam_hi: BigRat,
        u_cert: RatLogCert,
    },
}

#[derive(Clone, Debug)]
pub struct Stage2BranchCoupledRow {
    pub branch_a: BranchAClosure,
    pub x_cut: BigRat,
    pub cuts_b: Vec<BigRat>,
    pub lag_not_c: Option<(BigRat, Stage2LagrangeCoupledCert, BigRat, RatLogCert)>,
}

#[derive(Clone, Debug)]
pub struct Stage2BranchCoupledPddRow {
    pub gp: u128,
    pub pdd: PddLogCert,
    pub core: Stage2BranchCoupledRow,
}

#[derive(Clone, Debug)]
pub enum QuarticStage2WitnessFused {
    N2(QuarticStage2WitnessN2),
    T3wBoostUncond { cuts: Vec<BigRat> },
    T3wBoostSharp { cuts_a: Vec<BigRat>, cuts_b: Vec<BigRat> },
    RhoT3wBoostSharpDmax { m_grid: u64, cuts_a: Vec<BigRat>, cuts_b: Vec<BigRat> },
    RhoT3wBoostSharpPdd { m_grid: u64, cuts_a: Vec<BigRat>, cuts_b: Vec<BigRat>, row: Stage2RhoT3wPddRow },
    BranchCoupledDmax { m_grid: u64, row: Stage2BranchCoupledRow },
    BranchCoupledPdd { m_grid: u64, row: Stage2BranchCoupledPddRow },
    TailLeLagrangeCoupledDmax { m_grid: u64, row: Stage2LagrangeTailLeDmaxRow },
    TailLeLagrangeCoupledPdd { m_grid: u64, row: Stage2LagrangeTailLePddRow },
}

#[derive(Clone, Debug)]
pub struct QuarticLevelAdvanceN3 {
    pub j_idx: usize,
    pub rpp_idx: usize,
    pub s2_certs: Vec<(usize, QuarticStage2WitnessFused)>,
}

#[derive(Clone, Debug)]
pub struct QuarticStageStepN3 {
    pub next: QuarticStageRow,
    pub advances: Vec<QuarticLevelAdvanceN3>,
}

#[derive(Clone, Debug)]
pub struct QuarticLadderRoundN3 {
    pub b_mid: BigRat,
    pub steps: Vec<QuarticStageStepN3>,
}

#[derive(Clone, Debug)]
pub struct QuarticCellChainN3Cert {
    pub mode: PoolMode,
    pub r: usize,
    pub a: usize,
    pub d_cell: u128,
    pub s_max: usize,
    pub hw_idx: usize,
    pub init_stage: QuarticStageRow,
    pub rounds: Vec<QuarticLadderRoundN3>,
    pub steps: Vec<QuarticStageStepN3>,
}

#[derive(Clone, Debug)]
pub struct WIntervalChainN3 {
    pub lo: BigRat,
    pub hi: BigRat,
    pub hw_table: Vec<QuarticHWEntryIgnition>,
    pub rpp_table: Vec<QuarticRppN3Entry>,
    pub cells: Vec<QuarticCellChainN3Cert>,
    pub overflow_cell: QuarticCellChainN3Cert,
}

#[derive(Clone, Debug)]
pub struct WTailLayerN3 {
    pub s_cut: usize,
    pub w_cut: BigRat,
    pub close_tail_le: bool,
    pub chains: Vec<WIntervalChainN3>,
}

#[derive(Clone, Debug)]
pub struct WRegionN3 {
    pub lo: BigRat,
    pub hi: BigRat,
    pub layers: Vec<WTailLayerN3>,
}

#[derive(Clone, Debug)]
pub enum RppN3Rank2CellDeep {
    Base(RppN2CellQ),
    Sharp {
        c: RppN2CellQ,
        m1_drop: BigRat,
        use_max_card: bool,
    },
}

impl RppN3Rank2CellDeep {
    pub fn cell(&self) -> &RppN2CellQ {
        match self {
            RppN3Rank2CellDeep::Base(c) | RppN3Rank2CellDeep::Sharp { c, .. } => c,
        }
    }
    pub fn w_lo(&self) -> &BigRat {
        &self.cell().w_lo
    }
    pub fn w_hi(&self) -> &BigRat {
        &self.cell().w_hi
    }
}

#[derive(Clone, Debug)]
pub struct RppN3Rank2EntryDeep {
    pub k_g: usize,
    pub cells_a: Vec<RppN3Rank2CellDeep>,
    pub cells_b: Vec<RppN3Rank2CellDeep>,
}

#[derive(Clone, Debug)]
pub enum RppN3Rank3CellDeep {
    Base(RppN2CellQ),
    Sharp {
        c: RppN2CellQ,
        m1_drop: BigRat,
        use_max_card: bool,
    },
}

impl RppN3Rank3CellDeep {
    pub fn cell(&self) -> &RppN2CellQ {
        match self {
            RppN3Rank3CellDeep::Base(c) | RppN3Rank3CellDeep::Sharp { c, .. } => c,
        }
    }
    pub fn w_lo(&self) -> &BigRat {
        &self.cell().w_lo
    }
    pub fn w_hi(&self) -> &BigRat {
        &self.cell().w_hi
    }
}

#[derive(Clone, Debug)]
pub struct RppN3Rank3EntryDeep {
    pub k_h: usize,
    pub cells_a: Vec<RppN3Rank3CellDeep>,
    pub cells_b: Vec<RppN3Rank3CellDeep>,
}

#[derive(Clone, Debug)]
pub enum RppN3Sjm3WfCell {
    Iso {
        w_lo: BigRat,
        w_hi: BigRat,
        lam: BigRat,
    },
    Aniso3Sjm3(RppN2CellQ),
}

impl RppN3Sjm3WfCell {
    pub fn w_lo(&self) -> &BigRat {
        match self {
            RppN3Sjm3WfCell::Iso { w_lo, .. } => w_lo,
            RppN3Sjm3WfCell::Aniso3Sjm3(c) => &c.w_lo,
        }
    }
    pub fn w_hi(&self) -> &BigRat {
        match self {
            RppN3Sjm3WfCell::Iso { w_hi, .. } => w_hi,
            RppN3Sjm3WfCell::Aniso3Sjm3(c) => &c.w_hi,
        }
    }
}

#[derive(Clone, Debug)]
pub struct RppN3DeepColoopRow {
    pub cells_a: Vec<ColoopWfCell>,
    pub cells_b: Vec<ColoopWfCell>,
    pub s2_skip: usize,
    pub s2_rank2: Vec<RppN3Rank2EntryDeep>,
    pub s3_skip: usize,
    pub s3_rank3: Vec<RppN3Rank3EntryDeep>,
    pub rank3_first: bool,
}

#[derive(Clone, Debug)]
pub struct RppN3DeepSjm3Row {
    pub cells_a: Vec<RppN3Sjm3WfCell>,
    pub cells_b: Vec<RppN3Sjm3WfCell>,
    pub s2_skip: usize,
    pub s2_rank2: Vec<RppN3Rank2EntryDeep>,
    pub s3_skip: usize,
    pub s3_rank3: Vec<RppN3Rank3EntryDeep>,
    pub rank3_first: bool,
}

#[derive(Clone, Debug)]
pub struct RppN3DeepSjm2Row {
    pub cells_a: Vec<RppN3WfCell>,
    pub cells_b: Vec<RppN3WfCell>,
    pub s2_skip: usize,
    pub s2_rank2: Vec<RppN3Rank2EntryDeep>,
}

#[derive(Clone, Debug)]
pub enum QuarticRppN3DeepEntry {
    N3(QuarticRppN3Entry),
    AnisoN3Deep {
        j: usize,
        s_max: usize,
        r_rad: BigRat,
        r_t3w_sq: BigRat,
        s0_skip2: usize,
        s0_rank2: Vec<RppN3Rank2EntryDeep>,
        s0_skip3: usize,
        s0_rank3: Vec<RppN3Rank3EntryDeep>,
        s0_rank3_first: bool,
        coloop_rows: Vec<RppN3DeepColoopRow>,
        sjm3_row: Option<RppN3DeepSjm3Row>,
        sjm2_row: Option<RppN3DeepSjm2Row>,
        sjm1_row: Option<RppN3WfPair>,
    },
}

#[derive(Clone, Debug)]
pub struct WIntervalChainN3Deep {
    pub lo: BigRat,
    pub hi: BigRat,
    pub hw_table: Vec<QuarticHWEntryIgnition>,
    pub rpp_table: Vec<QuarticRppN3DeepEntry>,
    pub cells: Vec<QuarticCellChainN3Cert>,
    pub overflow_cell: QuarticCellChainN3Cert,
}

#[derive(Clone, Debug)]
pub struct WTailLayerN3Deep {
    pub s_cut: usize,
    pub w_cut: BigRat,
    pub close_tail_le: bool,
    pub chains: Vec<WIntervalChainN3Deep>,
}

#[derive(Clone, Debug)]
pub struct WRegionN3Deep {
    pub lo: BigRat,
    pub hi: BigRat,
    pub layers: Vec<WTailLayerN3Deep>,
}

#[derive(Clone, Debug)]
pub enum QuarticRppN3DeepW3Entry {
    Deep(QuarticRppN3DeepEntry),
    AnisoN3DeepW3 {
        j: usize,
        s_max: usize,
        r_rad: BigRat,
        r_t3w_sq: BigRat,
        s0_skip2: usize,
        s0_rank2: Vec<RppN3Rank2EntryDeep>,
        s0_skip3: usize,
        s0_rank3: Vec<RppN3Rank3EntryDeep>,
        s0_rank3_first: bool,
        coloop_rows: Vec<RppN3DeepColoopRow>,
        sjm3_row: Option<RppN3DeepSjm3Row>,
        sjm2_row: Option<RppN3DeepSjm2Row>,
        sjm1_row: Option<RppN3WfPair>,
    },
}

#[derive(Clone, Debug)]
pub struct WIntervalChainN3DeepW3 {
    pub lo: BigRat,
    pub hi: BigRat,
    pub hw_table: Vec<QuarticHWEntryIgnition>,
    pub rpp_table: Vec<QuarticRppN3DeepW3Entry>,
    pub cells: Vec<QuarticCellChainN3Cert>,
    pub overflow_cell: QuarticCellChainN3Cert,
}

#[derive(Clone, Debug)]
pub struct WTailLayerN3DeepW3 {
    pub s_cut: usize,
    pub w_cut: BigRat,
    pub close_tail_le: bool,
    pub chains: Vec<WIntervalChainN3DeepW3>,
}

#[derive(Clone, Debug)]
pub struct WRegionN3DeepW3 {
    pub lo: BigRat,
    pub hi: BigRat,
    pub layers: Vec<WTailLayerN3DeepW3>,
}

#[derive(Clone, Debug)]
pub enum QuarticRppN3DeepHkz3Entry {
    Deep(QuarticRppN3DeepEntry),
    AnisoN3DeepHkz3 {
        j: usize,
        s_max: usize,
        r_rad: BigRat,
        r_t3w_sq: BigRat,
        s0_skip2: usize,
        s0_rank2: Vec<RppN3Rank2EntryDeep>,
        s0_skip3: usize,
        s0_rank3: Vec<RppN3Rank3EntryDeep>,
        s0_rank3_first: bool,
        coloop_rows: Vec<RppN3DeepColoopRow>,
        sjm3_row: Option<RppN3DeepSjm3Row>,
        sjm2_row: Option<RppN3DeepSjm2Row>,
        sjm1_row: Option<RppN3WfPair>,
    },
}

#[derive(Clone, Debug)]
pub struct WIntervalChainN3DeepHkz3 {
    pub lo: BigRat,
    pub hi: BigRat,
    pub hw_table: Vec<QuarticHWEntryIgnition>,
    pub rpp_table: Vec<QuarticRppN3DeepHkz3Entry>,
    pub cells: Vec<QuarticCellChainN3Cert>,
    pub overflow_cell: QuarticCellChainN3Cert,
}

#[derive(Clone, Debug)]
pub struct WTailLayerN3DeepHkz3 {
    pub s_cut: usize,
    pub w_cut: BigRat,
    pub close_tail_le: bool,
    pub chains: Vec<WIntervalChainN3DeepHkz3>,
}

#[derive(Clone, Debug)]
pub struct WRegionN3DeepHkz3 {
    pub lo: BigRat,
    pub hi: BigRat,
    pub layers: Vec<WTailLayerN3DeepHkz3>,
}

#[derive(Clone, Debug)]
pub enum SolvedRegion {
    Boost(WRegionBoost),
    N2(WRegionN2),
    N3(WRegionN3),
    N3Deep(WRegionN3Deep),
    N3DeepW3(WRegionN3DeepW3),
    N3DeepHkz3(WRegionN3DeepHkz3),
}

#[derive(Clone, Debug)]
pub struct PrimeCert {
    pub label: String,
    pub d_base: u64,
    pub b_cert: BigRat,
    pub primes: Vec<u64>,
    pub pdd: PddLogCert,
    pub modulus: BigUint,
}
