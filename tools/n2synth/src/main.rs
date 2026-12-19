//! `lr-n2-synth`: Pure, zero-dependency, multi-threaded Rust Wave N2 certificate
//! synthesizer and direct `QCert1` emitter.

mod bigint;
mod caps;
mod codec;
mod hw_rpp;
mod qmath;
mod solver;
mod stage2;
mod types;

use crate::bigint::BigRat;
use crate::caps::{base_lcm_for_n, build_n2_caps, parse_cap_overrides, CapPreset, KConfig};
use crate::codec::{
    emit_full_qcert1_suite, emit_full_qcert3_deep_suite, emit_full_qcert3_deep_w3_suite,
    emit_full_qcert3_suite, emit_full_qcert3_w4_suite, emit_single_region_test, SolvedRound,
};
use crate::hw_rpp::synthesize_calc_table_for_n;
use crate::solver::{
    build_prime_cert_for_pmin, build_w_grid_for_round, compute_nq_floor, solve_region_worker,
    RoundContext, SynthOptions,
};
use crate::stage2::{pdd_loss_log, Stage2Cache};
use crate::types::{SolvedRegion, SynthMode};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

#[derive(Clone, Debug)]
struct RoundSpec {
    b_round: BigRat,
    is_boost: bool,
    is_coarse: bool,
}

#[derive(Clone, Debug)]
struct SingleRegionSpec {
    b_prior: Option<BigRat>,
    b_round: BigRat,
    is_boost: bool,
    is_fine: bool,
    is_final: bool,
    reg_idx: usize,
}

#[derive(Clone, Debug)]
struct RegionSplitSpec {
    round_b: BigRat,
    reg_idx: usize,
    cuts: Vec<BigRat>,
}

struct CliArgs {
    k: usize,
    b_target: Option<BigRat>,
    suffix: String,
    steps: usize,
    sig: usize,
    ge: Option<Vec<(usize, BigRat)>>,
    cap_preset: Option<String>,
    cap_override: String,
    caps_mod: Option<String>,
    caps_ident: Option<String>,
    schedule: Option<Vec<RoundSpec>>,
    region_splits: Vec<RegionSplitSpec>,
    threads: usize,
    cache_dir: Option<PathBuf>,
    d512: bool,
    d_pp: Vec<u64>,
    mode: SynthMode,
    base_lcm_pdd: Option<bool>,
    single_region: Option<SingleRegionSpec>,
    out_dir: Option<PathBuf>,
    repo_root: PathBuf,
}

fn print_usage() {
    eprintln!(
        "Usage: lr-n2-synth --k <18|19|20|21> [OPTIONS]\n\
         \n\
         Options:\n\
         \x20 --k <18|19|20|21>              Number of runners k (n = k - 1)\n\
         \x20 --b-target <num/den>           Target B (e.g. 1243/2, 1431/2)\n\
         \x20 --suffix <tag>                 Output suffix (e.g. 621, 715)\n\
         \x20 --steps <N>                    RPP bisection steps (default: 10)\n\
         \x20 --sig <N>                      Prefix floor sig digits (default: 4)\n\
         \x20 --ge <s:num/den,...>           Stage-1 tail-ge cuts (e.g. 3:1/200)\n\
         \x20 --cap-preset <name>            Cap preset (K19_V6, K20_V6, K20_V6EXT, K21_V6, K21_V6EXT, K19_529, K19_532, K20_611, K21_702, ...)\n\
         \x20 --cap-override <r,a=val;...>   Cap overrides (e.g. 5,11=589;5,12=589)\n\
         \x20 --caps-mod <LeanMod>           Lean caps module (default: GenumCapsN2)\n\
         \x20 --caps-ident <ident>           Lean caps identifier\n\
         \x20 --schedule <spec>              Custom round list: B:boost|n2[:coarse|fine],...\n\
         \x20 --region-split <B:idx:w0,...>  Targeted W-subdivision (repeatable)\n\
         \x20 --threads <N>                  Worker threads (default: 12)\n\
         \x20 --cache-dir <dir>              Optional per-round progress/cache dir\n\
         \x20 --d512                         Upgrade D_base to 7,449,361,920 (2^9 factor) for k>=19\n\
         \x20 --d-pp <csv>                   Upgrade D_base with prime powers from {{512,361,529,243,625,343,729,841}}\n\
         \x20 --mode <n2|n3|n3-deep|n3-w3|n3-w4>  Kernel/codec mode (n3-w4 = Wave N3-W4 QCert3DeepHkz3 + BaseLcm-PDD default)\n\
         \x20 --base-lcm-pdd                 Enable zero-loss BaseLcm-PDD (default in n3-w4; optional in n3-deep/n3-w3)\n\
         \x20 --no-base-lcm-pdd              Disable BaseLcm-PDD (fall back to legacy facs PDD)\n\
         \x20 --single-region <bp:br:boost:fine:final:idx>  Emit 1 isolated test chunk\n\
         \x20 --out-dir <dir>                Output directory (for --single-region or sieve)\n\
         \x20 --repo-root <dir>              Repository root (default: .)"
    );
}

fn parse_ge_spec(s: &str) -> Result<Vec<(usize, BigRat)>, String> {
    let mut out = Vec::new();
    for tok in s.split(',') {
        let tok = tok.trim();
        if tok.is_empty() {
            continue;
        }
        let parts: Vec<&str> = tok.split(':').collect();
        if parts.len() != 2 {
            return Err(format!("invalid --ge token '{}' (expected s:num/den)", tok));
        }
        let s_val: usize = parts[0]
            .trim()
            .parse()
            .map_err(|_| format!("invalid s in --ge '{}'", tok))?;
        let w_val = BigRat::parse_str(parts[1].trim())
            .map_err(|_| format!("invalid rational in --ge '{}'", tok))?;
        out.push((s_val, w_val));
    }
    Ok(out)
}

fn parse_schedule(s: &str) -> Result<Vec<RoundSpec>, String> {
    let mut out = Vec::new();
    for tok in s.split(',') {
        let tok = tok.trim();
        if tok.is_empty() {
            continue;
        }
        let parts: Vec<&str> = tok.split(':').collect();
        if parts.len() < 2 || parts.len() > 3 {
            return Err(format!(
                "invalid --schedule token '{}' (expected B:boost|n2[:coarse|fine])",
                tok
            ));
        }
        let b_round = BigRat::parse_str(parts[0].trim())
            .map_err(|_| format!("invalid B in --schedule '{}'", tok))?;
        let is_boost = match parts[1].trim().to_ascii_lowercase().as_str() {
            "boost" | "b" | "ign" | "1" => true,
            "n2" | "n" | "0" => false,
            other => return Err(format!("invalid round kind '{}' in --schedule", other)),
        };
        let is_coarse = if parts.len() == 3 {
            match parts[2].trim().to_ascii_lowercase().as_str() {
                "coarse" | "c" => true,
                "fine" | "f" => false,
                other => return Err(format!("invalid grid kind '{}' in --schedule", other)),
            }
        } else {
            false
        };
        out.push(RoundSpec {
            b_round,
            is_boost,
            is_coarse,
        });
    }
    Ok(out)
}

fn parse_region_split(s: &str) -> Result<RegionSplitSpec, String> {
    let parts: Vec<&str> = s.split(':').collect();
    if parts.len() != 3 {
        return Err(format!(
            "invalid --region-split '{}' (expected round_b:reg_idx:w0,w1,...)",
            s
        ));
    }
    let round_b = BigRat::parse_str(parts[0].trim())
        .map_err(|_| format!("invalid round_b in --region-split '{}'", s))?;
    let reg_idx: usize = parts[1]
        .trim()
        .parse()
        .map_err(|_| format!("invalid reg_idx in --region-split '{}'", s))?;
    let mut cuts = Vec::new();
    for w in parts[2].split(',') {
        let w = w.trim();
        if w.is_empty() {
            continue;
        }
        let r = BigRat::parse_str(w)
            .map_err(|_| format!("invalid cut '{}' in --region-split", w))?;
        cuts.push(r);
    }
    if cuts.len() < 2 {
        return Err(format!("--region-split '{}' needs at least 2 cuts", s));
    }
    Ok(RegionSplitSpec {
        round_b,
        reg_idx,
        cuts,
    })
}

fn parse_d_pp(s: &str) -> Result<Vec<u64>, String> {
    let mut out = Vec::new();
    for tok in s.split(',') {
        let tok = tok.trim();
        if tok.is_empty() {
            continue;
        }
        let v: u64 = tok
            .parse()
            .map_err(|_| format!("invalid --d-pp token '{}'", tok))?;
        match v {
            512 | 361 | 529 | 243 | 625 | 343 | 729 | 841 => out.push(v),
            _ => {
                return Err(format!(
                    "unsupported prime power {} in --d-pp (expected subset of {{512,361,529,243,625,343,729,841}})",
                    v
                ));
            }
        }
    }
    Ok(out)
}

fn d_pp_to_factor(pp: u64) -> Result<(u64, u32), String> {
    match pp {
        512 => Ok((2, 9)),
        243 => Ok((3, 5)),
        729 => Ok((3, 6)),
        625 => Ok((5, 4)),
        343 => Ok((7, 3)),
        361 => Ok((19, 2)),
        529 => Ok((23, 2)),
        841 => Ok((29, 2)),
        _ => Err(format!("unsupported prime power {}", pp)),
    }
}

fn apply_d_pp(cfg: &mut KConfig, pps: &[u64]) -> Result<(), String> {
    if pps.is_empty() {
        return Ok(());
    }
    if cfg.k < 19 {
        return Err(format!("--d-pp requires k >= 19 (got k={})", cfg.k));
    }
    let mut facs = cfg.facs.clone();
    for &pp in pps {
        let (p, exp) = d_pp_to_factor(pp)?;
        if let Some(entry) = facs.iter_mut().find(|(fp, _)| *fp == p) {
            entry.1 = entry.1.max(exp);
        } else {
            facs.push((p, exp));
        }
    }
    facs.sort_by_key(|&(p, _)| p);
    let mut d: u64 = 1;
    for &(p, exp) in &facs {
        let p_pow = p
            .checked_pow(exp)
            .ok_or_else(|| format!("prime power {}^{} overflowed u64", p, exp))?;
        d = d
            .checked_mul(p_pow)
            .ok_or_else(|| format!("D_base overflowed u64 when applying --d-pp {:?}", pps))?;
    }
    cfg.d_base = d;
    cfg.facs = facs;
    Ok(())
}

fn parse_single_region(s: &str) -> Result<SingleRegionSpec, String> {
    let parts: Vec<&str> = s.split(':').collect();
    if parts.len() != 6 {
        return Err(format!(
            "invalid --single-region '{}' (expected b_prior:b_round:is_boost:is_fine:is_final:reg_idx)",
            s
        ));
    }
    let bp_s = parts[0].trim().to_ascii_lowercase();
    let b_prior = if bp_s == "none" || bp_s == "-" || bp_s.is_empty() {
        None
    } else {
        Some(
            BigRat::parse_str(parts[0].trim())
                .map_err(|_| format!("invalid b_prior in --single-region '{}'", s))?,
        )
    };
    let b_round = BigRat::parse_str(parts[1].trim())
        .map_err(|_| format!("invalid b_round in --single-region '{}'", s))?;
    let parse_flag = |tok: &str, name: &str| -> Result<bool, String> {
        match tok.trim().to_ascii_lowercase().as_str() {
            "1" | "true" | "yes" | "y" => Ok(true),
            "0" | "false" | "no" | "n" => Ok(false),
            _ => Err(format!("invalid {} '{}' in --single-region", name, tok)),
        }
    };
    let is_boost = parse_flag(parts[2], "is_boost")?;
    let is_fine = parse_flag(parts[3], "is_fine")?;
    let is_final = parse_flag(parts[4], "is_final")?;
    let reg_idx: usize = parts[5]
        .trim()
        .parse()
        .map_err(|_| format!("invalid reg_idx in --single-region '{}'", s))?;
    Ok(SingleRegionSpec {
        b_prior,
        b_round,
        is_boost,
        is_fine,
        is_final,
        reg_idx,
    })
}

fn parse_args() -> Result<CliArgs, String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
        print_usage();
        std::process::exit(0);
    }

    let mut k: Option<usize> = None;
    let mut b_target: Option<BigRat> = None;
    let mut suffix = String::new();
    let mut steps: usize = 10;
    let mut sig: usize = 4;
    let mut ge: Option<Vec<(usize, BigRat)>> = None;
    let mut cap_preset: Option<String> = None;
    let mut cap_override = String::new();
    let mut caps_mod: Option<String> = None;
    let mut caps_ident: Option<String> = None;
    let mut schedule: Option<Vec<RoundSpec>> = None;
    let mut region_splits: Vec<RegionSplitSpec> = Vec::new();
    let mut threads: usize = 12;
    let mut cache_dir: Option<PathBuf> = None;
    let mut d512 = false;
    let mut d_pp: Vec<u64> = Vec::new();
    let mut mode = SynthMode::N2;
    let mut base_lcm_pdd: Option<bool> = None;
    let mut single_region: Option<SingleRegionSpec> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut repo_root = PathBuf::from(".");

    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        let next_val = |idx: &mut usize, name: &str| -> Result<String, String> {
            *idx += 1;
            if *idx >= args.len() {
                return Err(format!("missing value for {}", name));
            }
            Ok(args[*idx].clone())
        };
        match flag {
            "--k" => {
                let v = next_val(&mut i, "--k")?;
                k = Some(v.parse().map_err(|_| format!("invalid --k '{}'", v))?);
            }
            "--b-target" => {
                let v = next_val(&mut i, "--b-target")?;
                b_target = Some(
                    BigRat::parse_str(&v)
                        .map_err(|_| format!("invalid --b-target '{}'", v))?,
                );
            }
            "--suffix" => {
                suffix = next_val(&mut i, "--suffix")?;
            }
            "--steps" => {
                let v = next_val(&mut i, "--steps")?;
                steps = v.parse().map_err(|_| format!("invalid --steps '{}'", v))?;
            }
            "--sig" => {
                let v = next_val(&mut i, "--sig")?;
                sig = v.parse().map_err(|_| format!("invalid --sig '{}'", v))?;
            }
            "--ge" => {
                let v = next_val(&mut i, "--ge")?;
                ge = Some(parse_ge_spec(&v)?);
            }
            "--cap-preset" => {
                cap_preset = Some(next_val(&mut i, "--cap-preset")?);
            }
            "--cap-override" => {
                let v = next_val(&mut i, "--cap-override")?;
                if !cap_override.is_empty() {
                    cap_override.push(';');
                }
                cap_override.push_str(&v);
            }
            "--caps-mod" => {
                caps_mod = Some(next_val(&mut i, "--caps-mod")?);
            }
            "--caps-ident" => {
                caps_ident = Some(next_val(&mut i, "--caps-ident")?);
            }
            "--schedule" => {
                let v = next_val(&mut i, "--schedule")?;
                schedule = Some(parse_schedule(&v)?);
            }
            "--region-split" => {
                let v = next_val(&mut i, "--region-split")?;
                region_splits.push(parse_region_split(&v)?);
            }
            "--threads" => {
                let v = next_val(&mut i, "--threads")?;
                threads = v.parse().map_err(|_| format!("invalid --threads '{}'", v))?;
                if threads == 0 {
                    threads = 1;
                }
            }
            "--cache-dir" => {
                cache_dir = Some(PathBuf::from(next_val(&mut i, "--cache-dir")?));
            }
            "--d512" => {
                d512 = true;
            }
            "--d-pp" => {
                let v = next_val(&mut i, "--d-pp")?;
                d_pp.extend(parse_d_pp(&v)?);
            }
            "--mode" => {
                let v = next_val(&mut i, "--mode")?;
                mode = match v.trim().to_ascii_lowercase().as_str() {
                    "n2" | "qcert1" => SynthMode::N2,
                    "n3" | "qcert3" => SynthMode::N3,
                    "n3-deep" | "n3deep" | "qcert3deep" => SynthMode::N3Deep,
                    "n3-w3" | "n3w3" | "qcert3deepw3" => SynthMode::N3W3,
                    "n3-w4" | "n3w4" | "qcert3deephkz3" => SynthMode::N3W4,
                    other => {
                        return Err(format!(
                            "invalid --mode '{}' (expected n2, n3, n3-deep, n3-w3, or n3-w4)",
                            other
                        ))
                    }
                };
            }
            "--base-lcm-pdd" => {
                base_lcm_pdd = Some(true);
            }
            "--no-base-lcm-pdd" => {
                base_lcm_pdd = Some(false);
            }
            "--single-region" => {
                let v = next_val(&mut i, "--single-region")?;
                single_region = Some(parse_single_region(&v)?);
            }
            "--out-dir" => {
                out_dir = Some(PathBuf::from(next_val(&mut i, "--out-dir")?));
            }
            "--repo-root" => {
                repo_root = PathBuf::from(next_val(&mut i, "--repo-root")?);
            }
            other => {
                return Err(format!("unknown argument '{}'", other));
            }
        }
        i += 1;
    }

    let k = k.ok_or_else(|| "missing required --k <18|19|20|21>".to_string())?;
    Ok(CliArgs {
        k,
        b_target,
        suffix,
        steps,
        sig,
        ge,
        cap_preset,
        cap_override,
        caps_mod,
        caps_ident,
        schedule,
        region_splits,
        threads,
        cache_dir,
        d512,
        d_pp,
        mode,
        base_lcm_pdd,
        single_region,
        out_dir,
        repo_root,
    })
}

fn apply_region_splits(
    base_grid: Vec<(BigRat, BigRat)>,
    b_round: &BigRat,
    splits: &[RegionSplitSpec],
) -> Vec<(BigRat, BigRat)> {
    let mut by_idx: HashMap<usize, Vec<(BigRat, BigRat)>> = HashMap::new();
    for sp in splits {
        if &sp.round_b == b_round {
            let mut sub = Vec::new();
            for w in sp.cuts.windows(2) {
                if w[0] < w[1] {
                    sub.push((w[0].clone(), w[1].clone()));
                }
            }
            if !sub.is_empty() {
                by_idx.insert(sp.reg_idx, sub);
            }
        }
    }
    if by_idx.is_empty() {
        return base_grid;
    }
    let mut out = Vec::new();
    for (idx, reg) in base_grid.into_iter().enumerate() {
        if let Some(sub) = by_idx.get(&idx) {
            out.extend(sub.iter().cloned());
        } else {
            out.push(reg);
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn solve_round_parallel(
    ctx: &RoundContext<'_>,
    grid: &[(BigRat, BigRat)],
    threads: usize,
) -> Result<Vec<SolvedRegion>, String> {
    let n_regs = grid.len();
    let n_workers = threads.min(n_regs).max(1);
    let next_idx = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<SolvedRegion>>> = Mutex::new(vec![None; n_regs]);
    let first_err: Mutex<Option<String>> = Mutex::new(None);

    std::thread::scope(|s| {
        for _ in 0..n_workers {
            s.spawn(|| {
                loop {
                    if first_err.lock().unwrap().is_some() {
                        break;
                    }
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= n_regs {
                        break;
                    }
                    let (ref lo, ref hi) = grid[idx];
                    match solve_region_worker(ctx, lo, hi) {
                        Ok(solved) => {
                            results.lock().unwrap()[idx] = Some(solved);
                        }
                        Err(e) => {
                            let mut guard = first_err.lock().unwrap();
                            if guard.is_none() {
                                *guard = Some(format!("region[{}] [{}, {}]: {}", idx, lo, hi, e));
                            }
                            break;
                        }
                    }
                }
            });
        }
    });

    if let Some(err) = first_err.into_inner().unwrap() {
        return Err(err);
    }
    let out: Vec<SolvedRegion> = results
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|o| o.expect("all regions solved"))
        .collect();
    Ok(out)
}

fn resolve_stage1_ge(cfg: &KConfig, cli_ge: Option<Vec<(usize, BigRat)>>) -> Vec<(usize, BigRat)> {
    cli_ge.unwrap_or_else(|| cfg.default_stage1_ge.clone())
}

fn normalize_caps_mod(raw: String) -> String {
    raw.trim()
        .strip_prefix("LonelyRunner.Sieve.")
        .unwrap_or(raw.trim())
        .to_string()
}

fn resolve_caps_config(
    cfg: &mut KConfig,
    cap_preset: Option<&str>,
    cli_caps_mod: Option<String>,
    cli_caps_ident: Option<String>,
    cli_overrides: &[(usize, usize, u128)],
) -> Result<(String, String, Vec<(usize, usize, u128)>), String> {
    let preset = match cap_preset {
        Some(name) => Some(CapPreset::from_name(name)?),
        None => CapPreset::for_caps_mod_or_ident(
            cli_caps_mod.as_deref(),
            cli_caps_ident.as_deref(),
        ),
    };
    let mut overrides = Vec::new();
    let (caps_mod, caps_ident) = if let Some(p) = preset {
        if p.k != cfg.k {
            return Err(format!(
                "cap preset '{}' is for k={}, but --k {} was requested",
                p.name, p.k, cfg.k
            ));
        }
        cfg.v5_mod = p.v5_mod.to_string();
        cfg.v5_def = p.v5_def.to_string();
        cfg.v5_sound = p.v5_sound.to_string();
        if let Some(r_hi) = p.r_hi {
            cfg.r_hi = r_hi;
        }
        overrides.extend_from_slice(&p.overrides);
        let m = cli_caps_mod
            .map(normalize_caps_mod)
            .unwrap_or_else(|| p.caps_mod.to_string());
        let id = cli_caps_ident.unwrap_or_else(|| p.caps_ident.to_string());
        (m, id)
    } else {
        let m = cli_caps_mod
            .map(normalize_caps_mod)
            .unwrap_or_else(|| cfg.default_caps_mod.clone());
        let id = cli_caps_ident.unwrap_or_else(|| cfg.default_caps_ident.clone());
        (m, id)
    };
    overrides.extend_from_slice(cli_overrides);
    Ok((caps_mod, caps_ident, overrides))
}

fn default_schedule(cfg: &KConfig, b_target: &BigRat) -> Vec<RoundSpec> {
    let mut sched = Vec::new();
    for b in &cfg.ladder_mids {
        if b > b_target {
            sched.push(RoundSpec {
                b_round: b.clone(),
                is_boost: true,
                is_coarse: true,
            });
        }
    }
    for b in &cfg.fine_ign_mids {
        if b > b_target {
            sched.push(RoundSpec {
                b_round: b.clone(),
                is_boost: true,
                is_coarse: false,
            });
        }
    }
    for b in &cfg.aniso_mids {
        if b > b_target {
            sched.push(RoundSpec {
                b_round: b.clone(),
                is_boost: false,
                is_coarse: false,
            });
        }
    }
    sched.push(RoundSpec {
        b_round: b_target.clone(),
        is_boost: false,
        is_coarse: false,
    });
    sched
}

fn run() -> Result<(), String> {
    let t_total = Instant::now();
    let cli = parse_args()?;
    let mut cfg = KConfig::for_k(cli.k)?;
    if cli.d512 {
        if cfg.k < 19 {
            return Err(format!("--d512 requires k >= 19 (got k={})", cfg.k));
        }
        cfg.d_base = 7_449_361_920;
        cfg.facs[0] = (2, 9);
    }
    if !cli.d_pp.is_empty() {
        apply_d_pp(&mut cfg, &cli.d_pp)?;
    }
    let b_target = cli
        .b_target
        .clone()
        .unwrap_or_else(|| cfg.default_b_target.clone());
    let cli_overrides = parse_cap_overrides(&cli.cap_override)?;
    let (caps_mod, caps_ident, overrides) = resolve_caps_config(
        &mut cfg,
        cli.cap_preset.as_deref(),
        cli.caps_mod.clone(),
        cli.caps_ident.clone(),
        &cli_overrides,
    )?;

    let mut opts = SynthOptions::default();
    opts.rpp_steps = cli.steps;
    opts.prefix_sig = cli.sig;
    opts.stage1_ge = resolve_stage1_ge(&cfg, cli.ge);
    opts.mode = cli.mode;

    let base_lcm_pdd = cli.base_lcm_pdd.unwrap_or(cli.mode == SynthMode::N3W4);
    if base_lcm_pdd && !matches!(cli.mode, SynthMode::N3Deep | SynthMode::N3W3 | SynthMode::N3W4) {
        return Err(format!(
            "--base-lcm-pdd is only supported in n3-deep, n3-w3, and n3-w4 modes (got {:?})",
            cli.mode
        ));
    }

    let sieve_dir_repo = cli.repo_root.join("LonelyRunner").join("Sieve");
    let (_cap_map, active_cells) = build_n2_caps(&sieve_dir_repo, cfg.n, cfg.r_hi, &overrides)?;
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let (nq_floor, nq_cert) = compute_nq_floor(cfg.d_base, &b_target)?;
    let (pdd_n_q, pdd_facs, pdd_losses, ctx_d_base) = if base_lcm_pdd {
        let d0_base = base_lcm_for_n(cfg.n);
        if cfg.d_base % d0_base != 0 {
            return Err(format!(
                "--base-lcm-pdd requires D_base={} to be a multiple of baseLcm({})={}",
                cfg.d_base, cfg.n, d0_base
            ));
        }
        (
            nq_floor.mul_u64(d0_base),
            Vec::<(u64, u32)>::new(),
            vec![0.0_f64; cfg.n + 1],
            1u64,
        )
    } else {
        let losses: Vec<f64> = (0..=cfg.n)
            .map(|s| {
                if s == 0 {
                    0.0
                } else {
                    pdd_loss_log(&cfg.facs, s)
                }
            })
            .collect();
        (nq_floor.clone(), cfg.facs.clone(), losses, cfg.d_base)
    };

    eprintln!(
        "[lr-n2-synth] mode={:?} k={} n={} r_hi={} B_target={} ({:.3}) D={} base_lcm_pdd={} caps={}.{} active_cells={} threads={} steps={} sig={}",
        opts.mode,
        cfg.k,
        cfg.n,
        cfg.r_hi,
        b_target,
        b_target.to_f64(),
        cfg.d_base,
        base_lcm_pdd,
        caps_mod,
        caps_ident,
        active_cells.len(),
        cli.threads,
        opts.rpp_steps,
        opts.prefix_sig,
    );

    // ------------------------------------------------------------------------
    // Mode A: --single-region isolated parity test
    // ------------------------------------------------------------------------
    if let Some(sr) = cli.single_region {
        let base_grid = build_w_grid_for_round(cfg.n, !sr.is_fine);
        let grid = apply_region_splits(base_grid, &sr.b_round, &cli.region_splits);
        if sr.reg_idx >= grid.len() {
            return Err(format!(
                "--single-region reg_idx={} out of range (grid len={})",
                sr.reg_idx,
                grid.len()
            ));
        }
        let (ref reg_lo, ref reg_hi) = grid[sr.reg_idx];
        let b_scen = if sr.is_final {
            sr.b_round.sub(&BigRat::from_i128(1, 100))
        } else {
            sr.b_round.sub(&BigRat::from_i128(1, 10))
        };
        eprintln!(
            "[single-region] reg[{}]=[{}, {}] ({:.4}..{:.4}) b_prior={:?} b_scen={} b_round={} is_boost={} is_fine={} is_final={}",
            sr.reg_idx,
            reg_lo,
            reg_hi,
            reg_lo.to_f64(),
            reg_hi.to_f64(),
            sr.b_prior,
            b_scen,
            sr.b_round,
            sr.is_boost,
            sr.is_fine,
            sr.is_final
        );
        let ctx = RoundContext {
            n: cfg.n,
            r_hi: cfg.r_hi,
            d_base: ctx_d_base,
            active_cells: &active_cells,
            b_prior: sr.b_prior.as_ref(),
            b_scen: &b_scen,
            b_round: &sr.b_round,
            n_q: &pdd_n_q,
            facs: &pdd_facs,
            subset_dmax: &cfg.subset_dmax,
            calc_table: &calc_table,
            pdd_losses: &pdd_losses,
            is_final: !sr.is_boost,
            opts: &opts,
        };
        let t_solve = Instant::now();
        let solved = solve_region_worker(&ctx, reg_lo, reg_hi)?;
        let dt_solve = t_solve.elapsed().as_secs_f64();

        let out_dir = cli
            .out_dir
            .unwrap_or_else(|| PathBuf::from("/tmp/lr_n2_single_region"));
        let (lean_path, cert_bytes) = emit_single_region_test(
            &out_dir,
            &cfg,
            &caps_mod,
            &caps_ident,
            sr.b_prior.as_ref(),
            &b_scen,
            &sr.b_round,
            &nq_floor,
            &solved,
            base_lcm_pdd,
        )?;
        eprintln!(
            "[single-region] DONE solve={:.3}s total={:.3}s cert_bytes={} lean={}",
            dt_solve,
            t_total.elapsed().as_secs_f64(),
            cert_bytes,
            lean_path
        );
        return Ok(());
    }

    // ------------------------------------------------------------------------
    // Mode B: Full multi-round ladder synthesis + auto-bisect + direct QCert1
    // ------------------------------------------------------------------------
    if let Some(ref cdir) = cli.cache_dir {
        std::fs::create_dir_all(cdir)
            .map_err(|e| format!("create cache dir {:?}: {}", cdir, e))?;
    }

    let mut queue: Vec<RoundSpec> = match cli.schedule {
        Some(s) => s,
        None => default_schedule(&cfg, &b_target),
    };
    if queue.is_empty() {
        return Err("empty round schedule".to_string());
    }

    let mut solved_rounds: Vec<SolvedRound> = Vec::new();
    let mut b_prior: Option<BigRat> = None;
    let mut round_no = 0usize;

    while !queue.is_empty() {
        let mut spec = queue.remove(0);
        round_no += 1;
        let is_last_target = queue.is_empty() && !spec.is_boost;
        let b_scen = if is_last_target {
            spec.b_round.sub(&BigRat::from_i128(1, 100))
        } else {
            spec.b_round.sub(&BigRat::from_i128(1, 10))
        };
        let base_grid = build_w_grid_for_round(cfg.n, spec.is_coarse);
        let grid = apply_region_splits(base_grid, &spec.b_round, &cli.region_splits);

        eprintln!(
            "\n=== Round {} ({}, {}, {} regions): b_prior={:?} -> b_round={} ({:.3}) ===",
            round_no,
            if spec.is_boost { "BOOST" } else { "N2" },
            if spec.is_coarse { "coarse" } else { "fine" },
            grid.len(),
            b_prior.as_ref().map(|b| format!("{:.3}", b.to_f64())),
            spec.b_round,
            spec.b_round.to_f64(),
        );
        let t_rd = Instant::now();
        let ctx = RoundContext {
            n: cfg.n,
            r_hi: cfg.r_hi,
            d_base: ctx_d_base,
            active_cells: &active_cells,
            b_prior: b_prior.as_ref(),
            b_scen: &b_scen,
            b_round: &spec.b_round,
            n_q: &pdd_n_q,
            facs: &pdd_facs,
            subset_dmax: &cfg.subset_dmax,
            calc_table: &calc_table,
            pdd_losses: &pdd_losses,
            is_final: !spec.is_boost,
            opts: &opts,
        };

        match solve_round_parallel(&ctx, &grid, cli.threads) {
            Ok(regions) => {
                eprintln!(
                    "=== Round {} OK ({} regions) in {:.2}s ===",
                    round_no,
                    regions.len(),
                    t_rd.elapsed().as_secs_f64()
                );
                if let Some(ref cdir) = cli.cache_dir {
                    let marker = cdir.join(format!(
                        "round_{:02}_{}_{}.ok",
                        round_no,
                        if spec.is_boost { "boost" } else { "n2" },
                        spec.b_round.to_string().replace('/', "_")
                    ));
                    let _ = std::fs::write(
                        &marker,
                        format!(
                            "b_round={} regions={} dt={:.2}s\n",
                            spec.b_round,
                            regions.len(),
                            t_rd.elapsed().as_secs_f64()
                        ),
                    );
                }
                solved_rounds.push(SolvedRound {
                    b_prior: b_prior.clone(),
                    b_scen,
                    b_round: spec.b_round.clone(),
                    is_boost: spec.is_boost,
                    regions,
                });
                b_prior = Some(spec.b_round);
            }
            Err(err) => {
                // If a coarse round failed, retry the same B on the fine 28-region grid first.
                if spec.is_coarse {
                    eprintln!(
                        "!!! Round {} (coarse) failed ({}); retrying B={} ({:.3}) on fine grid !!!",
                        round_no,
                        err,
                        spec.b_round,
                        spec.b_round.to_f64()
                    );
                    spec.is_coarse = false;
                    queue.insert(0, spec);
                    continue;
                }
                // If fine BOOST cannot close a <= 3-nat step, hand off to N2 mode for this and all remaining rounds.
                if spec.is_boost {
                    if let Some(ref bp) = b_prior {
                        if bp.sub(&spec.b_round) <= BigRat::from_int(3) {
                            eprintln!(
                                "!!! Round {} (fine BOOST) hit floor ({}); switching B={} ({:.3}) and all remaining rounds to N2 mode !!!",
                                round_no,
                                err,
                                spec.b_round,
                                spec.b_round.to_f64()
                            );
                            spec.is_boost = false;
                            spec.is_coarse = false;
                            for r in &mut queue {
                                r.is_boost = false;
                                r.is_coarse = false;
                            }
                            queue.insert(0, spec);
                            continue;
                        }
                    }
                }
                // Auto-bisect the failed round if b_prior is available and gap > 1/4
                if let Some(ref bp) = b_prior {
                    let gap = bp.sub(&spec.b_round);
                    let min_gap = BigRat::from_i128(1, 4);
                    if gap > min_gap {
                        let mid = bp
                            .add(&spec.b_round)
                            .div(&BigRat::from_int(2))
                            .floor_sig(4);
                        if mid < *bp && mid > spec.b_round {
                            eprintln!(
                                "!!! Round {} failed ({}); auto-bisecting via mid={} ({:.3}) !!!",
                                round_no,
                                err,
                                mid,
                                mid.to_f64()
                            );
                            let mid_spec = RoundSpec {
                                b_round: mid,
                                is_boost: spec.is_boost,
                                is_coarse: false,
                            };
                            spec.is_coarse = false;
                            queue.insert(0, spec);
                            queue.insert(0, mid_spec);
                            continue;
                        }
                    }
                }
                return Err(format!("Round {} (B={}) failed: {}", round_no, spec.b_round, err));
            }
        }
    }

    // Synthesize PrimeCerts
    let mut s2_cache = Stage2Cache::default();
    let mut prime_certs = Vec::new();
    for (lbl, p_min) in &cfg.prime_mins {
        let pc = build_prime_cert_for_pmin(lbl, cfg.d_base, &b_target, *p_min, &mut s2_cache)?;
        prime_certs.push(pc);
    }

    let out_sieve_dir: PathBuf = cli.out_dir.unwrap_or(sieve_dir_repo);
    let (n_chunks, total_bytes) = match opts.mode {
        SynthMode::N3W4 => emit_full_qcert3_w4_suite(
            Path::new(&out_sieve_dir),
            &cfg,
            &caps_mod,
            &caps_ident,
            &cli.suffix,
            &b_target,
            &nq_floor,
            &nq_cert,
            &solved_rounds,
            &prime_certs,
            base_lcm_pdd,
        )?,
        SynthMode::N3W3 => emit_full_qcert3_deep_w3_suite(
            Path::new(&out_sieve_dir),
            &cfg,
            &caps_mod,
            &caps_ident,
            &cli.suffix,
            &b_target,
            &nq_floor,
            &nq_cert,
            &solved_rounds,
            &prime_certs,
            base_lcm_pdd,
        )?,
        SynthMode::N3Deep => emit_full_qcert3_deep_suite(
            Path::new(&out_sieve_dir),
            &cfg,
            &caps_mod,
            &caps_ident,
            &cli.suffix,
            &b_target,
            &nq_floor,
            &nq_cert,
            &solved_rounds,
            &prime_certs,
            base_lcm_pdd,
        )?,
        SynthMode::N3 => emit_full_qcert3_suite(
            Path::new(&out_sieve_dir),
            &cfg,
            &caps_mod,
            &caps_ident,
            &cli.suffix,
            &b_target,
            &nq_floor,
            &nq_cert,
            &solved_rounds,
            &prime_certs,
        )?,
        SynthMode::N2 => emit_full_qcert1_suite(
            Path::new(&out_sieve_dir),
            &cfg,
            &cli.suffix,
            &caps_mod,
            &caps_ident,
            &b_target,
            &nq_floor,
            &nq_cert,
            &solved_rounds,
            &prime_certs,
        )?,
    };
    eprintln!(
        "\n[lr-n2-synth] COMPLETE: {} rounds, {} chunks, {:.2} MB total .cert, wall={:.2}s",
        solved_rounds.len(),
        n_chunks,
        (total_bytes as f64) / 1_000_000.0,
        t_total.elapsed().as_secs_f64(),
    );
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("ERROR: {}", e);
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolve_stage1_ge_uses_per_k_default_and_respects_cli_override() {
        let cfg18 = KConfig::for_k(18).unwrap();
        let cfg19 = KConfig::for_k(19).unwrap();
        let cfg20 = KConfig::for_k(20).unwrap();
        let cfg21 = KConfig::for_k(21).unwrap();

        assert_eq!(resolve_stage1_ge(&cfg18, None), cfg18.default_stage1_ge);
        assert_eq!(resolve_stage1_ge(&cfg19, None), cfg19.default_stage1_ge);
        assert_eq!(resolve_stage1_ge(&cfg20, None), cfg20.default_stage1_ge);
        assert_eq!(resolve_stage1_ge(&cfg21, None), cfg21.default_stage1_ge);

        let override_ge = parse_ge_spec("3:1/200").unwrap();
        assert_eq!(
            resolve_stage1_ge(&cfg20, Some(override_ge.clone())),
            override_ge
        );
    }

    #[test]
    fn resolve_caps_config_supports_r5_329_presets_and_mod_inference() {
        let mut cfg21 = KConfig::for_k(21).unwrap();
        let (m21, id21, ov21) =
            resolve_caps_config(&mut cfg21, Some("K21_R5_329"), None, None, &[]).unwrap();
        assert_eq!(m21, "GenumCapsN2_K21_R5_329");
        assert_eq!(id21, "genumCaps20_n2_r5_329");
        assert_eq!(cfg21.v5_mod, "SpecConeV5R6Hi");
        assert_eq!(cfg21.v5_def, "scCapConeV5Hi_20Full");
        assert_eq!(cfg21.v5_sound, "scCapConeV5Hi_20Full_sound");
        assert_eq!(ov21.len(), 13);
        assert_eq!(ov21[0], (5, 10, 329));
        assert_eq!(ov21[10], (5, 20, 329));
        assert_eq!(ov21[11], (6, 19, 30000));
        assert_eq!(ov21[12], (6, 20, 30000));

        let mut cfg20 = KConfig::for_k(20).unwrap();
        let (m20, id20, ov20) = resolve_caps_config(
            &mut cfg20,
            None,
            Some("LonelyRunner.Sieve.GenumCapsN2_K20_R5_329".into()),
            None,
            &[(6, 10, 12000)],
        )
        .unwrap();
        assert_eq!(m20, "GenumCapsN2_K20_R5_329");
        assert_eq!(id20, "genumCaps19_n2_r5_329");
        assert_eq!(cfg20.v5_mod, "SpecConeV5R6Hi");
        assert_eq!(cfg20.v5_def, "scCapConeV5Hi_19Full");
        assert_eq!(cfg20.v5_sound, "scCapConeV5Hi_19Full_sound");
        assert_eq!(ov20.len(), 14);
        assert_eq!(ov20[0], (5, 9, 329));
        assert_eq!(ov20[10], (5, 19, 329));
        assert_eq!(ov20[11], (6, 18, 35000));
        assert_eq!(ov20[12], (6, 19, 35000));
        assert_eq!(ov20[13], (6, 10, 12000));

        assert!(resolve_caps_config(&mut cfg20, Some("K21_R5_329"), None, None, &[]).is_err());

        let mut cfg20_199 = KConfig::for_k(20).unwrap();
        let (m20_199, id20_199, ov20_199) =
            resolve_caps_config(&mut cfg20_199, Some("K20_R5_199"), None, None, &[]).unwrap();
        assert_eq!(m20_199, "GenumCapsN2_K20_R5_199");
        assert_eq!(id20_199, "genumCaps19_n2_r5_199");
        assert_eq!(cfg20_199.v5_mod, "SpecConeV5R6Hi");
        assert_eq!(cfg20_199.v5_def, "scCapConeV5Hi_19Full");
        assert_eq!(cfg20_199.v5_sound, "scCapConeV5Hi_19Full_sound");
        assert_eq!(ov20_199.len(), 14);
        assert_eq!(ov20_199[0], (5, 8, 199));
        assert_eq!(ov20_199[11], (5, 19, 199));
        assert_eq!(ov20_199[12], (6, 18, 35000));
        assert_eq!(ov20_199[13], (6, 19, 35000));

        let mut cfg20_611 = KConfig::for_k(20).unwrap();
        let (m20_611, id20_611, ov20_611) =
            resolve_caps_config(&mut cfg20_611, Some("K20_611"), None, None, &[]).unwrap();
        assert_eq!(m20_611, "GenumCapsN2_K20_611");
        assert_eq!(id20_611, "genumCaps19_n2_k20_611");
        assert_eq!(cfg20_611.v5_mod, "SpecConeV5R6K20");
        assert_eq!(cfg20_611.v5_def, "scCapConeV5K20_19Full");
        assert_eq!(cfg20_611.v5_sound, "scCapConeV5K20_19Full_sound");
        assert_eq!(ov20_611.len(), 18);
        assert_eq!(ov20_611[12], (6, 9, 7560));
        assert_eq!(ov20_611[17], (6, 19, 28500));

        let mut cfg19 = KConfig::for_k(19).unwrap();
        let (m19, id19, ov19) =
            resolve_caps_config(&mut cfg19, Some("K19_532"), None, None, &[]).unwrap();
        assert_eq!(m19, "GenumCapsN2_K19_532");
        assert_eq!(id19, "genumCaps18_n2_532");
        assert_eq!(cfg19.v5_mod, "RelationCapsSpecConeV5");
        assert_eq!(cfg19.v5_def, "scCapConeV5_18Full");
        assert_eq!(cfg19.v5_sound, "scCapConeV5_18Full_sound");
        assert_eq!(ov19.len(), 11);
        assert_eq!(ov19[0], (5, 9, 549));
        assert_eq!(ov19[9], (5, 18, 549));
        assert_eq!(ov19[10], (6, 9, 10499));
        assert!(resolve_caps_config(&mut cfg19, Some("K20_R5_329"), None, None, &[]).is_err());

        let mut cfg21_702 = KConfig::for_k(21).unwrap();
        let (m21_702, id21_702, ov21_702) =
            resolve_caps_config(&mut cfg21_702, Some("K21_702"), None, None, &[]).unwrap();
        assert_eq!(m21_702, "GenumCapsN2_K21_702");
        assert_eq!(id21_702, "genumCaps20_n2_k21_702");
        assert_eq!(cfg21_702.v5_mod, "SpecConeV5R6K21");
        assert_eq!(cfg21_702.v5_def, "scCapConeV5K21_20Full");
        assert_eq!(cfg21_702.v5_sound, "scCapConeV5K21_20Full_sound");
        assert_eq!(ov21_702.len(), 20);
        assert_eq!(ov21_702[12], (6, 7, 749));
        assert_eq!(ov21_702[13], (6, 9, 8155));
        assert_eq!(ov21_702[19], (6, 20, 25312));

        // Wave N3-W4 K20_V6EXT & K21_V6EXT presets
        let mut cfg20_ext = KConfig::for_k(20).unwrap();
        let (m20e, id20e, ov20e) =
            resolve_caps_config(&mut cfg20_ext, Some("K20_V6EXT"), None, None, &[]).unwrap();
        assert_eq!(m20e, "GenumCapsN2_K20_611");
        assert_eq!(id20e, "genumCaps19_n2_k20_611");
        assert_eq!(cfg20_ext.v5_mod, "SpecConeV6R6Ext");
        assert_eq!(cfg20_ext.v5_def, "scCapConeV6Ext_19Full");
        assert_eq!(cfg20_ext.v5_sound, "scCapConeV6Ext_19Full_sound");
        assert_eq!(cfg20_ext.r_hi, 14);
        assert!(ov20e.contains(&(6, 12, 18050)));
        assert!(ov20e.contains(&(6, 13, 19050)));
        assert!(ov20e.contains(&(6, 14, 19800)));

        let mut cfg21_ext = KConfig::for_k(21).unwrap();
        let (m21e, id21e, ov21e) =
            resolve_caps_config(&mut cfg21_ext, Some("K21_V6EXT"), None, None, &[]).unwrap();
        assert_eq!(m21e, "GenumCapsN2_K21_702");
        assert_eq!(id21e, "genumCaps20_n2_k21_702");
        assert_eq!(cfg21_ext.v5_mod, "SpecConeV6R6Ext");
        assert_eq!(cfg21_ext.v5_def, "scCapConeV6Ext_20Full");
        assert_eq!(cfg21_ext.v5_sound, "scCapConeV6Ext_20Full_sound");
        assert_eq!(cfg21_ext.r_hi, 15);
        assert!(ov21e.contains(&(6, 13, 17100)));
        assert!(ov21e.contains(&(6, 14, 18500)));
        assert!(ov21e.contains(&(14, 15, 468_163_596_102_345)));
        assert!(ov21e.contains(&(14, 20, 12_844_887_451_171_875)));
    }

    #[test]
    fn parse_and_apply_d_pp_updates_d_base_and_facs_cleanly() {
        assert_eq!(parse_d_pp("512, 243, 625").unwrap(), vec![512, 243, 625]);
        assert_eq!(parse_d_pp("").unwrap(), Vec::<u64>::new());
        assert!(parse_d_pp("128").is_err());
        assert!(parse_d_pp("abc").is_err());

        // Empty --d-pp preserves D_0 exactly.
        let mut cfg0 = KConfig::for_k(19).unwrap();
        apply_d_pp(&mut cfg0, &[]).unwrap();
        assert_eq!(cfg0.d_base, 232_792_560);
        assert_eq!(cfg0.facs[0], (2, 4));

        // --d-pp 512 matches --d512 exactly.
        let mut cfg512 = KConfig::for_k(19).unwrap();
        apply_d_pp(&mut cfg512, &[512]).unwrap();
        assert_eq!(cfg512.d_base, 7_449_361_920);
        assert_eq!(
            cfg512.facs,
            vec![(2, 9), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
        );

        // Multi-PP with new primes (529=23^2, 841=29^2) and overlapping base-3 powers (243, 729).
        let mut cfg_mix = KConfig::for_k(21).unwrap();
        apply_d_pp(&mut cfg_mix, &[512, 243, 729, 529]).unwrap();
        assert_eq!(cfg_mix.d_base, 232_792_560u64 * 32 * 81 * 529);
        assert_eq!(
            cfg_mix.facs,
            vec![(2, 9), (3, 6), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 2)]
        );

        // k=18 rejected.
        let mut cfg18 = KConfig::for_k(18).unwrap();
        assert!(apply_d_pp(&mut cfg18, &[512]).is_err());

        // Overflowing combination returns Err cleanly instead of panicking.
        let mut cfg_ovf = KConfig::for_k(21).unwrap();
        assert!(apply_d_pp(&mut cfg_ovf, &[512, 729, 625, 343, 361, 529, 841]).is_err());
    }
}
