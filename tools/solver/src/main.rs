//! `lr-solver`: Multithreaded Rust solver & verified certificate generator for
//! the Lonely Runner Conjecture modular sieve (`k = 7..14`).

mod knuth;
mod bitset;
mod cert;
pub mod lp;
pub mod lp_active;
pub mod lp_cuts;
pub mod lpw;
pub mod metal_gpu;
pub mod nogood;
pub mod sat_lift;
pub mod wgain;
mod math;
mod solver;

use std::env;
use std::fs;
use std::io::Write;
use std::process;
use std::time::Duration;

use crate::cert::{decode_lrc1, encode_lrc1, verify_cert};
use crate::math::{compute_fix0_schedule, is_prime};
use crate::solver::{CertGenConfig, SolveConfig, generate_cert, solve_crt, solve_prime};

fn default_threads() -> usize {
    let cores = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    let pct = solver::CPU_UTIL.load(std::sync::atomic::Ordering::Relaxed);
    solver::threads_for_cpu_util(cores, pct)
}

fn parse_steps(s: &str) -> Vec<u32> {
    if s.is_empty() || s == "1" {
        return Vec::new();
    }
    s.split(',')
        .map(|tok| {
            tok.trim()
                .parse::<u32>()
                .unwrap_or_else(|_| panic!("invalid step factor: '{tok}'"))
        })
        .collect()
}

fn format_steps(steps: &[u32]) -> String {
    if steps.is_empty() {
        return "1".to_string();
    }
    steps
        .iter()
        .map(|c| c.to_string())
        .collect::<Vec<_>>()
        .join(",")
}

/// Certified `log B(n)` thresholds from `ProductBound.lean` / `ProductBoundExt.lean`
/// (speed-adapted ellipsoid `Q` + `C1` cut).
fn certified_log_bound(n: usize) -> Option<(u32, u64, f64)> {
    // (H0, baseLcm n, log B(n))
    match n {
        6 => Some((101, 420, 38.20)),
        7 => Some((157, 840, 60.57)),
        8 => Some((228, 2520, 89.24)),
        9 => Some((316, 2520, 124.58)),
        10 => Some((416, 27720, 167.03)),
        11 => Some((530, 27720, 216.88)),
        12 => Some((659, 360360, 274.37)),
        13 => Some((802, 360360, 339.79)),
        14 => Some((961, 360360, 413.35)),
        15 => Some((1133, 720720, 495.30)),
        16 => Some((1320, 12252240, 585.83)),
        17 => Some((1522, 12252240, 685.12)),
        18 => Some((1739, 232792560, 793.36)),
        _ => None,
    }
}

fn print_usage() {
    eprintln!(
        "lr-solver — Multithreaded Lonely Runner sieve solver & Lean certificate generator

USAGE:
  lr-solver solve     <n> <p> <steps> [--no-ext] [--cascade [auto|c1;c2;...]] [--threads T] [--util-pct P] [--cpu-pct P] [--gpu-pct P] [--max-survivors M] [--timeout-ms MS]
  lr-solver crt       <n> <p> <steps1> <steps2> [--no-ext] [--threads T]
  lr-solver orbit-crt <n> <p> <steps1> <q2> [--no-ext] [--threads T] [--timeout-ms MS]
  lr-solver survey    <n> [--min-p P1] [--max-p P2] [--chains \"2,2,2;3,3;...\"] [--no-ext] [--timeout-ms MS] [--threads T]
  lr-solver cert      <n> <p> <steps> [--no-ext] [--hybrid-auto] [--format lean|bin] [--out FILE] [--threads T]
  lr-solver verify    <cert.lrc1>
  lr-solver knuth     <n> <p> <probes> <threads> [seed]
  lr-solver klift     <n> <p> <steps> <probes> <threads> [seed] [--no-ext]
  lr-solver bench     [k7|k8|k9|all] [--threads T]

ENV:
  LR_CAP=0|1|2 (default 2)     LR_CAP_MIN_REM=2     LR_LIFT_PRUNE=1|0 (default 1)
  LR_LPCUT=0|R (default 0)  LR_LPCUT_MAX=20          LR_LPWARM=0|1 (default 0)
  LR_LPRCF=0|1 (default 0)   LR_BRANCH=0..6 (default 0) LR_CLIQUE=0|1|2 (default 0)
  LR_HW=0..3 (default 0)    LR_WGAIN=0..5 (default 0)     LR_WGAIN_ROUNDS=0|1..32 (0=auto)
  LR_WGAIN_WARM=0|1|2 (def 1) LR_WGAIN_MIN_REM=3          LR_UNIT_PROP=0|1 (default auto)
  LR_WGAIN_PATTAB=0..4 (def 2) LR_WGAIN_PREPRUNE=0|1 (def 1) LR_WGAIN_FAST_EXIT=0|1|2 LR_OVLCORE=0|1
  LR_IRRED=0|1 (default 0; minimal-cover irredundance w/ s < n completion)
  LR_NOGOOD=0|1 (default 0; TranslateNogood orbit cache)   LR_NOGOOD_MAX_DEPTH=4
  LR_GPU=0|1 (default 0)     LR_GPU_REM=0|R (0=auto)       LR_GPU_BATCH=16384
  LR_GPU_STEPS=1024          LR_GPU_CPU_STEAL=0|1 (def 1)  LR_GPU_PREPRUNE=0|1 (def 0)
  LR_UTIL=0..100             LR_CPU_UTIL=0..100 (def 85)   LR_GPU_UTIL=0..100 (def 85)
  LR_GPU_WGAIN=0..4          LR_GPU_WGAIN_ROUNDS=0|1..32   LR_GPU_WGAIN_MIN_REM=0|R
  LR_GPU_HW=0..2             LR_GPU_BRANCH4=0|1            LR_GPU_UNIT_PROP=0|1
  LR_GPU_FLAGS (def 124511301: argmax|UP|casc-warm|warm-stack|warm-first|skip-hw1|w0-64|skip-cap|step1|branch4-cpu|B1-delta|B3-defer-UP|child0-inh|fast-adap|fast-rem2|fast-stall)
  LR_U19_LIFT5=0|1 (default 0; x5 lift check on k=20 u* survivors)
  LR_DOM_LIFT=0|1 (default 1; exact witness-MRV dom_dfs for prime lifts c in 3..=7)
  LR_DOM_MID=0|1 (default 1; also use dom_dfs on intermediate prime lifts)
  LR_DOM3=0|1 (default 0/1; enable bit-parallel dom_dfs for c=3 prime lifts)
  LR_SAT_LIFT=0|1|2 (default 1; 1=dom(2e5)->SAT(1e6)->dom fallback on final prime step, 2=direct SAT)
  LR_SAT_JOINT=0|1|2 (default 1; factored joint mod-ell CDCL SAT lift across multi-step composite chains)
  LR_CASCADE=auto|c1;c2;... (default off; smallest-level-first lazy sub-level cascade per L1 cover)
  LR_DUALINH=R (default off; inherited LP dual + dual fixing from rem==R down, e.g. 10 for k=20/21)
  LR_DIBRANCH=0|1 (def 0)    LR_DIFIX=0|1|2 (def 1)        LR_DISG=K (opt subgrad, def 0)
  LR_DISGREM=8   LR_SGBETA=700   LR_SGDELTA=3   LR_SAMPLE=seed:D
  LR_ORDERLY=0|1|3|4|5|auto (search only; forces fix0 off; ignored by cert)
  LR_ORDERLY_AUTO=0|1          LR_ORDERLY_LEAF=1            LR_SPLIT_DEPTH=D     LR_SHARD=i/N     LR_SHARD_INFO=1

EXAMPLES:
  LR_ORDERLY=4 LR_ORDERLY_LEAF=1 lr-solver solve 12 151 2,2 --max-survivors 100000
  LR_ORDERLY=4 lr-solver knuth 17 719 60000 18
  LR_ORDERLY=4 LR_ORDERLY_LEAF=1 lr-solver klift 17 211 5 60000 18"
    );
}

fn cmd_solve(args: &[String]) {
    if args.len() < 3 {
        print_usage();
        process::exit(1);
    }
    let n: usize = args[0].parse().expect("invalid n");
    let p: u32 = args[1].parse().expect("invalid p");
    let steps = parse_steps(&args[2]);
    let mut use_ext = true;
    let mut threads_override: Option<usize> = None;
    let mut cli_util_pct: Option<usize> = None;
    let mut cli_cpu_pct: Option<usize> = None;
    let mut cli_gpu_pct: Option<usize> = None;
    let mut max_survivors = 1usize;
    let mut timeout: Option<Duration> = None;
    let mut cascade_spec: Option<String> = None;
    let mut inb_prod_flag = false;
    let mut units_only_flag = false;

    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--no-ext" => use_ext = false,
            "--inb-prod" => inb_prod_flag = true,
            "--units-only" => units_only_flag = true,
            "--threads" => {
                i += 1;
                let t: usize = args[i].parse().expect("invalid --threads");
                threads_override = if t == 0 { None } else { Some(t) };
            }
            "--util-pct" => {
                i += 1;
                let pct: usize = args[i].parse::<usize>().expect("invalid --util-pct").min(100);
                cli_util_pct = Some(pct);
            }
            "--cpu-pct" => {
                i += 1;
                let pct: usize = args[i].parse::<usize>().expect("invalid --cpu-pct").min(100);
                cli_cpu_pct = Some(pct);
            }
            "--gpu-pct" => {
                i += 1;
                let pct: usize = args[i].parse::<usize>().expect("invalid --gpu-pct").min(100);
                cli_gpu_pct = Some(pct);
            }
            "--max-survivors" => {
                i += 1;
                max_survivors = args[i].parse().expect("invalid --max-survivors");
            }
            "--timeout-ms" => {
                i += 1;
                timeout = Some(Duration::from_millis(args[i].parse().expect("invalid --timeout-ms")));
            }
            "--cascade" => {
                if i + 1 < args.len() && !args[i + 1].starts_with("--") {
                    i += 1;
                    cascade_spec = Some(args[i].clone());
                } else {
                    cascade_spec = Some("auto".to_string());
                }
            }
            other => panic!("unknown flag: {other}"),
        }
        i += 1;
    }
    if let Some(pct) = cli_cpu_pct.or(cli_util_pct) {
        solver::CPU_UTIL.store(pct, std::sync::atomic::Ordering::Relaxed);
    }
    if let Some(pct) = cli_gpu_pct.or(cli_util_pct) {
        solver::GPU_UTIL.store(pct, std::sync::atomic::Ordering::Relaxed);
    }
    let gpu_cpu_steal_env_set = env::var("LR_GPU_CPU_STEAL")
        .ok()
        .is_some_and(|x| !x.trim().is_empty());
    if !gpu_cpu_steal_env_set {
        let eff_cpu_pct = solver::CPU_UTIL.load(std::sync::atomic::Ordering::Relaxed);
        let steal = if eff_cpu_pct == 0 && threads_override.is_none() { 0 } else { 1 };
        solver::GPU_CPU_STEAL.store(steal, std::sync::atomic::Ordering::Relaxed);
    }
    let threads = threads_override.unwrap_or_else(default_threads);

    let cfg = SolveConfig {
        n,
        p,
        steps: steps.clone(),
        use_ext,
        threads,
        max_survivors,
        timeout,
        split_depth: 2,
    };
    if inb_prod_flag {
        solver::INB_PROD.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    if units_only_flag {
        solver::UNITS_ONLY.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    let st = if let Some(spec) = cascade_spec.as_deref() {
        let stages = solver::parse_cascade_spec(spec, &steps);
        solver::solve_prime_with_full_opts(
            &cfg,
            solver::SolverOpts {
                cascade_stages: Some(stages),
                ..solver::SolverOpts::default()
            },
        )
    } else {
        solve_prime(&cfg)
    };

    let status = if st.timed_out {
        "TIMEOUT"
    } else if st.empty {
        "EMPTY"
    } else {
        "SURVIVOR"
    };
    println!(
        "{status} n={n} (k={}) p={p} steps=[{}] ell={} ell_fix={} mode={} time={:.2}ms \
         cover_nodes={} cap_prunes={} lift_prunes={} l1_covers={} l1_hash={:032x} lifts={} (fast={} full={} gcd={} few_ext={}) threads={threads}",
        n + 1,
        format_steps(&steps),
        st.ell,
        st.ell_fix,
        if use_ext { "I_ext" } else { "I" },
        st.elapsed.as_secs_f64() * 1e3,
        st.cover_nodes,
        st.cap_prunes,
        st.lift_prunes,
        st.level1_covers,
        st.l1_hash,
        st.lift_checks,
        st.fast_witness_hits,
        st.full_witness_hits,
        st.gcd_hits,
        st.few_except_hits,
    );
    if st.coset_wshift_hits > 0
        || std::env::var("LR_COSET_WSHIFT")
            .map(|v| v != "0" && !v.is_empty())
            .unwrap_or(false)
    {
        println!("COSETWSHIFT hits={}", st.coset_wshift_hits);
    }
    if st.wgain_prunes > 0
        || st.wgain_dels > 0
        || solver::WGAIN.load(std::sync::atomic::Ordering::Relaxed) > 0
    {
        println!(
            "WGAINSTATS prunes={} dels={}",
            st.wgain_prunes, st.wgain_dels
        );
    }
    if st.clique_prunes > 0
        || st.clique_fixed > 0
        || st.hw_prunes > 0
        || solver::CLIQUE_MODE.load(std::sync::atomic::Ordering::Relaxed) > 0
        || solver::HW_MODE.load(std::sync::atomic::Ordering::Relaxed) > 0
    {
        println!(
            "ALGSTATS clique_prunes={} clique_fixed={} hw_prunes={}",
            st.clique_prunes, st.clique_fixed, st.hw_prunes
        );
    }
    if st.irred_prunes > 0
        || st.irred_forb_kills > 0
        || solver::IRRED.load(std::sync::atomic::Ordering::Relaxed) > 0
    {
        println!(
            "IRREDSTATS prunes={} forb_kills={}",
            st.irred_prunes, st.irred_forb_kills
        );
    }
    if st.nogood_hits > 0
        || st.nogood_learns > 0
        || solver::NOGOOD.load(std::sync::atomic::Ordering::Relaxed) > 0
    {
        println!(
            "NOGOODSTATS hits={} learns={}",
            st.nogood_hits, st.nogood_learns
        );
    }
    if st.gpu_items > 0
        || st.gpu_batches > 0
        || (solver::GPU_MODE.load(std::sync::atomic::Ordering::Relaxed) > 0
            && solver::GPU_UTIL.load(std::sync::atomic::Ordering::Relaxed) > 0)
    {
        println!(
            "GPUSTATS dev=\"{}\" items={} batches={} nodes={} prunes={} steal_items={} steal_cnt={} gpu_util={}",
            st.gpu_device,
            st.gpu_items,
            st.gpu_batches,
            st.gpu_nodes,
            st.gpu_prunes,
            st.gpu_cpu_steal_items,
            st.gpu_cpu_steal_nodes,
            st.gpu_util,
        );
    }
    if st.cascade_max_ell > 0 {
        println!(
            "CASCADESTATS max_ell={} escalations={}",
            st.cascade_max_ell, st.cascade_escalations
        );
    }
    if st.lp_calls > 0 || solver::LPCUT.load(std::sync::atomic::Ordering::Relaxed) > 0 {
        println!(
            "LPTIME setup={:.3}s solve={:.3}s rcf={:.3}s cg={:.3}s",
            st.lp_setup_ns as f64 * 1e-9,
            st.lp_solve_ns as f64 * 1e-9,
            st.lp_rcf_ns as f64 * 1e-9,
            st.lp_cg_ns as f64 * 1e-9
        );
        println!(
            "LPSTATS warms={} calls={} prunes={} fixed={} iters={} cg_calls={} cg_prunes={}",
            st.lp_warms,
            st.lp_calls,
            st.lp_prunes,
            st.lp_fixed,
            st.lp_iters,
            st.lp_cg_calls,
            st.lp_cg_prunes
        );
    }
    if !st.survivors.is_empty() && st.timed_out {
        println!(
            "  partial survivors collected before timeout: {} (search incomplete)",
            st.survivors.len()
        );
    } else if !st.survivors.is_empty() {
        let non_tight = st
            .survivors
            .iter()
            .filter(|v| !solver::is_tight_orbit_mod_p(v, p))
            .count();
        let q = (st.ell as u64) * (p as u64);
        let non_tight_lift = st
            .survivors
            .iter()
            .filter(|v| !solver::is_tight_lift_mod_q(v, q))
            .count();
        let u19_tight = if n == 19 {
            st.survivors
                .iter()
                .filter(|v| solver::is_tight_variant_u19_mod_q(v, q))
                .count()
        } else {
            0
        };
        println!("  example survivor (mod {}): {:?}", st.ell * p, st.survivors[0]);
        if n == 19 {
            println!(
                "  total survivors collected: {} (tight_only={}, non_tight={}, tight_lift_only={}, non_tight_lift={}, u19_tight={}, non_tight_or_u19_lift={})",
                st.survivors.len(),
                non_tight == 0,
                non_tight,
                non_tight_lift == 0,
                non_tight_lift,
                u19_tight,
                non_tight_lift.saturating_sub(u19_tight),
            );
        } else {
            println!(
                "  total survivors collected: {} (tight_only={}, non_tight={}, tight_lift_only={}, non_tight_lift={})",
                st.survivors.len(),
                non_tight == 0,
                non_tight,
                non_tight_lift == 0,
                non_tight_lift,
            );
        }
        // Opt-in census hook (Floor-k20-21): LR_DUMP_SURV=<path> appends every collected survivor
        // as one line "n p ell v0,v1,...". No effect on search or output when unset.
        if let Ok(path) = std::env::var("LR_DUMP_SURV") {
            if !path.is_empty() {
                if let Ok(mut f) = fs::OpenOptions::new().create(true).append(true).open(&path) {
                    for v in &st.survivors {
                        let s: Vec<String> = v.iter().map(|x| x.to_string()).collect();
                        let _ = writeln!(f, "{} {} {} {}", n, p, st.ell, s.join(","));
                    }
                }
            }
        }
    }
}

fn cmd_crt(args: &[String]) {
    if args.len() < 4 {
        print_usage();
        process::exit(1);
    }
    let n: usize = args[0].parse().expect("invalid n");
    let p: u32 = args[1].parse().expect("invalid p");
    let steps1 = parse_steps(&args[2]);
    let steps2 = parse_steps(&args[3]);
    let mut use_ext = true;
    let mut threads = default_threads();
    let mut i = 4;
    while i < args.len() {
        match args[i].as_str() {
            "--no-ext" => use_ext = false,
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("invalid --threads");
            }
            other => panic!("unknown flag: {other}"),
        }
        i += 1;
    }

    let res = solve_crt(n, p, &steps1, &steps2, use_ext, threads);
    let status = if res.empty { "EMPTY" } else { "SURVIVOR" };
    println!(
        "CRT {status} n={n} p={p} f1={} [{}] f2={} [{}] ell={} mode={} time={:.2}ms \
         modp(f1)={} modp(f2)={} inter={}",
        res.f1,
        format_steps(&steps1),
        res.f2,
        format_steps(&steps2),
        res.f1 * res.f2,
        if use_ext { "I_ext" } else { "I" },
        res.elapsed.as_secs_f64() * 1e3,
        res.modp_f1,
        res.modp_f2,
        res.modp_intersection,
    );
    if !res.combined_survivors.is_empty() {
        println!("  combined survivor: {:?}", res.combined_survivors[0]);
    }
}

fn cmd_orbit_crt(args: &[String]) {
    if args.len() < 4 {
        eprintln!("USAGE: lr-solver orbit-crt <n> <p> <steps1> <q2> [--no-ext] [--threads T] [--timeout-ms MS]");
        process::exit(1);
    }
    let n: usize = args[0].parse().expect("invalid n");
    let p: u32 = args[1].parse().expect("invalid p");
    let steps1 = parse_steps(&args[2]);
    let q2: u32 = args[3].parse().expect("invalid q2");
    let mut use_ext = true;
    let mut threads = default_threads();
    let mut timeout: Option<Duration> = None;
    let mut i = 4;
    while i < args.len() {
        match args[i].as_str() {
            "--no-ext" => use_ext = false,
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("invalid --threads");
            }
            "--timeout-ms" => {
                i += 1;
                timeout = Some(Duration::from_millis(args[i].parse().expect("invalid --timeout-ms")));
            }
            other => panic!("unknown flag: {other}"),
        }
        i += 1;
    }
    let res = solver::solve_orbit_lift(n, p, &steps1, q2, use_ext, threads, timeout);
    let status = if res.timed_out {
        "TIMEOUT"
    } else if res.empty {
        "EMPTY"
    } else {
        "SURVIVOR"
    };
    let tot_ms = (res.stage1_elapsed + res.stage2_elapsed).as_secs_f64() * 1e3;
    println!(
        "ORBIT_CRT {status} n={n} (k={}) p={p} steps1=[{}]×{q2} ell={} mode={} total={tot_ms:.1}ms \
         (s1={:.1}ms cov={} l1={} surv={} orbits={} | s2={:.1}ms lifts={} fast={} full={} gcd={} few={})",
        n + 1,
        format_steps(&steps1),
        res.ell1 * res.q2,
        if use_ext { "I_ext" } else { "I" },
        res.stage1_elapsed.as_secs_f64() * 1e3,
        res.stage1_cover_nodes,
        res.stage1_l1_covers,
        res.stage1_survivors,
        res.unique_orbits,
        res.stage2_elapsed.as_secs_f64() * 1e3,
        res.stage2_lifts,
        res.stage2_fast,
        res.stage2_full,
        res.stage2_gcd,
        res.stage2_few,
    );
    if !res.final_survivors.is_empty() {
        println!("  final survivor (mod {}): {:?}", res.ell1 * res.q2 * p, res.final_survivors[0]);
    }
}

fn cmd_survey(args: &[String]) {
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }
    let n: usize = args[0].parse().expect("invalid n");
    let mut min_p = 17u32;
    let mut max_p = 211u32;
    let mut use_ext = true;
    let mut timeout_ms = 3000u64;
    let mut threads = default_threads();
    let mut chains: Vec<Vec<u32>> = vec![
        vec![2, 2],
        vec![3, 3],
        vec![2, 2, 2],
        vec![5, 2],
        vec![3, 2, 2],
        vec![2, 2, 2, 2],
        vec![5, 2, 2],
        vec![3, 3, 2],
        vec![3, 3, 3],
    ];

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--min-p" => {
                i += 1;
                min_p = args[i].parse().expect("invalid --min-p");
            }
            "--max-p" => {
                i += 1;
                max_p = args[i].parse().expect("invalid --max-p");
            }
            "--no-ext" => use_ext = false,
            "--timeout-ms" => {
                i += 1;
                timeout_ms = args[i].parse().expect("invalid --timeout-ms");
            }
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("invalid --threads");
            }
            "--chains" => {
                i += 1;
                chains = args[i].split(';').map(parse_steps).collect();
            }
            other => panic!("unknown flag: {other}"),
        }
        i += 1;
    }

    println!(
        "=== Survey n={n} (k={}) primes in [{min_p}, {max_p}], mode={}, timeout={}ms/chain, threads={threads} ===",
        n + 1,
        if use_ext { "I_ext" } else { "I" },
        timeout_ms
    );
    if let Some((h0, base_lcm, log_b)) = certified_log_bound(n) {
        println!(
            "Target certified bound: H0={h0}, baseLcm={base_lcm} (ln={:.2}), need sum(ln p) > {:.2}",
            (base_lcm as f64).ln(),
            log_b - (base_lcm as f64).ln()
        );
    }

    println!(
        "{:>5} {:>10} {:>5} {:>10} {:>12} {:>12} {:>10}",
        "p", "chain", "ell", "time_ms", "l1_covers", "lifts", "few_ext"
    );

    let mut winners: Vec<(u32, Vec<u32>, u32, f64, u64)> = Vec::new();
    for p in min_p..=max_p {
        if !is_prime(p) || p <= (n as u32 + 1) {
            continue;
        }
        let mut solved = false;
        for ch in &chains {
            let ell: u32 = ch.iter().product();
            if ell % p == 0 {
                continue;
            }
            let st = solve_prime(&SolveConfig {
                n,
                p,
                steps: ch.clone(),
                use_ext,
                threads,
                max_survivors: 1,
                timeout: Some(Duration::from_millis(timeout_ms)),
                split_depth: 2,
            });
            if st.empty {
                let ms = st.elapsed.as_secs_f64() * 1e3;
                println!(
                    "{:>5} {:>10} {:>5} {:>10.2} {:>12} {:>12} {:>10}",
                    p,
                    format_steps(ch),
                    st.ell,
                    ms,
                    st.level1_covers,
                    st.lift_checks,
                    st.few_except_hits
                );
                let _ = std::io::stdout().flush();
                winners.push((p, ch.clone(), st.ell, ms, st.lift_checks));
                solved = true;
                break;
            }
        }
        if !solved {
            println!("{:>5} {:>10}   --- (no tested chain empty within timeout)", p, "NONE");
            let _ = std::io::stdout().flush();
        }
    }

    if let Some((_h0, base_lcm, log_b)) = certified_log_bound(n) {
        let need = log_b - (base_lcm as f64).ln();
        // Sort winners by cost-per-bit (time_ms / ln(p)) to find fastest prime set!
        let mut by_speed = winners.clone();
        by_speed.sort_by(|a, b| {
            let ca = (a.3 + 0.05) / (a.0 as f64).ln();
            let cb = (b.3 + 0.05) / (b.0 as f64).ln();
            ca.partial_cmp(&cb).unwrap()
        });
        let mut chosen = Vec::new();
        let mut acc_log = 0.0f64;
        let mut acc_ms = 0.0f64;
        for w in &by_speed {
            if acc_log > need + 0.05 {
                break;
            }
            chosen.push(w.clone());
            acc_log += (w.0 as f64).ln();
            acc_ms += w.3;
        }
        chosen.sort_by_key(|x| x.0);
        println!("\n--- Fastest Prime Set Summary (n={n}, k={}) ---", n + 1);
        println!(
            "Total empty primes found: {} (total ln = {:.2}, need > {:.2})",
            winners.len(),
            winners.iter().map(|w| (w.0 as f64).ln()).sum::<f64>(),
            need
        );
        if acc_log > need {
            let plist: Vec<String> = chosen.iter().map(|x| x.0.to_string()).collect();
            println!(
                "Selected {} primes (sum ln = {:.2}, total Rust time = {:.1}ms = {:.2}s):",
                chosen.len(),
                acc_log,
                acc_ms,
                acc_ms / 1e3
            );
            println!("  primes: [{}]", plist.join(", "));
            for (p, ch, ell, ms, lifts) in &chosen {
                println!(
                    "    p={p:>3}: steps=[{:>7}] (ell={ell:>2})  {ms:>8.2}ms  lifts={lifts}",
                    format_steps(ch)
                );
            }
        } else {
            println!("Not enough empty primes yet (reached {:.2} / {:.2}).", acc_log, need);
        }
    }
}

fn cmd_cert(args: &[String]) {
    if args.len() < 3 {
        print_usage();
        process::exit(1);
    }
    let n: usize = args[0].parse().expect("invalid n");
    let p: u32 = args[1].parse().expect("invalid p");
    let steps = parse_steps(&args[2]);
    let mut use_ext = true;
    let mut hybrid_auto = false;
    let mut tight_only = false;
    let mut format = "bin".to_string();
    let mut out_path: Option<String> = None;
    let mut threads = default_threads();

    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--no-ext" => use_ext = false,
            "--hybrid-auto" => hybrid_auto = true,
            "--tight" => tight_only = true,
            "--format" => {
                i += 1;
                format = args[i].clone();
            }
            "--out" => {
                i += 1;
                out_path = Some(args[i].clone());
            }
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("invalid --threads");
            }
            other => panic!("unknown flag: {other}"),
        }
        i += 1;
    }

    if env::var("LR_ORDERLY")
        .ok()
        .is_some_and(|x| x.eq_ignore_ascii_case("auto") || x.parse::<u32>().unwrap_or(0) > 0)
        || env::var("LR_ORDERLY_AUTO").is_ok_and(|x| x != "0" && !x.is_empty())
    {
        eprintln!("NOTE: cert ignores LR_ORDERLY and emits a standard fix0 Lean certificate.");
    }
    let t0 = std::time::Instant::now();
    let Some((ell, ell_fix, cert)) = generate_cert(&CertGenConfig {
        n,
        p,
        steps: steps.clone(),
        use_ext,
        hybrid_auto,
        tight_only,
        threads,
    }) else {
        eprintln!(
            "FAILED: I_ext({n}, {}, {p}) is NOT {}!",
            steps.iter().product::<u32>(),
            if tight_only { "tight-only" } else { "empty" }
        );
        process::exit(2);
    };
    let gen_ms = t0.elapsed().as_secs_f64() * 1e3;
    let stats = cert.stats();

    let tv = std::time::Instant::now();
    if let Err(e) = verify_cert(n, p, ell, ell_fix, &cert) {
        eprintln!("INTERNAL VERIFY FAILURE: {e}");
        process::exit(3);
    }
    let ver_ms = tv.elapsed().as_secs_f64() * 1e3;

    let (q, k, _ef, ell_rem, _) = compute_fix0_schedule(p, &steps);
    let bin_bytes = encode_lrc1(n as u32, p, ell, ell_fix, &cert);
    println!(
        "CERT OK n={n} p={p} ell={ell} (q={q}^{k} * {ell_rem}, ell_fix={ell_fix}) \
         gen={gen_ms:.2}ms self_verify={ver_ms:.2}ms bin_bytes={}",
        bin_bytes.len()
    );
    println!(
        "  stats: cover_nodes={} (uncov={} lift_leaves={}) lift_nodes={} (wit={} gcd={} few={} auto={} tight={})",
        stats.cover_nodes,
        stats.uncov_leaves,
        stats.lift_leaves,
        stats.lift_nodes,
        stats.witness_leaves,
        stats.gcd_leaves,
        stats.few_except_leaves,
        stats.auto_leaves,
        stats.tight_orbit_leaves
    );

    if let Some(path) = out_path {
        match format.as_str() {
            "bin" => {
                fs::write(&path, &bin_bytes).expect("failed to write bin cert");
                println!("  wrote {} bytes to {path}", bin_bytes.len());
            }
            "lean" => {
                let mut lean = String::new();
                lean.push_str(&format!(
                    "-- Auto-generated by lr-solver: n={n}, p={p}, ell={ell}, ell_fix={ell_fix}\n"
                ));
                lean.push_str(&format!("def cert_{n}_{p} : CoverCert :=\n  "));
                cert.write_lean(&mut lean);
                lean.push('\n');
                fs::write(&path, &lean).expect("failed to write lean cert");
                println!("  wrote {} bytes of Lean CoverCert to {path}", lean.len());
            }
            other => panic!("unknown format: {other} (expected 'bin' or 'lean')"),
        }
    }
}

fn cmd_verify(args: &[String]) {
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }
    let path = &args[0];
    let data = fs::read(path).expect("failed to read cert file");
    let t0 = std::time::Instant::now();
    let (n, p, ell, ell_fix, cert) = decode_lrc1(&data).expect("decode failed");
    let dec_ms = t0.elapsed().as_secs_f64() * 1e3;
    let t1 = std::time::Instant::now();
    verify_cert(n as usize, p, ell, ell_fix, &cert).expect("verify failed");
    let ver_ms = t1.elapsed().as_secs_f64() * 1e3;
    let st = cert.stats();
    println!(
        "VERIFIED {path}: n={n} p={p} ell={ell} ell_fix={ell_fix} bytes={} decode={dec_ms:.2}ms verify={ver_ms:.2}ms nodes={} lift_nodes={}",
        data.len(),
        st.cover_nodes,
        st.lift_nodes
    );
}

fn cmd_bench(args: &[String]) {
    let target = args.first().map(|s| s.as_str()).unwrap_or("all");
    let mut threads = default_threads();
    let mut i = if args.first().is_some_and(|s| !s.starts_with("--")) {
        1
    } else {
        0
    };
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("invalid --threads");
            }
            other => panic!("unknown flag: {other}"),
        }
        i += 1;
    }

    let suites: Vec<(&str, usize, Vec<u32>, Vec<u32>)> = vec![
        ("k7", 6, vec![41, 47, 53, 59, 61, 67, 71, 73], vec![2, 2, 2, 7]),
        (
            "k8",
            7,
            vec![47, 71, 79, 97, 101, 103, 107, 127, 131, 137, 139, 149],
            vec![2, 2, 2],
        ),
        (
            "k9",
            8,
            vec![
                53, 71, 89, 97, 101, 107, 113, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
                181,
            ],
            vec![3, 3],
        ),
    ];

    for (name, n, primes, steps) in suites {
        if target != "all" && target != name {
            continue;
        }
        let t0 = std::time::Instant::now();
        let mut all_ok = true;
        let mut tot_l1 = 0u64;
        let mut tot_lifts = 0u64;
        println!(
            "\n=== Bench {name} (n={n}, {} primes, steps=[{}], threads={threads}) ===",
            primes.len(),
            format_steps(&steps)
        );
        for &p in &primes {
            let st = solve_prime(&SolveConfig {
                n,
                p,
                steps: steps.clone(),
                use_ext: false, // match Lean CoverChecker (ordinary I)
                threads,
                max_survivors: 1,
                timeout: None,
                split_depth: 2,
            });
            all_ok &= st.empty;
            tot_l1 += st.level1_covers;
            tot_lifts += st.lift_checks;
            println!(
                "  p={p:>3}: {} {:>8.2}ms  l1={:<8} lifts={}",
                if st.empty { "EMPTY" } else { "FAIL!" },
                st.elapsed.as_secs_f64() * 1e3,
                st.level1_covers,
                st.lift_checks
            );
        }
        println!(
            "=> {name} ALL {}: total={:.2}ms ({:.3}s)  l1_covers={tot_l1}  lifts={tot_lifts}",
            if all_ok { "EMPTY" } else { "FAILED" },
            t0.elapsed().as_secs_f64() * 1e3,
            t0.elapsed().as_secs_f64()
        );
    }
}

fn main() {
    if let Ok(x) = env::var("LR_LIFT_PRUNE") {
        solver::LIFT_PRUNE.store(x != "0", std::sync::atomic::Ordering::Relaxed);
    }
    if let Ok(x) = env::var("LR_CAP") {
        solver::CAP_PRUNE.store(
            x.parse().expect("invalid LR_CAP"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_CAP_MIN_REM") {
        solver::CAP_MIN_REM.store(
            x.parse().expect("invalid LR_CAP_MIN_REM"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_LPCUT") {
        solver::LPCUT.store(
            x.parse().expect("invalid LR_LPCUT"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_LPCUT_MAX") {
        solver::LPCUT_MAX.store(
            x.parse().expect("invalid LR_LPCUT_MAX"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_LPWARM") {
        solver::LPWARM.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_LPRCF") {
        solver::LPRCF.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_LPACTIVE") {
        solver::LPACTIVE.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_LPCUTS") {
        solver::LPCUTS.store(
            x.parse().expect("invalid LR_LPCUTS"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_BRANCH") {
        solver::BRANCH_MODE.store(
            x.parse().expect("invalid LR_BRANCH"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN") {
        solver::WGAIN.store(
            x.parse().expect("invalid LR_WGAIN"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN_ROUNDS") {
        solver::WGAIN_ROUNDS.store(
            x.parse().expect("invalid LR_WGAIN_ROUNDS"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN_WARM") {
        solver::WGAIN_WARM.store(
            x.parse().expect("invalid LR_WGAIN_WARM"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN_PATTAB") {
        solver::WGAIN_PATTAB.store(
            x.parse().expect("invalid LR_WGAIN_PATTAB"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN_PREPRUNE") {
        solver::WGAIN_PREPRUNE.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN_FAST_EXIT") {
        solver::WGAIN_FAST_EXIT.store(
            x.parse().expect("invalid LR_WGAIN_FAST_EXIT"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_OVLCORE") {
        solver::OVLCORE.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU_PREPRUNE") {
        solver::GPU_PREPRUNE.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU_WGAIN") {
        solver::GPU_WGAIN.store(
            x.parse().expect("invalid LR_GPU_WGAIN"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU_WGAIN_ROUNDS") {
        solver::GPU_WGAIN_ROUNDS.store(
            x.parse().expect("invalid LR_GPU_WGAIN_ROUNDS"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU_WGAIN_MIN_REM") {
        solver::GPU_WGAIN_MIN_REM.store(
            x.parse().expect("invalid LR_GPU_WGAIN_MIN_REM"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU_FLAGS") {
        solver::GPU_FLAGS.store(
            x.parse().expect("invalid LR_GPU_FLAGS"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU_HW") {
        solver::GPU_HW.store(
            x.parse().expect("invalid LR_GPU_HW"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU_BRANCH4") {
        solver::GPU_BRANCH4.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU_UNIT_PROP") {
        solver::GPU_UNIT_PROP.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_DIBRANCH") {
        solver::DIBRANCH.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN_MIN_REM") {
        solver::WGAIN_MIN_REM.store(
            x.parse::<usize>().expect("invalid LR_WGAIN_MIN_REM").max(1),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_UNIT_PROP") {
        solver::UNIT_PROP.store(
            if x == "0" { 0 } else { 1 },
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_CLIQUE") {
        solver::CLIQUE_MODE.store(
            x.parse().expect("invalid LR_CLIQUE"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_HW") {
        solver::HW_MODE.store(
            x.parse().expect("invalid LR_HW"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU") {
        solver::GPU_MODE.store(
            x.parse().expect("invalid LR_GPU"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU_REM") {
        solver::GPU_REM.store(
            x.parse().expect("invalid LR_GPU_REM"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU_BATCH") {
        solver::GPU_BATCH.store(
            x.parse::<usize>().expect("invalid LR_GPU_BATCH").max(256),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_GPU_STEPS") {
        solver::GPU_STEPS.store(
            x.parse::<usize>().expect("invalid LR_GPU_STEPS").max(256),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    let mut gpu_cpu_steal_explicit = false;
    if let Ok(x) = env::var("LR_GPU_CPU_STEAL") {
        if !x.trim().is_empty() {
            solver::GPU_CPU_STEAL.store(
                x.trim().parse().expect("invalid LR_GPU_CPU_STEAL"),
                std::sync::atomic::Ordering::Relaxed,
            );
            gpu_cpu_steal_explicit = true;
        }
    }
    if let Ok(x) = env::var("LR_UTIL") {
        if !x.trim().is_empty() {
            let pct = x.trim().parse::<usize>().expect("invalid LR_UTIL").min(100);
            solver::CPU_UTIL.store(pct, std::sync::atomic::Ordering::Relaxed);
            solver::GPU_UTIL.store(pct, std::sync::atomic::Ordering::Relaxed);
        }
    }
    if let Ok(x) = env::var("LR_CPU_UTIL") {
        if !x.trim().is_empty() {
            let pct = x.trim().parse::<usize>().expect("invalid LR_CPU_UTIL").min(100);
            solver::CPU_UTIL.store(pct, std::sync::atomic::Ordering::Relaxed);
        }
    }
    if let Ok(x) = env::var("LR_GPU_UTIL") {
        if !x.trim().is_empty() {
            let pct = x.trim().parse::<usize>().expect("invalid LR_GPU_UTIL").min(100);
            solver::GPU_UTIL.store(pct, std::sync::atomic::Ordering::Relaxed);
        }
    }
    if !gpu_cpu_steal_explicit && solver::CPU_UTIL.load(std::sync::atomic::Ordering::Relaxed) == 0 {
        solver::GPU_CPU_STEAL.store(0, std::sync::atomic::Ordering::Relaxed);
    }
    if let Ok(x) = env::var("LR_U19_LIFT5") {
        solver::U19_LIFT5.store(
            x.parse().expect("invalid LR_U19_LIFT5"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_DOM_LIFT") {
        solver::DOM_LIFT.store(
            x.parse().expect("invalid LR_DOM_LIFT"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_DOM_MID") {
        solver::DOM_MID.store(
            x.parse().expect("invalid LR_DOM_MID"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_DOM3") {
        solver::DOM3.store(
            x.parse().expect("invalid LR_DOM3"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_SAT_LIFT") {
        solver::SAT_LIFT.store(
            x.parse().expect("invalid LR_SAT_LIFT"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_SAT_JOINT") {
        solver::SAT_JOINT.store(
            x.parse().expect("invalid LR_SAT_JOINT"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_DUALINH") {
        let v: usize = if x == "0" || x.eq_ignore_ascii_case("off") || x.is_empty() {
            usize::MAX
        } else {
            x.parse().expect("invalid LR_DUALINH")
        };
        solver::DUALINH.store(v, std::sync::atomic::Ordering::Relaxed);
    }
    for (k, a) in [
        ("LR_DIFIX", &solver::DIFIX),
        ("LR_DISG", &solver::DISG),
        ("LR_DISGREM", &solver::DISGREM),
        ("LR_SGBETA", &solver::SGBETA),
        ("LR_SGDELTA", &solver::SGDELTA),
    ] {
        if let Ok(x) = env::var(k) {
            a.store(x.parse().expect("invalid env int"), std::sync::atomic::Ordering::Relaxed);
        }
    }
    if let Ok(x) = env::var("LR_IRRED") {
        solver::IRRED.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_NOGOOD") {
        solver::NOGOOD.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_NOGOOD_MAX_DEPTH") {
        solver::NOGOOD_MAX_DEPTH.store(
            x.parse().expect("invalid LR_NOGOOD_MAX_DEPTH"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_CPU_STEAL") {
        solver::CPU_STEAL.store(
            usize::from(x != "0" && !x.is_empty()),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN_FORCE") {
        solver::WGAIN_FORCE.store(
            x.parse().expect("invalid LR_WGAIN_FORCE"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_DEFER_UP") {
        solver::DEFER_UP.store(
            x.parse().expect("invalid LR_DEFER_UP"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN_ADAPTIVE") {
        wgain::WGAIN_ADAPTIVE.store(
            x.parse().expect("invalid LR_WGAIN_ADAPTIVE"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN_STEP") {
        wgain::WGAIN_STEP_MODE.store(
            x.parse().expect("invalid LR_WGAIN_STEP"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN_DEAD_CHK") {
        wgain::WGAIN_DEAD_CHK.store(
            x.parse().expect("invalid LR_WGAIN_DEAD_CHK"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_WGAIN_B2") {
        wgain::WGAIN_B2.store(
            x.parse().expect("invalid LR_WGAIN_B2"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_FAST_REM2") {
        solver::FAST_REM2.store(
            x.parse().expect("invalid LR_FAST_REM2"),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_INB_PROD") {
        solver::INB_PROD.store(
            x != "0" && !x.is_empty(),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_DEPTH_HIST") {
        solver::DEPTH_HIST.store(
            x != "0" && !x.is_empty(),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_ORDERLY_AUTO") {
        solver::ORDERLY_AUTO.store(
            x != "0" && !x.is_empty(),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    if let Ok(x) = env::var("LR_ORDERLY") {
        if x.eq_ignore_ascii_case("auto") {
            solver::ORDERLY_AUTO.store(true, std::sync::atomic::Ordering::Relaxed);
        }
    }
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        print_usage();
        process::exit(1);
    }
    match args[0].as_str() {
        "solve" => cmd_solve(&args[1..]),
        "crt" => cmd_crt(&args[1..]),
        "orbit-crt" => cmd_orbit_crt(&args[1..]),
        "survey" => cmd_survey(&args[1..]),
        "cert" => cmd_cert(&args[1..]),
        "verify" => cmd_verify(&args[1..]),
        "bench" => cmd_bench(&args[1..]),
        // Knuth random-probe tree-size estimator for the level-1 cover DFS (A cuts, orderly O1/O3/O4 mirrored
        // when LR_ORDERLY is set). Usage: lr-solver knuth <n> <p> <probes> <threads> [seed]
        "knuth" => {
            let a = &args[1..];
            knuth::run(a[0].parse().unwrap(), a[1].parse().unwrap(), a[2].parse().unwrap(), a[3].parse().unwrap(), a.get(4).map(|x| x.parse().unwrap()).unwrap_or(12345));
        }
        "klift" => {
            let a = &args[1..];
            if a.len() < 5 {
                eprintln!("USAGE: lr-solver klift <n> <p> <steps> <probes> <threads> [seed] [--no-ext]");
                process::exit(1);
            }
            let n: usize = a[0].parse().expect("invalid n");
            let p: u32 = a[1].parse().expect("invalid p");
            let steps = parse_steps(&a[2]);
            let probes: u64 = a[3].parse().expect("invalid probes");
            let threads: usize = a[4].parse().expect("invalid threads");
            let mut seed = 12345u64;
            let mut use_ext = true;
            for tok in &a[5..] {
                if tok == "--no-ext" {
                    use_ext = false;
                } else {
                    seed = tok.parse().expect("invalid seed");
                }
            }
            knuth::run_lift(n, p, &steps, use_ext, probes, threads, seed);
        }
        "satlift" => {
            let a = &args[1..];
            if a.len() < 5 {
                eprintln!("USAGE: lr-solver satlift <n> <p> <ell_parent> <c> <v0,v1,...> [timeout_ms]");
                process::exit(1);
            }
            let n: usize = a[0].parse().expect("invalid n");
            let p: u32 = a[1].parse().expect("invalid p");
            let ell_parent: u32 = a[2].parse().expect("invalid ell_parent");
            let c: u32 = a[3].parse().expect("invalid c");
            let v_parent: Vec<u32> = a[4].split(',').map(|s| s.parse().expect("invalid v")).collect();
            let timeout_ms: u64 = a.get(5).map(|s| s.parse().expect("invalid timeout_ms")).unwrap_or(15000);
            let use_wshift = env::var("LR_WSHIFT").map(|v| v != "0" && !v.is_empty()).unwrap_or(false);
            solver::bench_single_parent_lift(n, p, ell_parent, c, &v_parent, true, use_wshift, timeout_ms);
        }
        "-h" | "--help" | "help" => print_usage(),
        other => {
            eprintln!("Unknown subcommand: {other}");
            print_usage();
            process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::math::{dist_mod, few_except_max_e, gap_holds, prime_divisors, CoverTables, LevelTables};

    #[test]
    fn test_math_primitives() {
        assert_eq!(dist_mod(0, 7), 0);
        assert_eq!(dist_mod(3, 7), 3);
        assert_eq!(dist_mod(5, 7), 2);
        assert!(!gap_holds(3, 1, 7, 1)); // 4 * 1 < 7
        assert!(gap_holds(3, 2, 7, 1));  // 4 * 2 >= 7
        // Lemma 4.6 few_except_max_e:
        assert_eq!(few_except_max_e(6, 2), 1);
        assert_eq!(few_except_max_e(6, 3), 2);
        assert_eq!(few_except_max_e(9, 5), 4);
        assert_eq!(few_except_max_e(9, 7), 3);
        assert_eq!(prime_divisors(16 * 361), vec![2, 19]);
    }

    #[test]
    fn test_composite_moduli_ell_primes() {
        let _ct = CoverTables::new(6, 361);
        let lt = LevelTables::new(6, 16, 361);
        assert_eq!(lt.ell_primes, vec![2, 19]);
        // Prime p: extra d = p is present but never fires (units mod p).
        let lt_prime = LevelTables::new(8, 9, 53);
        assert_eq!(lt_prime.ell_primes, vec![3, 53]);
    }

    #[test]
    fn test_fix0_schedule() {
        let (q, k, ef, er, flags) = compute_fix0_schedule(41, &[2, 2, 2, 7]);
        assert_eq!((q, k, ef, er), (2, 3, 8, 7));
        assert_eq!(flags, vec![true, true, true, false]);

        let (q, k, ef, er, flags) = compute_fix0_schedule(19, &[5, 2]);
        assert_eq!((q, k, ef, er), (5, 1, 5, 2));
        assert_eq!(flags, vec![true, false]);

        let (q, k, ef, er, flags) = compute_fix0_schedule(53, &[3, 3]);
        assert_eq!((q, k, ef, er), (3, 2, 9, 1));
        assert_eq!(flags, vec![true, true]);
    }

    #[test]
    fn test_cert_roundtrip_3_7() {
        let (ell, ell_fix, cert) = generate_cert(&CertGenConfig {
            n: 3,
            p: 7,
            steps: vec![2, 2],
            use_ext: true,
            hybrid_auto: false,
            tight_only: false,
            threads: 1,
        })
        .expect("I_ext(3, 4, 7) must be empty");
        assert_eq!((ell, ell_fix), (4, 4));
        verify_cert(3, 7, ell, ell_fix, &cert).expect("direct verify failed");
        let bytes = encode_lrc1(3, 7, ell, ell_fix, &cert);
        let (dn, dp, dell, dfix, dcert) = decode_lrc1(&bytes).expect("decode failed");
        assert_eq!((dn, dp, dell, dfix), (3, 7, 4, 4));
        assert_eq!(dcert, cert);
        verify_cert(dn as usize, dp, dell, dfix, &dcert).expect("decoded verify failed");
    }

    #[test]
    fn test_cert_tight_orbit_3_11_and_521() {
        // Test OP_TIGHT_ORBIT = 10 at both p = 11 (≤ 509) and p = 521 (≥ 513, BitSet8 range!)
        for &p in &[11u32, 521u32] {
            let (ell, ell_fix, cert) = generate_cert(&CertGenConfig {
                n: 3,
                p,
                steps: vec![],
                use_ext: true,
                hybrid_auto: false,
                tight_only: true,
                threads: 1,
            })
            .expect("I_ext(3, 1, p) must be tight-only");
            assert_eq!((ell, ell_fix), (1, 1));
            assert!(cert.stats().tight_orbit_leaves >= 1, "expected tight-orbit leaf at p={p}");
            verify_cert(3, p, ell, ell_fix, &cert).expect("direct tight verify failed");
            let bytes = encode_lrc1(3, p, ell, ell_fix, &cert);
            let (dn, dp, dell, dfix, dcert) = decode_lrc1(&bytes).expect("tight decode failed");
            assert_eq!((dn, dp, dell, dfix), (3, p, 1, 1));
            assert_eq!(dcert, cert);
            verify_cert(dn as usize, dp, dell, dfix, &dcert).expect("decoded tight verify failed");
        }
    }

    #[test]
    fn test_cert_hybrid_6_41() {
        let (ell, ell_fix, cert) = generate_cert(&CertGenConfig {
            n: 6,
            p: 41,
            steps: vec![2, 2, 2, 7],
            use_ext: true,
            hybrid_auto: true,
            tight_only: false,
            threads: 4,
        })
        .expect("I_ext(6, 56, 41) must be empty");
        assert_eq!((ell, ell_fix), (56, 8));
        verify_cert(6, 41, ell, ell_fix, &cert).expect("hybrid verify failed");
    }

    #[test]
    fn test_k10_small_prime_19() {
        let st = solve_prime(&SolveConfig {
            n: 9,
            p: 19,
            steps: vec![5, 2],
            use_ext: true,
            threads: 4,
            max_survivors: 1,
            timeout: None,
            split_depth: 2,
        });
        assert!(st.empty, "I_ext(9, 10, 19) should be empty");
    }

    #[test]
    fn test_orderly_o4_leaf_orbit_equivalence() {
        use std::collections::HashSet;
        let cases: &[(usize, u32, &[u32])] = &[
            (6, 31, &[2, 2, 2]),
            (7, 37, &[2, 2]),
            (7, 43, &[3, 3]),
            (8, 47, &[2, 2]),
            (9, 19, &[5, 2]),
        ];
        for &(n, p, steps) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            let st_ref = solver::solve_prime_with_opts(&cfg, Some(0), Some(false), None);
            let st_o4 = solver::solve_prime_with_opts(&cfg, Some(4), Some(true), None);
            assert_eq!(st_o4.ell_fix, 1, "O4 must force fix0 off");
            assert_eq!(st_ref.empty, st_o4.empty, "verdict mismatch on n={n} p={p}");
            let q = st_ref.ell * p;
            let orb_ref: HashSet<Vec<u32>> = st_ref
                .survivors
                .iter()
                .map(|v| solver::canonical_orbit_key_pub(v, q))
                .collect();
            let orb_o4: HashSet<Vec<u32>> = st_o4
                .survivors
                .iter()
                .map(|v| solver::canonical_orbit_key_pub(v, q))
                .collect();
            assert_eq!(
                orb_ref, orb_o4,
                "survivor orbit mismatch on n={n} p={p} steps={steps:?}"
            );
        }
    }

    #[test]
    fn test_sharding_exact_with_o4_leaf() {
        let cfg = SolveConfig {
            n: 8,
            p: 47,
            steps: vec![2, 2],
            use_ext: true,
            threads: 2,
            max_survivors: 50_000,
            timeout: None,
            split_depth: 2,
        };
        let full = solver::solve_prime_with_opts(&cfg, Some(4), Some(true), None);
        let mut nodes_sum = 0u64;
        let mut l1_sum = 0u64;
        let mut surv_all: Vec<Vec<u32>> = Vec::new();
        for i in 0..7 {
            let sh = solver::solve_prime_with_opts(&cfg, Some(4), Some(true), Some((i, 7)));
            nodes_sum += sh.cover_nodes;
            l1_sum += sh.level1_covers;
            surv_all.extend(sh.survivors);
        }
        assert_eq!(nodes_sum, full.cover_nodes);
        assert_eq!(l1_sum, full.level1_covers);
        let mut full_s = full.survivors;
        full_s.sort();
        surv_all.sort();
        assert_eq!(surv_all, full_s);
    }

    #[test]
    fn test_weighted_shift_soundness() {
        use crate::math::has_weighted_shift;

        // Check brute-force shift existence over small (n, d) tuples with entries in 1..=d.
        // Whenever has_weighted_shift(n, d, u) is true and E = {v in u : d ∤ v} is nonempty,
        // any witness t0 = a/M for D = {v in u : d | v} must admit some shift q < d such that
        // t0 + q/d satisfies gap_holds for ALL v in u.
        let m_grid: u32 = 120;
        for &(n, d) in &[(3u32, 4u32), (4, 4), (5, 6), (6, 6)] {
            let mut u = vec![1u32; n as usize];
            let total = (d as usize).pow(n);
            for mut idx in 0..total {
                for slot in u.iter_mut() {
                    *slot = (idx % (d as usize)) as u32 + 1;
                    idx /= d as usize;
                }
                if !has_weighted_shift(n, d, &u) {
                    continue;
                }
                if u.iter().all(|&v| v % d == 0) {
                    continue;
                }
                let mut saw_t0 = false;
                for a in 1..m_grid {
                    if u.iter().filter(|&&v| v % d == 0).all(|&v| gap_holds(n, a, m_grid, v)) {
                        saw_t0 = true;
                        let has_q = (0..d).any(|q| {
                            u.iter()
                                .all(|&v| gap_holds(n, a * d + q * m_grid, m_grid * d, v))
                        });
                        assert!(
                            has_q,
                            "weighted shift soundness failed for n={n} d={d} u={u:?} t0={a}/{m_grid}"
                        );
                    }
                }
                assert!(saw_t0, "expected at least one witness t0 for D in {u:?}");
            }
        }

        assert!(!has_weighted_shift(7, 4, &[1, 1, 1, 1, 1, 1, 1])); // has_div = false
        assert!(!has_weighted_shift(7, 4, &[4, 1, 1, 1, 1, 1, 1])); // bad = 6 >= 4

        // Composite d = 4 case where prime divisor 2 (few_except_max_e(7, 2) = 1) does NOT fire.
        let lt4 = LevelTables::new(7, 4, 19);
        assert_eq!(lt4.wshift_d, vec![4]);
        let u4 = [4u32, 4, 4, 4, 4, 1, 3];
        assert_eq!(lt4.check_div_obstruction(&u4, true, false), None);
        assert_eq!(lt4.check_div_obstruction(&u4, true, true), Some((true, 0, 4)));

        // Composite d = 6 case where primes 2 (max_e=1) and 3 (max_e=2) do NOT fire.
        let lt6 = LevelTables::new(11, 6, 19);
        assert_eq!(lt6.wshift_d, vec![6]);
        let u6 = [6u32, 6, 6, 6, 6, 6, 6, 6, 1, 1, 5];
        assert_eq!(lt6.check_div_obstruction(&u6, true, false), None);
        assert_eq!(lt6.check_div_obstruction(&u6, true, true), Some((true, 0, 6)));

        // Composite prime-power modulus p = 343 = 7^3 includes composite divisors <= 512 of ell*p.
        let lt_pp = LevelTables::new(7, 1, 343);
        assert_eq!(lt_pp.wshift_d, vec![49, 343]);
    }

    #[test]
    fn test_coset_shape_wshift_archived_floor() {
        use crate::math::{
            coset_can_cover, gcd, has_coset_weighted_shift, has_weighted_shift, DivObstruction,
            LevelTables, COSET_WSHIFT_MAX_D,
        };
        use std::collections::{BTreeMap, BTreeSet};
        use std::path::PathBuf;

        // Independent exact BFS mask-union checker (no inverse arithmetic) to cross-check every closing signature.
        fn independent_can_cover(k: u32, d: u32, slopes: &[u8]) -> bool {
            let full = (1u128 << d) - 1;
            let mut opts: Vec<Vec<u128>> = Vec::with_capacity(slopes.len());
            for &sv in slopes {
                let v = sv as u32;
                let g = gcd(d, v);
                let h = d / g;
                let limit = (2 * h + k - 1) / k;
                let s = v / g;
                let mut set = BTreeSet::new();
                for a in 0..h {
                    let mut mask = 0u128;
                    for j in 0..d {
                        let r = ((j * s) % h + h - a) % h;
                        if r < limit {
                            mask |= 1u128 << j;
                        }
                    }
                    set.insert(mask);
                }
                opts.push(set.into_iter().collect());
            }
            opts.sort_by_key(|os| (std::cmp::Reverse(os[0].count_ones()), os.len()));
            let mut states: BTreeSet<u128> = BTreeSet::new();
            states.insert(opts[0][0]);
            let mut rem: u32 = opts[1..].iter().map(|os| os[0].count_ones()).sum();
            for os in &opts[1..] {
                rem -= os[0].count_ones();
                let mut next = BTreeSet::new();
                for &a in &states {
                    for &b in os {
                        let u = a | b;
                        if u.count_ones() + rem >= d {
                            next.insert(u);
                        }
                    }
                }
                states = next;
            }
            states.contains(&full)
        }

        let floor_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../ideas/floor");
        let mut files: Vec<PathBuf> = std::fs::read_dir(&floor_dir)
            .expect("ideas/floor directory must exist")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("txt"))
            .collect();
        files.sort();

        let mut new_closes: BTreeMap<String, usize> = BTreeMap::new();
        let mut breakdowns: BTreeMap<(String, u32, u32, u32, u32), usize> = BTreeMap::new();
        let mut signatures: BTreeSet<(u32, u32, Vec<u8>)> = BTreeSet::new();

        for path in files {
            let fname = path.file_name().unwrap().to_string_lossy().to_string();
            let content = std::fs::read_to_string(&path).unwrap();
            for line in content.lines() {
                let toks: Vec<&str> = line.split_whitespace().collect();
                if toks.len() != 4 {
                    continue;
                }
                let Ok(n) = toks[0].parse::<u32>() else { continue };
                let Ok(p) = toks[1].parse::<u32>() else { continue };
                let Ok(m) = toks[2].parse::<u32>() else { continue };
                let Ok(a) = toks[3]
                    .split(',')
                    .map(|s| s.parse::<u32>())
                    .collect::<Result<Vec<u32>, _>>()
                else {
                    continue;
                };
                if a.len() != n as usize {
                    continue;
                }
                let ds: Vec<u32> = (2..=m.min(COSET_WSHIFT_MAX_D))
                    .filter(|&d| m % d == 0)
                    .collect();
                // Skip rows already closed by stock weighted shift on any divisor d | m.
                if ds.iter().any(|&d| has_weighted_shift(n, d, &a)) {
                    continue;
                }
                for &d in &ds {
                    if has_coset_weighted_shift(n, d, &a) {
                        *new_closes.entry(fname.clone()).or_default() += 1;
                        *breakdowns.entry((fname.clone(), n, p, m, d)).or_default() += 1;
                        let mut z: Vec<u8> = a
                            .iter()
                            .filter_map(|&v| {
                                let r = v % d;
                                if r == 0 {
                                    None
                                } else {
                                    Some(r.min(d - r) as u8)
                                }
                            })
                            .collect();
                        z.sort_unstable();
                        signatures.insert((n + 1, d, z));
                        break;
                    }
                }
            }
        }

        assert_eq!(signatures.len(), 144, "expected 144 distinct closing signatures");
        assert_eq!(new_closes.get("k20_c.txt").copied().unwrap_or(0), 1704);
        assert_eq!(new_closes.get("k20_b.txt").copied().unwrap_or(0), 128);
        assert_eq!(
            breakdowns
                .get(&("k20_c.txt".to_string(), 19, 127, 48, 24))
                .copied()
                .unwrap_or(0),
            404
        );
        assert_eq!(
            breakdowns
                .get(&("k20_c.txt".to_string(), 19, 127, 48, 48))
                .copied()
                .unwrap_or(0),
            1300
        );
        assert_eq!(
            breakdowns
                .get(&("k20_b.txt".to_string(), 19, 127, 32, 32))
                .copied()
                .unwrap_or(0),
            128
        );

        // Cross-check all 144 distinct closing signatures with both `coset_can_cover` and independent BFS.
        for (k, d, z) in &signatures {
            assert_eq!(coset_can_cover(*k, *d, z), Some(false), "MRV mismatch on ({k}, {d}, {z:?})");
            assert!(
                !independent_can_cover(*k, *d, z),
                "independent BFS found a cover for ({k}, {d}, {z:?})"
            );
        }

        // Verify `check_div_obstruction_full` returns distinct `CosetWShift(24)` and NEVER leaks when disabled.
        let lt24 = LevelTables::new(19, 24, 127);
        let mut row24 = vec![24u32; 19];
        for (i, &v) in [1u32, 4, 6, 8, 9].iter().enumerate() {
            row24[i] = v;
        }
        assert!(!has_weighted_shift(19, 24, &row24));
        assert_eq!(lt24.check_div_obstruction(&row24, true, true), None);
        assert_eq!(
            lt24.check_div_obstruction_full(&row24, true, true, false),
            None
        );
        assert_eq!(
            lt24.check_div_obstruction_full(&row24, true, true, true),
            Some(DivObstruction::CosetWShift(24))
        );
    }

    #[test]
    fn test_lp_cut_cover_equivalence() {
        let cases: &[(usize, u32, &[u32])] = &[
            (7, 71, &[2]),
            (8, 89, &[2]),
        ];
        for &(n, p, steps) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 2,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            for &(ord_lvl, ord_leaf) in &[(0u32, false), (4u32, true)] {
                let norm = |sv: &mut Vec<Vec<u32>>| {
                    for v in sv.iter_mut() {
                        if ord_lvl == 0 {
                            v[1..].sort_unstable();
                        } else {
                            v.sort_unstable();
                        }
                    }
                    sv.sort();
                };
                let mut base = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(ord_lvl),
                        orderly_leaf: Some(ord_leaf),
                        lpcut: Some(0),
                        ..solver::SolverOpts::default()
                    },
                );
                norm(&mut base.survivors);
                assert_eq!(base.lp_calls, 0);

                for &(warm, rcf) in &[(false, true), (true, true)] {
                    let mut lp_st = solver::solve_prime_with_full_opts(
                        &cfg,
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            lpcut: Some(3),
                            lpcut_max: Some(20),
                            lpwarm: Some(warm),
                            lprcf: Some(rcf),
                            ..solver::SolverOpts::default()
                        },
                    );
                    norm(&mut lp_st.survivors);
                    assert_eq!(
                        lp_st.empty, base.empty,
                        "empty mismatch n={n} p={p} ord={ord_lvl} warm={warm}"
                    );
                    assert_eq!(
                        lp_st.level1_covers, base.level1_covers,
                        "l1 cover count mismatch n={n} p={p} ord={ord_lvl} warm={warm}"
                    );
                    assert_eq!(
                        lp_st.survivors.len(),
                        base.survivors.len(),
                        "survivor count mismatch n={n} p={p} ord={ord_lvl} warm={warm}"
                    );
                    assert_eq!(
                        lp_st.survivors, base.survivors,
                        "survivor mismatch n={n} p={p} ord={ord_lvl} warm={warm}"
                    );
                    assert!(
                        lp_st.lp_prunes > 0,
                        "expected lp_prunes > 0 on n={n} p={p} ord={ord_lvl} warm={warm}, got 0 (calls={})",
                        lp_st.lp_calls
                    );
                    if warm {
                        assert!(lp_st.lp_warms > 0, "expected lp_warms > 0 on n={n} p={p}");
                    }
                }
            }
        }
    }

    #[test]
    fn test_new_levers_cover_equivalence() {
        let cases: &[(usize, u32, &[u32])] = &[
            (7, 71, &[2]),
            (8, 89, &[2]),
        ];
        for &(n, p, steps) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 2,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            for &(ord_lvl, ord_leaf) in &[(0u32, false), (4u32, true)] {
                let norm = |sv: &mut Vec<Vec<u32>>| {
                    for v in sv.iter_mut() {
                        if ord_lvl == 0 {
                            v[1..].sort_unstable();
                        } else {
                            v.sort_unstable();
                        }
                    }
                    sv.sort();
                };
                let mut base = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(ord_lvl),
                        orderly_leaf: Some(ord_leaf),
                        lpcut: Some(0),
                        ..solver::SolverOpts::default()
                    },
                );
                norm(&mut base.survivors);

                let configs: &[(&str, solver::SolverOpts)] = &[
                    (
                        "lpactive",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            lpcut: Some(3),
                            lpcut_max: Some(20),
                            lpactive: Some(true),
                            lprcf: Some(true),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "lpcuts1",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            lpcut: Some(3),
                            lpcut_max: Some(20),
                            lpactive: Some(true),
                            lprcf: Some(true),
                            lpcuts: Some(1),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "branch2_cap2strong",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            lpcut: Some(0),
                            branch_mode: Some(2),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "branch1_dualmrv",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            lpcut: Some(3),
                            lpcut_max: Some(20),
                            lpactive: Some(true),
                            lprcf: Some(true),
                            branch_mode: Some(1),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "branch3_lpdualstrong",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            lpcut: Some(3),
                            lpcut_max: Some(20),
                            lpactive: Some(true),
                            lprcf: Some(true),
                            branch_mode: Some(3),
                            ..solver::SolverOpts::default()
                        },
                    ),
                ];

                for &(label, ref opts) in configs {
                    let mut st = solver::solve_prime_with_full_opts(&cfg, opts.clone());
                    norm(&mut st.survivors);
                    assert_eq!(
                        st.empty, base.empty,
                        "{label}: empty mismatch n={n} p={p} ord={ord_lvl}"
                    );
                    assert_eq!(
                        st.level1_covers, base.level1_covers,
                        "{label}: l1_covers mismatch n={n} p={p} ord={ord_lvl}"
                    );
                    assert_eq!(
                        st.survivors, base.survivors,
                        "{label}: survivors mismatch n={n} p={p} ord={ord_lvl}"
                    );
                    if label == "lpactive" {
                        assert!(st.lp_prunes > 0 && st.lp_warms > 0);
                    }
                    if label == "lpcuts1" {
                        assert!(st.lp_cg_calls > 0, "expected lp_cg_calls > 0 on {label}");
                    }
                }
            }
        }
    }

    #[test]
    fn test_wgain_cover_equivalence() {
        let cases: &[(usize, u32, &[u32])] = &[(7, 71, &[2]), (8, 89, &[2])];
        for &(n, p, steps) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 2,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            for &(ord_lvl, ord_leaf) in &[(0u32, false), (4u32, true)] {
                let norm = |sv: &mut Vec<Vec<u32>>| {
                    for v in sv.iter_mut() {
                        if ord_lvl == 0 {
                            v[1..].sort_unstable();
                        } else {
                            v.sort_unstable();
                        }
                    }
                    sv.sort();
                };
                let mut base = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(ord_lvl),
                        orderly_leaf: Some(ord_leaf),
                        wgain_mode: Some(0),
                        ..solver::SolverOpts::default()
                    },
                );
                norm(&mut base.survivors);

                for wmode in [1usize, 2, 3] {
                    let mut wg = solver::solve_prime_with_full_opts(
                        &cfg,
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            wgain_mode: Some(wmode),
                            ..solver::SolverOpts::default()
                        },
                    );
                    norm(&mut wg.survivors);
                    assert_eq!(
                        wg.empty, base.empty,
                        "wgain={wmode} empty mismatch n={n} p={p} ord={ord_lvl}"
                    );
                    assert_eq!(
                        wg.level1_covers, base.level1_covers,
                        "wgain={wmode} l1 mismatch n={n} p={p} ord={ord_lvl}"
                    );
                    assert_eq!(
                        wg.survivors, base.survivors,
                        "wgain={wmode} survivors mismatch n={n} p={p} ord={ord_lvl}"
                    );
                    assert!(
                        wg.wgain_prunes > 0 || wg.wgain_dels > 0,
                        "expected wgain={wmode} activity on n={n} p={p}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_algebraic_levers_cover_equivalence() {
        let ct_small = CoverTables::new(7, 43);
        assert!(
            ct_small.has_disjoint_pairs,
            "expected disjoint pairs in CoverTables(7, 43) where p < k^2"
        );
        let cases: &[(usize, u32, &[u32])] = &[
            (7, 43, &[2, 2]),
            (7, 71, &[2]),
            (8, 89, &[2]),
        ];
        for &(n, p, steps) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 2,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            for &(ord_lvl, ord_leaf) in &[(0u32, false), (4u32, true)] {
                let norm = |sv: &mut Vec<Vec<u32>>| {
                    for v in sv.iter_mut() {
                        if ord_lvl == 0 {
                            v[1..].sort_unstable();
                        } else {
                            v.sort_unstable();
                        }
                    }
                    sv.sort();
                };
                let mut base = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(ord_lvl),
                        orderly_leaf: Some(ord_leaf),
                        ..solver::SolverOpts::default()
                    },
                );
                norm(&mut base.survivors);

                let configs: &[(&str, solver::SolverOpts)] = &[
                    (
                        "clique1",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            clique_mode: Some(1),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "clique2",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            clique_mode: Some(2),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "hw1",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            hw_mode: Some(1),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "hw2_wgain3",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            wgain_mode: Some(3),
                            hw_mode: Some(2),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "branch4_corr_mrv",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            branch_mode: Some(4),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "branch5_near_corr_mrv",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            branch_mode: Some(5),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "combined_all",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            wgain_mode: Some(3),
                            clique_mode: Some(2),
                            hw_mode: Some(2),
                            branch_mode: Some(4),
                            ..solver::SolverOpts::default()
                        },
                    ),
                ];

                for &(label, ref opts) in configs {
                    let mut st = solver::solve_prime_with_full_opts(&cfg, opts.clone());
                    norm(&mut st.survivors);
                    assert_eq!(
                        st.empty, base.empty,
                        "{label}: empty mismatch n={n} p={p} ord={ord_lvl}"
                    );
                    assert_eq!(
                        st.level1_covers, base.level1_covers,
                        "{label}: l1_covers mismatch n={n} p={p} ord={ord_lvl}"
                    );
                    assert_eq!(
                        st.survivors, base.survivors,
                        "{label}: survivors mismatch n={n} p={p} ord={ord_lvl}"
                    );
                    if n == 7 && p == 43 && label == "clique2" {
                        assert!(
                            st.clique_prunes > 0 || st.clique_fixed > 0,
                            "expected clique2 activity on (7, 43) ord={ord_lvl}"
                        );
                    }
                    if label == "hw2_wgain3" {
                        assert!(
                            st.hw_prunes > 0 || st.wgain_prunes > 0,
                            "expected hw2_wgain3 activity on ({n}, {p}) ord={ord_lvl}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn test_fast_alg_cover_equivalence() {
        let cases: &[(usize, u32, &[u32])] = &[
            (7, 43, &[2, 2]),
            (7, 71, &[2]),
            (8, 89, &[2]),
        ];
        for &(n, p, steps) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 2,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 3,
            };
            for &(ord_lvl, ord_leaf) in &[(0u32, false), (4u32, true), (5u32, true)] {
                let norm = |sv: &mut Vec<Vec<u32>>| {
                    for v in sv.iter_mut() {
                        if ord_lvl == 0 {
                            v[1..].sort_unstable();
                        } else {
                            v.sort_unstable();
                        }
                    }
                    sv.sort();
                };
                let mut base = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(ord_lvl),
                        orderly_leaf: Some(ord_leaf),
                        wgain_mode: Some(0),
                        unit_prop: Some(false),
                        hw_mode: Some(0),
                        branch_mode: Some(0),
                        ..solver::SolverOpts::default()
                    },
                );
                norm(&mut base.survivors);

                // Also verify parity against generic `cover_dfs` explicitly for O0/O4
                // (O5 baseline already uses generic `cover_dfs`).
                if ord_lvl <= 4 {
                    let mut generic = solver::solve_prime_with_full_opts(
                        &cfg,
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            wgain_mode: Some(0),
                            unit_prop: Some(false),
                            lpcut: Some(99),
                            lpcut_max: Some(99),
                            ..solver::SolverOpts::default()
                        },
                    );
                    norm(&mut generic.survivors);
                    assert_eq!(generic.empty, base.empty);
                    assert_eq!(generic.level1_covers, base.level1_covers);
                    assert_eq!(generic.survivors, base.survivors);
                }

                let configs: &[(&str, solver::SolverOpts)] = &[
                    (
                        "B1_wgain3_up",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            wgain_mode: Some(3),
                            unit_prop: Some(true),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "B1_wgain1_up",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            wgain_mode: Some(1),
                            unit_prop: Some(true),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "B1_wgain2_up",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            wgain_mode: Some(2),
                            unit_prop: Some(true),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "B1_clique1",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            clique_mode: Some(1),
                            unit_prop: Some(true),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "B1_clique2",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            clique_mode: Some(2),
                            unit_prop: Some(true),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "B1_hw2",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            wgain_mode: Some(3),
                            unit_prop: Some(true),
                            hw_mode: Some(2),
                            ..solver::SolverOpts::default()
                        },
                    ),
                    (
                        "B1_hw2_clique2_br4",
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            wgain_mode: Some(3),
                            clique_mode: Some(2),
                            unit_prop: Some(true),
                            hw_mode: Some(2),
                            branch_mode: Some(4),
                            ..solver::SolverOpts::default()
                        },
                    ),
                ];

                for &(label, ref opts) in configs {
                    let mut st = solver::solve_prime_with_full_opts(&cfg, opts.clone());
                    norm(&mut st.survivors);
                    assert_eq!(
                        st.empty, base.empty,
                        "fast_alg {label}: empty mismatch n={n} p={p} ord={ord_lvl}"
                    );
                    assert_eq!(
                        st.level1_covers, base.level1_covers,
                        "fast_alg {label}: l1_covers mismatch n={n} p={p} ord={ord_lvl}"
                    );
                    assert_eq!(
                        st.survivors, base.survivors,
                        "fast_alg {label}: survivors mismatch n={n} p={p} ord={ord_lvl}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_metal_gpu_cover_equivalence() {
        let probe_ct = CoverTables::new(7, 43);
        if let Err(err) = crate::metal_gpu::MetalDfsContext::new(&probe_ct) {
            if err.contains("MTLCreateSystemDefaultDevice")
                || err.contains("requires macOS (Metal) or --features cuda")
            {
                // Metal GPU unavailable inside strict sandbox; verified outside sandbox.
                return;
            }
            panic!("Metal init failed unexpectedly: {err}");
        }
        let cases: &[(usize, u32, &[u32])] = &[
            (7, 43, &[2, 2]),
            (7, 71, &[2]),
            (8, 89, &[2]),
        ];
        for &(n, p, steps) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            for &(ord_lvl, ord_leaf) in &[(0u32, false), (4u32, true)] {
                let norm = |sv: &mut Vec<Vec<u32>>| {
                    for v in sv.iter_mut() {
                        if ord_lvl == 0 {
                            v[1..].sort_unstable();
                        } else {
                            v.sort_unstable();
                        }
                    }
                    sv.sort();
                };
                let mut base = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(ord_lvl),
                        orderly_leaf: Some(ord_leaf),
                        ..solver::SolverOpts::default()
                    },
                );
                norm(&mut base.survivors);

                for &(wgain_mode, unit_prop, branch_mode) in &[(0usize, false, 0usize), (1usize, true, 4usize)] {
                    let mut gst = solver::solve_prime_with_full_opts(
                        &cfg,
                        solver::SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            wgain_mode: Some(wgain_mode),
                            unit_prop: Some(unit_prop),
                            branch_mode: Some(branch_mode),
                            gpu_mode: Some(1),
                            gpu_rem: Some(4),
                            ..solver::SolverOpts::default()
                        },
                    );
                    norm(&mut gst.survivors);
                    assert!(
                        gst.gpu_batches > 0 && gst.gpu_nodes > 0,
                        "expected Metal GPU execution on n={n} p={p} ord={ord_lvl}"
                    );
                    assert_eq!(
                        gst.empty, base.empty,
                        "gpu empty mismatch n={n} p={p} ord={ord_lvl} wg={wgain_mode}"
                    );
                    assert_eq!(
                        gst.level1_covers, base.level1_covers,
                        "gpu l1 mismatch n={n} p={p} ord={ord_lvl} wg={wgain_mode}"
                    );
                    assert_eq!(
                        gst.survivors, base.survivors,
                        "gpu survivors mismatch n={n} p={p} ord={ord_lvl} wg={wgain_mode}"
                    );
                }
            }
        }
        // Also verify n=11 p=199 [2,2] O4+LEAF parity at gpu_rem=7
        let cfg11 = SolveConfig {
            n: 11,
            p: 199,
            steps: vec![2, 2],
            use_ext: true,
            threads: 8,
            max_survivors: 50_000,
            timeout: None,
            split_depth: 2,
        };
        let mut base11 = solver::solve_prime_with_full_opts(
            &cfg11,
            solver::SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                ..solver::SolverOpts::default()
            },
        );
        for v in base11.survivors.iter_mut() {
            v.sort_unstable();
        }
        base11.survivors.sort();
        let mut gst11 = solver::solve_prime_with_full_opts(
            &cfg11,
            solver::SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                wgain_mode: Some(1),
                unit_prop: Some(true),
                branch_mode: Some(4),
                gpu_mode: Some(1),
                gpu_rem: Some(7),
                ..solver::SolverOpts::default()
            },
        );
        for v in gst11.survivors.iter_mut() {
            v.sort_unstable();
        }
        gst11.survivors.sort();
        assert!(gst11.gpu_batches > 0 && gst11.gpu_nodes > 0);
        assert_eq!(gst11.empty, base11.empty);
        assert_eq!(gst11.level1_covers, base11.level1_covers);
        assert_eq!(gst11.survivors, base11.survivors);
    }

    #[test]
    fn test_metal_gpu_hw_equivalence() {
        let probe_ct = CoverTables::new(7, 43);
        if let Err(err) = crate::metal_gpu::MetalDfsContext::new(&probe_ct) {
            if err.contains("MTLCreateSystemDefaultDevice")
                || err.contains("requires macOS (Metal) or --features cuda")
            {
                return;
            }
            panic!("Metal init failed unexpectedly: {err}");
        }
        let cases: &[(usize, u32, &[u32], usize)] = &[
            (7, 43, &[2, 2], 4),
            (8, 89, &[2], 4),
            (11, 199, &[2, 2], 5),
            (11, 331, &[2], 5),
        ];
        for &(n, p, steps, grem) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            let mut base = solver::solve_prime_with_full_opts(
                &cfg,
                solver::SolverOpts {
                    orderly_lvl: Some(4),
                    orderly_leaf: Some(true),
                    ..solver::SolverOpts::default()
                },
            );
            for v in base.survivors.iter_mut() {
                v.sort_unstable();
            }
            base.survivors.sort();

            for &(hw, wg, steal) in &[(1usize, 0usize, 1usize), (2usize, 1usize, 0usize), (2usize, 1usize, 1usize)] {
                let mut gst = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(4),
                        orderly_leaf: Some(true),
                        hw_mode: Some(hw),
                        wgain_mode: Some(wg),
                        unit_prop: Some(true),
                        branch_mode: Some(4),
                        gpu_mode: Some(1),
                        gpu_rem: Some(grem),
                        gpu_cpu_steal: Some(steal),
                        ..solver::SolverOpts::default()
                    },
                );
                for v in gst.survivors.iter_mut() {
                    v.sort_unstable();
                }
                gst.survivors.sort();
                assert_eq!(gst.empty, base.empty, "hw gpu empty mismatch n={n} p={p} hw={hw} wg={wg} steal={steal}");
                assert_eq!(gst.level1_covers, base.level1_covers, "hw gpu l1 mismatch n={n} p={p} hw={hw} wg={wg} steal={steal}");
                assert_eq!(gst.survivors, base.survivors, "hw gpu surv mismatch n={n} p={p} hw={hw} wg={wg} steal={steal}");
            }
        }
    }

    #[test]
    fn test_metal_gpu_overflow_no_drop() {
        let ct = CoverTables::new(7, 43);
        let gctx = match crate::metal_gpu::MetalDfsContext::new(&ct) {
            Ok(g) => g,
            Err(err)
                if err.contains("MTLCreateSystemDefaultDevice")
                    || err.contains("requires macOS (Metal) or --features cuda") =>
            {
                return;
            }
            Err(err) => panic!("Metal init failed: {err}"),
        };
        let mut items = Vec::new();
        for &v1 in &ct.coverers[0] {
            let v1u = v1 as usize;
            let cov = ct.masks[1].or(&ct.masks[v1u], ct.nw);
            let mut acc = [0u32; crate::math::MAX_N];
            acc[0] = 1;
            acc[1] = v1u as u32;
            items.push(crate::metal_gpu::GpuWorkItem::from_state(
                ct.n - 2,
                &cov,
                &crate::bitset::BitSet::ZERO,
                &acc,
                2,
            ));
        }
        let cfg = crate::metal_gpu::GpuLaunchConfig {
            unit_prop: true,
            use_wgain: 0,
            use_branch4: true,
            use_hw: 1,
            step_budget: 256,
            wgain_rounds: 1,
            wgain_min_rem: 3,
            gpu_flags: 7,
        };
        let drain_all = |max_l: u32, max_o: u32| -> Vec<[u16; 24]> {
            let mut pending = items.clone();
            let mut all_leaves = Vec::new();
            while !pending.is_empty() {
                let mut next_ov = Vec::new();
                for ch in pending.chunks(8) {
                    let out = gctx
                        .run_batch_with_limits(ch, cfg, max_l, max_o)
                        .expect("gpu drain batch");
                    all_leaves.extend(out.leaves);
                    next_ov.extend(out.overflow);
                }
                pending = next_ov;
            }
            all_leaves
                .into_iter()
                .map(|l| {
                    let mut a = l.acc;
                    a[..ct.n].sort_unstable();
                    a
                })
                .collect()
        };
        let mut norm_big = drain_all(262_144, 65_536);
        let mut norm_tiny = drain_all(64, 128);
        assert!(!norm_big.is_empty());
        norm_big.sort();
        norm_tiny.sort();
        assert_eq!(norm_big.len(), norm_tiny.len(), "overflow recovery dropped or duplicated leaves");
        assert_eq!(norm_big, norm_tiny);
    }

    #[test]
    fn test_metal_gpu_wgain_subgrad_equivalence() {
        use std::collections::HashSet;
        let probe_ct = CoverTables::new(7, 43);
        if let Err(err) = crate::metal_gpu::MetalDfsContext::new(&probe_ct) {
            if err.contains("MTLCreateSystemDefaultDevice")
                || err.contains("requires macOS (Metal) or --features cuda")
            {
                return;
            }
            panic!("Metal init failed unexpectedly: {err}");
        }
        let cases: &[(usize, u32, &[u32], usize, u32)] = &[
            (6, 47, &[2, 2], 4, 4),
            (7, 43, &[2, 2], 4, 4),
            (8, 89, &[2], 4, 4),
            (11, 199, &[2, 2], 5, 4),
            (12, 251, &[2, 2, 2], 6, 4),
            (13, 139, &[2, 2, 2, 2, 7], 6, 4),
        ];
        for &(n, p, steps, grem, ord_lvl) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 8,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            let q_fin = steps.iter().product::<u32>() * p;
            let base = solver::solve_prime_with_full_opts(
                &cfg,
                solver::SolverOpts {
                    orderly_lvl: Some(0),
                    orderly_leaf: Some(false),
                    wgain_mode: Some(0),
                    gpu_mode: Some(0),
                    ..solver::SolverOpts::default()
                },
            );
            let base_orbits: HashSet<Vec<u32>> = base
                .survivors
                .iter()
                .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                .collect();

            for &(wg_gpu, rounds, wg_min_rem, steal) in &[
                (1usize, 1usize, 3usize, 0usize),
                (2usize, 2usize, 3usize, 0usize),
                (3usize, 4usize, 3usize, 0usize),
                (4usize, 4usize, 3usize, 0usize),
                (4usize, 6usize, 2usize, 1usize),
            ] {
                let gst = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(ord_lvl),
                        orderly_leaf: Some(true),
                        wshift: Some(false),
                        wgain_mode: Some(4),
                        wgain_rounds: Some(4),
                        hw_mode: Some(2),
                        branch_mode: Some(6),
                        unit_prop: Some(true),
                        gpu_mode: Some(1),
                        gpu_rem: Some(grem),
                        gpu_cpu_steal: Some(steal),
                        gpu_wgain: Some(wg_gpu),
                        gpu_wgain_rounds: Some(rounds),
                        gpu_wgain_min_rem: Some(wg_min_rem),
                        gpu_flags: Some(7),
                        ..solver::SolverOpts::default()
                    },
                );
                assert!(
                    gst.gpu_batches > 0 && gst.gpu_nodes > 0,
                    "expected GPU activity n={n} p={p}"
                );
                assert_eq!(
                    gst.empty, base.empty,
                    "gpu subgrad empty mismatch n={n} p={p} wg={wg_gpu} rounds={rounds} min_rem={wg_min_rem} steal={steal}"
                );
                let g_orbits: HashSet<Vec<u32>> = gst
                    .survivors
                    .iter()
                    .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                    .collect();
                assert_eq!(
                    g_orbits, base_orbits,
                    "gpu subgrad orbits mismatch n={n} p={p} wg={wg_gpu} rounds={rounds}"
                );
            }
        }
    }

    #[test]
    fn test_irredundance_orbit_equivalence() {
        use std::collections::HashSet;
        let cases: &[(usize, u32, &[u32])] = &[
            (6, 13, &[2]),
            (6, 19, &[2, 2]),
            (6, 23, &[2, 2]),
            (7, 19, &[2]),
            (7, 29, &[2, 2]),
            (8, 23, &[2]),
            (8, 31, &[2, 2]),
            (10, 43, &[2]),
            (12, 167, &[2, 2]),
            (12, 199, &[2, 2]),
            (13, 139, &[2, 2, 2, 2, 7]),
        ];
        for &(n, p, steps) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 8,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            let q_fin = steps.iter().product::<u32>() * p;
            let base = solver::solve_prime_with_full_opts(
                &cfg,
                solver::SolverOpts {
                    orderly_lvl: Some(0),
                    orderly_leaf: Some(false),
                    wgain_mode: Some(0),
                    irred: Some(false),
                    gpu_mode: Some(0),
                    ..solver::SolverOpts::default()
                },
            );
            let base_orbits: HashSet<Vec<u32>> = base
                .survivors
                .iter()
                .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                .collect();

            for &(ord_lvl, ord_leaf, wg, hw, br) in &[
                (0u32, false, 0usize, 0usize, 0usize),
                (4u32, true, 4usize, 2usize, 6usize),
            ] {
                let ist = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(ord_lvl),
                        orderly_leaf: Some(ord_leaf),
                        wshift: Some(false),
                        wgain_mode: Some(wg),
                        wgain_rounds: Some(4),
                        hw_mode: Some(hw),
                        branch_mode: Some(br),
                        unit_prop: Some(true),
                        irred: Some(true),
                        gpu_mode: Some(0),
                        ..solver::SolverOpts::default()
                    },
                );
                assert_eq!(
                    ist.empty, base.empty,
                    "irred empty mismatch n={n} p={p} ord={ord_lvl} wg={wg}"
                );
                let i_orbits: HashSet<Vec<u32>> = ist
                    .survivors
                    .iter()
                    .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                    .collect();
                assert_eq!(
                    i_orbits, base_orbits,
                    "irred orbits mismatch n={n} p={p} ord={ord_lvl} wg={wg}"
                );
            }
        }
    }

    #[test]
    fn test_translate_nogood_orbit_equivalence() {
        use std::collections::HashSet;
        let cases: &[(usize, u32, &[u32])] = &[
            (6, 23, &[2, 2]),
            (7, 29, &[2, 2]),
            (8, 31, &[2, 2]),
            (10, 43, &[2]),
            (12, 167, &[2, 2]),
            (12, 199, &[2, 2]),
            (13, 139, &[2, 2, 2, 2, 7]),
        ];
        for &(n, p, steps) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 8,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            let q_fin = steps.iter().product::<u32>() * p;
            let base = solver::solve_prime_with_full_opts(
                &cfg,
                solver::SolverOpts {
                    orderly_lvl: Some(0),
                    orderly_leaf: Some(false),
                    wgain_mode: Some(0),
                    nogood: Some(false),
                    gpu_mode: Some(0),
                    ..solver::SolverOpts::default()
                },
            );
            let base_orbits: HashSet<Vec<u32>> = base
                .survivors
                .iter()
                .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                .collect();

            for &(ord_lvl, ord_leaf, wg, hw, br) in &[
                (0u32, false, 0usize, 0usize, 0usize),
                (3u32, true, 4usize, 2usize, 6usize),
                (4u32, true, 4usize, 2usize, 6usize),
            ] {
                let nst = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(ord_lvl),
                        orderly_leaf: Some(ord_leaf),
                        wshift: Some(false),
                        wgain_mode: Some(wg),
                        wgain_rounds: Some(4),
                        hw_mode: Some(hw),
                        branch_mode: Some(br),
                        unit_prop: Some(true),
                        nogood: Some(true),
                        nogood_max_depth: Some(4),
                        gpu_mode: Some(0),
                        ..solver::SolverOpts::default()
                    },
                );
                assert_eq!(
                    nst.empty, base.empty,
                    "nogood empty mismatch n={n} p={p} ord={ord_lvl} wg={wg}"
                );
                let n_orbits: HashSet<Vec<u32>> = nst
                    .survivors
                    .iter()
                    .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                    .collect();
                assert_eq!(
                    n_orbits, base_orbits,
                    "nogood orbits mismatch n={n} p={p} ord={ord_lvl} wg={wg}"
                );
            }
        }
    }

    #[test]
    fn test_p_gt_1025_bitset_and_metal() {
        let ct = CoverTables::new(10, 1031);
        assert_eq!(ct.half, 515);
        assert_eq!(ct.nw, 9);
        assert_eq!(ct.cov_nw, 9);
        assert!(ct.full.test(514));
        assert!(!ct.full.test(515));
        let s = crate::bitset::SmallBitSet::<9>::from_bitset(&ct.masks[515]);
        assert!(s.count_ones() > 0);
        if let Ok(gctx) = crate::metal_gpu::MetalDfsContext::new(&ct) {
            assert_eq!(gctx.nw32, 17);
            assert_eq!(gctx.cov_nw32, 17);
        }
    }

    #[test]
    fn test_dualinh_dibranch_and_hybrid_gpu_equivalence() {
        use std::collections::HashSet;
        let probe_ct = CoverTables::new(7, 43);
        let has_metal = crate::metal_gpu::MetalDfsContext::new(&probe_ct).is_ok();
        let cases: &[(usize, u32, &[u32], usize, usize)] = &[
            (6, 47, &[2, 2], 5, 4),
            (7, 43, &[2, 2], 5, 4),
            (8, 89, &[2], 6, 4),
            (11, 199, &[2, 2], 8, 5),
            (12, 251, &[2, 2, 2], 8, 6),
            (13, 139, &[2, 2, 2, 2, 7], 8, 6),
        ];
        for &(n, p, steps, di_rem, grem) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            let q_fin = steps.iter().product::<u32>() * p;
            let base = solver::solve_prime_with_full_opts(
                &cfg,
                solver::SolverOpts {
                    orderly_lvl: Some(0),
                    orderly_leaf: Some(false),
                    wgain_mode: Some(0),
                    gpu_mode: Some(0),
                    ..solver::SolverOpts::default()
                },
            );
            let base_orbits: HashSet<Vec<u32>> = base
                .survivors
                .iter()
                .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                .collect();

            // 1. CPU O4 + DUALINH + DIBRANCH=1
            let di_st = solver::solve_prime_with_full_opts(
                &cfg,
                solver::SolverOpts {
                    orderly_lvl: Some(4),
                    orderly_leaf: Some(true),
                    wshift: Some(false),
                    dualinh: Some(di_rem),
                    dibranch: Some(true),
                    gpu_mode: Some(0),
                    ..solver::SolverOpts::default()
                },
            );
            assert_eq!(di_st.empty, base.empty, "dibranch empty mismatch n={n} p={p}");
            let di_orbits: HashSet<Vec<u32>> = di_st
                .survivors
                .iter()
                .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                .collect();
            assert_eq!(di_orbits, base_orbits, "dibranch orbits mismatch n={n} p={p}");

            // 2. Hybrid CPU O4 + DUALINH + PREPRUNE + STEAL + Metal GPU12 (decoupled HW/B4/UP)
            if has_metal {
                for &dibr in &[false, true] {
                    let hst = solver::solve_prime_with_full_opts(
                        &cfg,
                        solver::SolverOpts {
                            orderly_lvl: Some(4),
                            orderly_leaf: Some(true),
                            wshift: Some(false),
                            dualinh: Some(di_rem),
                            dibranch: Some(dibr),
                            gpu_mode: Some(1),
                            gpu_rem: Some(grem),
                            gpu_preprune: Some(true),
                            gpu_cpu_steal: Some(1),
                            gpu_wgain: Some(4),
                            gpu_wgain_rounds: Some(8),
                            gpu_wgain_min_rem: Some(3),
                            gpu_flags: Some(7 | 32 | 64 | 128 | 256),
                            ..solver::SolverOpts::default()
                        },
                    );
                    assert_eq!(
                        hst.empty, base.empty,
                        "hybrid DI+GPU empty mismatch n={n} p={p} dibr={dibr}"
                    );
                    let h_orbits: HashSet<Vec<u32>> = hst
                        .survivors
                        .iter()
                        .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                        .collect();
                    assert_eq!(
                        h_orbits, base_orbits,
                        "hybrid DI+GPU orbits mismatch n={n} p={p} dibr={dibr}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_metal_gpu_o4_and_stagnation_equivalence() {
        use std::collections::HashSet;
        let probe_ct = CoverTables::new(7, 43);
        if let Err(err) = crate::metal_gpu::MetalDfsContext::new(&probe_ct) {
            if err.contains("MTLCreateSystemDefaultDevice")
                || err.contains("requires macOS (Metal) or --features cuda")
            {
                return;
            }
            panic!("Metal init failed unexpectedly: {err}");
        }
        let cases: &[(usize, u32, &[u32], usize)] = &[
            (6, 47, &[2, 2], 4),
            (7, 43, &[2, 2], 4),
            (8, 89, &[2], 4),
            (11, 199, &[2, 2], 5),
            (12, 251, &[2, 2, 2], 6),
            (13, 139, &[2, 2, 2, 2, 7], 6),
        ];
        for &(n, p, steps, grem) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            let q_fin = steps.iter().product::<u32>() * p;
            let base = solver::solve_prime_with_full_opts(
                &cfg,
                solver::SolverOpts {
                    orderly_lvl: Some(0),
                    orderly_leaf: Some(false),
                    wgain_mode: Some(0),
                    gpu_mode: Some(0),
                    ..solver::SolverOpts::default()
                },
            );
            let base_orbits: HashSet<Vec<u32>> = base
                .survivors
                .iter()
                .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                .collect();

            for &flags in &[7u32 | 32 | 64 | 128 | 256, 7u32 | 32 | 64 | 128 | 512] {
                let gst = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(4),
                        orderly_leaf: Some(true),
                        wshift: Some(false),
                        wgain_mode: Some(4),
                        wgain_rounds: Some(4),
                        hw_mode: Some(2),
                        branch_mode: Some(6),
                        unit_prop: Some(true),
                        gpu_mode: Some(1),
                        gpu_rem: Some(grem),
                        gpu_cpu_steal: Some(0),
                        gpu_wgain: Some(4),
                        gpu_wgain_rounds: Some(12),
                        gpu_wgain_min_rem: Some(3),
                        gpu_flags: Some(flags),
                        ..solver::SolverOpts::default()
                    },
                );
                assert!(gst.gpu_nodes > 0, "expected GPU nodes n={n} p={p} flags={flags}");
                assert_eq!(gst.empty, base.empty, "o4/stag empty mismatch n={n} p={p} flags={flags}");
                let g_orbits: HashSet<Vec<u32>> = gst
                    .survivors
                    .iter()
                    .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                    .collect();
                assert_eq!(g_orbits, base_orbits, "o4/stag orbits mismatch n={n} p={p} flags={flags}");
            }
        }
    }

    #[test]
    fn test_cpu_pattab_warm_ovlcore_equivalence() {
        use std::collections::HashSet;
        let cases: &[(usize, u32, &[u32])] = &[
            (6, 47, &[2, 2]),
            (7, 43, &[2, 2]),
            (8, 89, &[2]),
            (11, 199, &[2, 2]),
            (12, 251, &[2, 2, 2]),
            (13, 139, &[2, 2, 2, 2, 7]),
        ];
        for &(n, p, steps) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            let q_fin = steps.iter().product::<u32>() * p;
            let base = solver::solve_prime_with_full_opts(
                &cfg,
                solver::SolverOpts {
                    orderly_lvl: Some(0),
                    orderly_leaf: Some(false),
                    wgain_mode: Some(0),
                    gpu_mode: Some(0),
                    ..solver::SolverOpts::default()
                },
            );
            let base_orbits: HashSet<Vec<u32>> = base
                .survivors
                .iter()
                .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                .collect();

            for &(rounds, warm, warm_persist, pattab, preprune, hw, min_rem, fast_exit, ovl, label) in &[
                (12usize, true, false, 1usize, false, 2usize, 3usize, 0usize, false, "pattab1+warm"),
                (12usize, true, false, 1usize, true, 3usize, 3usize, 0usize, false, "pattab1+warm+preprune+hw3"),
                (12usize, true, false, 2usize, true, 3usize, 2usize, 0usize, false, "pattab2+warm+preprune+r2"),
                (16usize, true, true, 2usize, true, 3usize, 2usize, 0usize, false, "pattab2+persist+preprune+r2+16"),
                (16usize, true, false, 3usize, true, 3usize, 2usize, 0usize, false, "pattab3+warm+preprune+r2+16"),
                (16usize, true, true, 4usize, true, 3usize, 2usize, 0usize, false, "pattab4+persist+preprune+r2+16"),
                (16usize, true, true, 3usize, true, 3usize, 2usize, 0usize, false, "pattab3+persist+preprune+r2+16"),
                (12usize, true, true, 2usize, true, 3usize, 2usize, 0usize, true, "pattab2+persist+ovlcore"),
                (12usize, true, false, 2usize, true, 3usize, 2usize, 2usize, false, "pattab2+warm+preprune+r2+fe2"),
                (12usize, true, false, 1usize, false, 2usize, 3usize, 0usize, true, "pattab1+warm+ovlcore"),
                (4usize, false, false, 0usize, false, 2usize, 3usize, 0usize, true, "u64+ovlcore"),
            ] {
                let st = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(4),
                        orderly_leaf: Some(true),
                        wshift: Some(false),
                        wgain_mode: Some(4),
                        wgain_rounds: Some(rounds),
                        wgain_warm: Some(warm),
                        wgain_warm_persist: Some(warm_persist),
                        wgain_pattab: Some(pattab),
                        wgain_preprune: Some(preprune),
                        wgain_fast_exit: Some(fast_exit),
                        wgain_min_rem: Some(min_rem),
                        ovlcore: Some(ovl),
                        hw_mode: Some(hw),
                        branch_mode: Some(6),
                        unit_prop: Some(true),
                        gpu_mode: Some(0),
                        ..solver::SolverOpts::default()
                    },
                );
                assert_eq!(st.empty, base.empty, "{label} empty mismatch n={n} p={p}");
                let orbits: HashSet<Vec<u32>> = st
                    .survivors
                    .iter()
                    .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                    .collect();
                assert_eq!(orbits, base_orbits, "{label} orbits mismatch n={n} p={p}");
            }
        }
    }

    #[test]
    fn test_metal_gpu_warm_and_ovlcore_equivalence() {
        use std::collections::HashSet;
        let probe_ct = CoverTables::new(7, 43);
        if let Err(err) = crate::metal_gpu::MetalDfsContext::new(&probe_ct) {
            if err.contains("MTLCreateSystemDefaultDevice")
                || err.contains("requires macOS (Metal) or --features cuda")
            {
                return;
            }
            panic!("Metal init failed unexpectedly: {err}");
        }
        let cases: &[(usize, u32, &[u32], usize)] = &[
            (6, 47, &[2, 2], 4),
            (7, 43, &[2, 2], 4),
            (8, 89, &[2], 4),
            (11, 199, &[2, 2], 5),
            (12, 251, &[2, 2, 2], 6),
            (13, 139, &[2, 2, 2, 2, 7], 6),
        ];
        for &(n, p, steps, grem) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            let q_fin = steps.iter().product::<u32>() * p;
            let base = solver::solve_prime_with_full_opts(
                &cfg,
                solver::SolverOpts {
                    orderly_lvl: Some(0),
                    orderly_leaf: Some(false),
                    wgain_mode: Some(0),
                    gpu_mode: Some(0),
                    ..solver::SolverOpts::default()
                },
            );
            let base_orbits: HashSet<Vec<u32>> = base
                .survivors
                .iter()
                .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                .collect();

            for &(flags, min_rem) in &[
                (615u32 | 1024, 3u32),
                (615u32 | 2048, 3u32),
                (615u32 | 1024 | 2048, 3u32),
                (1639u32 | 4096, 3u32),
                (1639u32 | 4096 | 8192, 2u32),
                (5735u32 | 16384, 2u32),
                (5735u32 | 32768, 2u32),
            ] {
                let gst = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(4),
                        orderly_leaf: Some(true),
                        wshift: Some(false),
                        wgain_mode: Some(4),
                        wgain_rounds: Some(12),
                        wgain_warm: Some(true),
                        wgain_pattab: Some(1),
                        wgain_preprune: Some(true),
                        wgain_min_rem: Some(min_rem as usize),
                        ovlcore: Some(true),
                        hw_mode: Some(2),
                        branch_mode: Some(6),
                        unit_prop: Some(true),
                        gpu_mode: Some(1),
                        gpu_rem: Some(grem),
                        gpu_cpu_steal: Some(0),
                        gpu_wgain: Some(4),
                        gpu_wgain_rounds: Some(12),
                        gpu_wgain_min_rem: Some(min_rem as usize),
                        gpu_flags: Some(flags),
                        ..solver::SolverOpts::default()
                    },
                );
                assert!(gst.gpu_nodes > 0, "expected GPU nodes n={n} p={p} flags={flags}");
                assert_eq!(gst.empty, base.empty, "warm/ovl empty mismatch n={n} p={p} flags={flags} r={min_rem}");
                let g_orbits: HashSet<Vec<u32>> = gst
                    .survivors
                    .iter()
                    .map(|v| solver::canonical_orbit_key_pub(v, q_fin))
                    .collect();
                assert_eq!(g_orbits, base_orbits, "warm/ovl orbits mismatch n={n} p={p} flags={flags} r={min_rem}");
            }
        }
    }

    #[test]
    fn test_l1_hash_cross_backend_and_sharding_invariance() {
        for &(n, p, steps) in &[
            (7usize, 47u32, &[2u32, 2, 2][..]),
            (11usize, 79u32, &[2u32, 2, 3][..]),
        ] {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 4,
                max_survivors: 64,
                timeout: None,
                split_depth: 2,
            };
            // Minimal scalar reference CPU (all advanced pruning & GPU disabled)
            let ref_st = solver::solve_prime_with_full_opts(
                &cfg,
                solver::SolverOpts {
                    orderly_lvl: Some(4),
                    orderly_leaf: Some(true),
                    wgain_mode: Some(0),
                    hw_mode: Some(0),
                    clique_mode: Some(0),
                    branch_mode: Some(0),
                    irred: Some(false),
                    nogood: Some(false),
                    gpu_mode: Some(0),
                    ..solver::SolverOpts::default()
                },
            );
            assert!(ref_st.empty, "expected EMPTY n={n} p={p}");
            assert!(ref_st.level1_covers > 0, "expected >0 l1_covers n={n} p={p}");
            assert_ne!(ref_st.l1_hash, 0, "expected non-zero l1_hash n={n} p={p}");

            // Full optimized CPU
            let opt_st = solver::solve_prime_with_full_opts(
                &cfg,
                solver::SolverOpts {
                    orderly_lvl: Some(4),
                    orderly_leaf: Some(true),
                    wgain_mode: Some(4),
                    hw_mode: Some(2),
                    clique_mode: Some(2),
                    branch_mode: Some(4),
                    gpu_mode: Some(0),
                    ..solver::SolverOpts::default()
                },
            );
            assert_eq!(opt_st.level1_covers, ref_st.level1_covers, "opt CPU l1_covers mismatch n={n} p={p}");
            assert_eq!(opt_st.l1_hash, ref_st.l1_hash, "opt CPU l1_hash mismatch n={n} p={p}");

            // Sharded run (4 shards, sum l1_hash mod 2^128)
            let mut sh_l1 = 0u64;
            let mut sh_hash = 0u128;
            for shard_idx in 0..4usize {
                let sst = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(4),
                        orderly_leaf: Some(true),
                        wgain_mode: Some(4),
                        hw_mode: Some(2),
                        clique_mode: Some(2),
                        branch_mode: Some(4),
                        gpu_mode: Some(0),
                        shard: Some((shard_idx, 4)),
                        ..solver::SolverOpts::default()
                    },
                );
                assert!(sst.empty);
                sh_l1 += sst.level1_covers;
                sh_hash = sh_hash.wrapping_add(sst.l1_hash);
            }
            assert_eq!(sh_l1, ref_st.level1_covers, "sharded l1_covers mismatch n={n} p={p}");
            assert_eq!(sh_hash, ref_st.l1_hash, "sharded l1_hash mismatch n={n} p={p}");

            // Metal GPU run (when available on macOS)
            #[cfg(all(target_os = "macos", not(feature = "cuda")))]
            {
                let gst = solver::solve_prime_with_full_opts(
                    &cfg,
                    solver::SolverOpts {
                        orderly_lvl: Some(4),
                        orderly_leaf: Some(true),
                        wgain_mode: Some(4),
                        hw_mode: Some(2),
                        clique_mode: Some(2),
                        branch_mode: Some(4),
                        gpu_mode: Some(1),
                        gpu_rem: Some(5),
                        ..solver::SolverOpts::default()
                    },
                );
                assert_eq!(gst.level1_covers, ref_st.level1_covers, "GPU l1_covers mismatch n={n} p={p}");
                assert_eq!(gst.l1_hash, ref_st.l1_hash, "GPU l1_hash mismatch n={n} p={p}");
            }
        }
    }
}
