//! `lr-solver`: Multithreaded Rust solver & verified certificate generator for
//! the Lonely Runner Conjecture modular sieve (`k = 7..14`).

mod knuth;
mod bitset;
mod cert;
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
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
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
  lr-solver solve     <n> <p> <steps> [--no-ext] [--threads T] [--max-survivors M] [--timeout-ms MS]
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
  LR_ORDERLY=0|1|3|4 (search only; forces fix0 off; ignored by cert)
  LR_ORDERLY_LEAF=1            LR_SPLIT_DEPTH=D     LR_SHARD=i/N     LR_SHARD_INFO=1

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
    let mut threads = default_threads();
    let mut max_survivors = 1usize;
    let mut timeout: Option<Duration> = None;

    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--no-ext" => use_ext = false,
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("invalid --threads");
            }
            "--max-survivors" => {
                i += 1;
                max_survivors = args[i].parse().expect("invalid --max-survivors");
            }
            "--timeout-ms" => {
                i += 1;
                timeout = Some(Duration::from_millis(args[i].parse().expect("invalid --timeout-ms")));
            }
            other => panic!("unknown flag: {other}"),
        }
        i += 1;
    }

    let st = solve_prime(&SolveConfig {
        n,
        p,
        steps: steps.clone(),
        use_ext,
        threads,
        max_survivors,
        timeout,
        split_depth: 2,
    });

    let status = if st.empty {
        "EMPTY"
    } else if st.timed_out {
        "TIMEOUT"
    } else {
        "SURVIVOR"
    };
    println!(
        "{status} n={n} (k={}) p={p} steps=[{}] ell={} ell_fix={} mode={} time={:.2}ms \
         cover_nodes={} cap_prunes={} lift_prunes={} l1_covers={} lifts={} (fast={} full={} gcd={} few_ext={}) threads={threads}",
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
        st.lift_checks,
        st.fast_witness_hits,
        st.full_witness_hits,
        st.gcd_hits,
        st.few_except_hits,
    );
    if !st.survivors.is_empty() {
        let non_tight = st
            .survivors
            .iter()
            .filter(|v| !solver::is_tight_orbit_mod_p(v, p))
            .count();
        println!("  example survivor (mod {}): {:?}", st.ell * p, st.survivors[0]);
        println!(
            "  total survivors collected: {} (tight_only={}, non_tight={})",
            st.survivors.len(),
            non_tight == 0,
            non_tight
        );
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
    let status = if res.empty {
        "EMPTY"
    } else if res.timed_out {
        "TIMEOUT"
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
        .and_then(|x| x.parse::<u32>().ok())
        .unwrap_or(0)
        > 0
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
}
