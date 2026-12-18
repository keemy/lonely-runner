use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

#[derive(Clone, Debug)]
struct DConfig {
    name: &'static str,
    pp_csv: &'static str, // "" for D_0
    d_val: u64,
    facs: Vec<(u64, u32)>,
}

fn pdd_exp_nat(vp: u32, k: usize) -> u32 {
    let mut best = u32::MAX;
    let ku = k as u32;
    for a in 0..=vp {
        let v = (ku * a).max(vp) - (ku - 1) * a;
        if v < best {
            best = v;
        }
    }
    best
}

fn pdd_loss_log(facs: &[(u64, u32)], k: usize) -> f64 {
    let mut loss = 0.0_f64;
    for &(p, vp) in facs {
        let keep = pdd_exp_nat(vp, k);
        if vp > keep {
            loss += ((vp - keep) as f64) * (p as f64).ln();
        }
    }
    loss
}

fn d_config(name: &'static str, pp_csv: &'static str) -> DConfig {
    let mut facs: Vec<(u64, u32)> = vec![
        (2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1),
    ];
    for tok in pp_csv.split(',') {
        let tok = tok.trim();
        if tok.is_empty() {
            continue;
        }
        let pp: u64 = tok.parse().unwrap();
        let (p, exp) = match pp {
            512 => (2, 9),
            243 => (3, 5),
            729 => (3, 6),
            625 => (5, 4),
            343 => (7, 3),
            361 => (19, 2),
            529 => (23, 2),
            841 => (29, 2),
            _ => panic!("unknown pp {}", pp),
        };
        if let Some(e) = facs.iter_mut().find(|(fp, _)| *fp == p) {
            e.1 = e.1.max(exp);
        } else {
            facs.push((p, exp));
        }
    }
    facs.sort_by_key(|&(p, _)| p);
    let mut d_val: u64 = 1;
    for &(p, exp) in &facs {
        d_val = d_val.checked_mul(p.pow(exp)).expect("u64 overflow");
    }
    DConfig {
        name,
        pp_csv,
        d_val,
        facs,
    }
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn primes_up_to(limit: usize) -> Vec<u64> {
    let mut sieve = vec![true; limit + 1];
    sieve[0] = false;
    sieve[1] = false;
    let mut i = 2;
    while i * i <= limit {
        if sieve[i] {
            let mut j = i * i;
            while j <= limit {
                sieve[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    (2..=limit).filter(|&x| sieve[x]).map(|x| x as u64).collect()
}

fn prime_cert_stats(d_val: u64, b_target: f64, p_min: u64) -> (usize, u64) {
    let ps = primes_up_to(2500);
    let log_d = (d_val as f64).ln();
    let mut log_p = 0.0_f64;
    let mut count = 0usize;
    let mut last_p = 0u64;
    for p in ps {
        if p < p_min || gcd_u64(p, d_val) != 1 {
            continue;
        }
        count += 1;
        last_p = p;
        log_p += (p as f64).ln();
        if log_d + log_p > b_target + 1e-4 {
            return (count, last_p);
        }
    }
    (count, last_p)
}

#[derive(Clone, Debug)]
enum RoundSpec {
    Fixed {
        label: &'static str,
        b_prior: &'static str,
        b_round: &'static str,
        is_boost: u8,
        is_fine: u8,
        is_final: u8,
        reg_idx: usize,
    },
    FinalAtTarget {
        label: &'static str,
        delta_units: i64, // in units of 1/step_denom
        reg_idx: usize,
    },
}

impl RoundSpec {
    fn label(&self) -> &'static str {
        match self {
            RoundSpec::Fixed { label, .. } => label,
            RoundSpec::FinalAtTarget { label, .. } => label,
        }
    }

    fn format_arg(&self, b_units: i64, step_denom: i64) -> String {
        match self {
            RoundSpec::Fixed {
                b_prior,
                b_round,
                is_boost,
                is_fine,
                is_final,
                reg_idx,
                ..
            } => format!(
                "{}:{}:{}:{}:{}:{}",
                b_prior, b_round, is_boost, is_fine, is_final, reg_idx
            ),
            RoundSpec::FinalAtTarget {
                delta_units,
                reg_idx,
                ..
            } => format!(
                "{}/{}:{}/{}:0:1:1:{}",
                b_units + delta_units,
                step_denom,
                b_units,
                step_denom,
                reg_idx
            ),
        }
    }
}

#[derive(Clone, Debug)]
struct Job {
    k: usize,
    preset: &'static str,
    d_cfg: DConfig,
    round: RoundSpec,
    step_denom: i64, // 4 = 0.25 nat, 2 = 0.50 nat
    lo_units: i64,
    hi_units: i64,
}

#[derive(Clone, Debug)]
struct JobResult {
    k: usize,
    preset: &'static str,
    d_name: &'static str,
    d_val: u64,
    pdd_l2: f64,
    pdd_l3: f64,
    pdd_l4: f64,
    round_label: &'static str,
    min_b: Option<f64>,
    probes: usize,
    elapsed_s: f64,
}

fn probe_once(
    bin: &str,
    out_dir: &PathBuf,
    k: usize,
    preset: &str,
    pp_csv: &str,
    b_units: i64,
    step_denom: i64,
    round: &RoundSpec,
) -> bool {
    let mut cmd = Command::new(bin);
    cmd.arg("--k")
        .arg(k.to_string())
        .arg("--cap-preset")
        .arg(preset)
        .arg("--b-target")
        .arg(format!("{}/{}", b_units, step_denom))
        .arg("--single-region")
        .arg(round.format_arg(b_units, step_denom))
        .arg("--out-dir")
        .arg(out_dir)
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    if !pp_csv.is_empty() {
        cmd.arg("--d-pp").arg(pp_csv);
    }
    match cmd.status() {
        Ok(st) => st.success(),
        Err(_) => false,
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let threads: usize = args.first().and_then(|s| s.parse().ok()).unwrap_or(14);
    let filter_k: Option<usize> = args.get(1).and_then(|s| s.parse().ok());

    let bin = "./tools/n2synth/target/release/lr-n2-synth";
    let base_out = PathBuf::from("ideas/n3_dopt/tmp_sweep");
    fs::create_dir_all(&base_out).unwrap();

    let d0_ref = d_config("D_0", "");
    let base_lnd = (d0_ref.d_val as f64).ln();

    let mut jobs: Vec<Job> = Vec::new();

    let mut push_suite = |k: usize,
                          preset: &'static str,
                          base_b: f64,
                          ds: &[DConfig],
                          rounds: &[(RoundSpec, i64, f64, f64)]| {
        for d in ds {
            let dlnd = ((d.d_val as f64).ln() - base_lnd).max(0.0);
            // Subtract ln(23) if 529 in D, since 529 only shifts pdd_loss by ln(23), not 2*ln(23)
            let pdd_max = pdd_loss_log(&d.facs, 18) - pdd_loss_log(&d0_ref.facs, 18);
            let shift = pdd_max.min(dlnd).max(0.0);
            for (r, denom, off_lo, off_hi) in rounds {
                let is_fin = matches!(r, RoundSpec::FinalAtTarget { .. });
                let s = if is_fin { shift * 0.35 } else { shift * 0.95 };
                let lo_f = base_b + off_lo + s;
                let hi_f = base_b + off_hi + s;
                let lo_u = (lo_f * (*denom as f64)).floor() as i64;
                let hi_u = (hi_f * (*denom as f64)).ceil() as i64;
                jobs.push(Job {
                    k,
                    preset,
                    d_cfg: d.clone(),
                    round: r.clone(),
                    step_denom: *denom,
                    lo_units: lo_u,
                    hi_units: hi_u.max(lo_u + 8),
                });
            }
        }
    };

    // k = 19 (K19_529), verified D_512 @ 532.90
    let k19_ds = vec![
        d_config("D_0", ""),
        d_config("D_512", "512"),
        d_config("D_512_243", "512,243"),
        d_config("D_512_625", "512,625"),
        d_config("D_512_243_625", "512,243,625"),
        d_config("D_512_529", "512,529"),
        d_config("D_512_361_529", "512,361,529"),
    ];
    let k19_rounds = vec![
        (
            RoundSpec::Fixed {
                label: "boost_655_618_c",
                b_prior: "655",
                b_round: "618",
                is_boost: 1,
                is_fine: 0,
                is_final: 0,
                reg_idx: 4,
            },
            4,
            -8.0,
            6.0,
        ),
        (
            RoundSpec::Fixed {
                label: "earlyN2_587.8_587.6",
                b_prior: "5878/10",
                b_round: "5876/10",
                is_boost: 0,
                is_fine: 1,
                is_final: 0,
                reg_idx: 12,
            },
            4,
            -6.0,
            6.0,
        ),
        (
            RoundSpec::FinalAtTarget {
                label: "final_target",
                delta_units: 1, // +0.5 nat
                reg_idx: 12,
            },
            2,
            -10.0,
            4.0,
        ),
    ];
    push_suite(19, "K19_529", 530.0, &k19_ds, &k19_rounds);

    // k = 20 (K20_611), verified D_0 @ 611.50
    let k20_ds = vec![
        d_config("D_0", ""),
        d_config("D_512", "512"),
        d_config("D_512_243", "512,243"),
        d_config("D_512_625", "512,625"),
        d_config("D_512_343", "512,343"),
        d_config("D_512_243_625", "512,243,625"),
        d_config("D_512_361_529", "512,361,529"),
    ];
    let k20_rounds = vec![
        (
            RoundSpec::Fixed {
                label: "boost_745_710_c",
                b_prior: "745",
                b_round: "710",
                is_boost: 1,
                is_fine: 0,
                is_final: 0,
                reg_idx: 4,
            },
            4,
            -3.0,
            4.0,
        ),
        (
            RoundSpec::Fixed {
                label: "boost_745_727.5_f",
                b_prior: "745",
                b_round: "1455/2",
                is_boost: 1,
                is_fine: 1,
                is_final: 0,
                reg_idx: 12,
            },
            4,
            -8.0,
            1.0,
        ),
        (
            RoundSpec::Fixed {
                label: "earlyN2_689.3_687.5",
                b_prior: "6893/10",
                b_round: "1375/2",
                is_boost: 0,
                is_fine: 1,
                is_final: 0,
                reg_idx: 12,
            },
            4,
            -8.0,
            0.0,
        ),
        (
            RoundSpec::FinalAtTarget {
                label: "final_target",
                delta_units: 1,
                reg_idx: 12,
            },
            2,
            -4.0,
            4.0,
        ),
    ];
    push_suite(20, "K20_611", 611.5, &k20_ds, &k20_rounds);

    // k = 21 (K21_702), verified D_0 @ 705.25
    let k21_ds = vec![
        d_config("D_0", ""),
        d_config("D_512", "512"),
        d_config("D_512_243", "512,243"),
        d_config("D_512_729", "512,729"),
        d_config("D_512_625", "512,625"),
        d_config("D_512_243_625", "512,243,625"),
        d_config("D_512_729_625", "512,729,625"),
        d_config("D_512_361_529", "512,361,529"),
    ];
    let k21_rounds = vec![
        (
            RoundSpec::Fixed {
                label: "boost_920_860_c",
                b_prior: "920",
                b_round: "860",
                is_boost: 1,
                is_fine: 0,
                is_final: 0,
                reg_idx: 4,
            },
            4,
            -3.0,
            4.0,
        ),
        (
            RoundSpec::Fixed {
                label: "boost_920_890_f",
                b_prior: "920",
                b_round: "890",
                is_boost: 1,
                is_fine: 1,
                is_final: 0,
                reg_idx: 12,
            },
            4,
            -8.0,
            1.0,
        ),
        (
            RoundSpec::Fixed {
                label: "earlyN2_780_778.1",
                b_prior: "780",
                b_round: "7781/10",
                is_boost: 0,
                is_fine: 1,
                is_final: 0,
                reg_idx: 12,
            },
            4,
            -8.0,
            0.0,
        ),
        (
            RoundSpec::FinalAtTarget {
                label: "final_target",
                delta_units: 1,
                reg_idx: 12,
            },
            2,
            -6.0,
            3.0,
        ),
    ];
    push_suite(21, "K21_702", 705.25, &k21_ds, &k21_rounds);

    if let Some(fk) = filter_k {
        jobs.retain(|j| j.k == fk);
    }

    let n_jobs = jobs.len();
    eprintln!("[sweep] launching {} jobs on {} threads...", n_jobs, threads);
    let t_start = Instant::now();
    let next_idx = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<JobResult>>> = Mutex::new(vec![None; n_jobs]);

    std::thread::scope(|s| {
        for tid in 0..threads {
            let jobs_ref = &jobs;
            let next_ref = &next_idx;
            let res_ref = &results;
            let out_dir = base_out.join(format!("w{}", tid));
            fs::create_dir_all(&out_dir).unwrap();
            s.spawn(move || {
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= jobs_ref.len() {
                        break;
                    }
                    let job = &jobs_ref[idx];
                    let tj = Instant::now();
                    let mut probes = 0usize;
                    let mut lo = job.lo_units;
                    let mut hi = job.hi_units;

                    // Expand hi if needed (up to 2 times)
                    let mut hi_ok = false;
                    for _ in 0..3 {
                        probes += 1;
                        if probe_once(
                            bin,
                            &out_dir,
                            job.k,
                            job.preset,
                            job.d_cfg.pp_csv,
                            hi,
                            job.step_denom,
                            &job.round,
                        ) {
                            hi_ok = true;
                            break;
                        }
                        lo = hi + 1;
                        hi += 8 * job.step_denom;
                    }

                    let min_b = if !hi_ok {
                        None
                    } else {
                        // Expand lo downward if lo passes (up to 2 times)
                        for _ in 0..2 {
                            probes += 1;
                            if probe_once(
                                bin,
                                &out_dir,
                                job.k,
                                job.preset,
                                job.d_cfg.pp_csv,
                                lo,
                                job.step_denom,
                                &job.round,
                            ) {
                                hi = lo;
                                lo -= 6 * job.step_denom;
                            } else {
                                lo += 1;
                                break;
                            }
                        }
                        while lo < hi {
                            let mid = lo + (hi - lo) / 2;
                            probes += 1;
                            if probe_once(
                                bin,
                                &out_dir,
                                job.k,
                                job.preset,
                                job.d_cfg.pp_csv,
                                mid,
                                job.step_denom,
                                &job.round,
                            ) {
                                hi = mid;
                            } else {
                                lo = mid + 1;
                            }
                        }
                        Some((hi as f64) / (job.step_denom as f64))
                    };

                    let dt = tj.elapsed().as_secs_f64();
                    let res = JobResult {
                        k: job.k,
                        preset: job.preset,
                        d_name: job.d_cfg.name,
                        d_val: job.d_cfg.d_val,
                        pdd_l2: pdd_loss_log(&job.d_cfg.facs, 2),
                        pdd_l3: pdd_loss_log(&job.d_cfg.facs, 3),
                        pdd_l4: pdd_loss_log(&job.d_cfg.facs, 4),
                        round_label: job.round.label(),
                        min_b,
                        probes,
                        elapsed_s: dt,
                    };
                    eprintln!(
                        "[{:2}/{}] k={} {:16} {:20} -> min_B={} (probes={}, {:.1}s)",
                        idx + 1,
                        jobs_ref.len(),
                        res.k,
                        res.d_name,
                        res.round_label,
                        match res.min_b {
                            Some(b) => format!("{:.2}", b),
                            None => "FAIL".to_string(),
                        },
                        res.probes,
                        res.elapsed_s
                    );
                    res_ref.lock().unwrap()[idx] = Some(res);
                }
            });
        }
    });

    let all: Vec<JobResult> = results
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|o| o.unwrap())
        .collect();

    println!("k,preset,d_name,d_val,ln_d,pdd_l2,pdd_l3,pdd_l4,round,min_b,net_b_minus_lnd,primes_count,max_prime");
    for r in &all {
        let ln_d = (r.d_val as f64).ln();
        match r.min_b {
            Some(b) => {
                let net = b - ln_d;
                let (cnt, maxp) = prime_cert_stats(r.d_val, b, 23);
                println!(
                    "{},{},{},{},{:.6},{:.4},{:.4},{:.4},{},{:.2},{:.6},{},{}",
                    r.k, r.preset, r.d_name, r.d_val, ln_d, r.pdd_l2, r.pdd_l3, r.pdd_l4,
                    r.round_label, b, net, cnt, maxp
                );
            }
            None => {
                println!(
                    "{},{},{},{},{:.6},{:.4},{:.4},{:.4},{},FAIL,FAIL,0,0",
                    r.k, r.preset, r.d_name, r.d_val, ln_d, r.pdd_l2, r.pdd_l3, r.pdd_l4,
                    r.round_label
                );
            }
        }
    }
    eprintln!("[sweep] DONE {} jobs in {:.1}s", n_jobs, t_start.elapsed().as_secs_f64());
}
