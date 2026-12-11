//! lr-genum: Exact odd-ternary relation-lattice enumerator and Theorem K refuter.
//!
//! Adapted with MIT attribution from David H. Silver (`github.com/silverdavi/lonely-runner`,
//! Zenodo `10.5281/zenodo.24822932`).

mod enum_search;
mod lattice;
mod riesz;
mod sha256;
mod thmk;
mod thmk_deg2;
mod thmk_deg3;
mod thmk_mout;

use std::collections::BTreeMap;
use std::fs::File;
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use enum_search::{run_cell, AdmittedLattice, EnumConfig};
use sha256::sha256_hex;
use thmk::{
    encode_sos_cert_str, find_thmk_cert, find_thmk_mout_cert, Ratio, ThmKCert, ThmKMOutCert,
};

const ALGO_VERSION: &str = "lr-genum-v2.1.0";

struct CellJob {
    r: usize,
    a: usize,
    g_min: u64,
    run_thmk: bool,
    /// When `profile_cap_only` is true (e.g. `g_min > scCap`), we confirm 0 profiles
    /// survive above `max_fallback_cap` (using `scCap` from `RelationCaps.lean`).
    sc_cap_fallback: Option<u64>,
}

fn format_ratio_json(r: &Ratio) -> String {
    format!("[{}, {}]", r.num, r.den)
}

fn format_i8_mat_json(m: &[Vec<i8>]) -> String {
    let rows: Vec<String> = m
        .iter()
        .map(|row| {
            let cs: Vec<String> = row.iter().map(|x| x.to_string()).collect();
            format!("[{}]", cs.join(", "))
        })
        .collect();
    format!("[{}]", rows.join(", "))
}

fn format_i128_mat_json(m: &[Vec<i128>]) -> String {
    let rows: Vec<String> = m
        .iter()
        .map(|row| {
            let cs: Vec<String> = row.iter().map(|x| x.to_string()).collect();
            format!("[{}]", cs.join(", "))
        })
        .collect();
    format!("[{}]", rows.join(", "))
}

fn format_thmk_cert_json(cert: &ThmKCert, avg: &Ratio) -> String {
    let pivs: Vec<String> = cert.pivots.iter().map(|p| p.to_string()).collect();
    let ainv: Vec<String> = cert
        .a_inv
        .iter()
        .map(|row| {
            let cs: Vec<String> = row.iter().map(format_ratio_json).collect();
            format!("[{}]", cs.join(", "))
        })
        .collect();
    let wterms: Vec<String> = cert
        .w_terms
        .iter()
        .map(|(z, c)| {
            let zs: Vec<String> = z.iter().map(|x| x.to_string()).collect();
            format!("{{\"z\": [{}], \"c\": {}}}", zs.join(", "), format_ratio_json(c))
        })
        .collect();
    let betas: Vec<String> = cert.beta.iter().map(format_ratio_json).collect();
    let bcos: Vec<String> = cert.b_cos.iter().map(format_ratio_json).collect();
    format!(
        "{{\"pivots\": [{}], \"aInv\": [{}], \"xHi\": {}, \"yCut\": {}, \"beta\": [{}], \"bCos\": [{}], \"wTerms\": [{}], \"evalThmKAvg\": {}}}",
        pivs.join(", "),
        ainv.join(", "),
        format_ratio_json(&cert.x_hi),
        format_ratio_json(&cert.y_cut),
        betas.join(", "),
        bcos.join(", "),
        wterms.join(", "),
        format_ratio_json(avg)
    )
}

fn format_thmk_mout_cert_json(n: usize, a: usize, cert: &ThmKMOutCert, main_obj: &Ratio) -> String {
    format!(
        "{{\"mOut\": {}, \"xHi\": {}, \"yCut\": {}, \"tVal\": {}, \"fgTerms\": {}, \"sosFTerms\": {}, \"sosGTerms\": {}, \"mainObj\": {}, \"encoded\": \"{}\"}}",
        n - a,
        format_ratio_json(&cert.x_hi),
        format_ratio_json(&cert.y_cut),
        format_ratio_json(&cert.t_val),
        cert.fg_tern.len(),
        cert.sos_f.len(),
        cert.sos_g.len(),
        format_ratio_json(main_obj),
        encode_sos_cert_str(cert)
    )
}

/// `find_thmk_cert` proves Theorem K for `n = a` (`mOut = n - a = 0` outside runners).
/// Applying it when `a < n` (`mOut > 0`) is unsound because the `n - a` outside runners
/// are not accounted for by `checkThmKCert`. For `a < n`, `find_thmk_mout_cert` must be used.
pub fn thmk_n_eq_a_sound(n: usize, a: usize) -> bool {
    a == n
}

fn refute_orbits_parallel<'a>(
    n: usize,
    r: usize,
    a: usize,
    orbits: &[(&'a AdmittedLattice, usize)],
    threads: usize,
) -> Vec<Result<(String, Ratio), String>> {
    let use_n_eq_a = thmk_n_eq_a_sound(n, a);
    let len = orbits.len();
    if len == 0 {
        return Vec::new();
    }
    let n_workers = threads.max(1).min(len);
    let next_idx = AtomicUsize::new(0);
    let mut results: Vec<Option<Result<(String, Ratio), String>>> = vec![None; len];
    let res_ptr = results.as_mut_ptr() as usize;

    std::thread::scope(|s| {
        for _ in 0..n_workers {
            let next_ref = &next_idx;
            s.spawn(move || loop {
                let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                if idx >= len {
                    break;
                }
                let rep = orbits[idx].0;
                let out = if use_n_eq_a {
                    match find_thmk_cert(&rep.sample_basis, &rep.sat.ker_basis, a) {
                        Ok((cert, avg)) => Ok((
                            format!(
                                "\"thmk_cert_n_eq_a\": {}",
                                format_thmk_cert_json(&cert, &avg)
                            ),
                            avg,
                        )),
                        Err(e) => Err(e),
                    }
                } else if n >= 11 {
                    match thmk_deg3::find_thmk_deep_putinar_cert(n, r, a, &rep.sat.ker_basis)
                        .map(|(_, std_cert, obj)| (std_cert, obj))
                    {
                        Ok((cert, main_obj)) => Ok((
                            format!(
                                "\"thmk_cert_mout\": {}",
                                format_thmk_mout_cert_json(n, a, &cert, &main_obj)
                            ),
                            main_obj,
                        )),
                        Err(e) => Err(e),
                    }
                } else {
                    match find_thmk_mout_cert(n, r, a, &rep.sat.ker_basis) {
                        Ok((cert, main_obj)) => Ok((
                            format!(
                                "\"thmk_cert_mout\": {}",
                                format_thmk_mout_cert_json(n, a, &cert, &main_obj)
                            ),
                            main_obj,
                        )),
                        Err(e) => Err(e),
                    }
                };
                unsafe {
                    let slot = (res_ptr as *mut Option<Result<(String, Ratio), String>>).add(idx);
                    *slot = Some(out);
                }
            });
        }
    });

    results.into_iter().map(|o| o.unwrap()).collect()
}

fn run_and_serialize_cell(n: usize, job: &CellJob, threads: usize) -> (String, u64) {
    let t0 = Instant::now();
    let res = run_cell(&EnumConfig {
        n,
        r: job.r,
        a: job.a,
        g_min: job.g_min,
        threads,
        use_g_rowsym: true,
        use_b0_sym: true,
        explicit_profiles: None,
    });
    let dt = t0.elapsed().as_secs_f64();

    let mut by_orbit: BTreeMap<Vec<i128>, Vec<&AdmittedLattice>> = BTreeMap::new();
    for lat in &res.distinct_lattices {
        by_orbit.entry(lat.orbit_sig.clone()).or_default().push(lat);
    }

    let maxg_pre_thmk = res.max_g_found as u64;
    let mut thmk_all_ok = true;
    let mut max_unrefuted: u64 = 0;
    let mut orbit_jsons = Vec::new();
    let orbits_vec: Vec<(&AdmittedLattice, usize)> =
        by_orbit.values().map(|lats| (lats[0], lats.len())).collect();

    if job.run_thmk && !orbits_vec.is_empty() {
        let ref_results = refute_orbits_parallel(n, job.r, job.a, &orbits_vec, threads);
        for ((rep, cnt), r_out) in orbits_vec.iter().zip(ref_results.into_iter()) {
            match r_out {
                Ok((cert_field, _metric)) => {
                    orbit_jsons.push(format!(
                        "{{\"g_sat\": {}, \"profile\": {:?}, \"count_in_orbit\": {}, \"sample_basis\": {}, \"ker_basis\": {}, {}}}",
                        rep.sat.g_sat,
                        rep.profile,
                        cnt,
                        format_i8_mat_json(&rep.sample_basis),
                        format_i128_mat_json(&rep.sat.ker_basis),
                        cert_field
                    ));
                }
                Err(e) => {
                    thmk_all_ok = false;
                    max_unrefuted = max_unrefuted.max(rep.sat.g_sat as u64);
                    orbit_jsons.push(format!(
                        "{{\"g_sat\": {}, \"profile\": {:?}, \"count_in_orbit\": {}, \"sample_basis\": {}, \"ker_basis\": {}, \"thmk_error\": \"{}\"}}",
                        rep.sat.g_sat,
                        rep.profile,
                        cnt,
                        format_i8_mat_json(&rep.sample_basis),
                        format_i128_mat_json(&rep.sat.ker_basis),
                        e
                    ));
                }
            }
        }
    }

    let maxg_final = if res.admitted_bases == 0 {
        let raw_cap = job.g_min - 1;
        match job.sc_cap_fallback {
            Some(sc) => raw_cap.min(sc),
            None => raw_cap,
        }
    } else if job.run_thmk {
        if thmk_all_ok {
            let raw_cap = job.g_min - 1;
            match job.sc_cap_fallback {
                Some(sc) => raw_cap.min(sc),
                None => raw_cap,
            }
        } else {
            max_unrefuted.max(job.g_min - 1)
        }
    } else {
        maxg_pre_thmk
    };

    let digest_input = format!(
        "{}|n={}|r={}|a={}|gmin={}|profs={}|leaves={}|adm={}|orbits={}|maxg_pre={}|maxg={}",
        ALGO_VERSION,
        n,
        job.r,
        job.a,
        job.g_min,
        res.profiles_count,
        res.leaves_explored,
        res.admitted_bases,
        by_orbit.len(),
        maxg_pre_thmk,
        maxg_final
    );
    let digest = sha256_hex(digest_input.as_bytes());

    let json = format!(
        "      {{\n        \"r\": {},\n        \"a\": {},\n        \"g_min\": {},\n        \"profiles_count\": {},\n        \"leaves\": {},\n        \"admitted_bases\": {},\n        \"distinct_lattices\": {},\n        \"num_orbits\": {},\n        \"maxg_pre_thmk\": {},\n        \"maxg\": {},\n        \"thmk_refuted_all\": {},\n        \"timing_s\": {:.4},\n        \"sha256\": \"{}\",\n        \"surviving_orbits\": [{}]\n      }}",
        job.r,
        job.a,
        job.g_min,
        res.profiles_count,
        res.leaves_explored,
        res.admitted_bases,
        res.distinct_lattices.len(),
        by_orbit.len(),
        maxg_pre_thmk,
        maxg_final,
        job.run_thmk && thmk_all_ok && !by_orbit.is_empty(),
        dt,
        digest,
        orbit_jsons.join(", ")
    );
    (json, maxg_final)
}

fn jobs_for_n15() -> Vec<CellJob> {
    let mut jobs = Vec::new();
    for a in 5..=15 {
        jobs.push(CellJob {
            r: 4,
            a,
            g_min: 1,
            run_thmk: a == 6,
            sc_cap_fallback: None,
        });
    }
    jobs.push(CellJob { r: 5, a: 6, g_min: 1, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 7, g_min: 900, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 8, g_min: 1800, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 9, g_min: 2500, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 10, g_min: 3200, run_thmk: false, sc_cap_fallback: Some(3969) });
    jobs.push(CellJob { r: 6, a: 7, g_min: 7500, run_thmk: false, sc_cap_fallback: Some(21875) });
    jobs.push(CellJob { r: 6, a: 8, g_min: 18000, run_thmk: false, sc_cap_fallback: Some(21609) });
    jobs
}

fn jobs_for_n16() -> Vec<CellJob> {
    let mut jobs = Vec::new();
    for a in 5..=16 {
        jobs.push(CellJob {
            r: 4,
            a,
            g_min: 1,
            run_thmk: a == 6,
            sc_cap_fallback: None,
        });
    }
    jobs.push(CellJob { r: 5, a: 6, g_min: 1, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 7, g_min: 1000, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 8, g_min: 1200, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 9, g_min: 2000, run_thmk: false, sc_cap_fallback: Some(2835) });
    jobs.push(CellJob { r: 5, a: 10, g_min: 2700, run_thmk: false, sc_cap_fallback: Some(3375) });
    jobs.push(CellJob { r: 6, a: 7, g_min: 6000, run_thmk: false, sc_cap_fallback: Some(15625) });
    jobs.push(CellJob { r: 6, a: 8, g_min: 15436, run_thmk: false, sc_cap_fallback: Some(21609) });
    jobs
}

fn jobs_for_n17() -> Vec<CellJob> {
    let mut jobs = Vec::new();
    for a in 5..=17 {
        jobs.push(CellJob {
            r: 4,
            a,
            g_min: 1,
            run_thmk: a == 6,
            sc_cap_fallback: None,
        });
    }
    jobs.push(CellJob { r: 5, a: 6, g_min: 1, run_thmk: true, sc_cap_fallback: None });
    // At n=17, all 157 orbits of (5, 7) are refuted by Theorem K (maxg = 0).
    jobs.push(CellJob { r: 5, a: 7, g_min: 1, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 8, g_min: 880, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 9, g_min: 2000, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 10, g_min: 2600, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 11, g_min: 2836, run_thmk: false, sc_cap_fallback: Some(2835) });
    jobs.push(CellJob { r: 5, a: 12, g_min: 3100, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 7, g_min: 5365, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 8, g_min: 12000, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 9, g_min: 54000, run_thmk: false, sc_cap_fallback: Some(60025) });
    jobs
}

fn jobs_for_n18_set_i() -> Vec<CellJob> {
    let mut jobs = Vec::new();
    for a in 5..=18 {
        jobs.push(CellJob {
            r: 4,
            a,
            g_min: 1,
            run_thmk: a == 6,
            sc_cap_fallback: None,
        });
    }
    jobs.push(CellJob { r: 5, a: 6, g_min: 1, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 7, g_min: 543, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 8, g_min: 880, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 9, g_min: 2000, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 10, g_min: 3100, run_thmk: false, sc_cap_fallback: Some(2835) });
    jobs.push(CellJob { r: 5, a: 11, g_min: 2850, run_thmk: false, sc_cap_fallback: Some(2835) });
    jobs.push(CellJob { r: 5, a: 12, g_min: 3400, run_thmk: false, sc_cap_fallback: Some(3267) });
    jobs.push(CellJob { r: 6, a: 7, g_min: 5000, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 8, g_min: 21876, run_thmk: false, sc_cap_fallback: Some(21875) });
    jobs.push(CellJob { r: 6, a: 9, g_min: 48500, run_thmk: false, sc_cap_fallback: Some(42875) });
    jobs
}

fn jobs_for_n18_set_ii() -> Vec<CellJob> {
    let mut jobs = Vec::new();
    for a in 5..=18 {
        jobs.push(CellJob {
            r: 4,
            a,
            g_min: 1,
            run_thmk: a == 6,
            sc_cap_fallback: None,
        });
    }
    jobs.push(CellJob { r: 5, a: 6, g_min: 1, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 7, g_min: 1, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 8, g_min: 880, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 9, g_min: 1380, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 10, g_min: 1900, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 11, g_min: 2500, run_thmk: false, sc_cap_fallback: Some(2835) });
    jobs.push(CellJob { r: 5, a: 12, g_min: 2500, run_thmk: false, sc_cap_fallback: None });
    for a in 13..=18 {
        jobs.push(CellJob { r: 5, a, g_min: 2500, run_thmk: false, sc_cap_fallback: None });
    }
    jobs.push(CellJob { r: 6, a: 7, g_min: 5000, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 8, g_min: 12000, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 9, g_min: 37000, run_thmk: false, sc_cap_fallback: Some(42875) });
    jobs
}

fn jobs_for_n19() -> Vec<CellJob> {
    let mut jobs = Vec::new();
    for a in 5..=19 {
        jobs.push(CellJob {
            r: 4,
            a,
            g_min: 1,
            run_thmk: false,
            sc_cap_fallback: None,
        });
    }
    jobs.push(CellJob { r: 5, a: 6, g_min: 1, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 7, g_min: 1, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 8, g_min: 313, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 9, g_min: 500, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 10, g_min: 700, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 11, g_min: 900, run_thmk: false, sc_cap_fallback: None });
    for a in 12..=19 {
        jobs.push(CellJob { r: 5, a, g_min: 850, run_thmk: false, sc_cap_fallback: None });
    }
    jobs.push(CellJob { r: 6, a: 7, g_min: 3500, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 8, g_min: 5750, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 9, g_min: 14800, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 10, g_min: 23500, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 11, g_min: 31800, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 7, a: 9, g_min: 180076, run_thmk: false, sc_cap_fallback: None });
    jobs
}

fn jobs_for_n20() -> Vec<CellJob> {
    let mut jobs = Vec::new();
    for a in 5..=20 {
        jobs.push(CellJob {
            r: 4,
            a,
            g_min: 1,
            run_thmk: false,
            sc_cap_fallback: None,
        });
    }
    jobs.push(CellJob { r: 5, a: 6, g_min: 1, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 7, g_min: 1, run_thmk: true, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 8, g_min: 140, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 9, g_min: 320, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 10, g_min: 550, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 5, a: 11, g_min: 700, run_thmk: false, sc_cap_fallback: None });
    for a in 12..=20 {
        jobs.push(CellJob { r: 5, a, g_min: 700, run_thmk: false, sc_cap_fallback: None });
    }
    jobs.push(CellJob { r: 6, a: 7, g_min: 3197, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 8, g_min: 5050, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 9, g_min: 14500, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 10, g_min: 22000, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 11, g_min: 33000, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 16, g_min: 36500, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 6, a: 17, g_min: 40000, run_thmk: false, sc_cap_fallback: None });
    jobs.push(CellJob { r: 7, a: 9, g_min: 180076, run_thmk: false, sc_cap_fallback: None });
    jobs
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: lr-genum <cell|crosscheck18|thmk-check|export-json> [options]");
        std::process::exit(1);
    }
    match args[1].as_str() {
        "cell" => {
            let mut n = 18usize;
            let mut r = 5usize;
            let mut a = 7usize;
            let mut g_min = 420u64;
            let mut threads = 12usize;
            let mut no_sym = false;
            let mut run_thmk = false;
            let mut sc_fallback: Option<u64> = None;
            let mut explicit_profiles: Option<Vec<Vec<usize>>> = None;
            let mut json_out: Option<String> = None;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--n" => { n = args[i + 1].parse().unwrap(); i += 2; }
                    "--r" => { r = args[i + 1].parse().unwrap(); i += 2; }
                    "--a" => { a = args[i + 1].parse().unwrap(); i += 2; }
                    "--gmin" => { g_min = args[i + 1].parse().unwrap(); i += 2; }
                    "--threads" => { threads = args[i + 1].parse().unwrap(); i += 2; }
                    "--no-sym" => { no_sym = true; i += 1; }
                    "--thmk" => { run_thmk = true; i += 1; }
                    "--sc-fallback" => { sc_fallback = Some(args[i + 1].parse().unwrap()); i += 2; }
                    "--profile" => {
                        let p: Vec<usize> = args[i + 1]
                            .split(',')
                            .map(|s| s.trim().parse().unwrap())
                            .collect();
                        explicit_profiles.get_or_insert_with(Vec::new).push(p);
                        i += 2;
                    }
                    "--json-out" => { json_out = Some(args[i + 1].clone()); i += 2; }
                    other => { eprintln!("Unknown arg: {}", other); std::process::exit(1); }
                }
            }
            if let Some(ref out_path) = json_out {
                assert!(!no_sym && explicit_profiles.is_none(), "--json-out requires full canonical run");
                let job = CellJob {
                    r,
                    a,
                    g_min,
                    run_thmk,
                    sc_cap_fallback: sc_fallback,
                };
                let (cj, maxg) = run_and_serialize_cell(n, &job, threads);
                let mut f = File::create(out_path).expect("failed to create cell json");
                f.write_all(cj.as_bytes()).expect("failed to write cell json");
                println!("cell ({}, {}) n={} gmin={} -> MAXG_FINAL={} (wrote {})", r, a, n, g_min, maxg, out_path);
                return;
            }
            let t0 = Instant::now();
            let res = run_cell(&EnumConfig {
                n,
                r,
                a,
                g_min,
                threads,
                use_g_rowsym: !no_sym,
                use_b0_sym: !no_sym,
                explicit_profiles,
            });
            let dt = t0.elapsed().as_secs_f64();
            println!(
                "cell ({}, {}) n={} gmin={}: profiles={}, leaves={}, admitted_bases={}, distinct_lattices={}, orbits={}, maxg={}, time={:.3}s",
                res.r, res.a, res.n, res.g_min, res.profiles_count, res.leaves_explored,
                res.admitted_bases, res.distinct_lattices.len(), res.num_orbits, res.max_g_found, dt
            );
            let mut by_orbit: BTreeMap<Vec<i128>, Vec<&AdmittedLattice>> = BTreeMap::new();
            for lat in &res.distinct_lattices {
                by_orbit.entry(lat.orbit_sig.clone()).or_default().push(lat);
            }
            let orbits_vec: Vec<(&AdmittedLattice, usize)> =
                by_orbit.values().map(|lats| (lats[0], lats.len())).collect();
            let mut thmk_ok_cnt = 0usize;
            let mut thmk_fail_cnt = 0usize;
            let mut max_unrefuted = 0u64;
            if run_thmk && !orbits_vec.is_empty() {
                let mode_tag = if thmk_n_eq_a_sound(n, a) { "thmk_n_eq_a" } else { "thmk_mout" };
                let ref_results = refute_orbits_parallel(n, r, a, &orbits_vec, threads);
                for (idx, ((rep, cnt), r_out)) in orbits_vec.iter().zip(ref_results.into_iter()).enumerate() {
                    let thmk_status = match r_out {
                        Ok((_cert_field, metric)) => {
                            thmk_ok_cnt += 1;
                            format!(", {}=OK(val={:.5})", mode_tag, metric.to_f64())
                        }
                        Err(e) => {
                            thmk_fail_cnt += 1;
                            max_unrefuted = max_unrefuted.max(rep.sat.g_sat as u64);
                            format!(", {}=FAIL({})", mode_tag, e)
                        }
                    };
                    if by_orbit.len() <= 32 || thmk_status.contains("FAIL") {
                        println!(
                            "  orbit #{}: count={}, g={}, profile={:?}{}",
                            idx + 1, cnt, rep.sat.g_sat, rep.profile, thmk_status
                        );
                    }
                }
            } else {
                for (idx, (rep, cnt)) in orbits_vec.iter().enumerate() {
                    if by_orbit.len() <= 32 {
                        println!(
                            "  orbit #{}: count={}, g={}, profile={:?}",
                            idx + 1, cnt, rep.sat.g_sat, rep.profile
                        );
                    }
                }
            }
            let maxg_final = if res.admitted_bases == 0 {
                let raw = g_min - 1;
                match sc_fallback {
                    Some(sc) => raw.min(sc),
                    None => raw,
                }
            } else if run_thmk {
                if thmk_fail_cnt == 0 {
                    let raw = g_min - 1;
                    match sc_fallback {
                        Some(sc) => raw.min(sc),
                        None => raw,
                    }
                } else {
                    max_unrefuted.max(g_min - 1)
                }
            } else {
                res.max_g_found as u64
            };
            println!(
                "MAXG_PRE={} MAXG_FINAL={} THMK_OK={} THMK_FAIL={}",
                res.max_g_found, maxg_final, thmk_ok_cnt, thmk_fail_cnt
            );
        }
        "profiles" => {
            let n: usize = args[2].parse().unwrap();
            let r: usize = args[3].parse().unwrap();
            let a: usize = args[4].parse().unwrap();
            let g_min: u64 = args[5].parse().unwrap();
            let profs = riesz::surviving_profiles(n, r, a, g_min);
            println!("n={} ({},{}) gmin={}: {} profiles: {:?}", n, r, a, g_min, profs.len(), profs);
        }
        "crosscheck18" => {
            let mut threads = 12usize;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--threads" => { threads = args[i + 1].parse().unwrap(); i += 2; }
                    other => { eprintln!("Unknown arg: {}", other); std::process::exit(1); }
                }
            }
            for job in jobs_for_n18_set_ii() {
                let t0 = Instant::now();
                let res = run_cell(&EnumConfig {
                    n: 18,
                    r: job.r,
                    a: job.a,
                    g_min: job.g_min,
                    threads,
                    use_g_rowsym: true,
                    use_b0_sym: true,
                    explicit_profiles: None,
                });
                let dt = t0.elapsed().as_secs_f64();
                println!(
                    "n=18 ({},{}) gmin={:>5}: profs={:>2}, leaves={:>10}, adm={:>4}, lats={:>3}, orbits={:>2}, maxg={:>5}, {:.3}s",
                    job.r, job.a, job.g_min, res.profiles_count, res.leaves_explored,
                    res.admitted_bases, res.distinct_lattices.len(), res.num_orbits, res.max_g_found, dt
                );
            }
        }
        "thmk-check" => {
            for &(n, r, a, gmin) in &[
                (18usize, 4usize, 6usize, 1u64),
                (18, 5, 6, 1),
                (18, 5, 7, 420),
                (17, 4, 6, 1),
                (17, 5, 6, 1),
                (17, 5, 7, 420),
                (19, 5, 6, 1),
                (19, 5, 7, 420),
                (20, 5, 6, 1),
                (20, 5, 7, 420),
            ] {
                let res = run_cell(&EnumConfig {
                    n,
                    r,
                    a,
                    g_min: gmin,
                    threads: 12,
                    use_g_rowsym: true,
                    use_b0_sym: true,
                    explicit_profiles: None,
                });
                let mut by_orbit: BTreeMap<Vec<i128>, Vec<&AdmittedLattice>> = BTreeMap::new();
                for lat in &res.distinct_lattices {
                    by_orbit.entry(lat.orbit_sig.clone()).or_default().push(lat);
                }
                let mut ok_cnt = 0usize;
                let mut fail_cnt = 0usize;
                for (_sig, lats) in &by_orbit {
                    let rep = lats[0];
                    if thmk_n_eq_a_sound(n, a) {
                        match find_thmk_cert(&rep.sample_basis, &rep.sat.ker_basis, a) {
                            Ok((cert, avg)) => {
                                ok_cnt += 1;
                                if by_orbit.len() <= 8 {
                                    println!(
                                        "  n={} ({},{}) g={}: ThmK(n=a) OK (w_terms={}, b_deg={}, avg={:.5})",
                                        n, r, a, rep.sat.g_sat, cert.w_terms.len(), cert.b_cos.len() - 1, avg.to_f64()
                                    );
                                }
                            }
                            Err(e) => {
                                fail_cnt += 1;
                                println!("  n={} ({},{}) g={}: ThmK(n=a) FAIL: {}", n, r, a, rep.sat.g_sat, e);
                            }
                        }
                    } else {
                        let res_mout = if n >= 11 {
                            thmk_deg2::find_thmk_deg2_cert(n, r, a, &rep.sat.ker_basis)
                                .map(|(_, std_cert, obj)| (std_cert, obj))
                        } else {
                            find_thmk_mout_cert(n, r, a, &rep.sat.ker_basis)
                        };
                        match res_mout {
                            Ok((cert, obj)) => {
                                ok_cnt += 1;
                                if by_orbit.len() <= 8 {
                                    println!(
                                        "  n={} ({},{}) mOut={} g={}: ThmK(mOut) OK (fg={}, sosF={}, sosG={}, obj={:.5})",
                                        n, r, a, n - a, rep.sat.g_sat, cert.fg_tern.len(), cert.sos_f.len(), cert.sos_g.len(), obj.to_f64()
                                    );
                                }
                            }
                            Err(e) => {
                                fail_cnt += 1;
                                println!("  n={} ({},{}) mOut={} g={}: ThmK(mOut) FAIL: {}", n, r, a, n - a, rep.sat.g_sat, e);
                            }
                        }
                    }
                }
                println!(
                    "thmk-check n={} ({},{}) gmin={}: orbits={}, ok={}, fail={}",
                    n, r, a, gmin, by_orbit.len(), ok_cnt, fail_cnt
                );
            }
        }
        "export-patch-r5" => {
            let out_path = args.get(2).cloned().unwrap_or_else(|| "/tmp/genum_patch_r5.json".to_string());
            let threads = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(12usize);
            let configs: Vec<(&str, usize, Vec<CellJob>)> = vec![
                ("n18_SetII", 18, jobs_for_n18_set_ii()),
                ("n19", 19, jobs_for_n19()),
                ("n20", 20, jobs_for_n20()),
            ];
            let mut entries = Vec::new();
            for (key, n, jobs) in configs {
                let mut cell_jsons = Vec::new();
                for job in &jobs {
                    if job.r == 5 && job.a >= 13 {
                        let (cj, maxg) = run_and_serialize_cell(n, job, threads);
                        eprintln!("[patch {}] ({}, {}) gmin={} -> maxg={}", key, job.r, job.a, job.g_min, maxg);
                        cell_jsons.push(cj);
                    }
                }
                entries.push(format!("  \"{}\": [\n{}\n  ]", key, cell_jsons.join(",\n")));
            }
            let full_json = format!("{{\n{}\n}}\n", entries.join(",\n"));
            let mut f = File::create(&out_path).expect("failed to create patch JSON");
            f.write_all(full_json.as_bytes()).expect("failed to write patch JSON");
            println!("Wrote {}", out_path);
        }
        "export-json" => {
            let mut out_path = String::from("genum_caps_k18_k21.json");
            let mut threads = 12usize;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--out" => { out_path = args[i + 1].clone(); i += 2; }
                    "--threads" => { threads = args[i + 1].parse().unwrap(); i += 2; }
                    other => { eprintln!("Unknown arg: {}", other); std::process::exit(1); }
                }
            }
            let configs: Vec<(&str, usize, Vec<CellJob>)> = vec![
                ("n17", 17, jobs_for_n17()),
                ("n18_SetI", 18, jobs_for_n18_set_i()),
                ("n18_SetII", 18, jobs_for_n18_set_ii()),
                ("n19", 19, jobs_for_n19()),
                ("n20", 20, jobs_for_n20()),
            ];
            let mut sections = Vec::new();
            for (key, n, jobs) in configs {
                let t_n = Instant::now();
                let mut cell_jsons = Vec::new();
                for job in &jobs {
                    let (cj, maxg) = run_and_serialize_cell(n, job, threads);
                    eprintln!("[{}] ({}, {}) gmin={} -> maxg={}", key, job.r, job.a, job.g_min, maxg);
                    cell_jsons.push(cj);
                }
                let dt_n = t_n.elapsed().as_secs_f64();
                let sec = format!(
                    "  \"{}\": {{\n    \"n\": {},\n    \"k\": {},\n    \"total_time_s\": {:.4},\n    \"cells\": [\n{}\n    ]\n  }}",
                    key, n, n + 1, dt_n, cell_jsons.join(",\n")
                );
                sections.push(sec);
            }
            let full_json = format!(
                "{{\n  \"algo_version\": \"{}\",\n  \"mit_attribution\": \"David H. Silver (github.com/silverdavi/lonely-runner, Zenodo 10.5281/zenodo.24822932)\",\n  \"threads\": {},\n{}\n}}\n",
                ALGO_VERSION, threads, sections.join(",\n")
            );
            let mut f = File::create(&out_path).expect("failed to create output JSON");
            f.write_all(full_json.as_bytes()).expect("failed to write output JSON");
            println!("Wrote {}", out_path);
        }
        "export-json-low" => {
            let mut out_path = String::from("genum_caps_k16_k17.json");
            let mut threads = 8usize;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--out" => { out_path = args[i + 1].clone(); i += 2; }
                    "--threads" => { threads = args[i + 1].parse().unwrap(); i += 2; }
                    other => { eprintln!("Unknown arg: {}", other); std::process::exit(1); }
                }
            }
            let configs: Vec<(&str, usize, Vec<CellJob>)> = vec![
                ("n15", 15, jobs_for_n15()),
                ("n16", 16, jobs_for_n16()),
            ];
            let mut sections = Vec::new();
            for (key, n, jobs) in configs {
                let t_n = Instant::now();
                let mut cell_jsons = Vec::new();
                for job in &jobs {
                    let (cj, maxg) = run_and_serialize_cell(n, job, threads);
                    eprintln!("[{}] ({}, {}) gmin={} -> maxg={}", key, job.r, job.a, job.g_min, maxg);
                    cell_jsons.push(cj);
                }
                let dt_n = t_n.elapsed().as_secs_f64();
                let sec = format!(
                    "  \"{}\": {{\n    \"n\": {},\n    \"k\": {},\n    \"total_time_s\": {:.4},\n    \"cells\": [\n{}\n    ]\n  }}",
                    key, n, n + 1, dt_n, cell_jsons.join(",\n")
                );
                sections.push(sec);
            }
            let full_json = format!(
                "{{\n  \"algo_version\": \"{}\",\n  \"mit_attribution\": \"David H. Silver (github.com/silverdavi/lonely-runner, Zenodo 10.5281/zenodo.24822932)\",\n  \"threads\": {},\n{}\n}}\n",
                ALGO_VERSION, threads, sections.join(",\n")
            );
            let mut f = File::create(&out_path).expect("failed to create output JSON");
            f.write_all(full_json.as_bytes()).expect("failed to write output JSON");
            println!("Wrote {}", out_path);
        }
        other => {
            eprintln!("Unknown command: {}", other);
            std::process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn test_symmetry_equivalence_4_6_5_6_5_7() {
        for &(n, r, a, gmin) in &[
            (18usize, 4usize, 6usize, 1u64),
            (18, 4, 7, 1u64),
            (18, 5, 6, 1u64),
            (18, 5, 7, 420u64),
            (19, 5, 6, 1u64),
            (19, 5, 7, 400u64),
            (20, 5, 6, 1u64),
            (20, 5, 7, 400u64),
        ] {
            let res_nosym = run_cell(&EnumConfig {
                n,
                r,
                a,
                g_min: gmin,
                threads: 12,
                use_g_rowsym: false,
                use_b0_sym: false,
                explicit_profiles: None,
            });
            let res_sym = run_cell(&EnumConfig {
                n,
                r,
                a,
                g_min: gmin,
                threads: 12,
                use_g_rowsym: true,
                use_b0_sym: true,
                explicit_profiles: None,
            });
            assert_eq!(
                res_nosym.num_orbits, res_sym.num_orbits,
                "orbit mismatch for n={} ({},{})", n, r, a
            );
            assert_eq!(
                res_nosym.max_g_found, res_sym.max_g_found,
                "maxg mismatch for n={} ({},{})", n, r, a
            );
            let sigs_nosym: BTreeSet<_> = res_nosym
                .distinct_lattices
                .iter()
                .map(|l| l.orbit_sig.clone())
                .collect();
            let sigs_sym: BTreeSet<_> = res_sym
                .distinct_lattices
                .iter()
                .map(|l| l.orbit_sig.clone())
                .collect();
            assert_eq!(sigs_nosym, sigs_sym, "orbit sig set mismatch for n={} ({},{})", n, r, a);
        }
    }

    #[test]
    fn test_thmk_certs_n18() {
        for &(r, a, gmin) in &[(4usize, 6usize, 1u64), (5, 6, 1), (5, 7, 420)] {
            let res = run_cell(&EnumConfig {
                n: 18,
                r,
                a,
                g_min: gmin,
                threads: 12,
                use_g_rowsym: true,
                use_b0_sym: true,
                explicit_profiles: None,
            });
            let mut by_orbit: BTreeMap<Vec<i128>, Vec<&AdmittedLattice>> = BTreeMap::new();
            for lat in &res.distinct_lattices {
                by_orbit.entry(lat.orbit_sig.clone()).or_default().push(lat);
            }
            for (_sig, lats) in by_orbit {
                let rep = lats[0];
                let res_cert = find_thmk_cert(&rep.sample_basis, &rep.sat.ker_basis, a);
                assert!(res_cert.is_ok(), "ThmK failed on n=18 ({},{}) g={}", r, a, rep.sat.g_sat);
            }
        }
    }

    #[test]
    fn test_thmk_enforces_a_eq_n_and_mout_soundness() {
        // 1. `n = a` Theorem K gate strictly enforces `a == n`
        assert!(!thmk_n_eq_a_sound(11, 4));
        assert!(!thmk_n_eq_a_sound(15, 6));
        assert!(!thmk_n_eq_a_sound(17, 7));
        assert!(thmk_n_eq_a_sound(6, 6));
        assert!(thmk_n_eq_a_sound(11, 11));

        // 2. `a < n` (`mOut = n - a > 0`) MUST never emit `thmk_cert_n_eq_a`;
        //    instead it runs sound `mOut > 0` Ternary-SOS (`thmk_cert_mout`).
        //    At n=11 (2,4) (`mOut = 7`), the unique g=9 orbit is genuinely infeasible
        //    for degree-1 Ternary-SOS, so maxg_final MUST remain 9 (> 0).
        let job_11 = CellJob {
            r: 2,
            a: 4,
            g_min: 1,
            run_thmk: true,
            sc_cap_fallback: None,
        };
        let (json_11, maxg_11) = run_and_serialize_cell(11, &job_11, 4);
        assert_eq!(maxg_11, 9, "n=11 (2,4) g=9 must NOT be falsely refuted to 0");
        assert!(json_11.contains("\"thmk_refuted_all\": false"));
        assert!(!json_11.contains("thmk_cert_n_eq_a"));

        // 3. At n=16 (4,6) (`mOut = 10`), high-g orbits (g=103, 111, 120, 133) are legitimately
        //    refuted by sound `mOut=10` Ternary-SOS, while g=48 is infeasible -> 48 <= maxg <= 55!
        let job_16 = CellJob {
            r: 4,
            a: 6,
            g_min: 1,
            run_thmk: true,
            sc_cap_fallback: None,
        };
        let (json_16, maxg_16) = run_and_serialize_cell(16, &job_16, 4);
        assert!(
            (48..=55).contains(&maxg_16),
            "n=16 (4,6) sound mOut=10 refutation must give 48 <= maxg <= 55, got {}",
            maxg_16
        );
        assert!(json_16.contains("\"thmk_cert_mout\""));
        assert!(!json_16.contains("thmk_cert_n_eq_a"));

        // 4. At n=16 (4,5) (`mOut = 11`), ALL orbits are legitimately refuted by sound mOut=11!
        let job_16_45 = CellJob {
            r: 4,
            a: 5,
            g_min: 1,
            run_thmk: true,
            sc_cap_fallback: None,
        };
        let (json_16_45, maxg_16_45) = run_and_serialize_cell(16, &job_16_45, 4);
        assert_eq!(maxg_16_45, 0, "n=16 (4,5) must be 100% refuted by sound mOut=11 Ternary-SOS");
        assert!(!json_16_45.contains("thmk_cert_n_eq_a"));

        // 5. Verify that a `mOut = 10` cert for n=16 (4,6) is rejected if checked at wrong n=11!
        let res_16 = run_cell(&EnumConfig {
            n: 16,
            r: 4,
            a: 6,
            g_min: 1,
            threads: 4,
            use_g_rowsym: true,
            use_b0_sym: true,
            explicit_profiles: None,
        });
        let rep_103 = res_16
            .distinct_lattices
            .iter()
            .find(|l| l.sat.g_sat == 103)
            .expect("n=16 (4,6) should have g=103 orbit");
        let (cert_16, obj_16) = find_thmk_mout_cert(16, 4, 6, &rep_103.sat.ker_basis)
            .expect("n=16 (4,6) g=103 must be soundly refuted at mOut=10");
        assert!(obj_16.lt(Ratio::ZERO));
        assert!(thmk::verify_thm_k_mout_cert(16, 4, 6, &cert_16).is_ok());
        assert!(
            thmk::verify_thm_k_mout_cert(11, 4, 6, &cert_16).is_err(),
            "cert verified for n=16 must fail verification at n=11"
        );
    }

    #[test]
    fn test_thmk_mout_deg2_n18_n19_n20() {
        for &(n, r, a) in &[(18usize, 4usize, 6usize), (19, 5, 6), (20, 5, 6), (20, 5, 7)] {
            let job = CellJob {
                r,
                a,
                g_min: 1,
                run_thmk: true,
                sc_cap_fallback: None,
            };
            let (json, maxg) = run_and_serialize_cell(n, &job, 4);
            assert_eq!(
                maxg, 0,
                "n={} ({},{}) must be 100% refuted by sound mOut={} Deg2 Ternary-SOS",
                n, r, a, n - a
            );
            assert!(json.contains("\"thmk_refuted_all\": true"));
            assert!(json.contains("\"thmk_cert_mout\""));
            assert!(!json.contains("thmk_cert_n_eq_a"));
        }
    }

    #[test]
    fn test_thmk_mout_deg2_n11_to_n16() {
        // Key low-k sound mOut > 0 cells tightened by overflow-free thmk_deg2:
        // - n=13 (3,5): 39 -> 24 (#1 binding cell of k=14)
        // - n=13 (4,5): 55 -> 0
        // - n=14 (3,6): 45 -> 0 (#1 binding cell of k=15)
        // - n=16 (4,6): 55 -> 48 (#1 binding cell of k=17, g=55 newly certified)
        // - n=16 (5,6): 179 -> 0
        for &(n, r, a, expected_maxg, expect_all) in &[
            (13usize, 3usize, 5usize, 24u64, false),
            (13, 4, 5, 0, true),
            (14, 3, 6, 0, true),
            (16, 4, 6, 48, false),
            (16, 5, 6, 0, true),
        ] {
            let job = CellJob {
                r,
                a,
                g_min: 1,
                run_thmk: true,
                sc_cap_fallback: None,
            };
            let (json, maxg) = run_and_serialize_cell(n, &job, 4);
            assert_eq!(
                maxg, expected_maxg,
                "n={} ({},{}) mOut={} expected maxg={}, got {}",
                n, r, a, n - a, expected_maxg, maxg
            );
            assert!(json.contains("\"thmk_cert_mout\""));
            assert!(!json.contains("thmk_cert_n_eq_a"));
            if expect_all {
                assert!(json.contains("\"thmk_refuted_all\": true"));
            }
        }
    }
}
