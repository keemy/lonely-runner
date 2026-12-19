//! Exact cap-table loader (`scCapConeV5_{n}Full` /\ `genumCaps{n}_n2` + CLI overrides)
//! and per-`k` (`k = 18..=21`) configuration.

use crate::bigint::BigRat;
use std::collections::HashMap;
use std::fs;
use std::path::Path;

#[derive(Clone, Debug)]
pub struct KConfig {
    pub k: usize,
    pub n: usize,
    pub r_hi: usize,
    pub d_base: u64,
    pub facs: Vec<(u64, u32)>,
    pub default_b_target: BigRat,
    pub ladder_mids: Vec<BigRat>,
    pub fine_ign_mids: Vec<BigRat>,
    pub aniso_mids: Vec<BigRat>,
    pub prime_mins: Vec<(String, u64)>,
    pub default_caps_mod: String,
    pub default_caps_ident: String,
    pub v5_mod: String,
    pub v5_def: String,
    pub v5_sound: String,
    pub subset_dmax: Vec<u64>,
    pub default_stage1_ge: Vec<(usize, BigRat)>,
}

impl KConfig {
    pub fn for_k(k: usize) -> Result<Self, String> {
        let r = |n: i128, d: i128| BigRat::from_i128(n, d);
        match k {
            18 => Ok(KConfig {
                k: 18,
                n: 17,
                r_hi: 13,
                d_base: 12_252_240,
                facs: vec![(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)],
                default_b_target: r(46650, 100),
                ladder_mids: vec![r(590, 1), r(545, 1), r(510, 1)],
                fine_ign_mids: vec![r(503, 1)],
                aniso_mids: vec![r(499, 1), r(496, 1), r(494, 1), r(492, 1), r(486, 1), r(478, 1), r(471, 1)],
                prime_mins: vec![
                    ("p_gt_18".into(), 19),
                    ("p_ge_163".into(), 163),
                    ("p_ge_211".into(), 211),
                    ("p_ge_257".into(), 257),
                ],
                default_caps_mod: "GenumCapsN2".into(),
                default_caps_ident: "genumCaps17_n2".into(),
                v5_mod: "RelationCapsSpecConeV5".into(),
                v5_def: "scCapConeV5_17Full".into(),
                v5_sound: "scCapConeV5_17Full_sound".into(),
                subset_dmax: vec![1, 1, 2, 4, 8, 24, 80, 2380, 161840],
                default_stage1_ge: vec![(1, r(1, 500)), (2, r(1, 500)), (3, r(1, 200))],
            }),
            19 => Ok(KConfig {
                k: 19,
                n: 18,
                r_hi: 13,
                d_base: 232_792_560,
                facs: vec![(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],
                default_b_target: r(54200, 100),
                ladder_mids: vec![r(692, 1), r(655, 1), r(615, 1), r(592, 1)],
                fine_ign_mids: vec![r(579, 1)],
                aniso_mids: vec![r(576, 1), r(573, 1), r(569, 1), r(563, 1), r(555, 1), r(548, 1)],
                prime_mins: vec![
                    ("p_gt_19".into(), 23),
                    ("p_ge_211".into(), 211),
                    ("p_ge_331".into(), 331),
                ],
                default_caps_mod: "GenumCapsN2".into(),
                default_caps_ident: "genumCaps18_n2".into(),
                v5_mod: "RelationCapsSpecConeV5".into(),
                v5_def: "scCapConeV5_18Full".into(),
                v5_sound: "scCapConeV5_18Full_sound".into(),
                subset_dmax: vec![1, 1, 2, 4, 8, 24, 80, 2016, 96768],
                default_stage1_ge: vec![(3, r(1, 1000)), (3, r(1, 200)), (4, r(1, 100))],
            }),
            20 => Ok(KConfig {
                k: 20,
                n: 19,
                r_hi: 14,
                d_base: 232_792_560,
                facs: vec![(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],
                default_b_target: r(62800, 100),
                ladder_mids: vec![r(815, 1), r(775, 1), r(745, 1), r(710, 1), r(680, 1)],
                fine_ign_mids: vec![r(671, 1), r(660, 1), r(647, 1)],
                aniso_mids: vec![r(635, 1)],
                prime_mins: vec![
                    ("p_gt_20".into(), 23),
                    ("p_ge_211".into(), 211),
                    ("p_ge_347".into(), 347),
                ],
                default_caps_mod: "GenumCapsN2".into(),
                default_caps_ident: "genumCaps19_n2".into(),
                v5_mod: "RelationCapsSpecConeV5".into(),
                v5_def: "scCapConeV5_19Full".into(),
                v5_sound: "scCapConeV5_19Full_sound".into(),
                subset_dmax: vec![1, 1, 2, 4, 8, 24, 72, 1596, 60648],
                default_stage1_ge: vec![(3, r(1, 1000)), (3, r(1, 200)), (4, r(1, 100))],
            }),
            21 => Ok(KConfig {
                k: 21,
                n: 20,
                r_hi: 14,
                d_base: 232_792_560,
                facs: vec![(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],
                default_b_target: r(72500, 100),
                ladder_mids: vec![r(920, 1), r(860, 1), r(800, 1), r(780, 1)],
                fine_ign_mids: vec![r(765, 1)],
                aniso_mids: vec![r(760, 1), r(755, 1), r(749, 1), r(743, 1), r(737, 1), r(731, 1)],
                prime_mins: vec![
                    ("p_gt_21".into(), 23),
                    ("p_ge_211".into(), 211),
                    ("p_ge_401".into(), 401),
                ],
                default_caps_mod: "GenumCapsN2".into(),
                default_caps_ident: "genumCaps20_n2".into(),
                v5_mod: "RelationCapsSpecConeV5".into(),
                v5_def: "scCapConeV5_20Full".into(),
                v5_sound: "scCapConeV5_20Full_sound".into(),
                subset_dmax: vec![1, 1, 2, 4, 8, 24, 72, 1440, 46080],
                default_stage1_ge: vec![(3, r(1, 1000)), (3, r(1, 200)), (4, r(1, 100))],
            }),
            _ => Err(format!("Unsupported k={} (expected 18..=21)", k)),
        }
    }
}

#[inline]
pub fn max_odd_le(a: usize) -> u64 {
    if a % 2 == 1 { a as u64 } else { (a - 1) as u64 }
}

/// Exact `baseLcm n = lcm(2..=n+1)` matching `BaseLcmPddN3.baseLcm_{17..20}_eq`.
#[inline]
pub fn base_lcm_for_n(n: usize) -> u64 {
    match n {
        17 => 12_252_240,
        18 | 19 | 20 => 232_792_560,
        _ => {
            let mut lcm: u64 = 1;
            for j in 2..=(n as u64 + 1) {
                let g = crate::bigint::gcd_u64(lcm, j);
                lcm = (lcm / g) * j;
            }
            lcm
        }
    }
}

fn parse_u64_at(bytes: &[u8], mut i: usize) -> Option<(u64, usize)> {
    while i < bytes.len() && !bytes[i].is_ascii_digit() {
        i += 1;
    }
    let start = i;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i == start {
        return None;
    }
    let v: u64 = std::str::from_utf8(&bytes[start..i]).ok()?.parse().ok()?;
    Some((v, i))
}

fn parse_lookup_pairs(list_slice: &str) -> Vec<(usize, u64)> {
    let mut out = Vec::new();
    let b = list_slice.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'(' {
            if let Some((a, i2)) = parse_u64_at(b, i + 1) {
                if let Some((val, i3)) = parse_u64_at(b, i2) {
                    out.push((a as usize, val));
                    i = i3;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

fn parse_match_lookup_caps(txt: &str, def_name: &str) -> Result<HashMap<(usize, usize), u64>, String> {
    let marker = format!("def {}", def_name);
    let start = txt
        .find(&marker)
        .ok_or_else(|| format!("Could not find '{}'", marker))?;
    let rest = &txt[start..];
    let end = rest
        .find("| _ => 0")
        .ok_or_else(|| format!("Could not find '| _ => 0' after '{}'", marker))?;
    let body = &rest[..end];
    let mut out = HashMap::new();
    for line in body.lines() {
        if let Some(lpos) = line.find("lookupCap") {
            let before = &line[..lpos];
            if let Some(bar) = before.find('|') {
                if let Some((r_val, _)) = parse_u64_at(before.as_bytes(), bar + 1) {
                    let after = &line[lpos..];
                    if let (Some(lb), Some(rb)) = (after.find('['), after.find(']')) {
                        for (a, val) in parse_lookup_pairs(&after[lb + 1..rb]) {
                            out.insert((r_val as usize, a), val);
                        }
                    }
                }
            }
        }
    }
    Ok(out)
}

fn parse_v5_r67_caps(sieve_dir: &Path, n: usize) -> Result<HashMap<(usize, usize), u64>, String> {
    let p = sieve_dir.join("SpecConeV5Shards").join(format!("Cells{}.lean", n));
    let txt = fs::read_to_string(&p).map_err(|e| format!("read {:?}: {}", p, e))?;
    let marker = format!("def scCapV5_{}_r67", n);
    let start = txt
        .find(&marker)
        .ok_or_else(|| format!("Could not find '{}' in {:?}", marker, p))?;
    let rest = &txt[start..];
    let end = rest
        .find("| r, a =>")
        .ok_or_else(|| format!("Could not find '| r, a =>' in {:?}", p))?;
    let body = &rest[..end];
    let mut out = HashMap::new();
    for line in body.lines() {
        if let (Some(bar), Some(arr)) = (line.find('|'), line.find("=>")) {
            let lhs = &line[bar + 1..arr];
            let rhs = &line[arr + 2..];
            if let Some((r, i2)) = parse_u64_at(lhs.as_bytes(), 0) {
                if let Some((a, _)) = parse_u64_at(lhs.as_bytes(), i2) {
                    if let Some((val, _)) = parse_u64_at(rhs.as_bytes(), 0) {
                        out.insert((r as usize, a as usize), val);
                    }
                }
            }
        }
    }
    Ok(out)
}

fn parse_cell_cap_list(lean_path: &Path, def_name: &str) -> Result<Vec<(usize, usize, u64)>, String> {
    let txt = fs::read_to_string(lean_path).map_err(|e| format!("read {:?}: {}", lean_path, e))?;
    let marker = format!("def {}", def_name);
    let start = txt
        .find(&marker)
        .ok_or_else(|| format!("Could not find '{}' in {:?}", marker, lean_path))?;
    let rest = &txt[start..];
    let lb = rest
        .find('[')
        .ok_or_else(|| format!("No '[' for '{}' in {:?}", def_name, lean_path))?;
    let rb = rest[lb..]
        .find(']')
        .ok_or_else(|| format!("No ']' for '{}' in {:?}", def_name, lean_path))?;
    let inner = &rest[lb + 1..lb + rb];
    let mut out = Vec::new();
    let mut idx = 0usize;
    while let Some(ob) = inner[idx..].find('{') {
        let s = idx + ob + 1;
        let cb = inner[s..].find('}').ok_or("unclosed '{' in CellCapEntry")?;
        let item = &inner[s..s + cb];
        let mut r_val = None;
        let mut a_val = None;
        let mut mg_val = None;
        for part in item.split(',') {
            let p = part.trim();
            if let Some(rest_p) = p.strip_prefix("r") {
                if let Some(eq) = rest_p.find(":=") {
                    r_val = rest_p[eq + 2..].trim().parse::<usize>().ok();
                }
            } else if let Some(rest_p) = p.strip_prefix("a") {
                if let Some(eq) = rest_p.find(":=") {
                    a_val = rest_p[eq + 2..].trim().parse::<usize>().ok();
                }
            } else if let Some(rest_p) = p.strip_prefix("maxg") {
                if let Some(eq) = rest_p.find(":=") {
                    mg_val = rest_p[eq + 2..].trim().parse::<u64>().ok();
                }
            }
        }
        if let (Some(r), Some(a), Some(mg)) = (r_val, a_val, mg_val) {
            out.push((r, a, mg));
        }
        idx = s + cb + 1;
    }
    Ok(out)
}

fn load_genum_n2_caps(sieve_dir: &Path, n: usize) -> Result<HashMap<(usize, usize), u64>, String> {
    let gc_path = sieve_dir.join("GenumCaps.lean");
    let def_name = match n {
        17 => "genumCaps17_clean",
        18 => "genumCaps18_SetII",
        19 => "genumCaps19",
        20 => "genumCaps20",
        _ => return Err(format!("Unsupported n={}", n)),
    };
    let mut entries = parse_cell_cap_list(&gc_path, def_name)?;
    // W15/W16 extras
    match n {
        18 => {
            entries.push((6, 11, 36249));
            entries.push((6, 12, 36249));
            entries.push((6, 13, 38999));
        }
        20 => {
            entries.push((6, 12, 35999));
        }
        _ => {}
    }
    let mut mp: HashMap<(usize, usize), u64> = HashMap::new();
    for (r, a, mg) in entries {
        mp.insert((r, a), mg);
    }
    // W15/W16 overrides
    let w1516_ovs: &[(usize, usize, u64)] = match n {
        17 => &[
            (5, 7, 272), (5, 8, 669), (5, 9, 1021), (5, 10, 1149),
            (5, 11, 1349), (5, 12, 1406), (6, 8, 8199), (6, 9, 17499), (6, 10, 27999),
        ],
        18 => &[
            (5, 8, 418), (5, 9, 559), (5, 10, 829), (5, 11, 999), (5, 12, 999),
            (6, 8, 5699), (6, 9, 13399), (6, 10, 18249), (6, 11, 24149), (7, 9, 149999),
        ],
        19 => &[
            (5, 9, 432), (5, 10, 574), (5, 11, 739),
            (6, 8, 4096), (6, 9, 10299), (6, 10, 14499), (6, 11, 19199), (7, 9, 149999),
        ],
        20 => &[
            (6, 8, 4096), (6, 9, 10299), (6, 10, 14499), (6, 11, 19199), (7, 9, 149999),
        ],
        _ => &[],
    };
    for &(r, a, v) in w1516_ovs {
        if mp.contains_key(&(r, a)) {
            mp.insert((r, a), v);
        }
    }
    // Wave N2 overrides (`GenumCapsN2`)
    let n2_ovs: &[(usize, usize, u64)] = match n {
        17 => &[(5, 10, 1140), (5, 11, 1287), (5, 13, 1553), (6, 9, 15299)],
        18 => &[(5, 11, 839), (5, 13, 1009), (5, 14, 1009), (6, 9, 11699), (6, 10, 15999), (6, 11, 18799)],
        19 => &[(6, 10, 12699), (6, 11, 16299)],
        20 => &[(6, 9, 8999), (6, 10, 12699), (6, 11, 14999)],
        _ => &[],
    };
    for &(r, a, v) in n2_ovs {
        mp.insert((r, a), v);
    }
    Ok(mp)
}

pub fn build_n2_caps(
    sieve_dir: &Path,
    n: usize,
    r_hi: usize,
    cli_overrides: &[(usize, usize, u128)],
) -> Result<(HashMap<(usize, usize), u128>, Vec<(usize, usize, u128)>), String> {
    let v3_txt = fs::read_to_string(sieve_dir.join("RelationCapsSpecConeV3.lean"))
        .map_err(|e| format!("read RelationCapsSpecConeV3.lean: {}", e))?;
    let sc3 = parse_match_lookup_caps(&v3_txt, &format!("scCapConeV3_{}", n))?;
    let hi_txt = fs::read_to_string(sieve_dir.join("SpecConeV5Shards").join("HiRank.lean"))
        .map_err(|e| format!("read HiRank.lean: {}", e))?;
    let hi = parse_match_lookup_caps(&hi_txt, &format!("scCapHi_{}", n))?;
    let r67 = parse_v5_r67_caps(sieve_dir, n)?;
    let gm_u64 = load_genum_n2_caps(sieve_dir, n)?;
    let mut gm: HashMap<(usize, usize), u128> = gm_u64
        .into_iter()
        .map(|(k, v)| (k, v as u128))
        .collect();
    for &(r, a, v) in cli_overrides {
        gm.insert((r, a), v);
    }

    let mut caps: HashMap<(usize, usize), u128> = HashMap::new();
    let mut active: Vec<(usize, usize, u128)> = Vec::new();
    for r in 1..=r_hi {
        for a in (r + 1)..=n {
            let c_v3: u128 = if r <= 11 {
                *sc3.get(&(r, a)).unwrap_or(&0) as u128
            } else {
                (a as u128).saturating_pow(r as u32)
            };
            let mut c_v5 = c_v3;
            if (12..=13).contains(&r) {
                if let Some(&hv) = hi.get(&(r, a)) {
                    c_v5 = c_v5.min(hv as u128);
                }
            }
            if (6..=7).contains(&r) {
                if let Some(&rv) = r67.get(&(r, a)) {
                    c_v5 = c_v5.min(rv as u128);
                }
            }
            let g_val = *gm.get(&(r, a)).unwrap_or(&c_v5);
            let d = c_v5.min(g_val);
            caps.insert((r, a), d);
            if d > 0 {
                active.push((r, a, d));
            }
        }
    }
    Ok((caps, active))
}

pub fn pareto_dedup_cells(n: usize, active_cells: &[(usize, usize, u128)]) -> Vec<(usize, usize, u128)> {
    let mut by_rs: HashMap<(usize, usize), u128> = HashMap::new();
    for &(r, a, d) in active_cells {
        let s_max = n - a;
        let ent = by_rs.entry((r, s_max)).or_insert(0);
        if d > *ent {
            *ent = d;
        }
    }
    let raw: Vec<(usize, usize, u128)> = by_rs.into_iter().map(|((r, s), d)| (r, s, d)).collect();
    let mut out = Vec::new();
    for (i, &(r2, s2, d2)) in raw.iter().enumerate() {
        let dominated = raw.iter().enumerate().any(|(j, &(r1, s1, d1))| {
            i != j && r1 == r2 && s1 >= s2 && d1 >= d2 && (s1, d1) > (s2, d2)
        });
        if !dominated {
            out.push((r2, s2, d2));
        }
    }
    out.sort();
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapPreset {
    pub name: &'static str,
    pub k: usize,
    pub r_hi: Option<usize>,
    pub caps_mod: &'static str,
    pub caps_ident: &'static str,
    pub v5_mod: &'static str,
    pub v5_def: &'static str,
    pub v5_sound: &'static str,
    pub overrides: Vec<(usize, usize, u128)>,
}

impl CapPreset {
    pub fn from_name(raw: &str) -> Result<Self, String> {
        let trimmed = raw.trim();
        let norm = trimmed
            .strip_prefix("LonelyRunner.Sieve.")
            .unwrap_or(trimmed);
        match norm.to_ascii_uppercase().as_str() {
            "K21_V6EXT" | "K21_702_V6EXT" | "SPECCONEV6EXT_K21" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (9..=20).map(|a| (5, a, 199)).collect();
                overrides.extend_from_slice(&[
                    (6, 7, 749),
                    (6, 9, 8155),
                    (6, 13, 17100),
                    (6, 14, 18500),
                    (6, 15, 19200),
                    (6, 16, 19200),
                    (6, 17, 20800),
                    (6, 18, 20800),
                    (6, 19, 21500),
                    (6, 20, 23105),
                    (7, 10, 235500),
                    (7, 11, 265000),
                    (7, 12, 295000),
                    (7, 13, 295000),
                    (7, 14, 295000),
                    (7, 15, 295000),
                    (7, 16, 335000),
                    (7, 17, 360000),
                    (7, 18, 360000),
                    (7, 19, 405000),
                    (7, 20, 445000),
                    (14, 15, 468_163_596_102_345),
                    (14, 16, 723_265_084_998_885),
                    (14, 17, 2_598_367_458_869_325),
                    (14, 18, 2_944_816_453_385_235),
                    (14, 19, 3_291_265_447_901_145),
                    (14, 20, 12_844_887_451_171_875),
                ]);
                Ok(CapPreset {
                    name: "K21_V6EXT",
                    k: 21,
                    r_hi: Some(15),
                    caps_mod: "GenumCapsN2_K21_702",
                    caps_ident: "genumCaps20_n2_k21_702",
                    v5_mod: "SpecConeV6R6Ext",
                    v5_def: "scCapConeV6Ext_20Full",
                    v5_sound: "scCapConeV6Ext_20Full_sound",
                    overrides,
                })
            }
            "K21_V6" | "K21_702_V6" | "SPECCONEV6_K21" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (9..=20).map(|a| (5, a, 199)).collect();
                overrides.extend_from_slice(&[
                    (6, 7, 749),
                    (6, 9, 8155),
                    (6, 13, 19200),
                    (6, 14, 19200),
                    (6, 15, 19200),
                    (6, 16, 19200),
                    (6, 17, 20800),
                    (6, 18, 20800),
                    (6, 19, 21500),
                    (6, 20, 23105),
                    (7, 10, 235500),
                    (7, 11, 265000),
                    (7, 12, 295000),
                    (7, 13, 295000),
                    (7, 14, 295000),
                    (7, 15, 295000),
                    (7, 16, 335000),
                    (7, 17, 360000),
                    (7, 18, 360000),
                    (7, 19, 405000),
                    (7, 20, 445000),
                ]);
                Ok(CapPreset {
                    name: "K21_V6",
                    k: 21,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K21_702",
                    caps_ident: "genumCaps20_n2_k21_702",
                    v5_mod: "SpecConeV6R7",
                    v5_def: "scCapConeV6_20Full",
                    v5_sound: "scCapConeV6_20Full_sound",
                    overrides,
                })
            }
            "K21_702" | "GENUMCAPSN2_K21_702" | "GENUMCAPS20_N2_K21_702" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (9..=20).map(|a| (5, a, 199)).collect();
                overrides.push((6, 7, 749));
                overrides.push((6, 9, 8155));
                overrides.push((6, 15, 21000));
                overrides.push((6, 16, 21000));
                overrides.push((6, 17, 23500));
                overrides.push((6, 18, 23500));
                overrides.push((6, 19, 25312));
                overrides.push((6, 20, 25312));
                Ok(CapPreset {
                    name: "K21_702",
                    k: 21,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K21_702",
                    caps_ident: "genumCaps20_n2_k21_702",
                    v5_mod: "SpecConeV5R6K21",
                    v5_def: "scCapConeV5K21_20Full",
                    v5_sound: "scCapConeV5K21_20Full_sound",
                    overrides,
                })
            }
            "K21_R5_199" | "GENUMCAPSN2_K21_R5_199" | "GENUMCAPS20_N2_R5_199" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (9..=20).map(|a| (5, a, 199)).collect();
                overrides.push((6, 19, 30000));
                overrides.push((6, 20, 30000));
                Ok(CapPreset {
                    name: "K21_R5_199",
                    k: 21,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K21_R5_199",
                    caps_ident: "genumCaps20_n2_r5_199",
                    v5_mod: "SpecConeV5R6Hi",
                    v5_def: "scCapConeV5Hi_20Full",
                    v5_sound: "scCapConeV5Hi_20Full_sound",
                    overrides,
                })
            }
            "K21_R5_329" | "GENUMCAPSN2_K21_R5_329" | "GENUMCAPS20_N2_R5_329" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (10..=20).map(|a| (5, a, 329)).collect();
                overrides.push((6, 19, 30000));
                overrides.push((6, 20, 30000));
                Ok(CapPreset {
                    name: "K21_R5_329",
                    k: 21,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K21_R5_329",
                    caps_ident: "genumCaps20_n2_r5_329",
                    v5_mod: "SpecConeV5R6Hi",
                    v5_def: "scCapConeV5Hi_20Full",
                    v5_sound: "scCapConeV5Hi_20Full_sound",
                    overrides,
                })
            }
            "K20_V6EXT" | "K20_611_V6EXT" | "SPECCONEV6EXT_K20" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (8..=19).map(|a| (5, a, 199)).collect();
                overrides.extend_from_slice(&[
                    (6, 9, 7560),
                    (6, 12, 18050),
                    (6, 13, 19050),
                    (6, 14, 19800),
                    (6, 15, 20100),
                    (6, 16, 20100),
                    (6, 17, 22500),
                    (6, 18, 22500),
                    (6, 19, 25150),
                    (7, 10, 239500),
                    (7, 11, 265000),
                    (7, 12, 305000),
                    (7, 13, 305000),
                    (7, 14, 315000),
                    (7, 15, 320000),
                    (7, 16, 350000),
                    (7, 17, 390000),
                    (7, 18, 390000),
                    (7, 19, 435000),
                ]);
                Ok(CapPreset {
                    name: "K20_V6EXT",
                    k: 20,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K20_611",
                    caps_ident: "genumCaps19_n2_k20_611",
                    v5_mod: "SpecConeV6R6Ext",
                    v5_def: "scCapConeV6Ext_19Full",
                    v5_sound: "scCapConeV6Ext_19Full_sound",
                    overrides,
                })
            }
            "K20_V6" | "K20_611_V6" | "SPECCONEV6_K20" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (8..=19).map(|a| (5, a, 199)).collect();
                overrides.extend_from_slice(&[
                    (6, 9, 7560),
                    (6, 13, 20100),
                    (6, 14, 20100),
                    (6, 15, 20100),
                    (6, 16, 20100),
                    (6, 17, 22500),
                    (6, 18, 22500),
                    (6, 19, 25150),
                    (7, 10, 239500),
                    (7, 11, 265000),
                    (7, 12, 305000),
                    (7, 13, 305000),
                    (7, 14, 315000),
                    (7, 15, 320000),
                    (7, 16, 350000),
                    (7, 17, 390000),
                    (7, 18, 390000),
                    (7, 19, 435000),
                ]);
                Ok(CapPreset {
                    name: "K20_V6",
                    k: 20,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K20_611",
                    caps_ident: "genumCaps19_n2_k20_611",
                    v5_mod: "SpecConeV6R7",
                    v5_def: "scCapConeV6_19Full",
                    v5_sound: "scCapConeV6_19Full_sound",
                    overrides,
                })
            }
            "K20_611" | "GENUMCAPSN2_K20_611" | "GENUMCAPS19_N2_K20_611" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (8..=19).map(|a| (5, a, 199)).collect();
                overrides.push((6, 9, 7560));
                overrides.push((6, 15, 24000));
                overrides.push((6, 16, 24000));
                overrides.push((6, 17, 26000));
                overrides.push((6, 18, 28500));
                overrides.push((6, 19, 28500));
                Ok(CapPreset {
                    name: "K20_611",
                    k: 20,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K20_611",
                    caps_ident: "genumCaps19_n2_k20_611",
                    v5_mod: "SpecConeV5R6K20",
                    v5_def: "scCapConeV5K20_19Full",
                    v5_sound: "scCapConeV5K20_19Full_sound",
                    overrides,
                })
            }
            "K20_R5_199" | "GENUMCAPSN2_K20_R5_199" | "GENUMCAPS19_N2_R5_199" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (8..=19).map(|a| (5, a, 199)).collect();
                overrides.push((6, 18, 35000));
                overrides.push((6, 19, 35000));
                Ok(CapPreset {
                    name: "K20_R5_199",
                    k: 20,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K20_R5_199",
                    caps_ident: "genumCaps19_n2_r5_199",
                    v5_mod: "SpecConeV5R6Hi",
                    v5_def: "scCapConeV5Hi_19Full",
                    v5_sound: "scCapConeV5Hi_19Full_sound",
                    overrides,
                })
            }
            "K20_R5_329" | "GENUMCAPSN2_K20_R5_329" | "GENUMCAPS19_N2_R5_329" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (9..=19).map(|a| (5, a, 329)).collect();
                overrides.push((6, 18, 35000));
                overrides.push((6, 19, 35000));
                Ok(CapPreset {
                    name: "K20_R5_329",
                    k: 20,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K20_R5_329",
                    caps_ident: "genumCaps19_n2_r5_329",
                    v5_mod: "SpecConeV5R6Hi",
                    v5_def: "scCapConeV5Hi_19Full",
                    v5_sound: "scCapConeV5Hi_19Full_sound",
                    overrides,
                })
            }
            "K19_V6" | "K19_529_V6" | "SPECCONEV6_K19" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (8..=18).map(|a| (5, a, 329)).collect();
                overrides.extend_from_slice(&[
                    (6, 9, 8366),
                    (6, 12, 22200),
                    (6, 13, 22500),
                    (6, 14, 22500),
                    (6, 15, 22600),
                    (6, 16, 24400),
                    (6, 17, 27600),
                    (6, 18, 31300),
                    (7, 11, 300200),
                    (7, 12, 328100),
                    (7, 13, 328100),
                    (7, 14, 345000),
                    (7, 15, 360000),
                    (7, 16, 405000),
                    (7, 17, 455000),
                    (7, 18, 535000),
                ]);
                Ok(CapPreset {
                    name: "K19_V6",
                    k: 19,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K19_529",
                    caps_ident: "genumCaps18_n2_529",
                    v5_mod: "SpecConeV6R7",
                    v5_def: "scCapConeV6_18Full",
                    v5_sound: "scCapConeV6_18Full_sound",
                    overrides,
                })
            }
            "K19_529" | "GENUMCAPSN2_K19_529" | "GENUMCAPS18_N2_529" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (8..=18).map(|a| (5, a, 329)).collect();
                overrides.push((6, 9, 8366));
                overrides.push((6, 15, 32058));
                overrides.push((6, 17, 48318));
                Ok(CapPreset {
                    name: "K19_529",
                    k: 19,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K19_529",
                    caps_ident: "genumCaps18_n2_529",
                    v5_mod: "SpecConeV5R6K19",
                    v5_def: "scCapConeV5K19_18Full",
                    v5_sound: "scCapConeV5K19_18Full_sound",
                    overrides,
                })
            }
            "K19_532" | "K19_R5_549" | "GENUMCAPSN2_K19_532" | "GENUMCAPS18_N2_532" => {
                let mut overrides: Vec<(usize, usize, u128)> =
                    (9..=18).map(|a| (5, a, 549)).collect();
                overrides.push((6, 9, 10499));
                Ok(CapPreset {
                    name: "K19_532",
                    k: 19,
                    r_hi: None,
                    caps_mod: "GenumCapsN2_K19_532",
                    caps_ident: "genumCaps18_n2_532",
                    v5_mod: "RelationCapsSpecConeV5",
                    v5_def: "scCapConeV5_18Full",
                    v5_sound: "scCapConeV5_18Full_sound",
                    overrides,
                })
            }
            _ => Err(format!(
                "Unknown cap preset '{}' (expected K19_V6, K19_529, K19_532, K20_V6EXT, K20_V6, K20_611, K20_R5_199, K20_R5_329, K21_V6EXT, K21_V6, K21_702, K21_R5_329, or K21_R5_199)",
                raw
            )),
        }
    }

    pub fn for_caps_mod_or_ident(caps_mod: Option<&str>, caps_ident: Option<&str>) -> Option<Self> {
        if let Some(m) = caps_mod {
            if let Ok(p) = Self::from_name(m) {
                return Some(p);
            }
        }
        if let Some(id) = caps_ident {
            if let Ok(p) = Self::from_name(id) {
                return Some(p);
            }
        }
        None
    }
}

pub fn parse_cap_overrides(spec: &str) -> Result<Vec<(usize, usize, u128)>, String> {
    let mut out = Vec::new();
    for part in spec.split(';') {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        let (lhs, rhs) = p
            .split_once('=')
            .ok_or_else(|| format!("Invalid cap-override '{}' (expected r,a=val)", p))?;
        let (rs, as_) = lhs
            .split_once(',')
            .ok_or_else(|| format!("Invalid cap-override '{}' (expected r,a=val)", p))?;
        let r: usize = rs.trim().parse().map_err(|_| format!("bad r in '{}'", p))?;
        let a: usize = as_.trim().parse().map_err(|_| format!("bad a in '{}'", p))?;
        let val: u128 = rhs.trim().parse().map_err(|_| format!("bad val in '{}'", p))?;
        out.push((r, a, val));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_stage1_ge_per_k() {
        let legacy = vec![
            (1, BigRat::from_i128(1, 500)),
            (2, BigRat::from_i128(1, 500)),
            (3, BigRat::from_i128(1, 200)),
        ];
        let split_ge = vec![
            (3, BigRat::from_i128(1, 1000)),
            (3, BigRat::from_i128(1, 200)),
            (4, BigRat::from_i128(1, 100)),
        ];

        assert_eq!(KConfig::for_k(18).unwrap().default_stage1_ge, legacy);
        assert_eq!(KConfig::for_k(19).unwrap().default_stage1_ge, split_ge);
        assert_eq!(KConfig::for_k(20).unwrap().default_stage1_ge, split_ge);
        assert_eq!(KConfig::for_k(21).unwrap().default_stage1_ge, split_ge);
    }

    #[test]
    fn cap_presets_k21_and_k20_r5_329() {
        let p21_702 = CapPreset::from_name("K21_702").unwrap();
        assert_eq!(p21_702.k, 21);
        assert_eq!(p21_702.caps_mod, "GenumCapsN2_K21_702");
        assert_eq!(p21_702.caps_ident, "genumCaps20_n2_k21_702");
        assert_eq!(p21_702.v5_mod, "SpecConeV5R6K21");
        assert_eq!(p21_702.v5_def, "scCapConeV5K21_20Full");
        assert_eq!(p21_702.v5_sound, "scCapConeV5K21_20Full_sound");
        assert_eq!(p21_702.overrides.len(), 20);
        assert_eq!(p21_702.overrides[0], (5, 9, 199));
        assert_eq!(p21_702.overrides[11], (5, 20, 199));
        assert_eq!(p21_702.overrides[12], (6, 7, 749));
        assert_eq!(p21_702.overrides[13], (6, 9, 8155));
        assert_eq!(p21_702.overrides[14], (6, 15, 21000));
        assert_eq!(p21_702.overrides[19], (6, 20, 25312));
        assert_eq!(
            CapPreset::from_name("LonelyRunner.Sieve.GenumCapsN2_K21_702").unwrap(),
            p21_702
        );

        let p21_199 = CapPreset::from_name("K21_R5_199").unwrap();
        assert_eq!(p21_199.k, 21);
        assert_eq!(p21_199.caps_mod, "GenumCapsN2_K21_R5_199");
        assert_eq!(p21_199.caps_ident, "genumCaps20_n2_r5_199");
        assert_eq!(p21_199.v5_mod, "SpecConeV5R6Hi");
        assert_eq!(p21_199.v5_def, "scCapConeV5Hi_20Full");
        assert_eq!(p21_199.v5_sound, "scCapConeV5Hi_20Full_sound");
        assert_eq!(p21_199.overrides.len(), 14);
        assert_eq!(p21_199.overrides[0], (5, 9, 199));
        assert_eq!(p21_199.overrides[11], (5, 20, 199));
        assert_eq!(p21_199.overrides[12], (6, 19, 30000));
        assert_eq!(p21_199.overrides[13], (6, 20, 30000));

        let p21 = CapPreset::from_name("K21_R5_329").unwrap();
        assert_eq!(p21.k, 21);
        assert_eq!(p21.caps_mod, "GenumCapsN2_K21_R5_329");
        assert_eq!(p21.caps_ident, "genumCaps20_n2_r5_329");
        assert_eq!(p21.v5_mod, "SpecConeV5R6Hi");
        assert_eq!(p21.v5_def, "scCapConeV5Hi_20Full");
        assert_eq!(p21.v5_sound, "scCapConeV5Hi_20Full_sound");
        assert_eq!(p21.overrides.len(), 13);
        assert_eq!(p21.overrides.first(), Some(&(5, 10, 329)));
        assert_eq!(p21.overrides[10], (5, 20, 329));
        assert_eq!(p21.overrides[11], (6, 19, 30000));
        assert_eq!(p21.overrides[12], (6, 20, 30000));
        assert_eq!(
            CapPreset::from_name("LonelyRunner.Sieve.GenumCapsN2_K21_R5_329").unwrap(),
            p21
        );

        let p20 = CapPreset::from_name("K20_R5_329").unwrap();
        assert_eq!(p20.k, 20);
        assert_eq!(p20.caps_mod, "GenumCapsN2_K20_R5_329");
        assert_eq!(p20.caps_ident, "genumCaps19_n2_r5_329");
        assert_eq!(p20.v5_mod, "SpecConeV5R6Hi");
        assert_eq!(p20.v5_def, "scCapConeV5Hi_19Full");
        assert_eq!(p20.v5_sound, "scCapConeV5Hi_19Full_sound");
        assert_eq!(p20.overrides.len(), 13);
        assert_eq!(p20.overrides.first(), Some(&(5, 9, 329)));
        assert_eq!(p20.overrides[10], (5, 19, 329));
        assert_eq!(p20.overrides[11], (6, 18, 35000));
        assert_eq!(p20.overrides[12], (6, 19, 35000));
        assert_eq!(
            CapPreset::from_name("LonelyRunner.Sieve.GenumCapsN2_K20_R5_329").unwrap(),
            p20
        );

        let p20_199 = CapPreset::from_name("K20_R5_199").unwrap();
        assert_eq!(p20_199.k, 20);
        assert_eq!(p20_199.caps_mod, "GenumCapsN2_K20_R5_199");
        assert_eq!(p20_199.caps_ident, "genumCaps19_n2_r5_199");
        assert_eq!(p20_199.v5_mod, "SpecConeV5R6Hi");
        assert_eq!(p20_199.v5_def, "scCapConeV5Hi_19Full");
        assert_eq!(p20_199.v5_sound, "scCapConeV5Hi_19Full_sound");
        assert_eq!(p20_199.overrides.len(), 14);
        assert_eq!(p20_199.overrides.first(), Some(&(5, 8, 199)));
        assert_eq!(p20_199.overrides[11], (5, 19, 199));
        assert_eq!(p20_199.overrides[12], (6, 18, 35000));
        assert_eq!(p20_199.overrides[13], (6, 19, 35000));
        assert_eq!(
            CapPreset::from_name("LonelyRunner.Sieve.GenumCapsN2_K20_R5_199").unwrap(),
            p20_199
        );

        let p20_611 = CapPreset::from_name("K20_611").unwrap();
        assert_eq!(p20_611.k, 20);
        assert_eq!(p20_611.caps_mod, "GenumCapsN2_K20_611");
        assert_eq!(p20_611.caps_ident, "genumCaps19_n2_k20_611");
        assert_eq!(p20_611.v5_mod, "SpecConeV5R6K20");
        assert_eq!(p20_611.v5_def, "scCapConeV5K20_19Full");
        assert_eq!(p20_611.v5_sound, "scCapConeV5K20_19Full_sound");
        assert_eq!(p20_611.overrides.len(), 18);
        assert_eq!(p20_611.overrides[0], (5, 8, 199));
        assert_eq!(p20_611.overrides[11], (5, 19, 199));
        assert_eq!(p20_611.overrides[12], (6, 9, 7560));
        assert_eq!(p20_611.overrides[13], (6, 15, 24000));
        assert_eq!(p20_611.overrides[14], (6, 16, 24000));
        assert_eq!(p20_611.overrides[15], (6, 17, 26000));
        assert_eq!(p20_611.overrides[16], (6, 18, 28500));
        assert_eq!(p20_611.overrides[17], (6, 19, 28500));
        assert_eq!(
            CapPreset::from_name("LonelyRunner.Sieve.GenumCapsN2_K20_611").unwrap(),
            p20_611
        );

        let p19 = CapPreset::from_name("K19_532").unwrap();
        assert_eq!(p19.k, 19);
        assert_eq!(p19.caps_mod, "GenumCapsN2_K19_532");
        assert_eq!(p19.caps_ident, "genumCaps18_n2_532");
        assert_eq!(p19.v5_mod, "RelationCapsSpecConeV5");
        assert_eq!(p19.v5_def, "scCapConeV5_18Full");
        assert_eq!(p19.v5_sound, "scCapConeV5_18Full_sound");
        assert_eq!(p19.overrides.len(), 11);
        assert_eq!(p19.overrides.first(), Some(&(5, 9, 549)));
        assert_eq!(p19.overrides[9], (5, 18, 549));
        assert_eq!(p19.overrides[10], (6, 9, 10499));
        assert_eq!(
            CapPreset::from_name("LonelyRunner.Sieve.GenumCapsN2_K19_532").unwrap(),
            p19
        );

        let p19_529 = CapPreset::from_name("K19_529").unwrap();
        assert_eq!(p19_529.k, 19);
        assert_eq!(p19_529.caps_mod, "GenumCapsN2_K19_529");
        assert_eq!(p19_529.caps_ident, "genumCaps18_n2_529");
        assert_eq!(p19_529.v5_mod, "SpecConeV5R6K19");
        assert_eq!(p19_529.v5_def, "scCapConeV5K19_18Full");
        assert_eq!(p19_529.v5_sound, "scCapConeV5K19_18Full_sound");
        assert_eq!(p19_529.overrides.len(), 14);
        assert_eq!(p19_529.overrides[0], (5, 8, 329));
        assert_eq!(p19_529.overrides[10], (5, 18, 329));
        assert_eq!(p19_529.overrides[11], (6, 9, 8366));
        assert_eq!(p19_529.overrides[12], (6, 15, 32058));
        assert_eq!(p19_529.overrides[13], (6, 17, 48318));
        assert_eq!(
            CapPreset::from_name("LonelyRunner.Sieve.GenumCapsN2_K19_529").unwrap(),
            p19_529
        );
    }

    #[test]
    fn cap_presets_v6_k19_to_k21() {
        let p19 = CapPreset::from_name("K19_V6").unwrap();
        assert_eq!(p19.name, "K19_V6");
        assert_eq!(p19.k, 19);
        assert_eq!(p19.caps_mod, "GenumCapsN2_K19_529");
        assert_eq!(p19.caps_ident, "genumCaps18_n2_529");
        assert_eq!(p19.v5_mod, "SpecConeV6R7");
        assert_eq!(p19.v5_def, "scCapConeV6_18Full");
        assert_eq!(p19.v5_sound, "scCapConeV6_18Full_sound");
        assert_eq!(p19.overrides.len(), 11 + 1 + 7 + 8);
        assert!(p19.overrides.contains(&(5, 8, 329)));
        assert!(p19.overrides.contains(&(5, 18, 329)));
        assert!(p19.overrides.contains(&(6, 9, 8366)));
        assert!(p19.overrides.contains(&(6, 12, 22200)));
        assert!(p19.overrides.contains(&(6, 15, 22600)));
        assert!(p19.overrides.contains(&(6, 18, 31300)));
        assert!(p19.overrides.contains(&(7, 11, 300200)));
        assert!(p19.overrides.contains(&(7, 18, 535000)));
        assert_eq!(CapPreset::from_name("k19_529_v6").unwrap(), p19);

        let p20 = CapPreset::from_name("K20_V6").unwrap();
        assert_eq!(p20.name, "K20_V6");
        assert_eq!(p20.k, 20);
        assert_eq!(p20.caps_mod, "GenumCapsN2_K20_611");
        assert_eq!(p20.caps_ident, "genumCaps19_n2_k20_611");
        assert_eq!(p20.v5_mod, "SpecConeV6R7");
        assert_eq!(p20.v5_def, "scCapConeV6_19Full");
        assert_eq!(p20.v5_sound, "scCapConeV6_19Full_sound");
        assert_eq!(p20.overrides.len(), 12 + 1 + 7 + 10);
        assert!(p20.overrides.contains(&(5, 8, 199)));
        assert!(p20.overrides.contains(&(5, 19, 199)));
        assert!(p20.overrides.contains(&(6, 9, 7560)));
        assert!(p20.overrides.contains(&(6, 13, 20100)));
        assert!(p20.overrides.contains(&(6, 19, 25150)));
        assert!(p20.overrides.contains(&(7, 10, 239500)));
        assert!(p20.overrides.contains(&(7, 19, 435000)));
        assert_eq!(CapPreset::from_name("k20_611_v6").unwrap(), p20);

        let p21 = CapPreset::from_name("K21_V6").unwrap();
        assert_eq!(p21.name, "K21_V6");
        assert_eq!(p21.k, 21);
        assert_eq!(p21.caps_mod, "GenumCapsN2_K21_702");
        assert_eq!(p21.caps_ident, "genumCaps20_n2_k21_702");
        assert_eq!(p21.v5_mod, "SpecConeV6R7");
        assert_eq!(p21.v5_def, "scCapConeV6_20Full");
        assert_eq!(p21.v5_sound, "scCapConeV6_20Full_sound");
        assert_eq!(p21.overrides.len(), 12 + 2 + 8 + 11);
        assert!(p21.overrides.contains(&(5, 9, 199)));
        assert!(p21.overrides.contains(&(5, 20, 199)));
        assert!(p21.overrides.contains(&(6, 7, 749)));
        assert!(p21.overrides.contains(&(6, 9, 8155)));
        assert!(p21.overrides.contains(&(6, 13, 19200)));
        assert!(p21.overrides.contains(&(6, 19, 21500)));
        assert!(p21.overrides.contains(&(6, 20, 23105)));
        assert!(p21.overrides.contains(&(7, 10, 235500)));
        assert!(p21.overrides.contains(&(7, 20, 445000)));
        assert_eq!(CapPreset::from_name("k21_702_v6").unwrap(), p21);

        // Verify all 22 r=6 and 29 r=7 V6 caps are strictly <= baseline V5 caps in repo
        let sieve_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join("LonelyRunner")
            .join("Sieve");
        for (preset, n, r_hi) in [(&p19, 18usize, 13usize), (&p20, 19, 14), (&p21, 20, 14)] {
            let (caps, _) = build_n2_caps(&sieve_dir, n, r_hi, &preset.overrides).unwrap();
            for &(r, a, expected) in &preset.overrides {
                assert_eq!(
                    caps.get(&(r, a)),
                    Some(&expected),
                    "preset {} cap ({},{}) mismatch",
                    preset.name,
                    r,
                    a
                );
            }
        }
    }

    #[test]
    fn cap_presets_v6ext_k20_and_k21_and_r15_no_overflow() {
        let p20 = CapPreset::from_name("K20_V6EXT").unwrap();
        assert_eq!(p20.name, "K20_V6EXT");
        assert_eq!(p20.k, 20);
        assert_eq!(p20.r_hi, None);
        assert_eq!(p20.v5_mod, "SpecConeV6R6Ext");
        assert_eq!(p20.v5_def, "scCapConeV6Ext_19Full");
        assert_eq!(p20.v5_sound, "scCapConeV6Ext_19Full_sound");
        assert!(p20.overrides.contains(&(6, 12, 18050)));
        assert!(p20.overrides.contains(&(6, 13, 19050)));
        assert!(p20.overrides.contains(&(6, 14, 19800)));
        assert!(p20.overrides.contains(&(6, 19, 25150)));
        assert_eq!(CapPreset::from_name("k20_611_v6ext").unwrap(), p20);

        let p21 = CapPreset::from_name("K21_V6EXT").unwrap();
        assert_eq!(p21.name, "K21_V6EXT");
        assert_eq!(p21.k, 21);
        assert_eq!(p21.r_hi, Some(15));
        assert_eq!(p21.v5_mod, "SpecConeV6R6Ext");
        assert_eq!(p21.v5_def, "scCapConeV6Ext_20Full");
        assert_eq!(p21.v5_sound, "scCapConeV6Ext_20Full_sound");
        assert!(p21.overrides.contains(&(6, 13, 17100)));
        assert!(p21.overrides.contains(&(6, 14, 18500)));
        assert!(p21.overrides.contains(&(14, 15, 468_163_596_102_345)));
        assert!(p21.overrides.contains(&(14, 20, 12_844_887_451_171_875)));
        assert_eq!(CapPreset::from_name("specconev6ext_k21").unwrap(), p21);

        let sieve_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join("LonelyRunner")
            .join("Sieve");
        let (caps20, _) = build_n2_caps(&sieve_dir, 19, 14, &p20.overrides).unwrap();
        for &(r, a, expected) in &p20.overrides {
            assert_eq!(caps20.get(&(r, a)), Some(&expected));
        }
        let (caps21, _) = build_n2_caps(&sieve_dir, 20, 15, &p21.overrides).unwrap();
        for &(r, a, expected) in &p21.overrides {
            assert_eq!(caps21.get(&(r, a)), Some(&expected));
        }
        // Verify r=15, a=20 does NOT overflow u64: exact 20^15 = 32,768,000,000,000,000,000.
        assert_eq!(caps21.get(&(15, 20)), Some(&20u128.pow(15)));
        assert_eq!(base_lcm_for_n(17), 12_252_240);
        assert_eq!(base_lcm_for_n(18), 232_792_560);
        assert_eq!(base_lcm_for_n(19), 232_792_560);
        assert_eq!(base_lcm_for_n(20), 232_792_560);
    }
}
