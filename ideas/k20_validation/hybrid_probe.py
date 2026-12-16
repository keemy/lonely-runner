"""Compare the CPU census recursion with a diagnostic U19 branch in a temporary copy."""
from pathlib import Path
import subprocess
import tempfile

source = Path('tools/solver/src/bin/lr_hybrid.rs').read_text()
cpu = source[:source.index('// Breakthrough B5: Purpose-Built GPU')]
before = cpu.index('        if may_be_tight', cpu.index('fn lift_full_recursive('))
branch = """
        if cfg.n == 19 && next_m >= 2081 && matches_u19(w_next, next_m) {
            *saw_tight = true;
            if outcome == LiftOutcome::Closed { outcome = LiftOutcome::TightOnly; }
            return true;
        }
"""
test = """
fn matches_u19(v: &[u32], q: u32) -> bool {
    v.iter().any(|&x| {
        let Some(inv) = mod_inv(x, q) else { return false };
        let mut w = v.iter().map(|&y| fold_mod(inv as u64 * y as u64, q as u64))
            .collect::<Vec<_>>();
        w.sort_unstable();
        w.into_iter().eq((1..=17u32).chain([19,36]))
    })
}
fn main() {
    let u = (1..=17u32).chain([19,36]).collect::<Vec<_>>();
    let mut count = 0;
    for p in 83u32..=251 {
        if !is_prime(p) { continue }
        let mut private = [false;19];
        for t in 1..=p/2 {
            let bad = (0..19).filter(|&i| (t*u[i]%p).min(p-t*u[i]%p)*20 < p)
                .collect::<Vec<_>>();
            assert!(!bad.is_empty());
            if bad.len() == 1 { private[bad[0]] = true; }
        }
        let tbl = PrimeTables::<u128>::new(19,p);
        let cfg = LiftCfg { n:19,p,max_e:6,q0:default_q0(19,p),strict_parity:false };
        for e in 1..=6 {
            assert!(!tbl.wshift.closes(19,e,&u));
            assert!(!is_tight_orbit_mod_q(&u,p<<e,e));
        }
        if !private.iter().all(|&x|x) { continue }
        let m = p<<6;
        let scaled = u.iter().rev().map(|x|m-5*x).collect::<Vec<_>>();
        assert!(matches_u19(&scaled,m));
        assert!(!matches_u19(&(1..=19u32).collect::<Vec<_>>(),m));
        let mut changed = u.clone();
        changed[18] = 35;
        assert!(!matches_u19(&changed,m));
        let mut survivor = None;
        let out = close_census_cover(&tbl,&cfg,&u,&mut vec![],&mut vec![vec![];7],
            &mut [0;256],&mut [0;256],&mut false,&mut survivor,None,&AtomicBool::new(false));
        if cfg!(patched) {
            assert_eq!(out, LiftOutcome::TightOnly);
            assert!(survivor.is_none());
        } else {
            assert_eq!(out, LiftOutcome::NonTightSurvivor);
            assert_eq!(survivor.as_ref(),Some(&u));
        }
        println!("{} {:?}",p,out);
        count += 1;
    }
    assert_eq!(count,10);
}
"""
with tempfile.TemporaryDirectory() as root:
    path = Path(root)/'census.rs'
    for edit in (False, True):
        path.write_text(cpu[:before]+(branch if edit else '')+cpu[before:]+test)
        exe = path.with_suffix('')
        args = ['--cfg', 'patched'] if edit else []
        subprocess.run(['rustc','-Awarnings','-O','--edition','2024',*args,str(path),'-o',str(exe)],check=True)
        subprocess.run([str(exe)],check=True)
