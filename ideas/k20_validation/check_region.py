"""Rebuild the 625.60 candidate for W in [4/5,21/25] and run the Lean chunk checker."""
import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path
import n2_probe as probe

e = probe.e
PACK = """
fn main() {
    let sh = pack_one_shard(20, 0, true, 0);
    let (blob, bounds, _) = build_chunk_blob(&[&sh]);
    fs::write("one.cert", blob).unwrap();
    println!("{}", format_bounds_lean(&bounds));
}
"""


def check(region, tmp):
    b = F('625.60')
    cfg = e.K_CONFIGS[20]
    nq, cert = e.compute_nq_floor(cfg['D'], b)
    rd = dict(b_prior=F(628), b_round=b, b_scen=b-F(1,100), is_fine=True,
              is_final=True, is_boost=False, regions=[region])
    # The emitter normally replaces shard files, so isolate its entire output directory.
    old = e.SIEVE_DIR
    try:
        e.SIEVE_DIR = tmp/'LonelyRunner/Sieve'
        e.SIEVE_DIR.mkdir(parents=True)
        e.emit_k_n2_sharded(20,cfg,b,nq,cert,[rd],{})
    finally:
        e.SIEVE_DIR = old
    src = Path('scripts/pack_n2_certs.rs').read_text()
    assert src.count('fn main() {') == 1
    (tmp/'pack.rs').write_text(src.split('fn main() {')[0]+PACK)
    subprocess.run(['rustc','--edition','2024','-Awarnings','pack.rs','-o','pack'],
                   cwd=tmp,check=True)
    bounds = subprocess.check_output(['./pack'],cwd=tmp,text=True).strip()
    assert bounds == '[((4 / 5), (21 / 25))]'
    template = (old/'StagedCellsN2Delta20_N10a.lean').read_text()
    text = template.replace('CertData20/N10a.cert','one.cert').replace(
        '(some 635) (62799 / 100) 628 pddCtx_n2_19',
        f'(some 628) (62559 / 100) (3128 / 5) (some ({nq}, facs_n2_19))')
    assert '62559' in text and 'include_str "one.cert"' in text
    lines = [line.split(':=')[0]+':= '+bounds if line.startswith('def bounds_') else line
             for line in text.splitlines() if not line.startswith('-- cert-hash')]
    (tmp/'Pilot.lean').write_text('\n'.join(lines)+'\n')
    subprocess.run(['lake','env','lean',str(tmp/'Pilot.lean')],check=True)


if __name__ == '__main__':
    region = probe.solve(6,F('625.60'),False)
    with tempfile.TemporaryDirectory() as root:
        check(region,Path(root))
    print("Lean accepted the 0.80 to 0.84 chunk at 625.60")
