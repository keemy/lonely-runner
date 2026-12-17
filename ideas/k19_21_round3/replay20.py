"""Rebuild the 624.75 candidate for the difficult boost intervals and run the Lean chunk checker."""
import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path
import plateau as probe

from boost_retry import e
PACK = """
fn main() {
    let sh = pack_one_shard(20, 0, false, 0);
    let (blob, bounds, _) = build_chunk_blob(&[&sh]);
    fs::write("one.cert", blob).unwrap();
    println!("{}", format_bounds_lean(&bounds));
}
"""


def check(region, tmp):
    b = F('624.75')
    cfg = e.K_CONFIGS[20]
    nq, cert = e.compute_nq_floor(cfg['D'], b)
    rd = dict(b_prior=F(775), b_round=F(745), b_scen=F('744.9'), is_fine=False,
              is_final=False, is_boost=True, regions=region)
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
    assert bounds == '[((21 / 10), (51 / 20)), ((51 / 20), (31 / 10)), ((31 / 10), (19 / 5))]', bounds
    template = (old/'StagedCellsN2Delta20_625_B02.lean').read_text()
    text = template.replace('CertData20_625/B02.cert','one.cert').replace(
        'pddCtx_n2_19', f'(some ({nq}, facs_n2_19))')
    text = text.replace('capN2_19', '(fun r a => if r = 5 ∧ 12 ≤ a ∧ a ≤ 19 then 779 else capN2_19 r a)')
    assert 'then 779' in text
    assert str(nq) in text and 'include_str "one.cert"' in text
    lines = [line.split(':=')[0]+':= '+bounds if line.startswith('def bounds_') else line
             for line in text.splitlines() if not line.startswith('-- cert-hash')]
    (tmp/'Pilot.lean').write_text('\n'.join(lines)+'\n')
    subprocess.run(['lake','env','lean',str(tmp/'Pilot.lean')],check=True)


if __name__ == '__main__':
    probe.init(779)
    orig = e._solve_region_worker
    saved=[]
    def save(args):
        region=orig(args)
        saved.append(region)
        return region
    e._solve_region_worker=save
    for i in (9,10,11):
        if not probe.trial((779,i)):
            raise RuntimeError('failed to synthesize')
    with tempfile.TemporaryDirectory() as tmp:
        check(saved,Path(tmp))
    print('Lean accepted the three 624.75 boost regions under the 779 cap')
