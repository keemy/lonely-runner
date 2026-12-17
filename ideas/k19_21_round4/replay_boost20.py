"""Check three repaired 775 to 745 requests in one temporary Lean chunk."""
from screen import *
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,runpy
def build(i):
    e.GENUM_N2_OVERRIDES[19].update({(5,a):589 for a in range(11,20)})
    orig=e._solve_region_worker
    saved=[]
    def save(args):
        reg=orig(args)
        saved.append(reg)
        return reg
    e._solve_region_worker=save
    try:
        assert runpy.run_path('ideas/k20_round2/boost.py')['run']((20,(),F('621.5'),F(775),F(745),True,i,1))
        return saved[0]
    finally:e._solve_region_worker=orig
def check(regions,tmp):
    cfg=e.K_CONFIGS[20];b=F('621.5')
    nq,cert=e.compute_nq_floor(D,b)
    rd=dict(b_prior=F(775),b_round=F(745),b_scen=F('744.9'),is_fine=False,is_final=False,is_boost=True,regions=regions)
    old=e.SIEVE_DIR
    try:
        e.SIEVE_DIR=tmp/'LonelyRunner/Sieve'
        e.SIEVE_DIR.mkdir(parents=True)
        e.emit_k_n2_sharded(20,cfg,b,nq,cert,[rd],{})
    finally:e.SIEVE_DIR=old
    src=Path('scripts/pack_n2_certs.rs').read_text()
    assert src.count('fn main() {')==1
    (tmp/'pack.rs').write_text(src.split('fn main() {')[0]+'''
fn main() {
    let sh = pack_one_shard(20, 0, false, 0);
    let (blob, bounds, _) = build_chunk_blob(&[&sh]);
    fs::write("one.cert", blob).unwrap();
    println!("{}", format_bounds_lean(&bounds));
}
''')
    subprocess.run(['rustc','--edition','2024','-Awarnings','pack.rs','-o','pack'],cwd=tmp,check=True)
    bounds=subprocess.check_output(['./pack'],cwd=tmp,text=True).strip()
    want='[(1, (28 / 25)), ((28 / 25), (63 / 50)), ((7 / 4), (21 / 10))]'
    assert bounds==want,bounds
    text=(old/'StagedCellsN2Delta20_624_B02.lean').read_text().replace('CertData20_624/B02.cert','one.cert')
    text=text.replace('pddCtx_n2_19',f'(some ({nq}, facs_n2_19))')
    text=text.replace('capN2_19','(fun r a => if r = 5 ∧ 11 ≤ a ∧ a ≤ 19 then 589 else capN2_19 r a)')
    assert 'then 589' in text and str(nq) in text and 'include_str "one.cert"' in text
    lines=[line.split(':=')[0]+':= '+bounds if line.startswith('def bounds_') else line for line in text.splitlines() if not line.startswith('-- cert-hash')]
    (tmp/'Pilot.lean').write_text('\n'.join(lines)+'\n')
    print(bounds,flush=True)
    subprocess.run(['lake','env','lean',str(tmp/'Pilot.lean')],check=True)
    print('Lean accepted three repaired boost regions under the 589 cap',flush=True)
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=3) as ex:
        regions=list(ex.map(build,[4,5,8]))
    with TemporaryDirectory() as temp:check(regions,Path(temp))
