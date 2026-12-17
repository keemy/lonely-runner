"""Check all six repaired 920 to 860 requests in one temporary Lean chunk."""
from screen import *
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,runpy
def build(i):
    e.GENUM_N2_OVERRIDES[20].update({(5,a):539 for a in range(11,21)})
    e.GENUM_N2_OVERRIDES[20][5,10]=494
    orig=e._solve_region_worker
    saved=[]
    def save(args):
        reg=orig(args)
        saved.append(reg)
        return reg
    e._solve_region_worker=save
    try:
        assert runpy.run_path('ideas/k20_round2/boost.py')['run']((21,(),F('715.5'),F(920),F(860),True,i,1))
        return saved[0]
    finally:e._solve_region_worker=orig
def check(regions,tmp):
    cfg=e.K_CONFIGS[21];b=F('715.5')
    nq,cert=e.compute_nq_floor(D,b)
    rd=dict(b_prior=F(920),b_round=F(860),b_scen=F('859.9'),is_fine=False,is_final=False,is_boost=True,regions=regions)
    old=e.SIEVE_DIR
    try:
        e.SIEVE_DIR=tmp/'LonelyRunner/Sieve'
        e.SIEVE_DIR.mkdir(parents=True)
        e.emit_k_n2_sharded(21,cfg,b,nq,cert,[rd],{})
    finally:e.SIEVE_DIR=old
    src=Path('scripts/pack_n2_certs.rs').read_text()
    assert src.count('fn main() {')==1
    (tmp/'pack.rs').write_text(src.split('fn main() {')[0]+'''
fn main() {
    let sh = pack_one_shard(21, 0, false, 0);
    let sh2 = pack_one_shard(21, 0, false, 1);
    let (blob, bounds, _) = build_chunk_blob(&[&sh, &sh2]);
    fs::write("one.cert", blob).unwrap();
    println!("{}", format_bounds_lean(&bounds));
}
''')
    subprocess.run(['rustc','--edition','2024','-Awarnings','pack.rs','-o','pack'],cwd=tmp,check=True)
    bounds=subprocess.check_output(['./pack'],cwd=tmp,text=True).strip()
    want='[((31 / 10), (19 / 5)), ((19 / 5), (93 / 20)), ((93 / 20), (57 / 10)), ((57 / 10), 7), (7, (41 / 5)), ((41 / 5), 10)]'
    assert bounds==want,bounds
    text=(old/'StagedCellsN2Delta21_718_B01.lean').read_text().replace('CertData21_718/B01.cert','one.cert')
    text=text.replace('pddCtx_n2_20',f'(some ({nq}, facs_n2_20))')
    text=text.replace('capN2_20','(fun r a => if r = 5 ∧ a = 10 then 494 else if r = 5 ∧ 11 ≤ a ∧ a ≤ 20 then 539 else capN2_20 r a)')
    assert 'then 539' in text and str(nq) in text and 'include_str "one.cert"' in text
    lines=[line.split(':=')[0]+':= '+bounds if line.startswith('def bounds_') else line for line in text.splitlines() if not line.startswith('-- cert-hash')]
    (tmp/'Pilot.lean').write_text('\n'.join(lines)+'\n')
    print(bounds,flush=True)
    subprocess.run(['lake','env','lean',str(tmp/'Pilot.lean')],check=True)
    print('Lean accepted all six repaired boost regions under the 494/539 caps',flush=True)
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=3) as ex:
        regions=list(ex.map(build,range(11,17)))
    with TemporaryDirectory() as temp:check(regions,Path(temp))
