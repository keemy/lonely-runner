"""Generate an isolated shard, pack it with the current codec, then check it in Lean."""
import re,os,subprocess,tempfile,sys,pickle
from test_region import *
def check(case,region,tmp):
    k,floor,bp,b,i=case
    n=k-1
    cfg=e.K_CONFIGS[k]
    nq,cert=e.compute_nq_floor(D,floor)
    assert (region['lo'],region['hi'])==e.build_w_grid_for_round(n,False)[i]
    rd=dict(b_prior=bp,b_round=b,b_scen=b-F(1,100),is_fine=True,is_final=True,is_boost=False,regions=[region])
    old=e.SIEVE_DIR
    try:
        e.SIEVE_DIR=tmp/'LonelyRunner/Sieve'
        e.SIEVE_DIR.mkdir(parents=True)
        e.emit_k_n2_sharded(k,cfg,floor,nq,cert,[rd],{})
    finally:e.SIEVE_DIR=old
    src=Path('scripts/pack_n2_certs.rs').read_text()
    assert src.count('fn main() {')==1
    (tmp/'pack.rs').write_text(src.split('fn main() {')[0]+'''
fn main() {
    let sh = pack_one_shard(KKK, 0, true, 0);
    let (blob, bounds, _) = build_chunk_blob(&[&sh]);
    fs::write("one.cert", blob).unwrap();
    println!("{}", format_bounds_lean(&bounds));
}
'''.replace('KKK',str(k)))
    subprocess.run(['rustc','--edition','2024','-Awarnings','pack.rs','-o','pack'],cwd=tmp,check=True)
    bounds=subprocess.check_output(['./pack'],cwd=tmp,text=True).strip()
    fn={19:'19_N11a',20:'20_624_N14a',21:'21_718_N17a'}[k]
    text=(old/f'StagedCellsN2Delta{fn}.lean').read_text()
    text=re.sub(r'include_str "[^"]+"','include_str "one.cert"',text)
    def q(x):return f'({x.numerator} / {x.denominator})'
    new=f"sh.check {n} {cfg['r_hi']} capN2_{n} (some {q(bp)}) {q(b-F(1,100))} {q(b)} (some ({nq}, facs_n2_{n})) = true"
    text,count=re.subn(r'sh.check .* = true',new,text)
    assert count==1 and 'include_str "one.cert"' in text
    lines=[line.split(':=')[0]+':= '+bounds if line.startswith('def bounds_') else line for line in text.splitlines() if not line.startswith('-- cert-hash')]
    (tmp/'Pilot.lean').write_text('\n'.join(lines)+'\n')
    print('k',k,'region',i,bounds,'prior',bp,'B',b,'NQ floor at',floor,'layers',len(region['layers']),'bytes',(tmp/'one.cert').stat().st_size,flush=True)
    subprocess.run(['lake','env','lean',str(tmp/'Pilot.lean')],check=True)
    print('Lean accepted',k,i,flush=True)
if __name__=='__main__':
    k,i=map(int,sys.argv[1:])
    case={19:(19,F('535.9'),F(537),F('535.9'),i),20:(20,F('621.5'),F('624.75'),F('621.5'),i),21:(21,F('715.5'),F('718.75'),F('715.5'),i)}[k]
    if os.getenv('OWN_CACHE'):
        # Only read trusted, locally generated test_region outputs.
        prior,region=pickle.loads((Path(os.environ['OWN_CACHE'])/f'{k}_{i}.pkl').read_bytes())
        assert prior==case
    else:
        config()
        region=run(case)
    with tempfile.TemporaryDirectory() as tmp:check(case,region,Path(tmp))
