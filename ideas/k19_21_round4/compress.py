"""Repack existing QCert1 blobs in scratch, prove exact decoded equality and rerun the original chunk."""
import sys,subprocess,re,tempfile,time
from pathlib import Path
p=Path(__file__).parent
base=Path('LonelyRunner/Sieve')
def check(tmp,name):
    k,tag,sh=name.split('_')
    blob=base/f'CertData{k}_{tag}'/(sh+'.cert')
    orig=(base/f'StagedCellsN2Delta{name}.lean').read_text()
    size=blob.stat().st_size
    subprocess.run([str(tmp/'pack'),str(tmp),str(blob)],check=True)
    (tmp/'raw.cert').write_bytes(blob.read_bytes())
    stub=(p/'Unpack.lean').read_text().split('import Std\n')[1]
    idx=orig.index('namespace LonelyRunner.')
    text=orig[:idx]+stub+orig[idx:]
    text,n=re.subn('include_str "[^"]+"',f'(LonelyRunner.RoundFour.expand (include_str "{sh}.cert") {size}).getD ""',text)
    assert n==1 and 'checkDecoded' in text
    idx=text.index('def bounds_')
    text=text[:idx]+f'example : blob_{sh} = (include_str "raw.cert") := by native_decide\n'+text[idx:]
    (tmp/'Pilot.lean').write_text(text)
    t=time.monotonic()
    subprocess.run(['lake','env','lean',str(tmp/'Pilot.lean')],check=True)
    print(name,'exact equality and original chunk passed Lean',round(time.monotonic()-t,2),'seconds',flush=True)
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as path:
        tmp=Path(path)
        subprocess.run(['rustc','--edition','2024','-O',str(p/'pack.rs'),'-o',str(tmp/'pack')],check=True)
        for name in sys.argv[1:]:check(tmp,name)
