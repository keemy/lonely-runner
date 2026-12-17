from pathlib import Path
import csv, sys, subprocess
p=Path(__file__).resolve().parent
args=[]
for a,b,c,d in list(csv.reader((p/'floor.csv').open()))[1:]:
    args.extend([f'20,{b},0',f'20,{c},1',f'21,{d},0'])
subprocess.run([sys.executable,str(p/'trees.py'),*args],check=True)
