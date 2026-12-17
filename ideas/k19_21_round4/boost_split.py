"""Exercise W subdivision on the remaining k=21 boost requests, with the candidate table."""
from screen import *
import runpy
def test(pair):
    i,split=pair
    e.GENUM_N2_OVERRIDES[20].update({(5,a):539 for a in range(11,21)})
    e.GENUM_N2_OVERRIDES[20][5,10]=494
    return runpy.run_path('ideas/k20_round2/boost.py')['run']((21,(),F('715.5'),F(860),F(800),True,i,split))
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=2) as ex:
        print(list(ex.map(test,[(int(x),int(sys.argv[1])) for x in sys.argv[2:]])))
