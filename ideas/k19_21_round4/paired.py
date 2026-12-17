"""Fixed NQ, identical W and prior. Vary only the rank-5 cap on support 11."""
from cell import *
def compare(i):
    lo,hi=e.build_w_grid_for_round(20,False)[i]
    for d in [699,539]:
        cell(21,F('715.5'),F('718.75'),F('715.5'),lo,hi,5,11,d)
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=2) as ex:list(ex.map(compare,[6,11,16,19]))
