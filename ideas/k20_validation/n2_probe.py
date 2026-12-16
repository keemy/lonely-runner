"""Extra N2 round after 628. Run from repo root with Python 3.12 and emitter dependencies."""
import argparse
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path('scripts').resolve()))
import emit_n2_delta_k18_21 as e


def solve(i, target, keep):
    cfg = e.K_CONFIGS[20]
    d = cfg['D']
    _, active = e.build_n2_caps(19, 14)
    assert len(active) == 93 and d == 232792560
    grid = e.build_w_grid_for_round(19, False)
    lo, hi = grid[i]
    nq = e.compute_nq_floor(d, F(628) if keep else target)[0]
    if keep:
        src = Path('LonelyRunner/Sieve/StagedCellsN2Delta20_Base.lean').read_text()
        assert nq == int(re.search(r'def NQ_floor_n2_19 : ℕ := (\d+)', src)[1])
    args = (19, 14, active, lo, hi, F(628), target-F(1,100), target, nq,
            cfg['facs'], cfg['subset_dmax'], e.e0.synthesize_calc_table_for_n(19),
            {j:e.ps.pdd_loss_log(d,j) for j in range(2,20)}, True, d)
    return e._solve_region_worker(args)


def run(job):
    i, target, keep = job
    try:
        region = solve(i,target,keep)
    except RuntimeError as exc:
        print('failed', i, exc, flush=True)
        return None
    layers = region['layers']
    count = sum(len(iv['cells'])+1 for layer in layers for iv in layer['chains'])
    print(i, 'ok', len(layers), count, flush=True)
    return len(layers), count


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target', type=F)
    parser.add_argument('indices', type=int, nargs='*')
    parser.add_argument('--keep-floor', action='store_true')
    parser.add_argument('--workers', type=int, default=4)
    opt = parser.parse_args()
    assert len(e.build_w_grid_for_round(19, False)) == 28
    assert opt.target < 628
    first = [6,0,18,26]
    indices = opt.indices or first+[i for i in range(28) if i not in first]
    jobs = [(i,opt.target,opt.keep_floor) for i in indices]
    with ProcessPoolExecutor(max_workers=opt.workers) as pool:
        res = list(pool.map(run,jobs))
    if None in res:
        raise SystemExit(1)
    print('regions, layers, chains including overflow', len(res), *map(sum,zip(*res)))
