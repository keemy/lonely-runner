"""Recheck the numerical claims in the k=20 review. Python 3.9+, standard library."""
import csv
import json
import math
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = 232792560
CHERRIES = (37, 59, 73, 79)
PP = (512, 361, 529, 625, 243, 343)
STD = tuple(range(1, 20))
U = tuple(range(1, 18)) + (19, 36)


def primes(low, high):
    return [p for p in range(low, high + 1)
            if p >= 2 and all(p % d for d in range(2, math.isqrt(p) + 1))]


def hit(x, t, m):
    r = x*t % m
    return 20*min(r, m-r) < m


def tight_times(v):
    points = {Fraction(0), Fraction(1)}
    for x in v:
        for j in range(x+1):
            for s in (-1, 1):
                t = Fraction(20*j+s, 20*x)
                if 0 < t < 1:
                    points.add(t)
    pts = sorted(points)

    def valid(t):
        return not any(hit(x, t.numerator, t.denominator) for x in v)

    assert not any(valid((a+b)/2) for a, b in zip(pts, pts[1:]))
    assert list(filter(valid, pts)) == [Fraction(i, 20) for i in (1,3,7,9,11,13,17,19)]
    print("Tight times checked", v[-3:], len(pts), "breakpoints")


def check_orbits():
    tight_times(STD)
    tight_times(U)
    minimal = []
    for p in primes(83, 251):
        hits = [[x for x in U if hit(x,t,p)] for t in range(1,p//2+1)]
        assert all(hits)
        if {h[0] for h in hits if len(h)==1} == set(U):
            minimal.append(p)
    print("Minimal U covers", minimal)
    assert minimal == [173,197,199,211,223,229,233,239,241,251]
    for power in (121,169,289,343,361,529,625):
        valid = []
        for ell in list(range(1,21)) + [28]:
            m = ell*power
            assert max(STD) < m and math.prod(STD) % power != 0
            assert all(math.gcd(m, *[x for x in STD if x != y]) == 1 for y in STD)
            # All primes >19 have all 19 exceptions.
            for d in primes(2,19):
                if m % d == 0:
                    cnt = sum(x % d != 0 for x in STD)
                    assert cnt * ((2*d-1)//20 + 1) >= d
            witness = any(not any(hit(x,t,m) for x in STD) for t in range(m))
            assert witness == (m % 20 == 0)
            if witness and ell <= 20:
                valid.append(ell)
        print(power, "multipliers <=20 passing the standard-tuple screen", valid)
    assert all(math.factorial(19) % power == 0 for power in (243,512))


def check_tree():
    records = [json.loads(line) for line in (HERE/'tree.jsonl').read_text().splitlines()]
    engine, oracle, fixed = [r for r in records if r['p']==37]
    assert len({(r['l1_hash'], r['l1_covers']) for r in (engine,oracle,fixed)}) == 1
    assert [r['survivors'] for r in (engine,oracle,fixed)] == [0,1,0]
    rows = {int(r['shard'].split('/')[0]):r for r in records if r['p']==29 and r['max_e']==8}
    assert sorted(rows) == list(range(0,32768,2048))
    assert all(r['verdict']=='EMPTY' and r['total_work_items']==548488 for r in rows.values())
    print("p=29 sample", sum(r['work_items'] for r in rows.values()), "roots")
    m = 29*128
    # Bit j represents the assignment given by the binary digits of j.
    full = (1 << (1 << 19))-1
    ones = [(full//((1 << (1<<i))+1)) << (1<<i) for i in range(19)]
    cutoffs = []
    for a in records:
        if 'parents' not in a:
            continue
        b = rows[int(a['shard'].split('/')[0])]
        assert (a['l1_hash'],a['nodes']) == (b['l1_hash'],b['nodes'])
        assert len(a['parents']) == a['survivors']
        for v in a['parents']:
            assert len(v)==19 and all(any(hit(x,t,m) for x in v) for t in range(m))
            live = full
            for t in range(1,m,2):
                mask = 0
                for i,x in enumerate(v):
                    if hit(x,t,2*m):
                        mask |= full ^ ones[i]
                    if hit(x+m,t,2*m):
                        mask |= ones[i]
                live &= mask
                if live == 0:
                    break
            assert live == 0
            cutoffs.append(t)
    assert len(cutoffs)==15
    print("Excluded", len(cutoffs)*(1<<19), "lifts by odd time index", max(cutoffs))


def min_modulus(b):
    # LinearMetricW.checkPrimeCert with m=ceil(B), k=1000*(m-B), c=1, d=1000.
    # Integral B permits the simpler k=c=0, d=1.
    m = math.ceil(b)
    k = 1000*(m-b)
    assert int(k)==k
    return (13591409143**m * 1000**int(k)) // (5000000000**m * 1001**int(k)) + 1


def pdd_exp(v, size):
    return min(max(size*a,v)-(size-1)*a for a in range(v+1))


def regions():
    with (HERE/'regions.csv').open() as f:
        rows = list(csv.DictReader(f))
    assert [int(row['index']) for row in rows] == list(range(28))
    assert Fraction(rows[0]['lo']) == Fraction(1,2)
    assert Fraction(rows[-1]['hi']) == Fraction(19,2)
    assert all(a['hi'] == b['lo'] for a,b in zip(rows,rows[1:]))
    for target, layers, chains in [('62796',40,2222), ('62560',42,2366)]:
        assert sum(int(r['layers_'+target]) for r in rows) == layers
        assert sum(int(r['chains_'+target]) for r in rows) == chains
    assert [i for i,r in enumerate(rows) if r['layers_62120']=='failed'] == [3,4,5,6,7,12]
    assert sum(bool(r['chains_62120']) for r in rows)==9
    print('Checked stored counts for 28 adjacent N2 regions')


def arithmetic():
    base = D*math.prod(CHERRIES)
    print("log D, cherries, remainder", math.log(D), math.log(base//D), 628-math.log(base))
    for low in (127,179,211,257,347):
        mod = base
        for i,p in enumerate(primes(low,1000),1):
            mod *= p
            if mod >= min_modulus(628):
                print("floor, count, last, log", low,i,p,math.log(mod))
                break
    for j in range(len(PP)+1):
        d = math.lcm(D,*PP[:j])
        mod = d*math.prod(CHERRIES)
        for i,p in enumerate(primes(127,739),1):
            if mod*p >= min_modulus(628):
                print("PP",PP[:j],"bonus, count, last, previous and new logs",
                      math.log(d/D),i,p,math.log(mod),math.log(mod*p))
                break
            mod *= p
    for v in range(1,10):
        for size in range(1,20):
            assert pdd_exp(v,size) == math.ceil(v/size)
    for size in (2,3,4,5,9,19):
        exps = [(2,4,9),(3,2,5),(5,1,4),(7,1,3),(19,1,2),(23,0,2)]
        gain = sum((pdd_exp(w,size)-pdd_exp(v,size))*math.log(p) for p,v,w in exps)
        print("PDD class, six-gate incremental log",size,gain)
    mod = base*math.prod(primes(127,733))
    assert mod < min_modulus(628) <= mod*739//661
    assert mod*739//673 < min_modulus(628)
    assert mod >= min_modulus(Fraction('625.60'))
    print("through 733, 739 minus 661, 733 plus 23 or 29",
          *(math.log(m) for m in (mod, mod*739//661, mod*23, mod*29)))


def rank_corr(xs,ys):
    assert len(set(xs))==len(xs) and len(set(ys))==len(ys)
    n = len(xs)
    return 1-6*sum((sorted(xs).index(x)-sorted(ys).index(y))**2
                   for x,y in zip(xs,ys))/(n*(n*n-1))


def choose(cost, threshold):
    # Exact product constraint. Keep only states improving product at increasing cost.
    frontier = [(0,1,())]
    for p in sorted(cost):
        add = [(c+cost[p], z*p, ps+(p,)) for c,z,ps in frontier if z < threshold]
        best = 0
        new = []
        for c,z,ps in sorted(frontier+add):
            if z > best:
                new.append((c,z,ps))
                best = z
                if best >= threshold:
                    break
        frontier = new
    assert frontier[-1][1] >= threshold
    return frontier[-1][2]


def tail():
    with (HERE/'tail.csv').open() as f:
        rows = list(csv.DictReader(f))
    for n in (17,19):
        sub = [r for r in rows if int(r['n'])==n]
        ps = sorted(int(r['p']) for r in sub)
        estimates = [{int(r['p']):int(float(r[key])) for r in sub} for key in ('seed79','seed373')]
        mean = {p:(estimates[0][p]+estimates[1][p])//2 for p in ps}
        print("n, primes, between-seed Spearman",n,len(ps),rank_corr(*[list(x.values()) for x in estimates]))
        if n==17:
            for key in ('nodes','wall_s'):
                actual = {int(r['p']):float(r[key]) for r in sub}
                print(key, "rank r vs estimates and p",
                      rank_corr(list(mean.values()),list(actual.values())),
                      rank_corr(ps,list(actual.values())))
                target = math.prod(ps[:11])
                selection = choose(mean,target)
                print("retrospective",ps[:11],selection, "costs", sum(actual[p] for p in ps[:11]),
                      sum(actual[p] for p in selection), "log gain",math.log(math.prod(selection)/target))
            continue
        assert ps == primes(521,859)
        for b,extra in ((628,1),(628,29),(Fraction('625.60'),1),(628,23),(628,math.lcm(D,*PP)//D)):
            fixed = math.prod(CHERRIES)*D*math.prod(primes(127,520))*extra
            target = (min_modulus(b)+fixed-1)//fixed
            end = next(i for i in range(1,len(ps)+1) if math.prod(ps[:i])>=target)
            prefix = ps[:end]
            print("Threshold",b,"extra",extra,"prefix",prefix[-1])
            for cost in [mean]+estimates:
                picked = choose(cost,target)
                assert fixed*math.prod(picked)>=min_modulus(b)
                print("drop",sorted(set(prefix)-set(picked)),"add",sorted(set(picked)-set(prefix)),
                      "log",math.log(fixed*math.prod(picked)), "proxy savings by seed",
                      [round(1-sum(a[p] for p in picked)/sum(a[p] for p in prefix),4) for a in estimates])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    check_tree()
    check_orbits()
    regions()
    arithmetic()
    tail()
