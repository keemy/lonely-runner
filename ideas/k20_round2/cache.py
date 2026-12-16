"""Check whether the generator can reuse a PDD answer across analytic contexts."""
from boost import e,F
ew=e.ew
def ctx(d,b):
    factors=[]
    val=d
    for p in (2,3,5,7,11,13,17,19,23):
        a=0
        while val%p==0:
            val//=p
            a+=1
        if a:factors.append((p,a))
    assert val==1
    return (10,e.compute_nq_floor(d,F(b))[0],factors,2,F(628))
def fresh(args):
    ew._PDD_LOG_CERT_CACHE.clear()
    return ew.synthesize_fast_pdd_log_cert(*args)
base=e.K_CONFIGS[20]['D']
a=ctx(base,'626.20')
for label,b in [('lower floor',ctx(base,'618')),('512 at same target',ctx(base*32,'626.20'))]:
    good=fresh(a)
    assert good and ew._fast_check_pdd_log_cert_q(*a,*good)
    reused=ew.synthesize_fast_pdd_log_cert(*b)
    invalid=reused is not None and not ew._fast_check_pdd_log_cert_q(*b,*reused)
    cold=fresh(b)
    reverse=ew.synthesize_fast_pdd_log_cert(*a)
    print(label,'strong',good,'weak cached',reused,'fails exact check',invalid,
          'weak cold',cold,'strong after weak',reverse)
    assert invalid and cold is None and reverse is None
ew._PDD_LOG_CERT_CACHE.clear()
