#!/usr/bin/env python3
"""Fast synthesis of branchA (ProfileV3CertsExt) certs for SpecConeV6R6 surviving non-G5 profiles."""
import sys, time
sys.path.insert(0, "scripts")
import emit_spec_cone_caps as esc
import emit_spec_cone_v2 as ev2
import probe_speccone_v2 as p2
import probe_n1b_caps_speccone_v5 as v5

DNUM = {18: 8956, 19: 10431, 20: 12008}

def synth_profile_cert(n, a, s, T):
    dn, dd = DNUM[n], 1000
    n_odd = a if a % 2 == 1 else a - 1
    rhs = dn * (1 << n_odd)
    p = 1
    for x in s: p *= x
    cu = p2.cum_k_bounds_core(a, s)
    ws = list(range(3, n_odd + 1, 2))
    base_m = []
    for idx, ww in enumerate(ws):
        jww = sum(1 for x in s if x <= ww)
        if jww == 0: base_m.append(0)
        else:
            ll = esc.eig_l_int(jww, p, T)
            sc = esc.count_odd_spec_cone(s[:jww], ll, ww, T, p) if ll > 0 else cu[idx]
            base_m.append(min(cu[idx], sc))
    for w in (5, 7, 9):
        if w not in ws: continue
        jw = sum(1 for x in s if x <= w)
        if jw == 0: continue
        L = esc.eig_l_int(jw, p, T)
        if L == 0: continue
        w_idx = ws.index(w)
        lo, hi = 0, base_m[w_idx]
        while lo < hi:
            mid = (lo + hi + 1) // 2
            m2 = list(base_m)
            m2[w_idx] = mid
            if p2.abel_sum(n_odd, dn, dd, m2) <= rhs: lo = mid
            else: hi = mid - 1
        if lo == 0: continue
        cert = ev2.synthesize_v3_cert(s[:jw], L, w, T, p, lo)
        if cert is not None:
            return {"s": list(s), "w": w, "cap": lo, "cert": cert}
    return None

def format_cert_entry(entry):
    s = entry["s"]
    w = entry["w"]
    cap = entry["cap"]
    cert = entry["cert"]
    sl_strs = ", ".join(ev2.format_slice_cert(sl) for sl in cert["slices"])
    return f"  ({s}, .branchA [({w}, {cap}, [{sl_strs}])])"

def test_r6():
    # Test exact achievable T for r=6 across n=18,19,20
    # Note: G5 covers any profile with s[4] <= 7 < s[5] (including jw5=5 and orth3 [3,3,3,7,7]!).
    targets = [
        # n=20 (k=21)
        (20, 15, 19200), (20, 16, 19200), (20, 17, 20800), (20, 18, 20800), (20, 19, 21500), (20, 20, 23105),
        # n=19 (k=20)
        (19, 15, 20100), (19, 16, 20100), (19, 17, 22500), (19, 18, 22500), (19, 19, 25150),
        # n=18 (k=19)
        (18, 12, 22200), (18, 13, 21600), (18, 14, 21600), (18, 15, 22600), (18, 16, 22600), (18, 17, 25600), (18, 18, 31300),
    ]
    all_certs = {18: {}, 19: {}, 20: {}}
    for n, a, T in targets:
        dn, dd = DNUM[n], 1000
        n_odd = a if a % 2 == 1 else a - 1
        rhs = dn * (1 << n_odd)
        g5_profs = []
        failed = []
        for p, s in p2.gen_profiles(6, a):
            if p <= T: continue
            if a % 2 == 1 and s[4] == a: continue
            cu = p2.cum_k_bounds_core(a, s)
            if p2.abel_sum(n_odd, dn, dd, cu) <= rhs or p2.check_seq_rr(n, a, s, T): continue
            if 4 * T < p:
                failed.append((list(s), "4T<p"))
                continue
            if v5.check_gram3_v5(n, a, s, T, p): continue
            if v5.check_gram4_3333_v5(n, a, s, T, p): continue
            if v5.check_gram4_v5(n, a, s, T, p): continue
            if s[4] <= 7 and s[5] > 7:
                g5_profs.append((list(s), p))
            else:
                key = tuple(s)
                c = synth_profile_cert(n, a, s, T)
                if c is not None:
                    # Keep cert with lowest T (tightest)
                    if key not in all_certs[n]:
                        all_certs[n][key] = (T, c)
                else:
                    failed.append((list(s), "no_branchA"))
        print(f"n={n} a={a:2d} T={T:5d}: g5={len(g5_profs):2d} failed={failed}")
        if not failed:
            # Summarize G5 prefixes needed
            by_pref = {}
            for s, p in g5_profs:
                pref = tuple(s[:5])
                dm = (T + s[5]) // s[5]
                by_pref[pref] = min(by_pref.get(pref, 10**9), dm)
            print(f"   G5 min detMin by prefix: {by_pref}")
    print("\n=== Synthesized branchA certs ===")
    for n in (18, 19, 20):
        print(f"-- n={n}: {len(all_certs[n])} certs")
        for key, (T, c) in sorted(all_certs[n].items()):
            print(format_cert_entry(c))

if __name__ == "__main__":
    test_r6()
