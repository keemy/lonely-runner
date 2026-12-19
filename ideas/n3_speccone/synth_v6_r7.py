#!/usr/bin/env python3
"""Fast synthesis of branchA certs & G5 anchor requirements for SpecConeV6R7 (n=18..20, a=10..n)."""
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

def test_r7():
    # Conservative-yet-aggressive targets for r=7 (all huge drops vs V3/V5!)
    # Note: we only use G5 when s[4]<=7 < s[5] AND s[5]>=11 (where r=7 G5 anchors are super strong!).
    # Profiles with s[5]==9 or s[5]<=7 are handled by branchA certs!
    targets = [
        # n=18 (V3: 10:264236, 11:302583, 12:401187, 13:401187, 14:444052, 15:512368, 16:682146, 17:773099, 18:993003)
        (18, 10, 235000), (18, 11, 270000), (18, 12, 325000), (18, 13, 325000),
        (18, 14, 345000), (18, 15, 360000), (18, 16, 405000), (18, 17, 455000), (18, 18, 535000),
        # n=19 (V3/V5: 10:252717, 11:280967, 12:376502, 13:376502, 14:425532, 15:490998, 16:595000, 17:722925, 18:813912, 19:909667)
        (19, 10, 225000), (19, 11, 265000), (19, 12, 305000), (19, 13, 305000),
        (19, 14, 315000), (19, 15, 320000), (19, 16, 350000), (19, 17, 390000), (19, 18, 390000), (19, 19, 435000),
        # n=20 (V3/V5: 10:240151, 11:270906, 12:376502, 13:376502, 14:376502, 15:419961, 16:545000, 17:595000, 18:755000, 19:909667, 20:1136296)
        (20, 10, 215000), (20, 11, 265000), (20, 12, 295000), (20, 13, 295000),
        (20, 14, 295000), (20, 15, 295000), (20, 16, 335000), (20, 17, 360000), (20, 18, 360000), (20, 19, 405000), (20, 20, 445000),
    ]
    all_certs = {18: {}, 19: {}, 20: {}}
    g5_reqs = {18: {}, 19: {}, 20: {}}
    t0 = time.time()
    for n, a, T in targets:
        dn, dd = DNUM[n], 1000
        n_odd = a if a % 2 == 1 else a - 1
        rhs = dn * (1 << n_odd)
        g5_cnt = 0
        failed = []
        for p, s in p2.gen_profiles(7, a):
            if p <= T: continue
            if a % 2 == 1 and s[5] == a: continue
            cu = p2.cum_k_bounds_core(a, s)
            if p2.abel_sum(n_odd, dn, dd, cu) <= rhs or p2.check_seq_rr(n, a, s, T): continue
            if 4 * T < p:
                failed.append((list(s), "4T<p"))
                continue
            if v5.check_gram3_v5(n, a, s, T, p): continue
            if v5.check_gram4_3333_v5(n, a, s, T, p): continue
            if v5.check_gram4_v5(n, a, s, T, p): continue
            # Try branchA first for s[5] <= 9, or G5 for s[4] <= 7 and s[5] >= 11
            if s[4] <= 7 and s[5] >= 11:
                g5_cnt += 1
                pref = tuple(s[:5])
                dm = (T + s[5]*s[6]) // (s[5]*s[6])
                key = (pref, s[5])
                g5_reqs[n][key] = min(g5_reqs[n].get(key, 10**9), dm)
            else:
                c = synth_profile_cert(n, a, s, T)
                if c is not None:
                    key = tuple(s)
                    if key not in all_certs[n]:
                        all_certs[n][key] = (T, c)
                else:
                    failed.append((list(s), "no_branchA"))
        print(f"n={n} a={a:2d} T={T:6d}: g5={g5_cnt:2d} failed={len(failed)} {failed[:3]} [{time.time()-t0:.1f}s]")
    print("\n=== G5 anchor requirements (r=7) ===")
    for n in (18, 19, 20):
        print(f"-- n={n}: {g5_reqs[n]}")
    print("\n=== Total branchA certs ===")
    for n in (18, 19, 20):
        print(f"-- n={n}: {len(all_certs[n])} certs")
    # Save certs to a json/lean-ready file
    with open("ideas/n3_speccone/r7_certs_dump.txt", "w") as f:
        for n in (18, 19, 20):
            f.write(f"def certsV6R7_{n} : ProfileV3CertsExt := [\n")
            items = [format_cert_entry(c) for _, (_, c) in sorted(all_certs[n].items())]
            f.write(",\n".join(items))
            f.write("\n]\n\n")

if __name__ == "__main__":
    test_r7()
