#!/usr/bin/env python3
"""Generate verified branchA cert pools & G5/V6 anchor tables for SpecConeV6R6 and SpecConeV6R7."""
import json, sys, time
sys.path.insert(0, "scripts")
import emit_spec_cone_caps as esc
import emit_spec_cone_v2 as ev2
import probe_speccone_v2 as p2
import probe_n1b_caps_speccone_v5 as v5

DNUM = {18: 8956, 19: 10431, 20: 12008}

def format_box_safe(box: dict) -> str:
    bk = box["kind"]
    if bk == "global" or ("r1Groups" in box and "p1Boxes" not in box and "p0Boxes" not in box):
        if bk == "k1":
            return f".k1 {ev2.format_r1_groups(box['r1Groups'])}"
        return f".global {ev2.format_r1_groups(box['r1Groups'])}"
    return ev2.format_box_cert(box)

def format_slice_safe(sl: dict) -> str:
    k = sl["kind"]
    if k == "infeasLow":
        return f".infeasLow {sl['lo']} {sl['hi']} {sl['nuNum']} {sl['nuDen']}"
    if k == "infeasHigh":
        return f".infeasHigh {sl['lo']} {sl['hi']} {sl['nuNum']} {sl['nuDen']}"
    if k == "active":
        q1s = "[" + ", ".join(ev2.format_q1_cert(q) for q in sl["q1Certs"]) + "]"
        q2s = "[" + ", ".join(ev2.format_q2_cert(q) for q in sl["q2Certs"]) + "]"
        return f".active {sl['lo']} {sl['hi']} {q1s} {q2s} ({format_box_safe(sl['box'])})"
    raise ValueError(f"Unknown slice kind {k}")

def format_cert_entry(entry: dict) -> str:
    s = entry["s"]
    w = entry["w"]
    cap = entry["cap"]
    cert = entry["cert"]
    sl_strs = ", ".join(format_slice_safe(sl) for sl in cert["slices"])
    return f"  ({s}, .branchA [({w}, {cap}, [{sl_strs}])])"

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

def ab_mk_tail21(a, s, dn, dd=1000):
    n_odd = a if a % 2 == 1 else a - 1
    cu = p2.cum_k_bounds_core(a, s)
    ws = list(range(3, n_odd + 1, 2))
    cmap = {w: cu[i] for i, w in enumerate(ws)}
    def me(w):
        return cmap[w] if w <= n_odd else cmap[n_odd]
    ab = (
        me(9) * (3 * dn + 25 * dd) * (1 << 10)
        + me(11) * (3 * dn + 31 * dd) * (1 << 8)
        + me(13) * (3 * dn + 37 * dd) * (1 << 6)
        + me(15) * (3 * dn + 43 * dd) * (1 << 4)
        + me(17) * (3 * dn + 49 * dd) * (1 << 2)
        + me(19) * (3 * dn + 55 * dd)
        + me(21) * (dn + 21 * dd)
    )
    mk = (
        me(9) * 3 * (1 << 10)
        + me(11) * 3 * (1 << 8)
        + me(13) * 3 * (1 << 6)
        + me(15) * 3 * (1 << 4)
        + me(17) * 3 * (1 << 2)
        + me(19) * 3
        + me(21)
    )
    return me(3), me(5), me(7), ab, mk

def run_rank(r, targets, out_prefix):
    all_certs = {18: {}, 19: {}, 20: {}}
    # Track exact (n, pref) -> list of (detMin, b3, b5, b7, ab, mk, a, s)
    g5_obs = {18: {}, 19: {}, 20: {}}
    t0 = time.time()
    for n, a, T in targets:
        dn, dd = DNUM[n], 1000
        n_odd = a if a % 2 == 1 else a - 1
        rhs = dn * (1 << n_odd)
        failed = []
        g5_cnt = 0
        for p, s in p2.gen_profiles(r, a):
            if p <= T: continue
            if a % 2 == 1 and s[r - 2] == a: continue
            cu = p2.cum_k_bounds_core(a, s)
            if p2.abel_sum(n_odd, dn, dd, cu) <= rhs or p2.check_seq_rr(n, a, s, T): continue
            if 4 * T < p:
                failed.append((list(s), "4T<p"))
                continue
            if v5.check_gram3_v5(n, a, s, T, p): continue
            if v5.check_gram4_3333_v5(n, a, s, T, p): continue
            if v5.check_gram4_v5(n, a, s, T, p): continue
            use_g5 = (s[4] <= 7 and s[5] > 7) if r == 6 else (s[4] <= 7 and s[5] >= 11)
            if use_g5:
                g5_cnt += 1
                pref = tuple(s[:5])
                ptail = 1
                for x in s[5:]: ptail *= x
                dm = (T + 1) // ptail  # A.detMin * ptail <= T + 1
                b3, b5, b7, ab, mk = ab_mk_tail21(a, s, dn, dd)
                g5_obs[n].setdefault(pref, []).append((dm, b3, b5, b7, ab, mk, s[5], list(s)))
            else:
                key = tuple(s)
                c = synth_profile_cert(n, a, s, T)
                if c is not None:
                    # Prefer lowest T cert (or store list if multiple T needed, actually keep tightest)
                    if key not in all_certs[n] or T < all_certs[n][key][0]:
                        all_certs[n][key] = (T, c)
                else:
                    failed.append((list(s), "no_branchA"))
        print(f"r={r} n={n} a={a:2d} T={T:6d}: g5={g5_cnt:2d} failed={failed} [{time.time()-t0:.1f}s]")
        assert not failed, f"Failed on r={r} n={n} a={a} T={T}: {failed}"

    # Write formatted certs
    with open(f"ideas/n3_speccone/{out_prefix}_certs.lean.inc", "w") as f:
        for n in (18, 19, 20):
            f.write(f"def certsV6R{r}_{n} : ProfileV3CertsExt := [\n")
            items = [format_cert_entry(c) for _, (_, c) in sorted(all_certs[n].items())]
            f.write(",\n".join(items))
            f.write("\n]\n\n")

    # Compute Pareto-dominated minimal G5 anchors per (n, pref, s5_bucket)
    anchors_summary = {}
    for n in (18, 19, 20):
        anchors_summary[n] = []
        for pref, obs in sorted(g5_obs[n].items()):
            # Group by s5 for r=7 (since abTail varies sharply with s5), or take global (min dm, max ab, max mk) for r=6!
            if r == 6:
                dm_min = min(x[0] for x in obs)
                b3_max = max(x[1] for x in obs)
                b5_max = max(x[2] for x in obs)
                b7_max = max(x[3] for x in obs)
                ab_max = max(x[4] for x in obs)
                mk_max = max(x[5] for x in obs)
                anchors_summary[n].append((list(pref), dm_min, b3_max, b5_max, b7_max, ab_max, mk_max))
            else:
                by_s5 = {}
                for x in obs:
                    by_s5.setdefault(x[6], []).append(x)
                for s5, sub in sorted(by_s5.items()):
                    dm_min = min(x[0] for x in sub)
                    b3_max = max(x[1] for x in sub)
                    b5_max = max(x[2] for x in sub)
                    b7_max = max(x[3] for x in sub)
                    ab_max = max(x[4] for x in sub)
                    mk_max = max(x[5] for x in sub)
                    anchors_summary[n].append((list(pref), dm_min, b3_max, b5_max, b7_max, ab_max, mk_max))
    with open(f"ideas/n3_speccone/{out_prefix}_anchors.json", "w") as f:
        json.dump(anchors_summary, f, indent=2)
    print(f"Saved {out_prefix}_certs.lean.inc and {out_prefix}_anchors.json")

if __name__ == "__main__":
    r6_targets = [
        # n=18 (k=19)
        (18, 12, 22200), (18, 13, 22500), (18, 14, 22500),
        (18, 15, 22600), (18, 16, 24400), (18, 17, 27600), (18, 18, 31300),
        # n=19 (k=20)
        (19, 13, 20100), (19, 14, 20100), (19, 15, 20100), (19, 16, 20100),
        (19, 17, 22500), (19, 18, 22500), (19, 19, 25150),
        # n=20 (k=21)
        (20, 13, 19200), (20, 14, 19200), (20, 15, 19200), (20, 16, 19200),
        (20, 17, 20800), (20, 18, 20800), (20, 19, 21500), (20, 20, 23105),
    ]
    r7_targets = [
        # n=18 (k=19)
        (18, 11, 300200), (18, 12, 328100), (18, 13, 328100),
        (18, 14, 345000), (18, 15, 360000), (18, 16, 405000), (18, 17, 455000), (18, 18, 535000),
        # n=19 (k=20)
        (19, 10, 239500), (19, 11, 265000), (19, 12, 305000), (19, 13, 305000),
        (19, 14, 315000), (19, 15, 320000), (19, 16, 350000), (19, 17, 390000), (19, 18, 390000), (19, 19, 435000),
        # n=20 (k=21)
        (20, 10, 235500), (20, 11, 265000), (20, 12, 295000), (20, 13, 295000),
        (20, 14, 295000), (20, 15, 295000), (20, 16, 335000), (20, 17, 360000), (20, 18, 360000),
        (20, 19, 405000), (20, 20, 445000),
    ]
    run_rank(6, r6_targets, "v6_r6")
    run_rank(7, r7_targets, "v6_r7")
