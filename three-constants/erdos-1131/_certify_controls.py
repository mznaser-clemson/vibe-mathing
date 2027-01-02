#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""_certify_controls.py — control suite for the C6 engine (T0 tier).

Part A: library identity controls (independent-path verifications).
Part B: MUST-FAIL tampers — corrupted witness node, LB claim above the true
        optimum, dropped box from a cover, sign-flipped collapse gate,
        inflated leaf floors, zero-denominator gate.
Part C: regression — n=4 bracket of the new engine vs the frozen spike
        bracket [1.709758511885, 1.710758107402].
Any failure aborts with exit 1. Exit 0 == ALL CONTROLS PASS.
"""
import gzip
import os
import random
import subprocess
import sys
import tempfile
from _lib_exact import F

import _lib_exact as X

BASE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
random.seed(20260811)
_N = [0]


def control(name, ok, detail=""):
    _N[0] += 1
    print("  [%s] %s%s" % ("PASS" if ok else "FAIL", name,
                           (" — " + detail) if detail else ""))
    if not ok:
        print("CONTROLS FAIL")
        sys.exit(1)


def rand_fr(lo=-1, hi=1, den=1 << 16):
    return F(random.randint(int(lo * den) + 1, int(hi * den) - 1), den)


def rand_nodes(n):
    while True:
        xs = tuple(sorted(rand_fr() for _ in range(n)))
        if len(set(xs)) == n:
            return xs


def part_a():
    print("== A. library identity controls ==")
    # A1 cross-path evaluator: polynomial integration vs kernel-trace (F4)
    ok = all(X.I_exact(x) == X.I_gram_exact(x)
             for n in (3, 4, 5, 6, 7, 8, 10) for x in [rand_nodes(n)])
    control("A1 I_exact == tr(K^-1) at random nodes n=3..10", ok)
    # A2 partition of unity via coefficient identity (n=5, 9)
    for n in (5, 9):
        xs = rand_nodes(n)
        pre = [[F(1)]]
        for j in range(n):
            pre.append(X.pmul(pre[-1], [-xs[j], F(1)]))
        suf = [[F(1)]]
        for j in range(n - 1, -1, -1):
            suf.append(X.pmul(suf[-1], [-xs[j], F(1)]))
        suf.reverse()
        tot = [F(0)]
        for k in range(n):
            L = X.pmul(pre[k], suf[k + 1])
            tot = X.padd(tot, [c / X.peval(L, xs[k]) for c in L])
        ok = tot[0] == 1 and all(c == 0 for c in tot[1:])
        control("A2 partition of unity coefficients (n=%d)" % n, ok)
    # A3 reflection invariance (F5)
    for n in (5, 8):
        xs = rand_nodes(n)
        control("A3 reflection invariance (n=%d)" % n,
                X.I_exact(xs) == X.I_exact(tuple(sorted(-v for v in xs))))
    # A4 n=2 closed form + exact symmetric minimization (spike C3)
    ok = all(X.I_exact((-t, t)) == (1 + 3 * t * t) / (3 * t * t)
             for t in (F(1, 3), F(2, 5), F(9, 10), F(1)))
    ok = ok and X.I_exact((-1, 1)) == F(4, 3)
    control("A4 n=2 closed form I2(t)=(1+3t^2)/(3t^2), I2(1)=4/3", ok)
    # A5 monic floor MU[d] == ∫(monic Legendre_d)^2 by direct computation
    ok = True
    for d in range(1, 10):
        P = X.legendre(d)
        monic = [c / P[d] for c in P]
        ok = ok and X.pint_sym(X.pmul(monic, monic)) == X.monic_floor(d)
        q = X.pmul([rand_fr() for _ in range(d)] + [F(1)],
                   [F(1)])          # random monic degree d
        ok = ok and X.pint_sym(X.pmul(q, q)) >= X.monic_floor(d)
    control("A5 monic floor: closed form == direct; random monics respect",
            ok)
    # A6 Christoffel reproducing property: ∫K(x0,t)t^m dt == x0^m, m<n (n=6)
    n = 6
    legs = [X.legendre(i) for i in range(n)]
    ok = True
    for _ in range(3):
        x0 = rand_fr()
        Kp = [F(0)]
        for i in range(n):
            Kp = X.padd(Kp, [X.peval(legs[i], x0) * F(2 * i + 1, 2) * c
                             for c in legs[i]])
        for m in range(n):
            ok = ok and X.pint_sym(X.pmul(Kp, [F(0)] * m + [F(1)])) == x0 ** m
    control("A6 CD reproducing property (n=6, 3 random x0, m=0..5)", ok)
    # A7 kdiag_poly + Bernstein cap dominate dense samples (n=6, 10)
    for n in (6, 10):
        st = X.Static(n)
        ok = True
        for t in range(41):
            x = F(t - 20, 20)
            v = X.peval(st.kdiag, x)
            ok = ok and v <= st.kcap
            ok = ok and v == sum(X.peval(X.legendre(i), x) ** 2
                                 * F(2 * i + 1, 2) for i in range(n))
        control("A7 K-diagonal identity + certified cap (n=%d)" % n, ok,
                "cap=%.4f vs n^2/2=%.1f" % (float(st.kcap), n * n / 2))
    # A8 gradient/Hessian vs independent univariate-polynomial paths (n=5)
    n = 5
    xs = rand_nodes(n)
    st = X.Static(n)
    core = X.BoxCore(st, tuple((v, v) for v in xs))
    G = X.grad_enclosure(st, core)
    H = X.hess_enclosure(st, core)
    okg = True
    okh = True
    for m in range(n):
        dtot = F(0)
        d2tot = F(0)
        for k in range(n):
            others = [j for j in range(n) if j != k]
            if m == k:
                Lp = [F(1)]
                for j in others:
                    Lp = X.pmul(Lp, [-xs[j], F(1)])
                Nv = X.pint_sym(X.pmul(Lp, Lp))
                Dp = X.pmul(Lp, Lp)          # D(s) = L(s)^2 as poly in s
                Dv = X.peval(Dp, xs[k])
                D1 = X.peval(X.pdiff(Dp), xs[k])
                D2 = X.peval(X.pdiff(X.pdiff(Dp)), xs[k])
                dtot += -Nv * D1 / Dv ** 2
                d2tot += (-Nv * D2 * Dv + 2 * Nv * D1 * D1) / Dv ** 3
            else:
                Rp = [F(1)]
                Kc = F(1)
                for j in others:
                    if j != m:
                        Rp = X.pmul(Rp, [-xs[j], F(1)])
                        Kc *= (xs[k] - xs[j]) ** 2
                R2 = X.pmul(Rp, Rp)
                A = X.pint_sym(R2)
                Bv = X.pint_sym(X.pmul(R2, [F(0), F(1)]))
                Cv = X.pint_sym(X.pmul(R2, [F(0), F(0), F(1)]))
                s = xs[m]
                Nv = A * s * s - 2 * Bv * s + Cv
                N1 = 2 * A * s - 2 * Bv
                N2 = 2 * A
                Dv = Kc * (xs[k] - s) ** 2
                D1 = -2 * Kc * (xs[k] - s)
                D2 = 2 * Kc
                dtot += (N1 * Dv - Nv * D1) / Dv ** 2
                d2tot += (N2 * Dv * Dv - Nv * D2 * Dv - 2 * N1 * D1 * Dv
                          + 2 * Nv * D1 * D1) / Dv ** 3
        okg = okg and G[m][0] <= dtot <= G[m][1]
        okh = okh and H[m][m][0] <= d2tot <= H[m][m][1]
        okg = okg and (G[m][1] - G[m][0]) < F(1, 1 << 60)
    control("A8a gradient == univariate exact path (n=5, all m)", okg)
    control("A8b Hessian diag == univariate exact 2nd derivative", okh)
    # A8c Hessian cross terms via bivariate quadratic structure of N_k
    m, p = 1, 3
    d2 = F(0)
    for k in range(n):
        others = [j for j in range(n) if j != k]
        if k in (m, p):
            mm = p if k == m else m
            # d²T/dx_k dx_mm computed from T(s)=N(s)/D(s) in s=x_mm then
            # differentiating in x_k is messy; use formula path consistency:
            continue
        Rp = [F(1)]
        Kc = F(1)
        for j in others:
            if j not in (m, p):
                Rp = X.pmul(Rp, [-xs[j], F(1)])
                Kc *= (xs[k] - xs[j]) ** 2
        R2 = X.pmul(Rp, Rp)
        mom = [X.pint_sym(X.pmul(R2, [F(0)] * e + [F(1)])) for e in range(5)]
        s, u = xs[m], xs[p]
        # N = ∫ (t-s)²(t-u)² R² = Σ coeffs; ∂²N/∂s∂u = ∫ 2(t-s)·2(t-u) R²·...
        # direct: ∂²N/∂s∂u = 4∫(t-s)(t-u)R² = 4(mom2 - (s+u)mom1 + s·u·mom0)
        N2su = 4 * (mom[2] - (s + u) * mom[1] + s * u * mom[0])
        Nv_s = 2 * (mom[3] - (2 * s + u) * mom[2]
                    + (s * s + 2 * s * u) * mom[1] - s * s * u * mom[0])
        # ∂N/∂s = -2∫(t-s)(t-u)²R² = -2(mom3 - (s+2u)mom2 + (2su+u²)mom1
        #          - su²mom0)
        N1s = -2 * (mom[3] - (s + 2 * u) * mom[2]
                    + (2 * s * u + u * u) * mom[1] - s * u * u * mom[0])
        N1u = -2 * (mom[3] - (u + 2 * s) * mom[2]
                    + (2 * s * u + s * s) * mom[1] - u * s * s * mom[0])
        del Nv_s
        Dv = Kc * (xs[k] - s) ** 2 * (xs[k] - u) ** 2
        D1s = -2 * Kc * (xs[k] - s) * (xs[k] - u) ** 2
        D1u = -2 * Kc * (xs[k] - u) * (xs[k] - s) ** 2
        D2su = 4 * Kc * (xs[k] - s) * (xs[k] - u)
        Nv = (mom[4] - 2 * (s + u) * mom[3]
              + (s * s + u * u + 4 * s * u) * mom[2]
              - 2 * (s * u * u + u * s * s) * mom[1] + s * s * u * u * mom[0])
        # d²(N/D)/ds du = [N2su - (N1s D1u + N1u D1s)/D + ... ] standard:
        val = (N2su / Dv - N1s * D1u / Dv ** 2 - N1u * D1s / Dv ** 2
               - Nv * D2su / Dv ** 2 + 2 * Nv * D1s * D1u / Dv ** 3)
        d2 += val
    # k in {m,p} contributions, fully independent path: for k==m the term is
    # T = N(w)/(Kc(s)(s-w)²) with s = x_k, w = x_other; N free of s.
    def cross_k_in(k, other):
        Rp = [F(1)]
        for j in range(n):
            if j not in (k, other):
                Rp = X.pmul(Rp, [-xs[j], F(1)])
        R2 = X.pmul(Rp, Rp)
        momv = [X.pint_sym(X.pmul(R2, [F(0)] * e + [F(1)]))
                for e in range(3)]
        w = xs[other]
        Nv = momv[2] - 2 * w * momv[1] + w * w * momv[0]
        Nw = -2 * momv[1] + 2 * w * momv[0]
        Kcp = [F(1)]
        for j in range(n):
            if j not in (k, other):
                Kcp = X.pmul(Kcp, [-xs[j], F(1)])
        Kcp = X.pmul(Kcp, Kcp)              # Kc(s)
        s = xs[k]
        Kc = X.peval(Kcp, s)
        Kc1 = X.peval(X.pdiff(Kcp), s)
        sw = s - w
        Dv = Kc * sw * sw
        Ds = Kc1 * sw * sw + 2 * Kc * sw
        Dw = -2 * Kc * sw
        Dsw = -2 * Kc1 * sw - 2 * Kc
        return (-Nw * Ds / Dv ** 2 - Nv * Dsw / Dv ** 2
                + 2 * Nv * Ds * Dw / Dv ** 3)
    d2 += cross_k_in(m, p) + cross_k_in(p, m)
    control("A8c Hessian cross (1,3) == independent bivariate path",
            H[m][p][0] <= d2 <= H[m][p][1],
            "indep=%.9f enc=[%.9f,%.9f]" % (float(d2), float(H[m][p][0]),
                                            float(H[m][p][1])))
    # A9 floors are true lower bounds on sampled boxes (n=5)
    st = X.Static(5)
    box = tuple((F(a, 8), F(b, 8)) for a, b in
                [(-8, -6), (-5, -3), (-1, 1), (3, 4), (6, 8)])
    core = X.BoxCore(st, box)
    fl, _ = X.floor_terms(st, core)
    ok = True
    for _ in range(6):
        smp = tuple(rand_fr(float(box[i][0]), float(box[i][1]))
                    for i in range(5))
        ok = ok and fl <= X.I_exact(smp)
    tf, _, _ = X.taylor_floor(st, core)
    for _ in range(4):
        smp = tuple(rand_fr(float(box[i][0]), float(box[i][1]))
                    for i in range(5))
        ok = ok and tf <= X.I_exact(smp)
    control("A9 floor_terms + taylor_floor <= sampled exact I (n=5)", ok,
            "floor=%.6f taylor=%.6f" % (float(fl), float(tf)))
    # A10 Bernstein range dominates dense samples on random polys
    ok = True
    for _ in range(4):
        p = [rand_fr(-2, 2) for _ in range(9)]
        a, b = sorted((rand_fr(), rand_fr()))
        if a == b:
            continue
        ub = X.bern_max_ub(p, a, b, 3)
        for t in range(21):
            xx = a + (b - a) * F(t, 20)
            ok = ok and X.peval(p, xx) <= ub
    control("A10 Bernstein max UB dominates dense samples", ok)
    # A11 Krawczyk positive control: n=4 box around the known optimum
    st = X.Static(4)
    a = F(3233, 7507)
    w = F(1, 800)
    box = ((F(-1), F(-1)), (-a - w, -a + w), (a - w, a + w), (F(1), F(1)))
    core = X.BoxCore(st, box)
    import _build_lb
    Cm = _build_lb.float_hess_inv(st, box, [1, 2])
    Ky, verdict = X.krawczyk(st, core, [1, 2], Cm)
    control("A11 Krawczyk 'inside' at n=4 optimum box", verdict == "inside",
            "verdict=%s" % verdict)
    # A12 SPD trace floor: sound on sampled admissible points, tight at
    # a point box (exact-at-center property)
    ok = True
    pt = (F(-1), -a, a, F(1))
    Iw = X.I_exact(pt)
    trp = X.trace_floor(st, tuple((v, v) for v in pt))
    ok = ok and trp is not None and trp <= Iw and Iw - trp < F(1, 10 ** 12)
    random.seed(77)
    for _ in range(4):
        w = F(random.randint(1, 40), 1000)
        bx = tuple((max(v - w, F(-1)), min(v + w, F(1))) for v in pt)
        tr = X.trace_floor(st, bx)
        if tr is None:
            ok = False
            continue
        for _ in range(3):
            smp = tuple(rand_fr(float(bx[i][0]), float(bx[i][1]))
                        for i in range(4))
            if len(set(smp)) == 4 and tuple(sorted(smp)) == smp:
                ok = ok and tr <= X.I_exact(smp)
    control("A12 trace floor sound + tight at point", ok,
            "I-floor at point = %.3g" % float(Iw - trp))
    # A13 kernel-only floor: <= full terms floor, sound vs sampled I
    st5 = X.Static(5)
    ok = True
    random.seed(78)
    for _ in range(3):
        vals = sorted(rand_fr(-0.95, 0.95) for _ in range(5))
        if len(set(vals)) < 5:
            continue
        w = F(1, 50)
        bx = tuple((v - w, v + w) for v in vals)
        fk = X.floor_kernel(st5, bx)
        core5 = X.BoxCore(st5, bx)
        ft, _ = X.floor_terms(st5, core5)
        if fk is None or ft is None:
            continue
        ok = ok and fk <= ft
        smp = tuple(sorted(rand_fr(float(bx[i][0]), float(bx[i][1]))
                           for i in range(5)))
        if len(set(smp)) == 5:
            ok = ok and fk <= X.I_exact(smp)
    control("A13 kernel floor <= terms floor, sound", ok)


def run_certify(n, path):
    r = subprocess.run([PY, os.path.join(BASE, "_certify_lb.py"),
                        str(n), path], capture_output=True, text=True,
                       cwd=BASE)
    return r.returncode, (r.stdout + r.stderr)


def tampered(n, edit_fn):
    src = os.path.join(BASE, "witness_lb_n%d.txt.gz" % n)
    with gzip.open(src, "rt", encoding="ascii") as f:
        lines = f.readlines()
    lines = edit_fn(lines)
    fd, tmp = tempfile.mkstemp(suffix=".txt", dir=BASE)
    os.close(fd)
    with open(tmp, "w", encoding="ascii") as f:
        f.writelines(lines)
    rc, out = run_certify(n, tmp)
    os.unlink(tmp)
    return rc, out


def part_b():
    print("== B. must-fail tampers ==")
    # B1 corrupted UB witness node
    src = os.path.join(BASE, "witness_ub_n5.txt")
    with open(src, "r", encoding="ascii") as f:
        txt = f.readlines()
    bad = []
    for line in txt:
        if line.startswith("nodes"):
            t = line.split()
            t[2] = X.fr_str(X.parse_fr(t[2]) + F(1, 10 ** 9))
            line = " ".join(t) + "\n"
        bad.append(line)
    fd, tmp = tempfile.mkstemp(suffix=".txt", dir=BASE)
    os.close(fd)
    with open(tmp, "w", encoding="ascii") as f:
        f.writelines(bad)
    r = subprocess.run(
        [PY, "-c",
         "import sys; sys.path.insert(0,%r); import _lib_exact as X\n"
         "nodes=None; val=None\n"
         "for line in open(%r):\n"
         "    t=line.split()\n"
         "    if not t or t[0].startswith('#'): continue\n"
         "    if t[0]=='nodes': nodes=tuple(X.parse_fr(s) for s in t[1:])\n"
         "    if t[0]=='I': val=X.parse_fr(t[1])\n"
         "sys.exit(0 if X.certify_value_claim(nodes,val) else 1)"
         % (BASE, tmp)], capture_output=True, text=True)
    os.unlink(tmp)
    control("B1 corrupted witness node REJECTED", r.returncode == 1)
    # B2 LB claim above the true optimum (n=2: I*_2 = 4/3)
    def edit_lb(lines):
        return [("lb 134/100\n" if l.startswith("lb ") else l)
                for l in lines]
    rc, out = tampered(2, edit_lb)
    control("B2 LB claim 1.34 > I*_2=4/3 REJECTED", rc == 1,
            out.strip().splitlines()[-1] if out.strip() else "")
    # B3 dropped box from the cover
    def edit_drop(lines):
        out = []
        dropped = False
        for l in lines:
            t = l.split()
            if not dropped and len(t) >= 2 and t[1] in ("V", "P", "U"):
                dropped = True
                continue
            out.append(l)
        if not dropped:
            raise RuntimeError("no leaf to drop")
        return out
    rc, out = tampered(4, edit_drop)
    control("B3 dropped leaf box REJECTED", rc == 1,
            out.strip().splitlines()[-1] if out.strip() else "")
    # B4 sign-flipped collapse gate
    def edit_flip(lines):
        out = []
        flipped = False
        for l in lines:
            t = l.split()
            if not flipped and len(t) == 5 and t[1] == "C":
                t[3] = "H" if t[3] == "L" else "L"
                l = " ".join(t) + "\n"
                flipped = True
            out.append(l)
        if not flipped:
            raise RuntimeError("no collapse to flip")
        return out
    rc, out = tampered(4, edit_flip)
    control("B4 sign-flipped collapse gate REJECTED", rc == 1,
            out.strip().splitlines()[-1] if out.strip() else "")
    # B5 inflated leaf floor (raise a V floor by 1e-30)
    def edit_inflate(lines):
        out = []
        done = False
        for l in lines:
            t = l.split()
            if not done and len(t) == 4 and t[1] == "V" and t[2] == "F":
                t[3] = X.fr_str(X.parse_fr(t[3]) + F(1, 10 ** 25))
                l = " ".join(t) + "\n"
                done = True
            out.append(l)
        if not done:
            raise RuntimeError("no V F leaf")
        return out
    rc, out = tampered(4, edit_inflate)
    control("B5 inflated V-floor REJECTED", rc == 1,
            out.strip().splitlines()[-1] if out.strip() else "")
    # B6 zero-straddling denominator gate
    try:
        X.idiv((F(1), F(2)), (F(-1), F(1)))
        ok = False
    except X.CertFail:
        ok = True
    control("B6 idiv zero-denominator gate raises", ok)
    # B7 inflated V G (trace-floor) leaf must be rejected
    target = None
    for n7 in (4, 5, 2, 3):
        p7 = os.path.join(BASE, "witness_lb_n%d.txt.gz" % n7)
        if not os.path.exists(p7):
            continue
        with gzip.open(p7, "rt", encoding="ascii") as f:
            if any(len(l.split()) == 4 and l.split()[1] == "V"
                   and l.split()[2] == "G" for l in f):
                target = n7
                break
    if target is None:
        control("B7 inflated V G floor REJECTED", False,
                "no V G leaf found in any certificate (n=2..5)")
    else:
        def edit_g(lines):
            out = []
            done = False
            for l in lines:
                t = l.split()
                if not done and len(t) == 4 and t[1] == "V" \
                        and t[2] == "G":
                    t[3] = X.fr_str(X.parse_fr(t[3]) + F(1, 10 ** 25))
                    l = " ".join(t) + "\n"
                    done = True
                out.append(l)
            return out
        rc, out = tampered(target, edit_g)
        control("B7 inflated V G floor REJECTED", rc == 1,
                out.strip().splitlines()[-1] if out.strip() else "")


def part_c():
    print("== C. regression vs frozen spike bracket (n=4) ==")
    rc, out = run_certify(4, os.path.join(BASE, "witness_lb_n4.txt.gz"))
    control("C1 n=4 certificate verifies end-to-end", rc == 0,
            out.strip().splitlines()[0] if out.strip() else "")
    import re
    with gzip.open(os.path.join(BASE, "witness_lb_n4.txt.gz"), "rt",
                   encoding="ascii") as f:
        kv = {}
        f.readline()
        for _ in range(3):
            t = f.readline().split()
            kv[t[0]] = X.parse_fr(t[1])
    spike_lb = F(1709758511885, 10 ** 12)
    spike_ub_nodes = (F(-1), F(-3233, 7507), F(3233, 7507), F(1))
    spike_ub = X.I_exact(spike_ub_nodes)
    ok = (kv["lb"] >= spike_lb) and (kv["ub"] <= spike_ub) \
        and kv["lb"] <= kv["ub"]
    control("C2 new bracket nested in spike bracket + consistent", ok,
            "[%s, %s] within [%s, spikeUB]"
            % (X.dec_str(kv["lb"], 12, "floor"),
               X.dec_str(kv["ub"], 12, "ceil"),
               X.dec_str(spike_lb, 12, "floor")))


def main():
    part_a()
    part_b()
    part_c()
    print("ALL %d CONTROLS PASS" % _N[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
