"""Verifier.  Tests of endcheck.py.  usage: python endtest.py poles | kernel | eval | fail | ident
poles : lemma P.  The functions j01, inner, outer, forms of endcheck.py are run unchanged over the exact field Q(K,J,jets of all stored functions) instead of balls.
        Every coefficient that endcheck.py drops (T.drop) must be zero IN THIS FIELD.  So all cancelled poles at r=0, r=k vanish identically, for every certificate that satisfies the exact relations.
kernel: F^e N = 0 as an identity in t,w,r and the free functions (sympy).
eval  : the matrices of endcheck.py against an evaluation of END_FORMAT.md in 60-digit arithmetic (derivatives of derived fields by numerical differentiation).
fail  : damaged certificates must be rejected.
ident : NUMERICAL. For random sums of Gaussians v with v(A)=v(B): B-G-int|grad psi|^2-int(V-1)psi^2 from its definition against 2 int_H F^e+F^o + 2 int_wall (C6)+(C5) forms (ENDPIECE Section 3)."""
import sys, os, random, shutil, tempfile
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); FILE = os.path.join(HERE, "END_eps0.8.npz"); sys.path.insert(0, HERE)
import numpy as np, endcheck as E

def poles(NN=7):
    from sympy.polys.fields import field
    from sympy import QQ
    names = ["i_s0", "i_s1", "i_s3", "i_om", "i_a00", "i_a22", "i_b0", "i_o2", "i_n2", "i_n3"] + ["pi_" + n for n in ("a00", "a01", "a11", "a22", "b0", "b1", "om")]; on = ["o_" + n for n in ("s0", "s2", "o1", "o2", "o3", "n2", "n3", "a00", "a01", "a11", "a22", "b0", "b1", "om")] + ["po_" + n for n in ("a00", "a01", "a11", "a22", "b0", "b1", "om")]
    for kind, side in (("0", "i"), ("k", "i"), ("k", "o")):
        use = names if side == "i" else on; res = field(["K", "J", "ue"] + ["%s_%d" % (n, j) for n in use for j in range(4)], QQ); F = res[0]; g = dict(zip([str(s) for s in F.symbols], res[1:])); K, J, ue = g["K"], g["J"], g["ue"]; Z = F.zero; one = F.one
        class CL(list): m = 0
        class T:
            count = 0; mult = []
            def __init__(s, C, v, c):
                s.C, s.v = C, v; m = c.m if isinstance(c, CL) else NN; c = [conv(x) for x in c][:NN]; s.c = CL(c + [Z]*(NN - len(c))); s.c.m = min(m, NN)            # c[j], j<m, are exact
            def at(s, v):
                c = CL(([Z]*(s.v - v) + list(s.c))[:NN]); c.m = min(NN, s.c.m + s.v - v); return c
            def __add__(s, o):
                if not isinstance(o, T): o = T(s.C, 0, [o])
                v = min(s.v, o.v); a, b = s.at(v), o.at(v); c = CL(x + y for x, y in zip(a, b)); c.m = min(a.m, b.m); return T(s.C, v, c)
            __radd__ = __add__
            def __neg__(s): c = CL(-x for x in s.c); c.m = s.c.m; return T(s.C, s.v, c)
            def __sub__(s, o): return s + (-o)
            def __rsub__(s, o): return (-s) + o
            def __mul__(s, o):
                if not isinstance(o, T): c = CL(x*conv(o) for x in s.c); c.m = s.c.m; return T(s.C, s.v, c)
                m = min(s.c.m, o.c.m); c = CL(sum((s.c[j]*o.c[n - j] for j in range(n + 1)), Z) if n < m else Z for n in range(NN)); c.m = m; return T(s.C, s.v + o.v, c)
            __rmul__ = __mul__
            def inv(s):
                c = s.c; assert c[0] != 0; g0 = 1/c[0]; h = [g0]
                for n in range(1, c.m): h.append(-g0*sum((c[j]*h[n - j] for j in range(1, n + 1)), Z))
                h = CL(h + [Z]*(NN - len(h))); h.m = c.m; return T(s.C, -s.v, h)
            def __truediv__(s, o): return s*o.inv() if isinstance(o, T) else s*(1/conv(o))
            def drop(s, m):
                assert m <= s.c.m, "order too low"
                for j in range(m): assert s.c[j] == 0, ("NOT ZERO", j, s.c[j]); T.count += 1
                c = CL(list(s.c[m:])); c.m = s.c.m - m; return T(s.C, s.v + m, c)
        def conv(x):
            if isinstance(x, float): assert x == int(x); x = int(x)
            return x if isinstance(x, type(one)) else F(x)
        saved = {n: getattr(E, n) for n in ("T", "arb", "ball", "K", "J0K", "T0", "HALF", "ZERO", "ONE", "N")}
        E.T, E.arb, E.ball, E.K, E.J0K, E.T0, E.HALF, E.ZERO, E.ONE, E.N = T, conv, (lambda m, r: Z), K, J, 2*(1 - J), one/2, Z, one, NN
        T0 = E.T0; q = {n: [g["%s_%d" % (n, j)] for j in range(4)] for n in use}                                                   # value and three Taylor coefficients at the centre, in x=r-rc
        class D: pass
        D.ie = 5; D.ue = ue; D.I = {n: n for n in use}; D.O = D.I; D.ui = D.uo = None; w0 = T0*T0*q["i_a00"][0] - 3 if side == "i" else None
        if kind == "0":
            q["i_om"][0] = (1 + w0)/K; q["i_om"][1] = (1 + w0)/K**2; q["i_b0"][0] = (w0 + 2)/T0
            for n in ("i_a00", "i_b0", "i_a22"): q[n][1] = Z
            D.C = q["pi_b0"][0] - q["pi_a01"][0]
        elif side == "i":
            gg = q["i_om"][0]; a = 2/K - 3*gg; be = q["i_b0"][0]; s0 = K**4*q["i_s0"][0] + K**2/T0**2; D.C = g["ue"]                    # C is free here: ue does not occur for i>=ie
            q["i_n3"][0] = -gg/K**2; q["i_o2"][0] = -be/K**2; q["i_n2"][0] = Z; q["i_a22"][0] = a/K; q["pi_om"][0] = -one; q["pi_om"][1] = -gg; q["pi_b0"][0] = be; q["pi_a22"][0] = a/K; q["pi_b1"][0] = -a/(2*K); q["pi_a11"][0] = Z; q["pi_a01"][0] = s0/2
        else:
            s0, a, eta, be = q["o_s0"][0], q["o_a22"][0], q["o_om"][1], q["o_b0"][0]; q["o_s2"][:2] = [one, Z]; q["o_om"][0] = q["po_om"][0] = -one; q["po_om"][1] = eta; q["o_n3"][:2] = [Z, -eta]; q["o_n2"][0] = Z; q["o_a01"][0] = q["po_a01"][0] = s0/2; q["o_o1"][0] = -s0/2; q["o_a11"][0] = q["po_a11"][0] = Z; q["po_b0"][0] = be; q["o_o2"][0] = -be; q["po_a22"][0] = a; q["o_b1"][0] = q["po_b1"][0] = -a/2; q["o_o3"][0] = a/2 - eta/2
        def poly(C, br, n, i, uc): c = q[n]; return T(C, 0, c), T(C, 0, [c[1], 2*c[2], 3*c[3]])
        D.poly = staticmethod(poly)
        class C: rc = Z if kind == "0" else K
        i = 0 if kind == "0" else 6; uc = 0. if kind == "0" else 1.
        cm, e, o, gg = (E.inner if side == "i" else E.outer)(D, C, uc, i, kind); mats = [E.forms(cm, e, gg, kind), E.forms(cm, o, gg, kind)]; bad = [f.v for M in mats for B in M for row in B for f in row if f.v < 0]
        if kind == "k": f1, f2 = o["a11"], o["a22"] + 2*o["b1"]; f1.drop(1 - f1.v); f2.drop(1 - f2.v); e["a11"].drop(1 - e["a11"].v)
        print("poles: centre r=%s, side %s: %d dropped coefficients are zero in Q(K,J,jets); entries with a remaining pole: %d; lowest valid order kept: %d" % (kind, side, T.count, len(bad), min(f.v + f.c.m for M in mats for B in M for row in B for f in row)))
        for n, v in saved.items(): setattr(E, n, v)

def kernel():
    import sympy as sp
    t, w, r = sp.symbols("t w r", nonzero=True); fr = {}
    def fn(n): f = sp.Symbol(n); fr[f] = sp.Symbol(n + "'"); return f
    s0, s1, qq, om, a00, b0, o2, n2, n3 = [fn(n) for n in ("s0", "s1", "qq", "om", "a00", "b0", "o2", "n2", "n3")]; omp = fr[om]; ompp = sp.Symbol("om''"); V = 1/r**2
    def D(f): return sp.diff(f, r) + sp.diff(f, t)*(w*t - 1) + sp.diff(f, w)*(w**2 - w/r + 1 - V) + sum(sp.diff(f, a)*b for a, b in fr.items()) + sp.diff(f, omp)*ompp
    h = sp.Rational(1, 2); s2 = 1 + 2*t*s1 - t**2*s0; s3 = s2 + qq; o1 = (w*t - 1)*s0 + h*(t*D(s0) - D(s1)); o3 = (s2 + s3 - t*s1)/(2*r) + t*o2 + w*(n3 - t*n2); a01 = t*a00 + w*(t*s0 - s1); a11 = 2*t*a01 - t**2*a00 - (1 + om)/r; b1 = w*(1 + om) - 1/r + t*b0 - omp/2
    v, p, a, c, al, be, ta = N = (t, -1, w, -1/r, w*t, -w, 0)
    rows = [(D(a00) + a00/r - (V - 1)*s0)*v + (a00 + D(a01) + (a01 - b0)/r - (V - 1)*s1)*p + a01*a + b0*c + h*D(s0)*al + (h*D(s1) - o1)*be + (s1/(2*r) - o2)*ta,
            (a00 + D(a01) + (a01 - b0)/r - (V - 1)*s1)*v + (-1 - (V - 1)*s2 + 2*a01 + D(a11) + (a11 - 2*b1)/r)*p + a11*a + (b1 + omp/2)*c + (h*D(s1) + s0 + o1)*al + (h*D(s2) + s1)*be + ((s2 - s3)/(2*r) - o3)*ta,
            a01*v + a11*p + a + (1 + om)*c + s1*al + s2*be, b0*v + (b1 + omp/2)*p + (1 + om)*a + c + s3*ta,
            h*D(s0)*v + (h*D(s1) + s0 + o1)*p + s1*a + s0*al + s1*be + n2*ta, (h*D(s1) - o1)*v + (h*D(s2) + s1)*p + s2*a + s1*al + s2*be + n3*ta, (s1/(2*r) - o2)*v + ((s2 - s3)/(2*r) - o3)*p + s3*c + n2*al + n3*be + s3*ta]
    res = [sp.simplify(sp.expand(x)) for x in rows]; print("kernel: F^e N =", res); assert all(x == 0 for x in res)

def mpfields(D, r, st):
    """END_FORMAT.md Section 3, evaluated in mpmath at r (r<k: 'i', r>k: 'o'); st: 'e' or 'o'"""
    import mpmath as mp
    k = mp.besseljzero(1, 1); J = mp.besselj(0, k); T0 = 2*(1 - J); u = r/k; side = "i" if r < k else "o"; br, co = (D.ui, D.I) if side == "i" else (D.uo, D.O); i = max(j for j in range(len(br) - 1) if mp.mpf(br[j]) <= u); th = (u - mp.mpf(br[i]))/(mp.mpf(br[i + 1]) - mp.mpf(br[i])); q = lambda x: mp.mpf(x.mid().str(60, radius=False))
    f = lambda n: sum(q(co[n][i][j])*mp.binomial(3, j)*th**j*(1 - th)**(3 - j) for j in range(4)); d1 = lambda n: 3*sum((q(co[n][i][j + 1]) - q(co[n][i][j]))*mp.binomial(2, j)*th**j*(1 - th)**(2 - j) for j in range(3))/(k*(mp.mpf(br[i + 1]) - mp.mpf(br[i])))
    R = {}
    if side == "o":
        R.update(s0=f("o_s0"), s1=mp.mpf(0), s2=f("o_s2"), s3=f("o_s2"), **{n: f("o_" + n) for n in ("o1", "o2", "o3", "n2", "n3")}); pre = "o_" if st == "e" else "po_"; R.update({n: f(pre + n) for n in ("a00", "a01", "a11", "a22", "b0", "b1", "om")}); return R
    t = (mp.besselj(0, r) - J)/mp.besselj(1, r); w = 1/r - mp.besselj(0, r)/mp.besselj(1, r); de = k - r; e = max(k*mp.mpf(D.ue) - r, 0); s0f = lambda x: None
    s0 = r**4*f("i_s0") + r**2/T0**2; s0p = r**4*d1("i_s0") + 4*r**3*f("i_s0") + 2*r/T0**2; s1 = r**3*e**2*f("i_s1"); s1p = r**3*e**2*d1("i_s1") + (3*r**2*e**2 - 2*r**3*e)*f("i_s1"); s2 = 1 + 2*t*s1 - t**2*s0; s3 = s2 + r**2*e**2*f("i_s3"); o2 = r**2*f("i_o2"); n2 = r**3*f("i_n2"); n3 = r**2*de*f("i_n3")
    R.update(s0=s0, s1=s1, s2=s2, s3=s3, o2=o2, n2=n2, n3=n3, o1=(w*t - 1)*s0 + (t*s0p - s1p)/2, o3=(s2 + s3 - t*s1)/(2*r) + t*o2 + w*(n3 - t*n2))
    if st == "e":
        om = -1 + de*f("i_om"); omp = de*d1("i_om") - f("i_om"); a00 = r*f("i_a00"); b0 = f("i_b0"); a01 = t*a00 + w*(t*s0 - s1); R.update(om=om, a00=a00, a22=r*f("i_a22"), b0=b0, a01=a01, a11=2*t*a01 - t**2*a00 - (1 + om)/r, b1=w*(1 + om) - 1/r + t*b0 - omp/2)
    else: C = q(D.C); R.update(a00=C/r + r*f("pi_a00"), a01=f("pi_a01"), a11=r*f("pi_a11"), a22=r*f("pi_a22"), b0=f("pi_b0"), b1=r*f("pi_b1"), om=f("pi_om"))
    return R
def mpform(D, r, st):
    """12x12 matrix of F of END_FORMAT.md Section 4 by polarisation of the written formula; order v,p,q,a,b,c,al,be,ka,mu,nu,ta"""
    import mpmath as mp
    R = mpfields(D, r, st); h = mp.mpf(10)**(-20); R1, R2 = mpfields(D, r + h, st), mpfields(D, r - h, st); d = {n: (R1[n] - R2[n])/(2*h) for n in R}; V = 1/r**2
    def F(z):
        v, p, q, a, b, c, al, be, ka, mu, nu, ta = z; s0, s1, s2, s3 = [R["s%d" % j] for j in range(4)]; S = s0*v*v + 2*s1*v*p + s2*p*p + s3*q*q; W = s0*(al**2 + mu**2) + 2*s1*(al*be + mu*nu) + s2*(be**2 + nu**2) + s3*(ka**2 + ta**2)
        G = al*(d["s0"]*v + (d["s1"] + 2*s0)*p + 2*s1*a) + be*(d["s1"]*v + (d["s2"] + 2*s1)*p + 2*s2*a) + ka*(d["s3"]*q + 2*s3*b) + mu*((2*s0 + s1/r)*q + 2*s1*b) + nu*((2*s1 + (s2 - s3)/r)*q + 2*s2*b) + ta*(s1/r*v + (s2 - s3)/r*p + 2*s3*c)
        Kk = 2*R["o1"]*(al*p - be*v) + 2*R["o2"]*(q*mu - v*ta) + 2*R["o3"]*(q*nu - p*ta) + 2*R["n2"]*(al*ta - ka*mu) + 2*R["n3"]*(be*ta - ka*nu); a00, a01, a11, a22, b0, b1, om = [R[n] for n in ("a00", "a01", "a11", "a22", "b0", "b1", "om")]
        dv = (d["a00"] + a00/r)*v*v + 2*(a00 + d["a01"] + (a01 - b0)/r)*v*p + 2*a01*v*a + 2*b0*v*c + (2*a01 + d["a11"] + (a11 - 2*b1)/r)*p*p + 2*a11*p*a + 2*(b1 + d["om"]/2)*p*c + (2*b0 + d["a22"] + (a22 + 2*b1)/r)*q*q + 2*(a22 + b1 - d["om"]/2)*q*b + 2*om*(a*c - b*b)
        return (a + c)**2 - p*p - q*q - (V - 1)*S + W + G + dv + Kk
    I = lambda *ix: [mp.mpf(int(j in ix)) for j in range(12)]; dg = [F(I(j)) for j in range(12)]; return [[dg[i] if i == j else (F(I(i, j)) - dg[i] - dg[j])/2 for j in range(12)] for i in range(12)], R
def evaluate(n=60):
    import mpmath as mp
    mp.mp.dps = 60; random.seed(3); D = E.Data(FILE); IE, IO = [0, 1, 3, 5, 6, 7, 11], [2, 4, 8, 9, 10]; worst = 0; out = 0; mine = 9
    pts = [("i", None) for _ in range(n)] + [("o", None) for _ in range(n)]
    for side, _ in pts:
        br = D.ui if side == "i" else D.uo; i = random.randrange(len(br) - 1); a, b = br[i], br[i + 1]
        for _ in range(random.randrange(5)): m = (a + b)/2; a, b = (a, m) if random.random() < .5 else (m, b)
        C, uc, kind = E.cell_of(a, b, side); h = min(C.h, .004) if kind != "m" else C.h; C = E.Cell(C.rc, h); lo, hi = ((0, 1) if kind == "0" else ((-1, 0) if side == "i" else (0, 1))) if kind != "m" else (-1, 1); x = mp.mpf(random.uniform(lo, hi))*mp.mpf(h)*mp.mpf(.99999); x = x if abs(x) > 1e-7 else mp.mpf("1e-5")*(1 if lo == 0 else -1); r = mp.mpf(C.rc.mid().str(60, radius=False)) + x; X = E.arb(mp.nstr(x, 60))
        for st, k0 in (("e", 0), ("o", 2)):
            M, _ = mpform(D, r, st); mats = E.matrices(D, side, C, uc, i, kind)
            for (nm, B, idx), sel in zip(mats[k0:k0 + 2], (IE, IO)):
                P = mp.matrix(len(sel)); m = len(sel)
                for j in range(m): P[j, j] = 1/r if (kind == "0" and sel[j] >= 6) else 1
                if kind == "k":
                    for aa, bs in (((2, (5,)), (3, (6,))) if m == 7 else ((1, (2, 4)),)):
                        P[aa, aa] = 1/x
                        for bb in bs: P[bb, aa] = -1/x
                Q = P.T*mp.matrix([[M[i1][j1] for j1 in sel] for i1 in sel])*P
                for i1 in range(m):
                    for j1 in range(m):
                        f = B[i1][j1]; y = sum((c*X**j for j, c in enumerate(f.c)), E.ZERO)*X**f.v; dd = abs(y - E.arb(mp.nstr(Q[i1, j1], 50))); worst = max(worst, float(dd.lower())); out += float(dd.lower()) > 1e-22
    print("eval: %d random points, all entries of F^e, F^o in the scaled variables: largest distance from the ball %.1e, entries further away than 1e-22: %d" % (len(pts), worst, out)); assert out == 0

def fail():
    import io, contextlib
    z = dict(np.load(FILE)); random.seed(5); tmp = tempfile.mkdtemp(dir=os.environ.get("TMP")); ok = 0; tot = 0
    def test(label, **ch):
        nonlocal ok, tot
        y = {k: np.array(v, copy=True) for k, v in z.items()}; y.update(ch); f = os.path.join(tmp, "x.npz"); np.savez(f, **y)
        with contextlib.redirect_stdout(io.StringIO()): o = E.run(f)
        tot += 1; ok += not o["CERTIFIED"]; print("  %-52s certified=%s far=%s wall=%s interior=%s override=%.1e" % (label, o["CERTIFIED"], o["far"][0], o["wall"][0], o["interior"][0], o["override"]))
    def ch(key, nm, i, j, d): A = z[key].copy(); n = list(z[key + "_names"]).index(nm) if nm else None; A[(n, i, j) if nm else (i, j)] += d; return {key: A}
    for nm, i, d in (("i_s0", 5, .02), ("i_s0", 5, -.02), ("i_a22", 7, .6), ("i_b0", 8, .5), ("i_om", 9, .5), ("pi_a00", 4, .8), ("pi_a01", 6, -.6), ("pi_om", 3, .7), ("i_o2", 9, .2)): test("inner %s cell %d %+g" % (nm, i, d), **ch("I", nm, i, 2, d))
    for nm, i, d in (("o_s0", 5, .6), ("o_s2", 6, .5), ("o_a01", 4, .5), ("o_o1", 7, .5), ("po_om", 5, .6), ("o_a00", 8, .6)): test("outer %s cell %d %+g" % (nm, i, d), **ch("O", nm, i, 2, d))
    test("wall G cell 3 -.5", **ch("GI", None, 3, 1, -.5)); test("wall G outer cell 4 -.6", **ch("GO", None, 4, 1, -.6))
    for n, d in (("tau", -.15), ("Kinf", .3), ("c1e", -.2), ("ome", .5), ("omo", -.5)): test("far %s %+g" % (n, d), **{n: z[n] + d})
    u = z["ui"].copy(); u[int(z["ie"])] = 0.62; test("break r_e moved to .62 k (order broken)", ui=u) if all(np.diff(u) > 0) else None
    shutil.rmtree(tmp); print("fail: %d of %d damaged certificates rejected" % (ok, tot))
def ident(seed=4, ng=20, nth=120, pin=True):
    from scipy.special import j0, j1
    D = E.Data(FILE); fl = lambda c: np.array([[float(x.mid()) for x in row] for row in c]); I = {n: fl(D.I[n]) for n in D.I}; O = {n: fl(D.O[n]) for n in D.O}; ui, uo, K, J, C = np.array(D.ui, float), np.array(D.uo, float), float(E.K.mid()), float(E.J0K.mid()), float(D.C.mid()); T0 = 2*(1 - J); re, R0 = K*float(D.ue), K*uo[-1]
    def sp(br, c, u): i = np.clip(np.searchsorted(br, u, side="right") - 1, 0, len(br) - 2); t = (u - br[i])/(br[i + 1] - br[i]); c = c[i]; return c[:, 0]*(1 - t)**3 + 3*c[:, 1]*t*(1 - t)**2 + 3*c[:, 2]*t*t*(1 - t) + c[:, 3]*t**3
    def dsp(br, c, u): i = np.clip(np.searchsorted(br, u, side="right") - 1, 0, len(br) - 2); H = K*(br[i + 1] - br[i]); t = (u - br[i])/(br[i + 1] - br[i]); c = c[i]; return 3*((c[:, 1] - c[:, 0])*(1 - t)**2 + 2*(c[:, 2] - c[:, 1])*t*(1 - t) + (c[:, 3] - c[:, 2])*t*t)/H
    names = ("s0", "s1", "s2", "s3", "o1", "o2", "o3", "n2", "n3", "a00", "a01", "a11", "a22", "b0", "b1", "om")
    def fields(r, st):
        """r: array inside ONE region (all < k or all > k)"""
        u = r/K
        if r[0] < K:
            f = lambda n: sp(ui, I[n], u); d1 = lambda n: dsp(ui, I[n], u); t = (j0(r) - J)/j1(r); w = 1/r - j0(r)/j1(r); de = K - r; e = np.maximum(re - r, 0); s0 = r**4*f("i_s0") + r**2/T0**2; s0p = r**4*d1("i_s0") + 4*r**3*f("i_s0") + 2*r/T0**2; s1 = r**3*e**2*f("i_s1"); s1p = r**3*e**2*d1("i_s1") + (3*r**2*e**2 - 2*r**3*e)*f("i_s1"); tp = w*t - 1; wp = w*w - w/r + 1 - 1/r**2; s2 = 1 + 2*t*s1 - t**2*s0; s2p = 2*tp*s1 + 2*t*s1p - 2*t*tp*s0 - t*t*s0p; s3 = s2 + r**2*e**2*f("i_s3"); s3p = s2p + r**2*e**2*d1("i_s3") + (2*r*e**2 - 2*r**2*e)*f("i_s3"); d = dict(s0=s0p, s1=s1p, s2=s2p, s3=s3p); lin = lambda n: f(n) + r*d1(n); o2 = r**2*f("i_o2"); n2 = r**3*f("i_n2"); n3 = r**2*de*f("i_n3"); R = dict(s0=s0, s1=s1, s2=s2, s3=s3, o1=(w*t - 1)*s0 + (t*s0p - s1p)/2, o2=o2, o3=(s2 + s3 - t*s1)/(2*r) + t*o2 + w*(n3 - t*n2), n2=n2, n3=n3)
            if st == "e": om = -1 + de*f("i_om"); omp = de*d1("i_om") - f("i_om"); a00 = r*f("i_a00"); b0 = f("i_b0"); a01 = t*a00 + w*(t*s0 - s1); R.update(a00=a00, a01=a01, a11=2*t*a01 - t**2*a00 - (1 + om)/r, a22=r*f("i_a22"), b0=b0, b1=w*(1 + om) - 1/r + t*b0 - omp/2, om=om); a1 = tp*a00 + t*lin("i_a00") + wp*(t*s0 - s1) + w*(tp*s0 + t*s0p - s1p); d.update(a00=lin("i_a00"), a22=lin("i_a22"), om=omp, a01=a1, a11=2*tp*a01 + 2*t*a1 - 2*t*tp*a00 - t*t*lin("i_a00") - omp/r + (1 + om)/r**2)
            else: R.update(a00=C/r + r*f("pi_a00"), a01=f("pi_a01"), a11=r*f("pi_a11"), a22=r*f("pi_a22"), b0=f("pi_b0"), b1=r*f("pi_b1"), om=f("pi_om")); d.update(a00=-C/r**2 + lin("pi_a00"), a01=d1("pi_a01"), a11=lin("pi_a11"), a22=lin("pi_a22"), om=d1("pi_om"))
        else:
            v = np.minimum(u, uo[-1]); g = lambda n: sp(uo, O[n], v); g1 = lambda n: dsp(uo, O[n], v)*(u < uo[-1]); d = dict(s0=g1("o_s0"), s1=0*r, s2=g1("o_s2"), s3=g1("o_s2"), **{n: g1(("o_" if st == "e" else "po_") + n) for n in ("a00", "a01", "a11", "a22", "om")}); R = dict(s0=g("o_s0"), s1=0*r, s2=g("o_s2"), s3=g("o_s2"), **{n: g("o_" + n) for n in names[4:9]}, **{n: g(("o_" if st == "e" else "po_") + n) for n in names[9:]})
        return R, d
    def F(R, d, r, z):
        v, p, q, a, b, c, al, be, ka, mu, nu, ta = z; s0, s1, s2, s3 = [R["s%d" % j] for j in range(4)]; V = 1/r**2; o1, o2, o3, n2, n3, a00, a01, a11, a22, b0, b1, om = [R[n] for n in names[4:]]
        G = al*(d["s0"]*v + (d["s1"] + 2*s0)*p + 2*s1*a) + be*(d["s1"]*v + (d["s2"] + 2*s1)*p + 2*s2*a) + ka*(d["s3"]*q + 2*s3*b) + mu*((2*s0 + s1/r)*q + 2*s1*b) + nu*((2*s1 + (s2 - s3)/r)*q + 2*s2*b) + ta*(s1/r*v + (s2 - s3)/r*p + 2*s3*c)
        W = s0*(al**2 + mu**2) + 2*s1*(al*be + mu*nu) + s2*(be**2 + nu**2) + s3*(ka**2 + ta**2); Kk = 2*o1*(al*p - be*v) + 2*o2*(q*mu - v*ta) + 2*o3*(q*nu - p*ta) + 2*n2*(al*ta - ka*mu) + 2*n3*(be*ta - ka*nu)
        dv = (d["a00"] + a00/r)*v*v + 2*(a00 + d["a01"] + (a01 - b0)/r)*v*p + 2*a01*v*a + 2*b0*v*c + (2*a01 + d["a11"] + (a11 - 2*b1)/r)*p*p + 2*a11*p*a + 2*(b1 + d["om"]/2)*p*c + (2*b0 + d["a22"] + (a22 + 2*b1)/r)*q*q + 2*(a22 + b1 - d["om"]/2)*q*b + 2*om*(a*c - b*b)
        return (a + c)**2 - p*p - q*q - (V - 1)*(s0*v*v + 2*s1*v*p + s2*p*p + s3*q*q) + W + G + dv + Kk
    def jet(P, x, y, cr, sr):
        c, X, Y, S = P; dx, dy = x[..., None] - X, y[..., None] - Y; g = c*np.exp(-(dx**2 + dy**2)/(2*S**2)); v = g.sum(-1); vx = (-dx/S**2*g).sum(-1); vy = (-dy/S**2*g).sum(-1); xx = ((dx**2/S**4 - 1/S**2)*g).sum(-1); yy = ((dy**2/S**4 - 1/S**2)*g).sum(-1); xy = (dx*dy/S**4*g).sum(-1)
        return np.stack([v, cr*vx + sr*vy, -sr*vx + cr*vy, cr*cr*xx + 2*cr*sr*xy + sr*sr*yy, -cr*sr*xx + (cr*cr - sr*sr)*xy + cr*sr*yy, sr*sr*xx - 2*cr*sr*xy + cr*cr*yy])
    rng = np.random.default_rng(seed); gx, gw = np.polynomial.legendre.leggauss(ng); tx, tw = np.polynomial.legendre.leggauss(nth)
    for d in (3.032, 3.2, 3.6, 3.95, 5.):
        n = 7; P = [rng.normal(size=n), rng.uniform(-d - 2, d + 2, n), rng.uniform(-2.5, 2.5, n), rng.uniform(.7, 1.8, n)]; val = lambda P, x: float((P[0]*np.exp(-((x - P[1])**2 + P[2]**2)/(2*P[3]**2))).sum()); P[0] = np.append(P[0], 0.); P[1] = np.append(P[1], d + .3); P[2] = np.append(P[2], .2); P[3] = np.append(P[3], .9); one = [np.array([1.])] + [q[-1:] for q in P[1:]]; P[0][-1] = -(val(P, d) - val(P, -d))/(val(one, d) - val(one, -d)) if pin else .4; Pt = [P[0], -P[1], P[2], P[3]]                    # plane coordinates, A=(d,0), B=(-d,0), the wall x=0
        cuts = sorted(set([0.] + [K*x for x in ui] + [K*x for x in uo] + [d, d + .02, d + .15, d + .6] + list(np.arange(R0, 16, .8)))); L = np.zeros(6)
        for r0, r1 in zip(cuts[:-1], cuts[1:]):
            if r1 - r0 < 1e-12: continue
            sub = r0 if r0 != d else None; y = (gx + 1)/2; r = r0 + (r1 - r0)*(y if sub is not None else y**2); wr = gw/2*(r1 - r0)*(1 if sub is not None else 2*y)                                             # square root end of the arc at r=d
            tm = np.where(r > d, np.arccos(np.clip(-d/r, -1, 1)), np.pi); th = tm[:, None]*tx[None]; wt = wr[:, None]*tm[:, None]*tw[None]*r[:, None]; cr, sr = np.cos(th), np.sin(th); rr = np.broadcast_to(r[:, None], th.shape); x, yy = d + rr*cr, rr*sr; fd = {}
            for st in ("e", "o"): fd[st] = tuple({m: q[m][:, None] for m in q} for q in fields(r, st))
            R, dR = fd["e"]; Z = []; dens = 0
            for Q in (P, Pt):
                v, p, q, a, b, c = jt = jet(Q, x, yy, cr, sr); s0, s1, s2, s3 = [R["s%d" % j] for j in range(4)]; sg = s0*v*v + 2*s1*v*p + s2*p*p + s3*q*q
                gr = dR["s0"]*v*v + 2*dR["s1"]*v*p + dR["s2"]*p*p + dR["s3"]*q*q + 2*s0*v*p + 2*s1*(p*p + v*a) + 2*s2*p*a + 2*s3*q*b; gt = 2*s0*v*q + 2*s1*(q*p + v*(b + q/rr)) + 2*s2*p*(b + q/rr) + 2*s3*q*(c - p/rr); w1, w2 = -gr/(2*sg), -gt/(2*sg); dens = dens + (a + c)**2 - p*p - q*q - (1/rr**2 - 1)*sg - (gr**2 + gt**2)/(4*sg); Z.append(np.concatenate([jt, [w1*v, w1*p, w1*q, w2*v, w2*p, w2*q]])); L[4] += (wt*(a + c)**2).sum()
            Zp, Zm = (Z[0] + Z[1])/2, (Z[0] - Z[1])/2; L[0] += (wt*dens).sum(); L[1] += (wt*2*F(R, dR, rr, Zp)).sum(); L[2] += (wt*2*F(*fd["o"], rr, Zm)).sum()
        Gs = lambda r: np.where(r < K, sp(np.array(D.ug, float), fl(D.GI), r/K), sp(uo, fl(D.GO), np.minimum(r/K, uo[-1])))
        dGs = lambda r: np.where(r < K, dsp(np.array(D.ug, float), fl(D.GI), r/K), np.where(r < R0, dsp(uo, fl(D.GO), np.minimum(r/K, uo[-1])), 0.))
        tc = sorted(set([0.] + [float(np.sqrt(x*x - d*d)) for x in [K*z for z in list(ui) + list(uo) + list(np.array(D.ug, float))] if x > d] + list(np.arange(.3, 14, .7))))
        for t0, t1 in zip(tc[:-1], tc[1:]):
            if t1 - t0 < 1e-12: continue
            t = t0 + (t1 - t0)*(gx + 1)/2; wt = gw/2*(t1 - t0); r = np.hypot(d, t); c, s = d/r, t/r
            for sg in (1, -1):
                x = np.zeros_like(t); y = sg*t; J1, J2 = jet(P, x, y, 1., 0.), jet(Pt, x, y, 1., 0.); e, o = (J1 + J2)/2, (J1 - J2)/2                                     # frame (n into H = +x, tangent y)
                r_ = r; reg = [fields(r_[m], st)[0] if m.any() else None for st in ("e", "o") for m in (r_ < K, r_ >= K)]; mg = lambda i, n: np.concatenate([q[n] for q in reg[i:i + 2] if q is not None]); f = lambda st, n: mg(0 if st == "e" else 2, n)
                ss, et, oo_n = sg*s, e[2], o[1]; L[3] += 2*(wt*c*((-ss**2*(f("e", "a11") - 2*f("e", "b1")) - (1 - ss**2)*f("e", "a22"))*et**2 + 2*ss*(f("e", "b0") - f("e", "a01") + Gs(r))*et*e[0] + (-f("e", "a00") + Gs(r)/r + ss**2*(dGs(r) - 2*Gs(r)/r))*e[0]**2)).sum(); L[5] += 2*(wt*-c*oo_n**2*(c**2*f("o", "a11") + (1 - c**2)*(f("o", "a22") + 2*f("o", "b1")))).sum()
        print("ident: d=%.3f  int over H of D[v]+D[v~] = %.8f;  2 int F^e = %.8f, 2 int F^o = %.8f, wall even %.8f, wall odd %.8f;  difference %.1e  (int (Lap v)^2 = %.4f, v(A)-v(B) = %.0e)" % (d, L[0], L[1], L[2], L[3], L[5], L[0] - L[1] - L[2] - L[3] - L[5], L[4], val(P, d) - val(P, -d)) + ("" if pin else "; no pin: predicted difference 4 pi C o(A)^2 = %.8f, found %.8f" % (np.pi*C*(val(P, d) - val(P, -d))**2, L[0] - L[1] - L[2] - L[3] - L[5])))
if __name__ == "__main__":
    for a in sys.argv[1:]: {"poles": poles, "kernel": kernel, "eval": evaluate, "fail": fail, "ident": ident}[a]()
