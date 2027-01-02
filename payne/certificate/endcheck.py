"""Verifier.  Interval checker for the END certificate: radial fields about A, valid for ALL half distances d >= r_e (statement and proof: ENDPIECE.md, theorem E).
Arithmetic: python-flint balls (arb).  On every r-cell each function is f = x^v (c_0+..+c_{N-1}x^{N-1}+c_N x^N), x=r-rc, c_j balls, c_N encloses the remainder for all |x|<=h.
The certified object is the npz file (doubles) PLUS the rules in class Data: end coefficients fixed by the exact relations at r=0, r=k and r=R0 are replaced by their formulas.
usage: python endcheck.py FILE.npz [log=PATH]"""
import sys, os, json, time, hashlib
sys.dont_write_bytecode = True
import numpy as np
from flint import arb, arb_mat, arb_poly, ctx
ctx.prec = 200
N = 12; ZERO, ONE = arb(0), arb(1); HALF = arb(1)/2
def ball(m, rad): return arb(m, rad)
def bessel_k():
    """k=j_{1,1}: J1>0 on (0,3.8] and exactly one sign change in the enclosure (J1' <0 there)"""
    a = arb("3.8317059702075123156144358863081607665645452742878019287622989899"); lo, hi = a - arb("1e-55"), a + arb("1e-55")
    assert lo.bessel_j(1) > 0 and hi.bessel_j(1) < 0
    n = 400                                                   # J1(r)/r = 0F1(;2;-r^2/4)/2 > 0 on [0,lo]
    for i in range(n):
        x = arb((2*i + 1)*3.84/(2*n), 3.84/(2*n)*1.0000001); s = ZERO; term = HALF; q = -x*x/4
        for m in range(1, 25): s += term; term = term*q/(m*(m + 1))
        s += ball(0, 1)*abs(term)*2
        if not s > 0:                                          # last cells near k: use monotonicity, J1' = J0 - J1/r < 0 and J1(lo) > 0
            assert x > arb("3.7") and (x.bessel_j(0) - x.bessel_j(1)/x) < 0, i
    return a + ball(0, arb("1e-55"))
K = bessel_k(); J0K = K.bessel_j(0); T0 = 2*(1 - J0K)
class Cell:
    """centre rc (ball), half width h (upper bound, float), x in [-h,h]"""
    def __init__(s, rc, h): s.rc = rc; s.h = h; s.X = ball(0, h); s.pw = [ball(0, arb(h)**j) if j else ONE for j in range(2*N + 40)]
class T:
    __slots__ = ("C", "v", "c")
    def __init__(s, C, v, c): c = list(c)[:N + 1] if len(c) <= N + 1 else fold(C, c); s.C, s.v, s.c = C, v, c + [ZERO]*(N + 1 - len(c))
    def __add__(s, o):
        if not isinstance(o, T): o = T(s.C, 0, [arb(o)])
        v = min(s.v, o.v); a, b = s.at(v), o.at(v); return T(s.C, v, [x + y for x, y in zip(a, b)])
    __radd__ = __add__
    def at(s, v): return s.c if v == s.v else fold(s.C, [ZERO]*(s.v - v) + s.c)
    def __neg__(s): return T(s.C, s.v, [-x for x in s.c])
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if not isinstance(o, T): o = arb(o); return T(s.C, s.v, [x*o for x in s.c])
        p = arb_poly(s.c)*arb_poly(o.c); return T(s.C, s.v + o.v, fold(s.C, [p[i] for i in range(2*N + 1)]))
    __rmul__ = __mul__
    def inv(s):
        c = s.c; g0 = 1/c[0]; g = [g0]
        for n in range(1, N): g.append(-g0*sum((c[j]*g[n - j] for j in range(1, n + 1)), ZERO))
        p = arb_poly(c)*arb_poly(g); E = sum((p[n]*s.C.pw[n - N] for n in range(N, 2*N)), ZERO); R = sum((c[j]*s.C.pw[j] for j in range(N + 1)), ZERO); assert not R.contains(0), "division by an interval that contains 0"
        return T(s.C, -s.v, g + [-E/R])
    def __truediv__(s, o): return s*o.inv() if isinstance(o, T) else s*(1/arb(o))
    def drop(s, m):
        """the first m coefficients vanish identically by the exact relations (lemma P in ENDPIECE.md, proved symbolically by endtest.py poles)"""
        for j in range(m): assert s.c[j].contains(0) and s.c[j].rad() < arb("1e-30") and abs(s.c[j].mid()) < arb("1e-30"), ("pole does not cancel", j, s.c[j])
        return T(s.C, s.v + m, s.c[m:])
    def range(s): assert s.v >= 0, "pole"; return sum((x*p for x, p in zip(s.at(0), s.C.pw)), ZERO)
def fold(C, c):
    if len(c) <= N + 1: return list(c) + [ZERO]*(N + 1 - len(c))
    return list(c[:N]) + [sum((c[n]*C.pw[n - N] for n in range(N, len(c))), ZERO)]
class Data:
    """file + exact relations.  I[name][cell], O[name][cell]: 4 Bernstein coefficients in u=r/k (inner breaks ui on [0,1], outer breaks uo on [1,R0/k])"""
    def __init__(s, fn):
        z = np.load(fn, allow_pickle=False); s.ui, s.uo, s.ug = [[float(x) for x in z[n]] for n in ("ui", "uo", "ug")]; s.ie = int(z["ie"]); s.ue = s.ui[s.ie]
        for u in (s.ui, s.uo, s.ug): assert all(a < b for a, b in zip(u, u[1:]))
        assert s.ui[0] == 0 and s.ui[-1] == 1 == s.uo[0] and s.ug[0] == s.ue and s.ug[-1] == 1 and 0 < s.ie < len(s.ui) - 1
        rd = lambda key, nm: {n: [[arb(float(x)) for x in c] for c in z[key][i]] for i, n in enumerate(z[nm])}
        s.I, s.O = rd("I", "I_names"), rd("O", "O_names"); s.GI = [[arb(float(x)) for x in c] for c in z["GI"]]; s.GO = [[arb(float(x)) for x in c] for c in z["GO"]]; s.far = {n: arb(float(z[n])) for n in ("tau", "Kinf", "c1e", "c1o", "ome", "omo")}
        for F, n in ((s.I, len(s.ui) - 1), (s.O, len(s.uo) - 1)):
            for nm, c in F.items():
                assert len(c) == n
                for a, b in zip(c, c[1:]): b[0] = a[3]           # continuity at the breaks
        for c in (s.GI, s.GO):
            for a, b in zip(c, c[1:]): b[0] = a[3]
        s.dev = 0.; s.rules()
    def put(s, c, j, val):
        s.dev = max(s.dev, float(abs(c[j] - val).upper())); c[j] = val
    def slope(s, c, br, end, val):
        """prescribe d/dr at the left (0) or right (1) end of a cell, the end value being fixed already"""
        h = (arb(br[1]) - arb(br[0]))*K
        if end == 0: s.put(c, 1, c[0] + h*val/3)
        else: s.put(c, 2, c[3] - h*val/3)
    def rules(s):
        I, O, P = s.I, s.O, s.put; b0, bk, bo = s.ui[:2], s.ui[-2:], s.uo[:2]; f = lambda n: I[n][0]; l = lambda n: I[n][-1]; o = lambda n: O[n][0]; e = lambda n: O[n][-1]
        # r=0, exact sector: omega(0)=T0^2 a00'(0)-3, b0(0)=(omega(0)+2)/T0, zero slopes
        A0 = f("i_a00")[0]; w0 = T0*T0*A0 - 3; P(f("i_om"), 0, (1 + w0)/K); s.slope(f("i_om"), b0, 0, (1 + w0)/K/K); P(f("i_b0"), 0, (w0 + 2)/T0)
        for n in ("i_a00", "i_b0", "i_a22"): s.slope(f(n), b0, 0, ZERO)
        s.C = f("pi_b0")[0] - f("pi_a01")[0]                     # pinned sector: a00 = C/r + r pi_a00
        # r=k from inside
        s.S0K = K**4*l("i_s0")[3] + K*K/T0**2; g = l("i_om")[3]; s.g = g; a22 = 2/K - 3*g; s.a22k = a22; bi = l("i_b0")[3]
        P(l("i_n3"), 3, -g/K**2); P(l("i_o2"), 3, -bi/K**2); P(l("i_n2"), 3, ZERO); P(l("i_a22"), 3, a22/K); P(l("pi_om"), 3, -ONE); s.slope(l("pi_om"), bk, 1, -g); P(l("pi_b0"), 3, bi); P(l("pi_a22"), 3, a22/K); P(l("pi_b1"), 3, -a22/(2*K)); P(l("pi_a11"), 3, ZERO); P(l("pi_a01"), 3, s.S0K/2)
        # r=k from outside
        P(o("o_s0"), 0, s.S0K); P(o("o_s2"), 0, ONE); s.slope(o("o_s2"), bo, 0, ZERO); P(o("o_om"), 0, -ONE); P(o("po_om"), 0, -ONE); h = 3*(o("o_om")[1] - o("o_om")[0])/((arb(bo[1]) - arb(bo[0]))*K); s.hk = h; s.slope(o("po_om"), bo, 0, h); P(o("o_n3"), 0, ZERO); s.slope(o("o_n3"), bo, 0, -h); P(o("o_n2"), 0, ZERO)
        P(o("o_a00"), 0, K*l("i_a00")[3]); P(o("po_a00"), 0, s.C/K + K*l("pi_a00")[3]); P(o("o_a01"), 0, s.S0K/2); P(o("po_a01"), 0, s.S0K/2); P(o("o_o1"), 0, -s.S0K/2); P(o("o_a11"), 0, ZERO); P(o("po_a11"), 0, ZERO); bk_ = o("o_b0")[0]; P(o("po_b0"), 0, bk_); P(o("o_o2"), 0, -bk_)
        P(o("o_a22"), 0, a22); P(o("po_a22"), 0, a22); P(o("o_b1"), 0, -a22/2); P(o("po_b1"), 0, -a22/2); P(o("o_o3"), 0, a22/2 - h/2); P(s.GO[0], 0, s.GI[-1][3])
        # r=R0
        F = s.far
        for n, val in (("o_s0", F["tau"]), ("o_s2", F["Kinf"]), ("o_om", F["ome"]), ("po_om", F["omo"]), ("o_a01", F["c1e"]/2), ("o_b0", F["c1e"]/2), ("po_a01", F["c1o"]/2), ("po_b0", F["c1o"]/2)): P(e(n), 3, val)
        for n in ("a00", "a11", "a22", "b1"): P(e("o_" + n), 3, ZERO); P(e("po_" + n), 3, ZERO)
        P(s.GO[-1], 3, ZERO); P(s.GO[-1], 2, ZERO)                 # G(R0)=G'(R0)=0
    def poly(s, C, br, co, i, uc):
        """(f,f') of the cubic of cell i as T forms about uc (float), x=r-k uc"""
        a, b = arb(br[i]), arb(br[i + 1]); w = b - a; t0 = (arb(uc) - a)/w; B = co[i]; d = [B[0], 3*(B[1] - B[0]), 3*(B[2] - 2*B[1] + B[0]), B[3] - 3*B[2] + 3*B[1] - B[0]]
        if uc == br[i]: c = d
        elif uc == br[i + 1]: c = [B[3], 3*(B[3] - B[2]), 3*(B[3] - 2*B[2] + B[1]), d[3]]
        else: c = [((d[3]*t0 + d[2])*t0 + d[1])*t0 + d[0], (3*d[3]*t0 + 2*d[2])*t0 + d[1], 3*d[3]*t0 + d[2], d[3]]
        q = 1/(w*K); c = [c[0], c[1]*q, c[2]*q*q, c[3]*q**3]; return T(C, 0, c), T(C, 0, [c[1], 2*c[2], 3*c[3]])
def j01(C, kind):
    """J0, J1, U=J0-J0(k) about rc; Taylor recursion from r f''+f'+r f=0, remainder |J_n^(N)|<=1"""
    M = N + 1; a = [ZERO]*(M + 1); rc = C.rc; fac = ONE
    if kind == "0":
        a[0] = ONE
        for j in range(2, M + 1, 2): a[j] = -a[j - 2]/(j*j)
    else:
        a[0] = J0K if kind == "k" else rc.bessel_j(0); a[1] = ZERO if kind == "k" else -rc.bessel_j(1)
        for j in range(M - 1): a[j + 2] = -((j + 1)**2*a[j + 1] + rc*a[j] + (a[j - 1] if j else ZERO))/(rc*(j + 2)*(j + 1))
    for j in range(1, N + 1): fac = fac*j
    R = ball(0, 1/fac); J0 = a[:N] + [R]; J1 = [-(j + 1)*a[j + 1] for j in range(N)] + [R]; U = [a[0] - J0K] + J0[1:]
    if kind == "0": return T(C, 0, J0), T(C, 1, J1[1:]), T(C, 0, U)
    if kind == "k": return T(C, 0, J0), T(C, 1, J1[1:]), T(C, 2, J0[2:])
    return T(C, 0, J0), T(C, 0, J1), T(C, 0, U)
def inner(D, C, uc, i, kind):
    """common fields, exact sector E, pinned sector Q on inner cell i"""
    P = {n: D.poly(C, D.ui, D.I[n], i, uc) for n in D.I}; X = lambda c: T(C, 0, c); one = X([ONE]); r = T(C, 1, [ONE]) if kind == "0" else X([C.rc, ONE]); ri = r.inv(); J0, J1, U = j01(C, kind); t = U/J1; w = ri - J0/J1; dt = w*t - 1; dw = w*w - w*ri + 1 - ri*ri
    if kind == "k": dl = T(C, 1, [-ONE])
    else: dl = X([K*(1 - arb(uc)), -ONE])
    r2, r3 = r*r, r*r*r; a, b = P["i_s0"]; s0 = r2*r2*a + r2*(1/T0**2); s0p = r2*r2*b + 4*r3*a + r*(2/T0**2); z = X([ZERO])
    if i < D.ie:
        e = X([K*(arb(D.ue) - arb(uc)), -ONE]); e2 = e*e; a, b = P["i_s1"]; s1 = r3*e2*a; s1p = r3*e2*b + 3*r2*e2*a - 2*r3*e*a; a, b = P["i_s3"]; q = r2*e2*a; qp = r2*e2*b + 2*r*e2*a - 2*r2*e*a
    else: s1 = s1p = q = qp = z
    s2 = 1 + 2*t*s1 - t*t*s0; s2p = 2*dt*s1 + 2*t*s1p - 2*t*dt*s0 - t*t*s0p
    if kind == "0": s2 = s2.drop(2); s2p = s2p.drop(-s2p.v + 1)
    s3 = s2 + q; s3p = s2p + qp; n2 = r3*P["i_n2"][0]; n3 = r2*dl*P["i_n3"][0]; o2 = r2*P["i_o2"][0]; o1 = (w*t - 1)*s0 + HALF*(t*s0p - s1p); o3 = HALF*ri*(s2 + s3 - t*s1) + t*o2 + w*(n3 - t*n2)
    if kind == "0": o1 = o1.drop(1 - o1.v)
    if kind == "k": n2 = n2.drop(1)
    cm = dict(s0=s0, s0p=s0p, s1=s1, s1p=s1p, s2=s2, s2p=s2p, s3=s3, s3p=s3p, o1=o1, o2=o2, o3=o3, n2=n2, n3=n3)
    # exact sector
    g, gp = P["i_om"]; om1 = dl*g; omp = dl*gp - g; f, fp = P["i_a00"]; a00 = r*f; a00p = r*fp + f; f, fp = P["i_a22"]; a22 = r*f; a22p = r*fp + f; b0 = P["i_b0"][0]
    x = t*s0 - s1; xp = dt*s0 + t*s0p - s1p; a01 = t*a00 + w*x; a01p = dt*a00 + t*a00p + dw*x + w*xp; a11 = 2*t*a01 - t*t*a00 - ri*om1; a11p = 2*dt*a01 + 2*t*a01p - 2*t*dt*a00 - t*t*a00p - ri*omp + ri*ri*om1; b1 = w*om1 - ri + t*b0 - HALF*omp
    if kind == "0": a01p = a01p.drop(-a01p.v); a11 = a11.drop(1 - a11.v); a11p = a11p.drop(-a11p.v); b1 = b1.drop(1 - b1.v)
    E = dict(om1=om1, omp=omp, a00=a00, a00p=a00p, a01=a01, a01p=a01p, a11=a11, a11p=a11p, a22=a22, a22p=a22p, b0=b0, b1=b1)
    if kind == "k":                                              # nominal poles of the products w*(..), w'*(..) at r=k vanish identically
        for F in (cm, E):
            for n, f in F.items(): F[n] = f.drop(-f.v) if f.v < 0 else f
    Q = {}; f, fp = P["pi_a00"]; Q["a00"] = r*f + D.C*ri; Q["a00p"] = r*fp + f - D.C*ri*ri; Q["qv"] = 2*f + r*fp       # a00'+a00/r = 2f+r f'
    for n in ("a11", "a22", "b1"): f, fp = P["pi_" + n]; Q[n] = r*f; Q[n + "p"] = r*fp + f
    for n in ("a01", "b0"): Q[n], Q[n + "p"] = P["pi_" + n]
    f, fp = P["pi_om"]; Q["om1"] = 1 + f; Q["omp"] = fp; return cm, E, Q, dict(r=r, ri=ri, t=t, w=w, one=one)
def outer(D, C, uc, i, kind):
    P = {n: D.poly(C, D.uo, D.O[n], i, uc) for n in D.O}; X = lambda c: T(C, 0, c); r = X([C.rc, ONE]); z = X([ZERO]); s2, s2p = P["o_s2"]; s0, s0p = P["o_s0"]
    cm = dict(s0=s0, s0p=s0p, s1=z, s1p=z, s2=s2, s2p=s2p, s3=s2, s3p=s2p, **{n: P["o_" + n][0] for n in ("o1", "o2", "o3", "n2", "n3")}); R = []
    for pre in ("o_", "po_"):
        F = {}
        for n in ("a00", "a01", "a11", "a22", "b0", "b1"): F[n], F[n + "p"] = P[pre + n]
        F["om1"], F["omp"] = 1 + P[pre + "om"][0], P[pre + "om"][1]; R.append(F)
    return cm, R[0], R[1], dict(r=r, ri=r.inv(), one=X([ONE]))
def forms(c, F, g, kind):
    """blocks (u,p,a,c,R0,R1,T2) and (q,b,R2,T0,T1) of ENDPIECE.md section 2, congruent scaling: W=What/r at the centre; a=ahat/x, R1-=ahat/x, c=chat/x, T2-=chat/x, b=bhat/x, R2-=, T1-=bhat/x at r=k"""
    ri, one = g["ri"], g["one"]; H = HALF; V1 = ri*ri - 1; z = 0*one; s0, s1, s2, s3 = c["s0"], c["s1"], c["s2"], c["s3"]; n2, n3 = c["n2"], c["n3"]; m1 = c["o1"]; m2 = c["o2"] - H*ri*s1; m3 = c["o3"] - H*ri*(s2 + s3); zero = kind == "0"; d0 = (lambda f: f.drop(-f.v) if f.v < 0 else f) if zero else (lambda f: f)
    E = [[None]*7 for _ in range(7)]; O = [[None]*5 for _ in range(5)]
    def se(M, i, j, f): M[i][j] = M[j][i] = f
    se(E, 0, 0, d0(F["qv"] - V1*s0) if "qv" in F else d0(F["a00p"] + F["a00"]*ri - V1*s0)); se(E, 0, 1, d0(F["a01p"] + (F["a01"] - F["b0"])*ri + F["a00"] - V1*s1)); se(E, 0, 2, F["a01"]); se(E, 0, 3, F["b0"]); se(E, 1, 1, d0(F["a11p"] + (F["a11"] - 2*F["b1"])*ri + 2*F["a01"] - 1 - V1*s2)); se(E, 1, 2, F["a11"]); se(E, 1, 3, F["b1"] + H*F["omp"]); se(E, 2, 2, one); se(E, 3, 3, one); se(E, 2, 3, F["om1"])
    se(E, 4, 4, s0); se(E, 4, 5, s1); se(E, 5, 5, s2); se(E, 6, 6, s3); se(E, 4, 0, H*c["s0p"]); se(E, 4, 1, H*c["s1p"] + s0 + m1); se(E, 4, 2, s1); se(E, 4, 3, z); se(E, 5, 0, H*c["s1p"] - m1); se(E, 5, 1, H*c["s2p"] + s1); se(E, 5, 2, s2); se(E, 5, 3, z)
    se(E, 6, 0, -m2); se(E, 6, 1, -(s3*ri) - m3); se(E, 6, 2, z); se(E, 6, 3, s3); se(E, 4, 6, n2); se(E, 5, 6, n3)
    se(O, 0, 0, d0(F["a22p"] + (F["a22"] + 2*F["b1"])*ri + 2*F["b0"] - 1 - V1*s3)); se(O, 0, 1, F["a22"] + F["b1"] - H*F["omp"]); se(O, 1, 1, 2 - 2*F["om1"]); se(O, 2, 2, s3); se(O, 3, 3, s0); se(O, 4, 4, s2); se(O, 3, 4, s1); se(O, 2, 0, H*c["s3p"]); se(O, 2, 1, s3); se(O, 3, 0, s0 + s1*ri + m2); se(O, 3, 1, s1); se(O, 4, 0, s1 + s2*ri + m3); se(O, 4, 1, s2); se(O, 2, 3, -n2); se(O, 2, 4, -n3)
    if zero:
        for M, a in ((E, 4), (O, 2)):
            for i in range(len(M)):
                for j in range(len(M)):
                    m = (i >= a) + (j >= a)
                    if m: f = M[i][j]; M[i][j] = T(f.C, f.v - m, f.c)
    if kind == "k":
        x1 = lambda f: T(f.C, f.v - 1, f.c); cols = {"E": ((2, 5), (3, 6)), "O": ((1, 2, 4),)}
        for M, cc in ((E, cols["E"]), (O, cols["O"])):
            for a, *bs in cc:                                    # column a -> (column a - sum of the columns bs)/x, then the same for rows
                for i in range(len(M)):
                    f = M[i][a]
                    for b in bs: f = f - M[i][b]
                    M[i][a] = x1(f)
                for j in range(len(M)):
                    f = M[a][j]
                    for b in bs: f = f - M[b][j]
                    M[a][j] = x1(f)
    fix = lambda f: f.drop(-f.v) if f.v < 0 else f
    return [[fix(f) for f in row] for row in E], [[fix(f) for f in row] for row in O]
def posdef(M, idx):
    """M(x) > 0 for all |x|<=h: P^t M(x) P = 1 + R(x), row sums of |R| < 1; P = float inverse Cholesky factor of M(0)"""
    n = len(idx); C = M[0][0].C; co = [[M[i][j].at(0) for j in idx] for i in idx]; A = np.array([[float(co[i][j][0].mid()) for j in range(n)] for i in range(n)]); A = (A + A.T)/2
    try: L = np.linalg.cholesky(A)
    except np.linalg.LinAlgError: return False, float(np.linalg.eigvalsh(A)[0])
    P = np.linalg.inv(L).T; Pm = arb_mat(n, n, [arb(float(x)) for x in P.ravel()]); Pt = Pm.transpose(); R = [[ZERO]*n for _ in range(n)]
    for j in range(N + 1):
        B = Pt*arb_mat(n, n, [co[a][b][j] for a in range(n) for b in range(n)])*Pm
        for a in range(n):
            for b in range(n): y = B[a, b] - (1 if a == b and j == 0 else 0); R[a][b] += abs(y)*(C.pw[j].rad() if j else 1)
    m = max(float(sum(R[a], ZERO).upper()) for a in range(n)); return m < 1, 1 - m
KER = {"0": [0, 1, 2, 4, 5, 6], "p": [0, 2, 3, 4, 5, 6]}          # delete c (kernel component -1/r) or p (kernel component -1)
def matrices(D, side, C, uc, i, kind):
    cm, E, Q, g = (inner if side == "i" else outer)(D, C, uc, i, kind); out = []
    for nm, F in (("e", E), ("o", Q)):
        A, B = forms(cm, F, g, kind); full = list(range(7))
        if side == "i" and nm == "e": full = KER["0"] if (kind == "0" or C.rc < 2) else KER["p"]
        out += [(nm + "7", A, full), (nm + "5", B, list(range(5)))]
    return out
def cells(D, side):
    br = D.ui if side == "i" else D.uo
    for i in range(len(br) - 1): yield i, br[i], br[i + 1]
def cell_of(a, b, side):
    """centre and half width: at u=0 and u=1 the centre is the end point itself"""
    if side == "i" and a == 0: uc, kind = 0., "0"
    elif side == "i" and b == 1: uc, kind = 1., "k"
    elif side == "o" and a == 1: uc, kind = 1., "k"
    else: uc, kind = (a + b)/2, "m"
    h = max(abs(arb(b) - arb(uc)).upper(), abs(arb(a) - arb(uc)).upper()); rc = ZERO if kind == "0" else (K if kind == "k" else K*arb(uc)); return Cell(rc, float((h*K).upper())*(1 + 1e-12)), uc, kind
def interior(D, depth=26):
    st = {}; bad = []; ncell = 0; types = {}
    for side in "io":
        stack = [(i, a, b, 0) for i, a, b in cells(D, side)][::-1]
        while stack:
            i, a, b, dep = stack.pop(); C, uc, kind = cell_of(a, b, side); ok = True
            try:
                for nm, M, idx in matrices(D, side, C, uc, i, kind):
                    good, mg = posdef(M, idx)
                    if not good: ok = False; why = (nm, mg); break
                    st[side + nm] = min(st.get(side + nm, 9), mg)
            except AssertionError as e: ok = False; why = str(e)
            if ok: ncell += 1; types[side + kind] = max(types.get(side + kind, 0), C.h) ; continue
            if dep >= depth: bad.append((side, a, b, str(why))); break
            m = (a + b)/2; assert a < m < b; stack += [(i, m, b, dep + 1), (i, a, m, dep + 1)]
        if bad: break
    return not bad, ncell, st, types, bad
def far(D):
    """r>=R0: constant fields, F = F(V=0) - V diag(S) is smallest at V=1/R0^2"""
    f = D.far; R0 = K*arb(D.uo[-1]); C = Cell(R0, 0.); X = lambda x: T(C, 0, [x]); z = X(ZERO); c = dict(s0=X(f["tau"]), s0p=z, s1=z, s1p=z, s2=X(f["Kinf"]), s2p=z, s3=X(f["Kinf"]), s3p=z, **{n: X(D.O["o_" + n][-1][3]) for n in ("o1", "o2", "o3", "n2", "n3")}); g = dict(ri=X(1/R0), one=X(ONE)); res = []
    for om, c1 in ((f["ome"], f["c1e"]), (f["omo"], f["c1o"])):
        F = {n: z for n in ("a00", "a00p", "a01p", "a11", "a11p", "a22", "a22p", "b0p", "b1", "omp")}; F["a01"] = F["b0"] = X(c1/2); F["om1"] = X(1 + om)
        for M in forms(c, F, g, "m"): res.append(posdef(M, list(range(len(M)))))
    return all(x[0] for x in res), [x[1] for x in res]
def wall(D, depth=26):
    """(w1),(w2) for all d>=r_e: positivity of the functions of ENDPIECE.md section 4 on [r_e,R0], factors x=r-k and y=r-R0 removed exactly"""
    re2 = (K*arb(D.ue))**2; last = D.uo[-1]; ncell = 0; bad = []; mins = {}
    for side in "io":
        br = sorted(set(D.ui[D.ie:]) | set(D.ug)) if side == "i" else D.uo; stack = [(a, b, 0) for a, b in zip(br, br[1:])][::-1]
        while stack:
            a, b, dep = stack.pop(); uc, kind = (a + b)/2, "m"
            if b == 1: uc, kind = 1., "k"
            if side == "o" and a == 1: uc, kind = 1., "k"
            if side == "o" and b == last: uc, kind = last, "R"
            h = max(abs(arb(b) - arb(uc)).upper(), abs(arb(a) - arb(uc)).upper()); C = Cell(K if kind == "k" else K*arb(uc), float((h*K).upper())*(1 + 1e-12)); U = D.ui if side == "i" else D.uo; i = max(j for j in range(len(U) - 1) if U[j] <= a); ug = D.ug if side == "i" else D.uo; ig = max(j for j in range(len(ug) - 1) if ug[j] <= a); assert b <= U[i + 1] and b <= ug[ig + 1]
            cm, E, Q, g = (inner if side == "i" else outer)(D, C, uc, i, "k" if kind == "k" else "m"); G, Gp = D.poly(C, ug, D.GI if side == "i" else D.GO, ig, uc); r, ri = g["r"], g["ri"]; s = 1 - re2*ri*ri
            f1 = -Q["a11"]; f2 = -(re2*Q["a11"]) - (r*r - re2)*(Q["a22"] + 2*Q["b1"]); P0 = -E["a22"]; P1 = E["a22"] - E["a11"] + 2*E["b1"]; Q0 = G*ri - E["a00"]; Q1 = Gp - 2*G*ri; Hh = E["b0"] - E["a01"] + G; pos = {}
            if kind == "k":
                q1, q2 = f1.drop(1 - f1.v), f2.drop(1 - f2.v); sg = -1 if side == "i" else 1        # x<0 inside, x>0 outside
                pos["w1a"] = sg*T(C, 0, q1.c); pos["w1b"] = sg*T(C, 0, q2.c)
            elif kind == "R":
                dv = lambda f: T(C, 0, f.drop(1 - f.v).c)*(-1)                                        # f/(R0-r)
                pos["w1a"], pos["w1b"] = dv(f1), dv(f2); P0, P1, Q0, Q1, Hh = [dv(f) for f in (P0, P1, Q0, Q1, Hh)]
            else: pos["w1a"], pos["w1b"] = f1, f2
            pos["P0"] = P0; pos["Pm"] = P0 + HALF*s*P1; pos["Q0"] = Q0; pos["Dm"] = pos["Pm"]*Q0 - HALF*s*Hh*Hh; pos["P1"] = P0 + s*P1; pos["Q1"] = Q0 + s*Q1; pos["D1"] = pos["P1"]*pos["Q1"] - s*Hh*Hh
            val = {n: f.range() for n, f in pos.items()}
            if all(x > 0 for x in val.values()):
                ncell += 1
                for n, x in val.items(): mins[n] = min(mins.get(n, 9), float(x.lower()))
                continue
            if dep >= depth: bad.append((side, a, b, {n: str(x) for n, x in val.items() if not x > 0})); break
            m = (a + b)/2; assert a < m < b; stack += [(m, b, dep + 1), (a, m, dep + 1)]
        if bad: break
    return not bad, ncell, mins, bad
def run(fn, log=None):
    t0 = time.time(); D = Data(fn); fok, fm = far(D); wok, wn, wm, wb = wall(D); t1 = time.time(); iok, n, st, ty, bad = interior(D); re = K*arb(D.ue)
    o = dict(file=os.path.basename(fn), sha256=hashlib.sha256(open(fn, "rb").read()).hexdigest(), checker=hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()[:16], r_e=re.str(12), r_e_below_25_8=bool(re < arb(25)/8), override=D.dev, far=[fok, [round(x, 4) for x in fm]], wall=[wok, wn, {a: round(b, 6) for a, b in wm.items()}, wb], interior=[iok, n, {a: round(b, 4) for a, b in st.items()}, bad], centre_cells={a: round(b, 5) for a, b in ty.items()}, prec=ctx.prec, order=N, sec=[round(t1 - t0, 1), round(time.time() - t1, 1)], CERTIFIED=bool(fok and wok and iok))
    print(json.dumps(o))
    if log: open(log, "a", encoding="utf-8").write(json.dumps(o) + "\n")
    return o
if __name__ == "__main__":
    a = sys.argv[1:]; opt = dict(x.split("=", 1) for x in a if "=" in x and not os.path.exists(x))
    for f in a:
        if os.path.exists(f): run(f, opt.get("log"))
