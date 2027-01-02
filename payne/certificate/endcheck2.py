"""Recombination: SECOND rigorous checker for the END certificate (radial fields about A, every half distance d >= r_e).
Statement and hand derivation: END2.md.  Radial matrix from my earlier file recombination/code/radlmi.py, own parity split, own entry formulas.
DISCLOSURE: the author had read verifier/endcheck.py and endexport.py once, before the instruction not to open them; matrix and split are older
than that reading, and the enclosure method is different.  File format: verifier/END_FORMAT.md.
Method: a function f on a cell |r-rc|<=h is a pair of lists: c[n]=f^(n)(rc)/n!, C[n]=enclosure of f^(n)(xi)/n! for ALL xi in the cell.
Taylor-Lagrange: f(rc+x) lies in sum_{n<N} c[n]x^n + C[N]x^N.  f/(r-p) with f(p)=0 (p=0,k,R0): in the cell centred at p shift both lists
(n-th coefficient of f/(r-p) at xi = int_0^1 (n+1)s^n f_{n+1}(p+s(xi-p))ds, a mean of values of f_{n+1} on the cell); elsewhere divide by the series r-p.
The SAME functions zone1, zone2, zone3 run on balls (class Num), on a fraction field (class Sym: the entries are the congruent raw matrix, exact
proof) and on formal power series at 0, k-, k+, R0 (class Ser: every f(p)=0 used is an exact consequence of the corrected coefficients).
usage: python -B endcheck2.py sym      |      python -B endcheck2.py FILE.npz [log=PATH]"""
import sys, os, json, time, hashlib
sys.dont_write_bytecode = True
import numpy as np
from flint import arb, arb_mat, arb_poly, ctx
ctx.prec = 256
N = 10; L0 = N + 8; Z0, O1, HF = arb(0), arb(1), arb(1)/2; TINY = arb("1e-45")
def ball(m, rad): return arb(m, rad)
FACT = [O1]
for _i in range(1, 400): FACT.append(FACT[-1]*_i)
BIN = [[O1]]
for _i in range(1, 140): BIN.append([O1] + [BIN[-1][m - 1] + BIN[-1][m] for m in range(1, _i)] + [O1])
# ---------------------------------------------------------------- J0 and j=J1/r from their power series
MM = 60
CJ0 = [(-1)**m/(arb(4)**m*FACT[m]*FACT[m]) for m in range(MM + 1)]; CJ = [HF*(-1)**m/(arb(4)**m*FACT[m]*FACT[m + 1]) for m in range(MM + 1)]
def taylor_even(co, x, n):
    """f(y)=sum co[m] y^(2m): f^(i)(x)/i!, i<n, |x|<4.01.  Tail: sum_{m>MM}|co_m|(|x|+1)^(2m) <= sum 6.3^m/(m!)^2 < 1e-90"""
    assert abs(x) < arb("4.01"); pw = [O1]
    for i in range(2*MM): pw.append(pw[-1]*x)
    return [sum((co[m]*BIN[2*m][i]*pw[2*m - i] for m in range((i + 1)//2, MM + 1)), Z0) + ball(0, arb("1e-90")) for i in range(n)]
assert sum((arb("6.3")**m/(FACT[m]*FACT[m]) for m in range(MM + 1, MM + 80)), Z0)*2 < arb("1e-90")
def cellrun(c, h, n, bound):
    """from f_m(rc), m<K, and |f^(m)|<=bound for all m: enclosures of f_i(xi), i<n, |xi-rc|<=h.  |J0^(m)|<=1, |j^(m)|<=1/2 by the Poisson integrals"""
    K = len(c); h = arb(h); pw = [O1] + [ball(0, h**m) for m in range(1, K)]
    return [sum((BIN[m][i]*c[m]*pw[m - i] for m in range(i, K)), Z0) + ball(0, bound*h**(K - i)/(FACT[i]*FACT[K - i])*h.exp()) for i in range(n)]
def first_zero():
    """k=j_{1,1}: j>0 on [0,3.8], j'<0 on [3.8,3.86], sign change inside the returned ball, so it holds the first positive zero of J1"""
    for i in range(190): assert cellrun(taylor_even(CJ, arb(2*i + 1)/100, 24), arb("0.0101"), 1, HF)[0] > 0, i
    assert cellrun(taylor_even(CJ, arb("3.83"), 24), arb("0.0301"), 2, HF)[1] < 0
    lo, hi = arb("3.83"), arb("3.84")
    for _ in range(230):
        m = ((lo + hi)/2).mid(); v = taylor_even(CJ, m, 1)[0]
        if v > 0: lo = m
        elif v < 0: hi = m
        else: break
    assert taylor_even(CJ, lo, 1)[0] > 0 and taylor_even(CJ, hi, 1)[0] < 0; return lo.union(hi)
K_ = first_zero(); J0K = taylor_even(CJ0, K_, 1)[0]; T0 = 2*(1 - J0K)
# ---------------------------------------------------------------- ball pairs
def mul(a, b, n): p = arb_poly(a[:n])*arb_poly(b[:n]); return [p[i] for i in range(n)]
def sinv(a):
    assert not a[0].contains(0), "division by a ball that contains 0"; g0 = 1/a[0]; g = [g0]
    for n in range(1, len(a)): g.append(-g0*sum((a[i]*g[n - i] for i in range(1, n + 1)), Z0))
    return g
class Fn:
    __slots__ = ("c", "C")
    def __init__(s, c, C): n = min(len(c), len(C)); s.c, s.C = c[:n], C[:n]
    def __add__(s, o):
        if not isinstance(o, Fn): o = arb(o); return Fn([s.c[0] + o] + s.c[1:], [s.C[0] + o] + s.C[1:])
        return Fn([x + y for x, y in zip(s.c, o.c)], [x + y for x, y in zip(s.C, o.C)])
    __radd__ = __add__
    def __neg__(s): return Fn([-x for x in s.c], [-x for x in s.C])
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if not isinstance(o, Fn): o = arb(o); return Fn([x*o for x in s.c], [x*o for x in s.C])
        n = min(len(s.c), len(o.c)); return Fn(mul(s.c, o.c, n), mul(s.C, o.C, n))
    __rmul__ = __mul__
def bern_end(B, left):
    """Taylor coefficients in theta (left end) or theta-1 (right end) of the cubic with Bernstein coefficients B"""
    d3 = B[3] - 3*B[2] + 3*B[1] - B[0]; return [B[0], 3*(B[1] - B[0]), 3*(B[2] - 2*B[1] + B[0]), d3] if left else [B[3], 3*(B[3] - B[2]), 3*(B[3] - 2*B[2] + B[1]), d3]
class Num:
    """cell [a,b] in u=r/k with centre uc (doubles); sing = None or the point 0,k,R at which it is centred"""
    hf = HF
    def __init__(s, data, side, a, b, uc, sing):
        s.d, s.side, s.a, s.b, s.uc, s.sing = data, side, a, b, uc, sing; s.rc = K_*arb(uc); w = max(arb(b) - arb(uc), arb(uc) - arb(a), key=float); s.h = arb((w*K_*(1 + arb(2)**-40)).upper()); s.Xi = s.rc + ball(0, s.h)
        s.k, s.iT, s.J0k, s.re, s.C0 = K_, 1/T0, J0K, data.re, data.C0; s.r = Fn([s.rc, O1] + [Z0]*(L0 - 2), [s.Xi, O1] + [Z0]*(L0 - 2)); s.cache = {}
        if side == "i":
            for nm, co, bd in (("J0", CJ0, O1), ("j", CJ, HF)): c = taylor_even(co, s.rc, L0 + 8); setattr(s, nm, Fn(c[:L0], cellrun(c, s.h, L0, bd)))
    def P(s, nm):
        if nm in s.cache: return s.cache[nm]
        br, co = s.d.F[nm]; i = max(j for j in range(len(br) - 1) if br[j] <= s.a); assert br[i] <= s.a and s.b <= br[i + 1], (nm, s.a, s.b)
        u0, u1 = arb(br[i]), arb(br[i + 1]); w = u1 - u0; d = bern_end(co[i], True); d3 = d[3]
        if s.uc == br[i]: c = d
        elif s.uc == br[i + 1]: c = bern_end(co[i], False)
        else: t = (arb(s.uc) - u0)/w; c = [d[0] + t*(d[1] + t*(d[2] + t*d3)), d[1] + t*(2*d[2] + 3*t*d3), d[2] + 3*t*d3, d3]
        q = 1/(w*K_); c = [c[0], c[1]*q, c[2]*q**2, c[3]*q**3]; y = ball(0, s.h)
        C = [c[0] + y*(c[1] + y*(c[2] + y*c[3])), c[1] + y*(2*c[2] + 3*y*c[3]), c[2] + 3*y*c[3], c[3]]; pad = [Z0]*(L0 - 4); s.cache[nm] = Fn(c + pad, C + pad); return s.cache[nm]
    def D(s, f): return Fn([(i + 1)*x for i, x in enumerate(f.c[1:])], [(i + 1)*x for i, x in enumerate(f.C[1:])])
    def inv(s, f): return Fn(sinv(f.c), sinv(f.C))
    def dv(s, f, p):
        if s.sing == p:                                         # f(p)=0 is exact (class Ser); here only a plausibility test
            assert f.c[0].contains(0) and arb(f.c[0].rad()) < TINY and abs(f.c[0].mid()) < TINY, ("no zero at", p, str(f.c[0])); return Fn(f.c[1:], f.C[1:])
        q = {"0": Z0, "k": K_, "R": s.d.R0}[p]; pad = [Z0]*(L0 - 2); return f*Fn(sinv([s.rc - q, O1] + pad), sinv([s.Xi - q, O1] + pad))
def poly_range(c, CN, h): return sum((x*ball(0, h**i) for i, x in enumerate(c[:N]) if i), c[0]) + CN*ball(0, h**N)
def lower(f, h): assert len(f.c) > N; return poly_range(f.c, f.C[N], h)
# ---------------------------------------------------------------- corrected coefficients (END_FORMAT.md section 2), written for any number type
def corrections(F, k, T0, far):
    """F[name]=(breaks, cells), cells[i]=[c0..c3].  Works for balls and for elements of a fraction field.  Returns C0 (a00 of set o = C0/r+r*pi_a00)"""
    def first(n, v): F[n][1][0][0] = v
    def last(n, v): F[n][1][-1][3] = v
    H = lambda n, i: (F[n][0][i + 1] - F[n][0][i])*k
    def sfirst(n, s): c = F[n][1][0]; c[1] = c[0] + H(n, 0)*s/3
    def slast(n, s): i = len(F[n][1]) - 1; c = F[n][1][-1]; c[2] = c[3] - H(n, i)*s/3
    A = lambda n: F[n][1][0][0]
    B = lambda n: F[n][1][-1][3]
    for br, cells in F.values():
        for p, q in zip(cells, cells[1:]): q[0] = p[3]
    w0 = T0*T0*A("i_a00") - 3; first("i_om", (1 + w0)/k); sfirst("i_om", (1 + w0)/(k*k)); first("i_b0", (w0 + 2)/T0)
    for n in ("i_a00", "i_b0", "i_a22"): sfirst(n, 0*k)
    C0 = A("pi_b0") - A("pi_a01"); s = k**4*B("i_s0") + k*k/(T0*T0); g = B("i_om"); a = 2/k - 3*g; be = B("i_b0")
    last("i_n3", -g/(k*k)); last("i_o2", -be/(k*k)); last("i_n2", 0*k); last("i_a22", a/k); last("pi_om", 0*k - 1); slast("pi_om", -g); last("pi_b0", be); last("pi_a22", a/k); last("pi_b1", -a/(2*k)); last("pi_a11", 0*k); last("pi_a01", s/2)
    first("o_s0", s); first("o_s2", 0*k + 1); sfirst("o_s2", 0*k); first("o_om", 0*k - 1); first("po_om", 0*k - 1); et = 3*(F["o_om"][1][0][1] - F["o_om"][1][0][0])/H("o_om", 0); sfirst("po_om", et)
    first("o_n3", 0*k); sfirst("o_n3", -et); first("o_n2", 0*k); first("o_a00", k*B("i_a00")); first("po_a00", C0/k + k*B("pi_a00")); first("o_a01", s/2); first("po_a01", s/2); first("o_o1", -s/2); first("o_a11", 0*k); first("po_a11", 0*k)
    bp = A("o_b0"); first("po_b0", bp); first("o_o2", -bp); first("o_a22", a); first("po_a22", a); first("o_b1", -a/2); first("po_b1", -a/2); first("o_o3", a/2 - et/2); first("o_G", B("i_G"))
    for n, v in (("o_s0", far["tau"]), ("o_s2", far["Kinf"]), ("o_om", far["ome"]), ("po_om", far["omo"]), ("o_a01", far["c1e"]/2), ("o_b0", far["c1e"]/2), ("po_a01", far["c1o"]/2), ("po_b0", far["c1o"]/2)): last(n, v)
    for n in ("a00", "a11", "a22", "b1"): last("o_" + n, 0*k); last("po_" + n, 0*k)
    last("o_G", 0*k); slast("o_G", 0*k); return C0
class Data:
    def __init__(s, fn):
        z = np.load(fn, allow_pickle=False); s.ui, s.uo, s.ug = [[float(x) for x in z[n]] for n in ("ui", "uo", "ug")]; s.ie = int(z["ie"])
        for u in (s.ui, s.uo, s.ug): assert all(np.isfinite(u)) and all(p < q for p, q in zip(u, u[1:]))
        assert s.ui[0] == 0 and s.ui[-1] == 1 and s.uo[0] == 1 and s.ug[-1] == 1 and 0 < s.ie < len(s.ui) - 1 and s.ug[0] == s.ui[s.ie]
        rows = lambda M, m: [[arb(float(x)) for x in c] for c in M] if M.shape == (m, 4) and np.isfinite(M).all() else 1/0
        s.F = {str(n): (s.ui, rows(z["I"][i], len(s.ui) - 1)) for i, n in enumerate(z["I_names"])}; s.F.update({str(n): (s.uo, rows(z["O"][i], len(s.uo) - 1)) for i, n in enumerate(z["O_names"])})
        s.F["i_G"] = (s.ug, rows(z["GI"], len(s.ug) - 1)); s.F["o_G"] = (s.uo, rows(z["GO"], len(s.uo) - 1)); s.far = {n: arb(float(z[n])) for n in ("tau", "Kinf", "c1e", "c1o", "ome", "omo")}
        old = {n: [list(c) for c in v[1]] for n, v in s.F.items()}; s.C0 = corrections(FA(s.F), K_, T0, s.far); s.re = K_*arb(s.ui[s.ie]); s.R0 = K_*arb(s.uo[-1])
        s.dev = max(float(abs(x - y).upper()) for n, v in s.F.items() for p, q in zip(v[1], old[n]) for x, y in zip(p, q))
def FA(F): return {n: ([arb(x) for x in v[0]], v[1]) for n, v in F.items()}
# ---------------------------------------------------------------- entries.  Even block variables a,c,v,p,X=w_r v,Y=w_r p,Z=w_t q; odd block b,q,R=w_r q,U=w_t v,W=w_t p
def MJ(a, b): return {**a, **b}
def zone1(Z):
    """0<=r<=r_e.  W-variables multiplied by r (Xh=r X, ...).  Returns raw fields and the entries of the four blocks"""
    r, D, P, hf, k = Z.r, Z.D, Z.P, Z.hf, Z.k; d0 = lambda f: Z.dv(f, "0"); dl = -(r - k); e = -(r - Z.re); e2 = e*e; r2 = r*r; iT2 = Z.iT*Z.iT
    ij = Z.inv(Z.j); ta = (Z.J0 - Z.J0k)*ij; al = Z.J0*ij - 1; dta = D(ta); y0, y1, y3 = P("i_s0"), e2*P("i_s1"), e2*P("i_s3"); n2, n3, o2 = P("i_n2"), dl*P("i_n3"), P("i_o2")
    s00 = r2*y0 + iT2; s11 = d0(d0(-(ta*ta*iT2 - 1))) + 2*(ta*y1) - ta*ta*y0; s22 = s11 + y3; ds = D(s00); V1 = -(r2 - 1); mm = hf*y1 - o2; nn = al*(n2*ta - n3)
    E = {("a", "a"): Z.one, ("c", "c"): Z.one, ("a", "X"): r2*y1, ("a", "Y"): r*s11, ("a", "Z"): Z.zero, ("c", "X"): Z.zero, ("c", "Y"): Z.zero, ("c", "Z"): r*s22, ("v", "X"): s00 + hf*(r*ds), ("v", "Y"): 3*(r*y1) + r2*D(y1) - s00*dta - hf*(ds*ta), ("v", "Z"): r*mm,
         ("p", "X"): r*s00 + s00*dta + hf*(ds*ta), ("p", "Y"): s11 + hf*(r*D(s11)) + r2*y1, ("p", "Z"): ta*mm - s22 - nn, ("X", "X"): s00, ("X", "Y"): r*y1, ("X", "Z"): r*n2, ("Y", "Y"): s11, ("Y", "Z"): n3, ("Z", "Z"): s22}
    O = {("b", "R"): r*s22, ("b", "U"): r2*y1, ("b", "W"): r*s11, ("q", "R"): s22 + hf*(r*D(s22)), ("q", "U"): r*o2 + r*s00 + hf*(r*y1), ("q", "W"): r2*y1 + s11 - ta*mm + nn, ("R", "R"): s22, ("R", "U"): -(r*n2), ("R", "W"): -n3, ("U", "U"): s00, ("U", "W"): r*y1, ("W", "W"): s11}
    out = {}
    # set e, exact on the disk function
    ah = P("i_a00"); om1 = dl*P("i_om"); omp = D(om1); a01 = ta*ah - al*(s00*ta - r2*y1); b0 = P("i_b0"); ka = 2*(a01*ta) - om1 - ah*(ta*ta); be = ta*b0 - al*om1 - 1; be1 = d0(be); be2 = d0(be1); a11 = d0(ka); a22h = P("i_a22"); a22 = r*a22h
    out["e7"] = MJ(E, {("a", "c"): om1, ("a", "v"): a01, ("a", "p"): a11, ("c", "v"): b0, ("c", "p"): be1, ("v", "v"): 2*ah + r*D(ah) - V1*s00, ("v", "p"): D(a01) + d0(a01 - b0) + r*ah - V1*(r*y1), ("p", "p"): d0(D(ka) + omp) - 2*be2 + 2*a01 - 1 - V1*s11})
    out["e5"] = MJ(O, {("b", "b"): -(2*om1 - 2), ("b", "q"): a22 + be1 - omp, ("q", "q"): 2*a22h + r*D(a22h) + 2*b0 + 2*be2 - d0(omp) - 1 - V1*s22})
    fe = dict(a00=r*ah, a01=a01, a11=a11, a22=a22, b0=b0, b1=be1 - hf*omp, om1=om1)
    # set o
    ah = P("pi_a00"); om1 = P("pi_om") + 1; omp = D(om1); a01, b0 = P("pi_a01"), P("pi_b0"); a11h, a22h, b1h = P("pi_a11"), P("pi_a22"), P("pi_b1"); b1 = r*b1h
    out["o7"] = MJ(E, {("a", "c"): om1, ("a", "v"): a01, ("a", "p"): r*a11h, ("c", "v"): b0, ("c", "p"): b1 + hf*omp, ("v", "v"): 2*ah + r*D(ah) - V1*s00, ("v", "p"): D(a01) + d0(a01 - b0 + Z.C0) + r*ah - V1*(r*y1), ("p", "p"): 2*a11h + r*D(a11h) - 2*b1h + 2*a01 - 1 - V1*s11})
    out["o5"] = MJ(O, {("b", "b"): -(2*om1 - 2), ("b", "q"): r*a22h + b1 - hf*omp, ("q", "q"): 2*a22h + r*D(a22h) + 2*b0 + 2*b1h - 1 - V1*s22})
    com = dict(s00=s00, y1=y1, s11=s11, s22=s22, o2=o2, n2=n2, n3=n3); return com, fe, dict(ah=ah, a01=a01, a11=r*a11h, a22=r*a22h, b0=b0, b1=b1, om1=om1), out
def zone2(Z):
    """r_e<=r<=k, x=r-k, s1=0, s2=s3.  A=(e_a-e_Y)/x, C=(e_c-e_Z)/x, B=(e_b-e_R-e_W)/x replace e_a, e_c, e_b.  Set e: variable a deleted (kernel component of a: w>0)"""
    r, D, P, hf, k = Z.r, Z.D, Z.P, Z.hf, Z.k; dk = lambda f: Z.dv(f, "k"); x = r - k; ir = Z.inv(r); V1 = ir*ir - 1; iT2 = Z.iT*Z.iT; r2 = r*r
    jh = dk(Z.j); up = dk(dk(Z.J0 - Z.J0k)); den = Z.inv(r*jh); Th = up*den; Wh = (Z.J0 - Z.j)*den       # J1=x r jh, t=x Th, w=-Wh/x  (Th(k)=-1/2, Wh(k)=1)
    s0 = r2*iT2 + r2*r2*P("i_s0"); F0 = Th*Th*s0; x2 = x*x; S = -(x2*F0 - 1); dF = D(F0); hS = -(x*F0 + hf*(x2*dF))                # S=1-t^2 s0, hS=S'/2
    m4, m5h, o2 = r*r2*P("i_n2"), -(r2*P("i_n3")), r2*P("i_o2"); m4h = dk(m4); m5 = x*m5h; t = x*Th; m1 = s0*(1 + Wh*Th) - hf*(t*D(s0)); m3 = -(t*o2) - S*ir - Wh*(Th*m4 - m5h); z = Z.zero
    com7 = {("A", "A"): F0, ("A", "X"): z, ("A", "Y"): z, ("A", "Z"): -m5h, ("C", "C"): F0, ("C", "X"): -m4h, ("C", "Y"): -m5h, ("C", "Z"): z, ("v", "X"): hf*D(s0), ("v", "Y"): m1, ("v", "Z"): -o2, ("p", "X"): s0 - m1, ("p", "Y"): hS, ("p", "Z"): m3,
            ("X", "X"): s0, ("X", "Y"): z, ("X", "Z"): m4, ("Y", "Y"): S, ("Y", "Z"): m5, ("Z", "Z"): S}
    com5 = {("B", "R"): m5h, ("B", "U"): m4h, ("B", "W"): m5h, ("q", "R"): hS, ("q", "U"): o2 + s0, ("q", "W"): -m3, ("R", "R"): S, ("R", "U"): -m4, ("R", "W"): -m5, ("U", "U"): s0, ("U", "W"): z, ("W", "W"): S}
    out = {}; Sx = -(F0 + hf*(x*dF))                                                   # Sx = S'/(2x)
    def rest(f, W2):
        a00, a01, a11, a22, b0, b1, om1 = [f[n] for n in ("a00", "a01", "a11", "a22", "b0", "b1", "om1")]; omp = D(om1)
        c7 = {("A", "C"): W2, ("A", "v"): dk(a01 - m1), ("A", "p"): dk(a11) - Sx, ("C", "v"): dk(b0 + o2), ("C", "p"): dk(hf*omp + b1 - m3), ("v", "v"): D(a00) + a00*ir - V1*s0, ("v", "p"): D(a01) + (a01 - b0)*ir + a00, ("p", "p"): D(a11) + (a11 - 2*b1)*ir + 2*a01 - 1 - V1*S}
        c5 = {("B", "B"): 2*F0 - 2*W2, ("B", "q"): dk(a22 + b1 - hf*omp + m3) - Sx, ("q", "q"): D(a22) + a22*ir + 2*b0 + 2*(b1*ir) - 1 - V1*S}; return MJ(com7, c7), MJ(com5, c5)
    g = P("i_om"); om1 = -(x*g); a00 = r*P("i_a00"); a01 = t*a00 - Wh*(Th*s0); a11h = 2*(Th*a01) - x*(Th*Th*a00) + g*ir; a11 = x*a11h; b0 = P("i_b0"); b1 = t*b0 + Wh*g - ir - hf*D(om1); fe = dict(a00=a00, a01=a01, a11=a11, a22=r*P("i_a22"), b0=b0, b1=b1, om1=om1)
    e7, out["e5"] = rest(fe, dk(m5h - g)); out["e6"] = {q: f for q, f in e7.items() if "A" not in q}; out["e7"] = e7
    fo = dict(a00=Z.C0*ir + r*P("pi_a00"), a01=P("pi_a01"), a11=r*P("pi_a11"), a22=r*P("pi_a22"), b0=P("pi_b0"), b1=r*P("pi_b1"), om1=P("pi_om") + 1)
    out["o7"], out["o5"] = rest(fo, dk(dk(fo["om1"] + m5))); return dict(s0=s0, S=S, m1=m1, m3=m3, m4=m4, m5=m5, o2=o2, Wh=Wh, Th=Th), fe, fo, out
def zone3(Z):
    """k<=r<=R0, x=r-k, stored functions, same scaled variables A, B, C as in zone2"""
    r, D, P, hf, k = Z.r, Z.D, Z.P, Z.hf, Z.k; dk = lambda f: Z.dv(f, "k"); ir = Z.inv(r); V1 = ir*ir - 1; z = Z.zero
    s0, S, o1, o2, o3, n2, n3 = [P("o_" + n) for n in ("s0", "s2", "o1", "o2", "o3", "n2", "n3")]; Q = -dk(dk(S - 1)); n2h, n3h = dk(n2), dk(n3); hS = hf*D(S); out = {}
    com7 = {("A", "A"): Q, ("A", "X"): z, ("A", "Y"): z, ("A", "Z"): -n3h, ("C", "C"): Q, ("C", "X"): -n2h, ("C", "Y"): -n3h, ("C", "Z"): z, ("v", "X"): hf*D(s0), ("v", "Y"): -o1, ("v", "Z"): -o2, ("p", "X"): s0 + o1, ("p", "Y"): hS, ("p", "Z"): -o3,
            ("X", "X"): s0, ("X", "Y"): z, ("X", "Z"): n2, ("Y", "Y"): S, ("Y", "Z"): n3, ("Z", "Z"): S}
    com5 = {("B", "R"): n3h, ("B", "U"): n2h, ("B", "W"): n3h, ("q", "R"): hS, ("q", "U"): o2 + s0, ("q", "W"): o3, ("R", "R"): S, ("R", "U"): -n2, ("R", "W"): -n3, ("U", "U"): s0, ("U", "W"): z, ("W", "W"): S}; F = []
    for pre, nm in (("o_", "e"), ("po_", "o")):
        a00, a01, a11, a22, b0, b1 = [P(pre + n) for n in ("a00", "a01", "a11", "a22", "b0", "b1")]; om1 = P(pre + "om") + 1; omp = D(om1); W2 = dk(dk(om1 + n3)); F.append(dict(a00=a00, a01=a01, a11=a11, a22=a22, b0=b0, b1=b1, om1=om1))
        out[nm + "7"] = MJ(com7, {("A", "C"): W2, ("A", "v"): dk(a01 + o1), ("A", "p"): dk(a11 - hS), ("C", "v"): dk(b0 + o2), ("C", "p"): dk(hf*omp + b1 + o3), ("v", "v"): D(a00) + a00*ir - V1*s0, ("v", "p"): D(a01) + (a01 - b0)*ir + a00, ("p", "p"): D(a11) + (a11 - 2*b1)*ir + 2*a01 - 1 - V1*S})
        out[nm + "5"] = MJ(com5, {("B", "B"): 2*Q - 2*W2, ("B", "q"): dk(a22 + b1 - hf*omp - hS - o3), ("q", "q"): D(a22) + a22*ir + 2*b0 + 2*(b1*ir) - 1 - V1*S})
    return dict(s0=s0, S=S, m1=-o1, m3=-o3, m4=n2, m5=n3, o2=o2), F[0], F[1], out
def walls(Z, fe, fo, side):
    """wall data as functions of r alone (END2.md section 5).  s^2=sin^2 runs through [0,s1], s1=1-(r_e/r)^2, for the half distances r_e<=d<=r"""
    ir = Z.inv(Z.r); G = Z.P(side + "_G"); q = Z.re*Z.re*(ir*ir); s1 = -(q - 1)
    return dict(P0=-fe["a22"], P1=fe["a22"] - fe["a11"] + 2*fe["b1"], H=fe["b0"] - fe["a01"] + G, Q0=G*ir - fe["a00"], Q1=Z.D(G) - 2*(G*ir), w0=-fo["a11"], w1=-(q*fo["a11"] + s1*(fo["a22"] + 2*fo["b1"])), s1=s1)
# ---------------------------------------------------------------- positivity on cells
ORD = {"7a": ["a", "c", "v", "p", "X", "Y", "Z"], "7A": ["A", "C", "v", "p", "X", "Y", "Z"], "5b": ["b", "q", "R", "U", "W"], "5B": ["B", "q", "R", "U", "W"]}
def posdef(ent, var, h):
    """M(x)>0 for |x|<=h:  P^t M P = I + E with row sums of |E| below 1, P = double approximation of the inverse Cholesky factor of M(0)"""
    n = len(var); g = lambda i, j: ent[(var[i], var[j])] if (var[i], var[j]) in ent else ent[(var[j], var[i])]
    ents = [[g(i, j) for j in range(n)] for i in range(n)]; assert all(len(f.c) > N for row in ents for f in row)
    A = np.array([[float(ents[i][j].c[0].mid()) for j in range(n)] for i in range(n)])
    try: L = np.linalg.cholesky((A + A.T)/2)
    except np.linalg.LinAlgError: return -abs(float(np.linalg.eigvalsh((A + A.T)/2)[0])) - 1e-300
    Pm = arb_mat(n, n, [arb(float(x)) for x in np.linalg.inv(L).T.ravel()]); Pt = Pm.transpose(); T = [Z0]*n
    for m in range(N + 1):
        B = Pt*arb_mat(n, n, [ents[i][j].c[m] if m < N else ents[i][j].C[N] for i in range(n) for j in range(n)])*Pm; f = h**m
        for i in range(n): T[i] = T[i] + sum((abs(B[i, j] - (1 if (m == 0 and i == j) else 0)) for j in range(n)), Z0)*f
    x = 1 - max(float(y.upper()) for y in T); return x if all(bool(y < 1) for y in T) else min(x, -1e-300)
def blocks(Z, zone):
    com, fe, fo, out = {1: zone1, 2: zone2, 3: zone3}[zone](Z)
    if zone == 1: L = [("e7", ORD["7a"][:1] + ORD["7a"][2:], "kernel"), ("e5", ORD["5b"], ""), ("o7", ORD["7a"], ""), ("o5", ORD["5b"], "")]
    elif zone == 2: assert lower(com["Wh"], Z.h) > 0; L = [("e6", ORD["7A"][1:], "kernel"), ("e5", ORD["5B"], ""), ("o7", ORD["7A"], ""), ("o5", ORD["5B"], "")]
    else: L = [("e7", ORD["7A"], ""), ("e5", ORD["5B"], ""), ("o7", ORD["7A"], ""), ("o5", ORD["5B"], "")]
    return (com, fe, fo), [(nm, out[nm], v) for nm, v, _ in L]
def split(cells, test, maxdepth=24):
    """bisect until test(a,b) is None (accepted) or the depth is exhausted.  Returns (ok, number of cells, first failure)"""
    st = [(a, b, 0) for a, b in cells][::-1]; n = 0
    while st:
        a, b, dep = st.pop(); why = None
        try: why = test(a, b)
        except AssertionError as e: why = "assert " + str(e)[:200]
        if why is None: n += 1; continue
        if dep >= maxdepth: return False, n, [a, b, why]
        m = (a + b)/2; assert a < m < b; st += [(m, b, dep + 1), (a, m, dep + 1)]
    return True, n, None
def centre(a, b, zone, D, wall=False):
    if zone == 1 and a == 0: return 0., "0"
    if (zone == 2 and b == 1) or (zone == 3 and a == 1): return 1., "k"
    if wall and zone == 3 and b == D.uo[-1]: return b, "R"
    return (a + b)/2, None
def interior(D):
    res = {}; u = D.ui; parts = {1: list(zip(u[:D.ie], u[1:D.ie + 1])), 2: list(zip(u[D.ie:-1], u[D.ie + 1:])), 3: list(zip(D.uo, D.uo[1:]))}
    for zone, cells in parts.items():
        mg, big = {}, {}
        def test(a, b):
            uc, sg = centre(a, b, zone, D); Z = Num(D, "o" if zone == 3 else "i", a, b, uc, sg); Z.one, Z.zero = K1, K0; cur = {}
            for nm, ent, var in blocks(Z, zone)[1]:
                x = posdef(ent, var, Z.h)
                if not x > 0: return "%s margin %.4g" % (nm, x)
                cur[nm] = x
            for q, x in cur.items(): mg[q] = min(mg.get(q, 9), x)
            if sg: big[sg] = (b - a)*float(K_)
        ok, n, bad = split(cells, test); res["zone%d" % zone] = dict(ok=ok, cells=n, margin={q: round(x, 4) for q, x in mg.items()}, singular_cell={q: round(x, 4) for q, x in big.items()}, bad=bad)
    return res
K1 = Fn([O1] + [Z0]*(L0 - 1), [O1] + [Z0]*(L0 - 1)); K0 = Fn([Z0]*L0, [Z0]*L0)
def wallcheck(D):
    res = {}; br2 = sorted(set(D.ui[D.ie:]) | set(D.ug)); parts = {2: list(zip(br2, br2[1:])), 3: list(zip(D.uo, D.uo[1:]))}
    for zone, cells in parts.items():
        mn = {}
        def test(a, b):
            uc, sg = centre(a, b, zone, D, True); side = "o" if zone == 3 else "i"; Z = Num(D, side, a, b, uc, sg); Z.one, Z.zero = K1, K0; (_, fe, fo), _ = blocks(Z, zone); w = walls(Z, fe, fo, side); h = Z.h; s1 = w.pop("s1")
            if sg == "R": w = {n: -Z.dv(f, "R") for n, f in w.items()}                 # all functions vanish at R0, divide by R0-r>0
            if sg == "k":                                                            # w0,w1 vanish at k: divide by |r-k|
                for n in ("w0", "w1"): f = Z.dv(w[n], "k"); w[n] = f if zone == 3 else -f
            P0, P1, H, Q0, Q1 = [w[n] for n in ("P0", "P1", "H", "Q0", "Q1")]; Pm, P2 = P0 + HF*(s1*P1), P0 + s1*P1; Q2 = Q0 + s1*Q1; H2 = H*H
            # the form (P0+yP1)a^2+2 sqrt(y)H ab+(Q0+yQ1)b^2, y in [0,s1]: the determinant is quadratic in y, Bernstein coefficients on [0,s1] and on its two halves
            f0, f1, f2 = P0*Q0, P0*Q0 + HF*(s1*(P0*Q1 + P1*Q0 - H2)), P2*Q2 - s1*H2; g1, g2 = HF*(f0 + f1), HF*(f1 + f2); mid = HF*(g1 + g2)
            w = dict(w0=w["w0"], w1=w["w1"], P0=P0, P2=P2, Q0=Q0, Q2=Q2, D0=f0, D2=f2, Dg1=g1, Dg2=g2, Dmid=mid); val = {n: lower(f, h) for n, f in w.items()}; bad = [n for n, v in val.items() if not v > 0]
            if bad: return "not positive: " + ",".join("%s %s" % (n, val[n].str(5)) for n in bad[:3])
            for n, v in val.items(): mn[n] = min(mn.get(n, 9), float(v.lower()))
        ok, n, bad = split(cells, test); res["wall%d" % zone] = dict(ok=ok, cells=n, minima={q: float("%.4g" % x) for q, x in mn.items()}, bad=bad)
    return res
def far_entries(t, Kf, om, a, o1, o2, o3, n2, n3, V1, one):
    """r>=R0: s0=t, s1=0, s2=s3=Kf, a01=b0=a, a00=a11=a22=b1=0, all constant; V1=V-1"""
    z = 0*one
    return {("a", "a"): one, ("c", "c"): one, ("a", "c"): 1 + om, ("a", "v"): a, ("a", "p"): z, ("a", "X"): z, ("a", "Y"): Kf, ("a", "Z"): z, ("c", "v"): a, ("c", "p"): z, ("c", "X"): z, ("c", "Y"): z, ("c", "Z"): Kf, ("v", "v"): -V1*t, ("v", "p"): z, ("v", "X"): z, ("v", "Y"): -o1, ("v", "Z"): -o2,
            ("p", "p"): 2*a - 1 - V1*Kf, ("p", "X"): t + o1, ("p", "Y"): z, ("p", "Z"): -o3, ("X", "X"): t, ("X", "Y"): z, ("X", "Z"): n2, ("Y", "Y"): Kf, ("Y", "Z"): n3, ("Z", "Z"): Kf}, \
           {("b", "b"): -2*om, ("b", "q"): z, ("b", "R"): Kf, ("b", "U"): z, ("b", "W"): Kf, ("q", "q"): 2*a - 1 - V1*Kf, ("q", "R"): z, ("q", "U"): o2 + t, ("q", "W"): o3, ("R", "R"): Kf, ("R", "U"): -n2, ("R", "W"): -n3, ("U", "U"): t, ("U", "W"): z, ("W", "W"): Kf}
def farfield(D):
    """M(V)=M(0)-V diag(S on v,p,q) with S>=0 is smallest at V=1/R0^2"""
    f = D.far; V1 = 1/(D.R0*D.R0) - 1; t, Kf = f["tau"], f["Kinf"]; mu = [D.F["o_" + n][1][-1][3] for n in ("o1", "o2", "o3", "n2", "n3")]; res = {}; c = lambda x: Fn([arb(x)] + [Z0]*N, [arb(x)] + [Z0]*N)
    for nm, om, c1 in (("e", f["ome"], f["c1e"]), ("o", f["omo"], f["c1o"])):
        for e, var in zip(far_entries(t, Kf, om, c1/2, *mu, V1, O1), (ORD["7a"], ORD["5b"])): res[nm + str(len(var))] = posdef({q: c(x) for q, x in e.items()}, var, arb(0))
    return dict(ok=all(x > 0 for x in res.values()) and bool(t > 0) and bool(Kf > 0), margin={q: round(x, 4) for q, x in res.items()})
def run(fn, log=None):
    t0 = time.time(); D = Data(fn); sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest(); fa = farfield(D); wa = wallcheck(D); t1 = time.time(); it = interior(D); ok = fa["ok"] and all(x["ok"] for x in wa.values()) and all(x["ok"] for x in it.values())
    o = dict(checker="recombination/endcheck2.py", checker_sha256=sha(os.path.abspath(__file__))[:16], file=os.path.basename(fn), sha256=sha(fn), r_e=D.re.str(12), r_e_below_25_8=bool(D.re < arb(25)/8), largest_correction=D.dev, k=K_.str(25), far=fa, wall=wa, interior=it, prec=ctx.prec, order=N, sec=[round(t1 - t0, 1), round(time.time() - t1, 1)], CERTIFIED=bool(ok), disclosure="the author had read verifier/endcheck.py and endexport.py once before the instruction not to open them; matrix, split and entry formulas are own work, format from END_FORMAT.md")
    print(json.dumps(o, indent=1))
    if log: open(log, "a", encoding="utf-8").write(json.dumps(o) + "\n")
    return o
# ---------------------------------------------------------------- exact proofs (python -B endcheck2.py sym)
VARS = ["a", "b", "c", "v", "p", "q", "X", "Y", "R", "U", "W", "Z"]                      # X=w_r v, Y=w_r p, R=w_r q, U=w_t v, W=w_t p, Z=w_t q
def rawform(u, V, f, d, one):
    """term lists of my earlier radlmi.basis: list of (coefficient, x, y) with F = sum coefficient*x*y;  f, d = fields and their r-derivatives"""
    s0, s1, s2, s3 = [f[n] for n in ("s0", "s1", "s2", "s3")]; g = V - one; T = [(one, "a", "a"), (2*one, "a", "c"), (one, "c", "c"), (-one, "p", "p"), (-one, "q", "q")]
    T += [(-g*s0, "v", "v"), (s0, "X", "X"), (s0, "U", "U"), (2*s0, "p", "X"), (2*s0, "v", "Z"), (d["s0"], "v", "X")]
    T += [(-2*g*s1, "v", "p"), (2*s1, "X", "Y"), (2*s1, "U", "W"), (2*s1, "p", "Y"), (2*s1, "a", "X"), (2*s1, "p", "Z"), (2*s1, "b", "U"), (2*u*s1, "v", "Z"), (2*d["s1"], "v", "Y")]
    T += [(-g*s2, "p", "p"), (s2, "Y", "Y"), (s2, "W", "W"), (2*s2, "a", "Y"), (2*s2, "b", "W"), (2*u*s2, "p", "Z"), (d["s2"], "p", "Y")]
    T += [(-g*s3, "q", "q"), (s3, "R", "R"), (s3, "Z", "Z"), (2*s3, "b", "R"), (2*s3, "c", "Z"), (-2*u*s3, "p", "Z"), (d["s3"], "q", "R")]
    a00, a01, a11, a22, b0, b1, om = [f[n] for n in ("a00", "a01", "a11", "a22", "b0", "b1", "om")]
    T += [(2*a00, "v", "p"), (u*a00 + d["a00"], "v", "v"), (2*a01, "p", "p"), (2*a01, "v", "a"), (2*u*a01 + 2*d["a01"], "v", "p"), (2*a11, "p", "a"), (u*a11 + d["a11"], "p", "p"), (2*a22, "q", "b"), (u*a22 + d["a22"], "q", "q")]
    T += [(2*b0, "q", "q"), (2*b0, "v", "c"), (-2*u*b0, "v", "p"), (2*b1, "b", "q"), (2*u*b1, "q", "q"), (2*b1, "p", "c"), (-2*u*b1, "p", "p"), (2*om, "a", "c"), (-2*om, "b", "b"), (d["om"], "p", "c"), (-d["om"], "q", "b")]
    for n, x, y, z, w in (("m1", "v", "Y", "p", "X"), ("m2", "v", "Z", "q", "U"), ("m3", "p", "Z", "q", "W"), ("m4", "X", "Z", "R", "U"), ("m5", "Y", "Z", "R", "W")): T += [(2*f[n], x, y), (-2*f[n], z, w)]
    return T
def matrix(T, zero):
    M = {}
    for co, x, y in T:
        for i, j in ((x, y), (y, x)): M[(i, j)] = M.get((i, j), zero) + co/2
    return M
def polar_identity():
    """F with X=w_r v, ... equals (tr M)^2-|grad v|^2-(V-1)sigma+sigma|w|^2+w.grad sigma+div alpha+w'(cp-bq)+2w(ac-b^2) in the jet algebra
    d_r: v->p, p->a, q->b;   (1/r)d_theta: v->q, p->b+q/r, q->c-p/r"""
    from sympy import ring, QQ
    fl = ["s0", "s1", "s2", "s3", "a00", "a01", "a11", "a22", "b0", "b1", "om", "m1", "m2", "m3", "m4", "m5"]; R, *g = ring(["a", "b", "c", "v", "p", "q", "wr", "wt", "u", "V"] + fl + ["d_" + n for n in fl], QQ)
    a, b, c, v, p, q, wr, wt, u, V = g[:10]; f = dict(zip(fl, g[10:26])); d = dict(zip(fl, g[26:])); val = dict(a=a, b=b, c=c, v=v, p=p, q=q, X=wr*v, Y=wr*p, R=wr*q, U=wt*v, W=wt*p, Z=wt*q)
    lhs = sum((co*val[x]*val[y] for co, x, y in rawform(u, V, f, d, R.one)), R.zero)
    ru = {v: (p, q), p: (a, b + u*q), q: (b, c - u*p)}
    def dr(F): return sum((F.diff(x)*y[0] for x, y in ru.items()), R.zero) + sum((F.diff(f[n])*d[n] for n in fl), R.zero)
    def dt(F): return sum((F.diff(x)*y[1] for x, y in ru.items()), R.zero)
    sg = f["s0"]*v**2 + 2*f["s1"]*v*p + f["s2"]*p**2 + f["s3"]*q**2; ar = f["a00"]*v**2 + 2*f["a01"]*v*p + f["a11"]*p**2 + f["a22"]*q**2; at = 2*f["b0"]*v*q + 2*f["b1"]*p*q
    rhs = (a + c)**2 - p**2 - q**2 - (V - 1)*sg + sg*(wr**2 + wt**2) + wr*dr(sg) + wt*dt(sg) + dr(ar) + u*ar + dt(at) + d["om"]*(c*p - b*q) + 2*f["om"]*(a*c - b**2)
    assert lhs == rhs; return len(lhs.terms())
class Sym:
    """fraction field over Q in r, J0(r), j(r)=J1(r)/r, constants, and value+derivative of every stored function (treated as arbitrary)"""
    def __init__(s, names):
        from sympy import field, QQ
        base = ["r", "J0", "j", "k", "J0k", "iT", "re", "C0"]; K, *g = field(base + [n + t for n in names for t in ("", "_1", "_2")], QQ); s.K = K; s.G = dict(zip(base + [n + t for n in names for t in ("", "_1", "_2")], g))
        for n in base: setattr(s, n, s.G[n])
        s.one, s.zero, s.hf = K.one, K.zero, K.one/2; s.rule = [("r", K.one), ("J0", -s.r*s.j), ("j", (s.J0 - 2*s.j)/s.r)] + [(n + x, s.G[n + y]) for n in names for x, y in (("", "_1"), ("_1", "_2"))]; s.names = names
    def P(s, n): return s.G[n]
    def D(s, f):
        num, den = f.numer, f.denom; R = s.K.ring; up = s.K.zero
        for n, y in s.rule:
            x = R.gens[[str(t) for t in R.symbols].index(n)]; dn, dd = num.diff(x), den.diff(x)
            if dn: up += s.K(dn)*y/s.K(den)
            if dd: up -= s.K(num)*s.K(dd)*y/(s.K(den)*s.K(den))
        for n in s.names: assert not num.diff(R.gens[[str(t) for t in R.symbols].index(n + "_2")]) and not den.diff(R.gens[[str(t) for t in R.symbols].index(n + "_2")]), "third derivative needed"
        return up
    def inv(s, f): return 1/f
    def dv(s, f, p): return f/(s.r - {"0": 0, "k": s.k}[p])
def fmt_fields(Z, zone):
    """the raw fields exactly as in END_FORMAT.md section 3, with t=(J0-J0k)/J1, w=1/r-J0/J1.  m1..m5 = my multipliers in terms of o1,o2,o3,n2,n3"""
    r, D, P, hf = Z.r, Z.D, Z.P, Z.hf; one, zero = Z.one, Z.zero; pre = ("o_", "po_")
    if zone < 3:
        e = (Z.re - r) if zone == 1 else zero; t = (Z.J0 - Z.J0k)/(r*Z.j); w = 1/r - Z.J0/(r*Z.j); dl = Z.k - r
        s0 = r**4*P("i_s0") + r**2*Z.iT**2; s1 = r**3*e**2*P("i_s1"); s2 = one + 2*t*s1 - t**2*s0; s3 = s2 + r**2*e**2*P("i_s3"); o2 = r**2*P("i_o2"); n2 = r**3*P("i_n2"); n3 = r**2*dl*P("i_n3")
        o1 = (w*t - 1)*s0 + hf*(t*D(s0) - D(s1)); o3 = (s2 + s3 - t*s1)/(2*r) + t*o2 + w*(n3 - t*n2)
        om = dl*P("i_om") - 1; a00 = r*P("i_a00"); a22 = r*P("i_a22"); b0 = P("i_b0"); a01 = t*a00 + w*(t*s0 - s1); a11 = 2*t*a01 - t**2*a00 - (1 + om)/r; b1 = w*(1 + om) - 1/r + t*b0 - hf*D(om)
        fe = dict(a00=a00, a01=a01, a11=a11, a22=a22, b0=b0, b1=b1, om=om); fo = dict(a00=Z.C0/r + r*P("pi_a00"), a01=P("pi_a01"), a11=r*P("pi_a11"), a22=r*P("pi_a22"), b0=P("pi_b0"), b1=r*P("pi_b1"), om=P("pi_om")); ker = dict(a=w, c=-1/r, v=t, p=-one, X=w*t, Y=-w, Z=zero)
    else:
        s0, s2, o1, o2, o3, n2, n3 = [P("o_" + n) for n in ("s0", "s2", "o1", "o2", "o3", "n2", "n3")]; s1, s3 = zero, s2; fe, fo = [{n: P(q + n) for n in ("a00", "a01", "a11", "a22", "b0", "b1", "om")} for q in pre]; ker = None
    c = dict(s0=s0, s1=s1, s2=s2, s3=s3, m1=-o1 - hf*D(s1), m2=-o2 - s0 - s1/(2*r), m3=-o3 - s1 - (s2 - s3)/(2*r), m4=n2, m5=n3); return c, fe, fo, ker
def congruence(zone, names):
    """entries of zone1..3 = P^t M P with M the raw 12x12 matrix of the fields of END_FORMAT, exact in the fraction field; the disk vector is in the kernel (set e, r<k)"""
    Z = Sym([n for n in names if n.startswith("o_") or n.startswith("po_")] if zone == 3 else [n for n in names if n.startswith("i_") or n.startswith("pi_")]); r, x, D = Z.r, Z.r - Z.k, Z.D
    com, fe, fo, out = {1: zone1, 2: zone2, 3: zone3}[zone](Z); c, Fe, Fo, ker = fmt_fields(Z, zone); one, cnt = Z.one, 0
    for nm, raw, mine in (("e", Fe, fe), ("o", Fo, fo)):
        # raw flux fields handed to walls() and to the continuity test
        for n in ("a00", "a01", "a11", "a22", "b0", "b1"):
            val = mine[n] if n in mine else (Z.C0/r + r*mine["ah"]); assert val == raw[n], (zone, nm, n)
        assert mine["om1"] == raw["om"] + 1
        f = dict(c, **raw); d = {n: D(f[n]) for n in ("s0", "s1", "s2", "s3", "a00", "a01", "a11", "a22", "om")}; M = matrix(rawform(1/r, 1/r**2, f, d, one), Z.zero)
        if zone == 1: B = {n: {n: one} for n in ("a", "b", "c", "v", "p", "q")}; B.update({n: {n: 1/r} for n in ("X", "Y", "R", "U", "W", "Z")}); L = (ORD["7a"], ORD["5b"])
        else: B = {n: {n: one} for n in ("v", "p", "q", "X", "Y", "R", "U", "W", "Z")}; B.update(A={"a": 1/x, "Y": -1/x}, C={"c": 1/x, "Z": -1/x}, B={"b": 1/x, "R": -1/x, "W": -1/x}); L = (ORD["7A"], ORD["5B"])
        ev, od = {y for n in L[0] for y in B[n]}, {y for n in L[1] for y in B[n]}; assert len(ev) == 7 and len(od) == 5 and all((i in ev) == (j in ev) for (i, j), y in M.items() if y), "blocks"
        for var, ent in ((L[0], out[nm + "7"]), (L[1], out[nm + "5"])):
            assert all(q[0] in var and q[1] in var for q in ent)
            for i in range(len(var)):
                for j in range(i, len(var)):
                    want = sum((y1*y2*M.get((n1, n2), Z.zero) for n1, y1 in B[var[i]].items() for n2, y2 in B[var[j]].items()), Z.zero); got = ent[(var[i], var[j])]; assert got == want, (zone, nm, var[i], var[j]); cnt += 1
        if nm == "e" and zone < 3:
            assert all(sum((M.get((n, m), Z.zero)*y for m, y in ker.items()), Z.zero) == 0 for n in ORD["7a"]), "kernel"
            if zone == 2: assert out["e6"] == {q: y for q, y in out["e7"].items() if "A" not in q} and ker["a"]*x == -com["Wh"]
    if zone == 1: assert com["s00"]*r**2 == c["s0"] and com["y1"]*r**3 == c["s1"] and com["s11"]*r**2 == c["s2"] and com["s22"]*r**2 == c["s3"]
    else: assert com["s0"] == c["s0"] and com["S"] == c["s2"] == c["s3"]
    return cnt
def far_congruence():
    from sympy import field, QQ
    K, u, V, t, Kf, om, a, o1, o2, o3, n2, n3 = field("u,V,t,Kf,om,a,o1,o2,o3,n2,n3", QQ); z = K.zero; f = dict(s0=t, s1=z, s2=Kf, s3=Kf, a00=z, a01=a, a11=z, a22=z, b0=a, b1=z, om=om, m1=-o1, m2=-o2 - t, m3=-o3, m4=n2, m5=n3); d = {n: z for n in f}; M = matrix(rawform(u, V, f, d, K.one), z); n = 0
    for e, var in zip(far_entries(t, Kf, om, a, o1, o2, o3, n2, n3, V - 1, K.one), (ORD["7a"], ORD["5b"])):
        for i in range(len(var)):
            for j in range(i, len(var)): assert e[(var[i], var[j])] == M.get((var[i], var[j]), z), (var[i], var[j]); n += 1
    return n
class Poison:
    """value that must not be used"""
    def _p(s, *a): return s
    __add__ = __radd__ = __sub__ = __rsub__ = __mul__ = __rmul__ = __truediv__ = __rtruediv__ = __neg__ = __pow__ = _p
class SerF:
    """formal power series in r-p over a fraction field, truncated"""
    __slots__ = ("c",)
    def __init__(s, c): s.c = c
    def __add__(s, o): return SerF([x + y for x, y in zip(s.c, o.c)]) if isinstance(o, SerF) else SerF([s.c[0] + o] + s.c[1:])
    __radd__ = __add__
    def __neg__(s): return SerF([-x for x in s.c])
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o): return SerF([sum((s.c[i]*o.c[n - i] for i in range(n + 1)), s.c[0]*0) for n in range(min(len(s.c), len(o.c)))]) if isinstance(o, SerF) else SerF([x*o for x in s.c])
    __rmul__ = __mul__
class Ser:
    """series at p: '0' (first inner cells), 'k-' (last inner cells), 'k+' (first outer cells), 'R' (last outer cells)"""
    M = 6
    def __init__(s, names, point):
        from sympy import field, QQ
        inn = [n for n in names if n[0] == "i" or n[:2] == "pi"]; outn = [n for n in names if n not in inn]; need = {"0": [(n, 0, c) for n in inn for c in range(4)], "k-": [(n, int(c > 0), c or 3) for n in inn for c in range(4)] + [("pi_b0", 0, 0), ("pi_a01", 0, 0)]}   # (0,3) = left value of the last cell
        need["k+"] = need["k-"] + [(n, 0, c) for n in outn for c in range(4)]; need["R"] = [(n, int(c > 0), c or 3) for n in outn for c in range(4)]
        fars = ["tau", "Kinf", "c1e", "c1o", "ome", "omo"]; K, *g = field(["k", "J0k", "re", "R0", "u1"] + fars + ["%s_%d%d" % q for q in need[point]], QQ); s.k, s.J0k, s.re, s.R0, u1 = g[:5]; s.K = K; po = Poison(); sy = dict(zip(need[point], g[11:])); s.hf = K.one/2; s.pt = point
        T0_ = 2*(1 - s.J0k); s.iT = 1/T0_; br = {True: [K.zero, u1, K.one], False: [K.one, u1, s.R0/s.k]}; s.F = {n: (br[n in inn], [[sy.get((n, i, c), po) for c in range(4)] for i in (0, 1)]) for n in names}
        s.far = dict(zip(fars, g[5:11])); s.C0 = corrections(s.F, s.k, T0_, s.far); s.one = SerF([K.one] + [K.zero]*(s.M - 1)); s.zero = SerF([K.zero]*s.M); p = {"0": K.zero, "k-": s.k, "k+": s.k, "R": s.R0}[point]; s.r = SerF([p, K.one] + [K.zero]*(s.M - 2)); s.used = 0
        if point == "0":
            from math import factorial as fa
            s.J0 = SerF([K(QQ((-1)**(i//2), 4**(i//2)*fa(i//2)**2)) if i % 2 == 0 else K.zero for i in range(s.M)]); s.j = SerF([K(QQ((-1)**(i//2), 2*4**(i//2)*fa(i//2)*fa(i//2 + 1))) if i % 2 == 0 else K.zero for i in range(s.M)])
        elif point == "k-":                                    # J1(k)=0: j=B0+B1x+.., B0=0, A0=J0(k); J0'=-r j, r j'=J0-2j
            A, B = [s.J0k], [K.zero]
            for n in range(s.M - 1): A.append(-(s.k*B[n] + (B[n - 1] if n else K.zero))/(n + 1)); B.append((A[n] - (n + 2)*B[n])/(s.k*(n + 1)))
            s.J0, s.j = SerF(A), SerF(B)
    def P(s, n):
        br, co = s.F[n]; i = {"0": 0, "k-": 1, "k+": 0, "R": 1}[s.pt]; q = 1/((br[i + 1] - br[i])*s.k); d = bern_end(co[i], i == 0); assert not any(isinstance(x, Poison) for x in d), (n, s.pt); return SerF([d[0], d[1]*q, d[2]*q**2, d[3]*q**3] + [s.K.zero]*(s.M - 4))
    def D(s, f): return SerF([(i + 1)*x for i, x in enumerate(f.c[1:])])
    def inv(s, f):
        g = [1/f.c[0]]
        for n in range(1, len(f.c)): g.append(-g[0]*sum((f.c[i]*g[n - i] for i in range(1, n + 1)), s.K.zero))
        return SerF(g)
    def dv(s, f, p):
        if p == s.pt[0]: assert f.c[0] == 0, ("no exact zero", p); s.used += 1; return SerF(f.c[1:])
        return f*s.inv(s.r - {"0": s.K.zero, "k": s.k, "R": s.R0}[p])
def zeros(names):
    """every quotient f/(r-p) of zone1..3 and of the walls, at the four singular points, has f(p)=0 exactly; the fields are continuous at k and R0"""
    n = {}; vals = {}
    for pt, zone, side in (("0", 1, "i"), ("k-", 2, "i"), ("k+", 3, "o"), ("R", 3, "o")):
        Z = Ser(names, pt); com, fe, fo, out = {1: zone1, 2: zone2, 3: zone3}[zone](Z)
        assert all(len(f.c) > 0 for e in out.values() for f in e.values())
        if pt != "0":
            w = walls(Z, fe, fo, side)
            for q in ("w0", "w1") if pt[0] == "k" else ("P0", "P1", "H", "Q0", "Q1", "w0", "w1"): Z.dv(w[q], pt[0])
            vals[pt] = [com["s0"].c[0], com["S"].c[0]] + [f[x].c[0] for f in (fe, fo) for x in ("a00", "a01", "a11", "a22", "om1")] + [Z.P(side + "_G").c[0]]
        if pt == "R": f = Z.far; z = Z.K.zero; want = [f["tau"], f["Kinf"], z, f["c1e"]/2, z, z, f["ome"] + 1, z, f["c1o"]/2, z, z, f["omo"] + 1, z]; assert vals["R"] == want and fe["b0"].c[0] == f["c1e"]/2 and fo["b0"].c[0] == f["c1o"]/2 and fe["b1"].c[0] == 0 == fo["b1"].c[0], "R0"
        n[pt] = Z.used
    from sympy import simplify, sympify
    ex = lambda f: f.as_expr() if hasattr(f, "as_expr") else sympify(f)
    assert len(vals["k-"]) == len(vals["k+"]) == 13 and all(simplify(ex(x) - ex(y)) == 0 for x, y in zip(vals["k-"], vals["k+"])), "continuity at k"; return n
NAMES_I = "i_s0 i_s1 i_s3 i_om i_a00 i_a22 i_b0 i_o2 i_n2 i_n3 pi_a00 pi_a01 pi_a11 pi_a22 pi_b0 pi_b1 pi_om".split(); NAMES_O = "o_s0 o_s2 o_o1 o_o2 o_o3 o_n2 o_n3 o_a00 o_a01 o_a11 o_a22 o_b0 o_b1 o_om po_a00 po_a01 po_a11 po_a22 po_b0 po_b1 po_om".split()
def symbolic(log=None):
    t = time.time(); o = dict(proof="exact identities", polar_identity_terms=polar_identity()); al = NAMES_I + ["i_G"] + NAMES_O + ["o_G"]
    for z in (1, 2, 3): o["entries_zone%d" % z] = congruence(z, NAMES_I + NAMES_O); print("zone", z, "entries equal to the congruent raw matrix:", o["entries_zone%d" % z], round(time.time() - t, 1), flush=True)
    o["entries_far"] = far_congruence(); o["exact_zeros_divided_out"] = zeros(al); o["sec"] = round(time.time() - t, 1); o["checker_sha256"] = hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()[:16]; print(json.dumps(o))
    if log: open(log, "a", encoding="utf-8").write(json.dumps(o) + "\n")
if __name__ == "__main__":
    a = sys.argv[1:]; kw = dict(x.split("=", 1) for x in a if "=" in x); f = [x for x in a if "=" not in x]
    if f == ["sym"]: symbolic(**kw)
    else: sys.exit(0 if run(f[0], **kw)["CERTIFIED"] else 1)
