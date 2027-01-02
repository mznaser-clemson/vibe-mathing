"""Direct worker (Claude Opus 5.6).  BLIND check of verifier/end/END_eps0.8.npz: conditions (C1)-(C6) of ENDPIECE.md section 1.
Matrices, null vector, scalings: own derivation (END_DERIVATION.md).  Input format: verifier/END_FORMAT.md.
Regions in u=r/k:  (0,x0] Taylor forms at r=0 | [x0,1-x1] interval Taylor pieces | [1-x1,1) Taylor forms at r=k- | (1,1+x1] at k+ | [1+x1,uR] pieces | [uR,oo) affine in 1/r^2.
At r=0,k-,k+,R0 the leading Taylor coefficients are EXACT elements of Q[k^+-1,T^+-1], T=2(1-J0(k)); every division by a power of the local variable is allowed only if the coefficients in front vanish identically.
Elsewhere: double intervals with outward rounding.  Positive definiteness: |C M C^T - I| has row sums < 1.
usage: python -B endcheck_blind.py [file.npz] [log]"""
import sys, os, time, math, hashlib, numpy as np
from gmpy2 import mpq, mpz
HERE = os.path.dirname(os.path.abspath(__file__)); FILE = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "verifier", "end", "END_eps0.8.npz"); LOG = open(sys.argv[2], "w", encoding="utf8") if len(sys.argv) > 2 else None
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True)
    if LOG: LOG.write(s + "\n"); LOG.flush()
HALF = mpq(1, 2)
MAXD = int(os.environ.get("ECB_DEPTH", 30))                                          # bisection limit; reaching it means NOT CERTIFIED
# ------------------------------------------------ rational intervals
G2 = mpz(1) << 240
def dn(x): return x if x.denominator <= G2 else mpq((x.numerator*G2)//x.denominator, G2)
def upq(x): return -dn(-x)
class QI:
    __slots__ = ("a", "b")
    def __init__(s, a, b=None): s.a = mpq(a); s.b = mpq(a if b is None else b); assert s.a <= s.b
    def __add__(s, o): return QI(dn(s.a + o.a), upq(s.b + o.b))
    def __neg__(s): return QI(-s.b, -s.a)
    def __sub__(s, o): return s + (-o)
    def __mul__(s, o): p = (s.a*o.a, s.a*o.b, s.b*o.a, s.b*o.b); return QI(dn(min(p)), upq(max(p)))
    def inv(s): assert s.a > 0 or s.b < 0, "division by an interval with 0"; return QI(dn(1/s.b), upq(1/s.a))
    def fl(s):
        lo, hi = float(s.a), float(s.b); lo = lo if mpq(lo) <= s.a else math.nextafter(lo, -math.inf); hi = hi if mpq(hi) >= s.b else math.nextafter(hi, math.inf); assert mpq(lo) <= s.a and mpq(hi) >= s.b; return lo, hi
Q0, Q1 = QI(0), QI(1)
def bes(r, M=60):
    """J0, J1/r for a rational interval r in [0,4] (nested alternating series; the inner factor lies in [0,1])"""
    x = r*r*QI(mpq(1, 4)); f = g = QI(0, 1)
    for m in range(M, 0, -1): f = Q1 - x*QI(mpq(1, m*m))*f; g = Q1 - x*QI(mpq(1, m*(m + 1)))*g
    return f, g*QI(HALF)
def find_k():
    import mpmath as mp
    mp.mp.dps = 90; k0 = mpq(str(mp.nstr(mp.besseljzero(1, 1), 75))); e = mpq(1, mpz(10)**65); lo, hi = k0 - e, k0 + e
    assert bes(QI(lo))[1].a > 0 > bes(QI(hi))[1].b
    # J1/r is strictly decreasing on (0,4]: (J1/r)' = -J2/r, J2 = 2 J1/r - J0 ; J2>0 shown on pieces, near 0 by J2/r^2 = sum (-1)^m x^m/(m!(m+2)!)/4
    n = 400
    for i in range(n):
        r = QI(mpq(4*i, n), mpq(4*(i + 1), n)); x = r*r*QI(mpq(1, 4)); f = QI(0, 1)
        for m in range(60, 0, -1): f = Q1 - x*QI(mpq(1, m*(m + 2)))*f
        assert f.a > 0
    J = bes(QI(k0))[0]; J = J + QI(-e, e); return QI(lo, hi), (Q1 - J)*QI(2)                              # |J0(k)-J0(k0)| <= |k-k0|
KQ, TQ = find_k()
# ------------------------------------------------ exact ring Q[k^+-1, T^+-1]
_pw = {}
def pw(i, j):
    if (i, j) not in _pw:
        r = Q1
        for b, n in ((KQ, i), (TQ, j)):
            b = b if n >= 0 else b.inv()
            for _ in range(abs(n)): r = r*b
        _pw[i, j] = r
    return _pw[i, j]
class R:
    __slots__ = ("d", "_iv")
    def __init__(s, d): s.d = {m: c for m, c in d.items() if c != 0}; s._iv = None
    def __add__(s, o):
        if not isinstance(o, NUM): return NotImplemented
        o = toR(o); d = dict(s.d)
        for m, c in o.d.items(): d[m] = d.get(m, 0) + c
        return R(d)
    __radd__ = __add__
    def __neg__(s): return R({m: -c for m, c in s.d.items()})
    def __sub__(s, o): return s + (-toR(o)) if isinstance(o, NUM) else NotImplemented
    def __rsub__(s, o): return toR(o) - s
    def __mul__(s, o):
        if not isinstance(o, NUM): return NotImplemented
        o = toR(o); d = {}
        for (i, j), c in s.d.items():
            for (p, q), e in o.d.items(): d[i + p, j + q] = d.get((i + p, j + q), 0) + c*e
        return R(d)
    __rmul__ = __mul__
    def inv(s): assert len(s.d) == 1, "only monomials are inverted"; (i, j), c = next(iter(s.d.items())); return R({(-i, -j): 1/c})
    def __truediv__(s, o): return s*toR(o).inv() if isinstance(o, NUM) else NotImplemented
    def iv(s):
        if s._iv is None:
            r = Q0
            for (i, j), c in s.d.items(): r = r + QI(c)*pw(i, j)
            s._iv = r
        return s._iv
    def zero(s): return not s.d
NUM = (R, int, type(HALF))
def toR(x): return x if isinstance(x, R) else R({(0, 0): mpq(x)})
Rk, RT, R0_ = R({(1, 0): mpq(1)}), R({(0, 1): mpq(1)}), R({})
# ------------------------------------------------ local Taylor forms  x^v ( sum c_i x^i + q x^n ),  0 <= x <= X1,  c_i exact, q interval
class TS:
    __slots__ = ("v", "c", "q"); X1 = None; L = 11
    def __init__(s, v, c, q=Q0): s.v, s.c, s.q = v, c, q
    @staticmethod
    def of(x): return x if isinstance(x, TS) else TS(0, [toR(x)] + [R0_]*(TS.L - 1))
    @staticmethod
    def poly(cs): return TS(0, [toR(c) for c in cs] + [R0_]*(TS.L - len(cs)))
    @staticmethod
    def X(m): return Q1 if m == 0 else QI(0, upq(TS.X1**m))
    def tail(s, e):
        r = s.q*TS.X(s.v + len(s.c) - e)
        for i, c in enumerate(s.c):
            if s.v + i >= e and not c.zero(): r = r + c.iv()*TS.X(s.v + i - e)
        return r
    def get(s, p): i = p - s.v; return s.c[i] if 0 <= i < len(s.c) else R0_
    def __add__(s, o): o = TS.of(o); v = min(s.v, o.v); e = min(s.v + len(s.c), o.v + len(o.c)); assert e > v; return TS(v, [s.get(p) + o.get(p) for p in range(v, e)], s.tail(e) + o.tail(e))
    __radd__ = __add__
    def __neg__(s): return TS(s.v, [-c for c in s.c], -s.q)
    def __sub__(s, o): return s + (-TS.of(o))
    def __rsub__(s, o): return TS.of(o) - s
    def __mul__(s, o):
        if isinstance(o, NUM): o = toR(o); return TS(s.v, [c*o for c in s.c], s.q*o.iv())
        n = min(len(s.c), len(o.c)); c = []
        for m in range(n):
            t = R0_
            for i in range(m + 1):
                if not s.c[i].zero() and not o.c[m - i].zero(): t = t + s.c[i]*o.c[m - i]
            c.append(t)
        A, B = [x.iv() for x in s.c] + [s.q], [x.iv() for x in o.c] + [o.q]; q = Q0
        for i, a in enumerate(A):
            for j, b in enumerate(B):
                if i + j >= n: q = q + a*b*TS.X(i + j - n)
        return TS(s.v + o.v, c, q)
    __rmul__ = __mul__
    def strip(s):
        """remove leading coefficients that vanish identically"""
        i = 0
        while i < len(s.c) - 1 and s.c[i].zero(): i += 1
        return TS(s.v + i, s.c[i:], s.q)
    def __truediv__(s, o):
        if isinstance(o, NUM): return s*toR(o).inv()
        o = o.strip(); g = o.c[0].inv(); n = min(len(s.c), len(o.c)); c = []
        for m in range(n):
            t = s.c[m]
            for i in range(1, m + 1): t = t - o.c[i]*c[m - i]
            c.append(t*g)
        A, B, C = [x.iv() for x in s.c] + [s.q], [x.iv() for x in o.c] + [o.q], [x.iv() for x in c]; rho = Q0; den = Q0
        for i in range(n, len(A)): rho = rho + A[i]*TS.X(i - n)
        for i, b in enumerate(B):
            den = den + b*TS.X(i)
            for j, x in enumerate(C):
                if i + j >= n: rho = rho - b*x*TS.X(i + j - n)
        return TS(s.v - o.v, c, rho*den.inv())
    def __rtruediv__(s, o): return TS.of(o)/s
    def shift(s, m): return TS(s.v + m, s.c, s.q)
    def lim(s):
        """exact value at x=0; the negative powers must vanish identically"""
        assert all(s.get(p).zero() for p in range(s.v, 0)), "singular"; return s.get(0)
# ------------------------------------------------ vectors of double intervals
nx = np.nextafter
class Iv:
    __slots__ = ("a", "b"); __array_priority__ = 100
    def __init__(s, a, b=None): s.a = np.asarray(a, float); s.b = s.a if b is None else np.asarray(b, float)
    def __add__(s, o): return Iv(nx(s.a + o.a, -np.inf), nx(s.b + o.b, np.inf))
    def __neg__(s): return Iv(-s.b, -s.a)
    def __sub__(s, o): return Iv(nx(s.a - o.b, -np.inf), nx(s.b - o.a, np.inf))
    def __mul__(s, o): p = np.stack(np.broadcast_arrays(s.a*o.a, s.a*o.b, s.b*o.a, s.b*o.b)); return Iv(nx(p.min(0), -np.inf), nx(p.max(0), np.inf))
    def inv(s): assert np.all((s.a > 0) | (s.b < 0)), "division by an interval with 0"; return Iv(nx(1/s.b, -np.inf), nx(1/s.a, np.inf))
    def __getitem__(s, i): return Iv(s.a[i], s.b[i])
    def mag(s): return np.maximum(np.abs(s.a), np.abs(s.b))
def sym(h): return Iv(-h, h)
_fc = {}
def toI(x):
    if isinstance(x, Iv): return x
    if isinstance(x, (int, float)): return Iv(float(x))
    if isinstance(x, R):
        if id(x) not in _fc: _fc[id(x)] = (Iv(*x.iv().fl()), x)
        return _fc[id(x)][0]
    return Iv(*QI(x).fl())
class TV:
    """c0 + c1 s + c2(s) s^2, |s| <= h (vectors over the pieces)"""
    __slots__ = ("c", "h")
    def __init__(s, c, h): s.c, s.h = c, h
    def of(s, x): return x if isinstance(x, TV) else TV([toI(x), Iv(0.), Iv(0.)], s.h)
    def __add__(s, o): o = s.of(o); return TV([a + b for a, b in zip(s.c, o.c)], s.h)
    __radd__ = __add__
    def __neg__(s): return TV([-a for a in s.c], s.h)
    def __sub__(s, o): o = s.of(o); return TV([a - b for a, b in zip(s.c, o.c)], s.h)
    def __rsub__(s, o): return s.of(o) - s
    def __mul__(s, o):
        if not isinstance(o, TV): o = toI(o); return TV([a*o for a in s.c], s.h)
        a, b = s.c, o.c; H = sym(s.h); return TV([a[0]*b[0], a[0]*b[1] + a[1]*b[0], a[0]*b[2] + a[1]*b[1] + a[2]*b[0] + (a[1]*b[2] + a[2]*b[1])*H + a[2]*b[2]*H*H], s.h)
    __rmul__ = __mul__
    def rng(s): H = sym(s.h); return s.c[0] + (s.c[1] + s.c[2]*H)*H
    def __truediv__(s, o):
        if not isinstance(o, TV): return s*toI(o).inv()
        a, b = s.c, o.c; g = b[0].inv(); q0 = a[0]*g; q1 = (a[1] - b[1]*q0)*g; H = sym(s.h); rho = a[2] - b[2]*q0 - b[1]*q1 - b[2]*q1*H; return TV([q0, q1, rho*o.rng().inv()], s.h)
    def __rtruediv__(s, o): return s.of(o)/s
def bes_iv(r, M=45):
    x = r*r*Iv(.25); f = g = Iv(0., 1.)
    for m in range(M, 0, -1): f = Iv(1.) - x*f*Iv(float(m*m)).inv(); g = Iv(1.) - x*g*Iv(float(m*(m + 1))).inv()
    return f, g*r*Iv(.5)
# ------------------------------------------------ the certificate: exact coefficients (END_FORMAT.md section 2)
raw = open(FILE, "rb").read(); SHA = hashlib.sha256(raw).hexdigest(); D = np.load(FILE); ui, uo, ug = [[mpq(float(x)) for x in D[n]] for n in ("ui", "uo", "ug")]; IE = int(D["ie"]); ue = ui[IE]; uR = uo[-1]; assert ui[0] == 0 and ui[-1] == 1 == uo[0] == ug[-1] and ug[0] == ue and all(x < y for g in (ui, uo, ug) for x, y in zip(g[:-1], g[1:]))
def rd(A): return [[[toR(mpq(float(x))) for x in c] for c in f] for f in A]
CI = dict(zip([str(x) for x in D["I_names"]], rd(D["I"]))); CO = dict(zip([str(x) for x in D["O_names"]], rd(D["O"]))); CI["GI"] = rd(D["GI"][None])[0]; CO["GO"] = rd(D["GO"][None])[0]
SC = {n: toR(mpq(float(D[n]))) for n in ("tau", "Kinf", "c1e", "c1o", "ome", "omo")}; ORIG = {n: [[c.iv() for c in cell] for cell in f] for X in (CI, CO) for n, f in X.items()}
def correct():
    for X in (CI, CO):
        for f in X.values():
            for i in range(1, len(f)): f[i][0] = f[i - 1][3]
    H0, HL, H1 = Rk*(ui[1] - ui[0]), Rk*(ui[-1] - ui[-2]), Rk*(uo[1] - uo[0]); ki = R({(-1, 0): mpq(1)})
    def left(X, n, val=None, der=None, H=None):
        c = X[n][0]
        if val is not None: c[0] = toR(val)
        if der is not None: c[1] = c[0] + H*toR(der)/3
    def right(X, n, val=None, der=None, H=None):
        c = X[n][-1]
        if val is not None: c[3] = toR(val)
        if der is not None: c[2] = c[3] - H*toR(der)/3
    w0 = RT*RT*CI["i_a00"][0][0] - 3; left(CI, "i_om", (w0 + 1)/Rk, (w0 + 1)/(Rk*Rk), H0); left(CI, "i_b0", (w0 + 2)/RT, 0, H0); left(CI, "i_a00", None, 0, H0); left(CI, "i_a22", None, 0, H0); C = CI["pi_b0"][0][0] - CI["pi_a01"][0][0]
    s = Rk*Rk*Rk*Rk*CI["i_s0"][-1][3] + Rk*Rk/(RT*RT); g = CI["i_om"][-1][3]; a = 2*ki - 3*g; be = CI["i_b0"][-1][3]
    for n, v in (("i_n3", -g*ki*ki), ("i_o2", -be*ki*ki), ("i_n2", 0), ("i_a22", a*ki), ("pi_b0", be), ("pi_a22", a*ki), ("pi_b1", -a*ki*HALF), ("pi_a11", 0), ("pi_a01", s*HALF)): right(CI, n, v)
    right(CI, "pi_om", -1, -g, HL)
    left(CO, "o_s0", s); left(CO, "o_s2", 1, 0, H1); left(CO, "o_om", -1); eta = (CO["o_om"][0][1] + 1)*3/H1; left(CO, "po_om", -1, eta, H1); left(CO, "o_n3", 0, -eta, H1); left(CO, "o_n2", 0); left(CO, "o_a00", Rk*CI["i_a00"][-1][3]); left(CO, "po_a00", C*ki + Rk*CI["pi_a00"][-1][3])
    for n in ("o_a01", "po_a01"): left(CO, n, s*HALF)
    left(CO, "o_o1", -s*HALF); left(CO, "o_a11", 0); left(CO, "po_a11", 0); bp = CO["o_b0"][0][0]; left(CO, "po_b0", bp); left(CO, "o_o2", -bp)
    for n in ("o_a22", "po_a22"): left(CO, n, a)
    for n in ("o_b1", "po_b1"): left(CO, n, -a*HALF)
    left(CO, "o_o3", a*HALF - eta*HALF); left(CO, "GO", CI["GI"][-1][3])
    for n, v in (("o_s0", SC["tau"]), ("o_s2", SC["Kinf"]), ("o_om", SC["ome"]), ("po_om", SC["omo"]), ("o_a01", SC["c1e"]*HALF), ("o_b0", SC["c1e"]*HALF), ("po_a01", SC["c1o"]*HALF), ("po_b0", SC["c1o"]*HALF)) + tuple((n, 0) for n in ("o_a00", "o_a11", "o_a22", "o_b1", "po_a00", "po_a11", "po_a22", "po_b1")): right(CO, n, v)
    right(CO, "GO", 0, 0, Rk); return C, dict(s=s, g=g, a=a, eta=eta, C=C)
CC, VALS = correct()
def mono(c): return [c[0], (c[1] - c[0])*3, (c[2] - 2*c[1] + c[0])*3, c[3] - 3*c[2] + 3*c[1] - c[0]]
# ------------------------------------------------ fields from formulas (same code for exact local forms and for interval pieces)
def inner(r, t, w, f, below, G=None):
    """f(name) -> (value, d/dr).  below: r<r_e.  Returns common, even, odd"""
    t1 = w*t - 1; w1 = w*w - w/r + 1 - 1/(r*r); r2 = r*r; de = Rk - r; c = {}; T2 = (RT*RT).inv(); H, H_ = f("i_s0"); s0 = r2*r2*H + r2*T2; s0_ = 4*r2*r*H + r2*r2*H_ + 2*r*T2
    if below: e = Rk*ue - r; S, S_ = f("i_s1"); s1 = r2*r*e*e*S; s1_ = 3*r2*e*e*S - 2*r2*r*e*S + r2*r*e*e*S_
    else: s1 = s1_ = r*0
    gs = t*s0 - s1; gs_ = t1*s0 + t*s0_ - s1_; s2 = 1 + 2*t*s1 - t*t*s0; s2_ = 2*(t1*s1 + t*s1_) - 2*t*t1*s0 - t*t*s0_
    if below: S, S_ = f("i_s3"); s3 = s2 + r2*e*e*S; s3_ = s2_ + 2*r*e*e*S - 2*r2*e*S + r2*e*e*S_
    else: s3, s3_ = s2, s2_
    e2 = s1/r*HALF - r2*f("i_o2")[0]; m4 = r2*r*f("i_n2")[0]; m5 = r2*de*f("i_n3")[0]; e1 = s0 + s1_ - t*(s0_*HALF + w*s0); e3 = t*e2 - s3/r + w*t*m4 - w*m5
    c.update(s0=s0, s0_=s0_, s1=s1, s1_=s1_, s2=s2, s2_=s2_, s3=s3, s3_=s3_, e1=e1, e2=e2, e3=e3, m4=m4, m5=m5)
    H, H_ = f("i_om"); ho = de*H; om_ = de*H_ - H; H, H_ = f("i_a00"); a00 = r*H; a00_ = H + r*H_; H, H_ = f("i_a22"); a22 = r*H; a22_ = H + r*H_; b0 = f("i_b0")[0]
    E = dict(om=ho - 1, om_=om_, a00=a00, a00_=a00_, a22=a22, a22_=a22_, b0=b0, a01=t*a00 + w*gs, a01_=t1*a00 + t*a00_ + w1*gs + w*gs_, a11=t*t*a00 + 2*w*t*gs - ho/r, a11_=2*t*t1*a00 + t*t*a00_ + 2*(w1*t + w*t1)*gs + 2*w*t*gs_ - om_/r + ho/r2, b1=ho*w - 1/r + t*b0 - om_*HALF)
    A, A_ = f("pi_a00"); om, om_ = f("pi_om"); O = dict(a00=CC/r + r*A, a00_=A + r*A_ - CC/r2, om=om, om_=om_, b0=f("pi_b0")[0], b1=r*f("pi_b1")[0]); O["a01"], O["a01_"] = f("pi_a01")
    for n in ("a11", "a22"): A, A_ = f("pi_" + n); O[n] = r*A; O[n + "_"] = A + r*A_
    return c, E, O
def outer(r, f):
    z = r*0; s2, s2_ = f("o_s2"); s0, s0_ = f("o_s0"); c = dict(s0=s0, s0_=s0_, s1=z, s1_=z, s2=s2, s2_=s2_, s3=s2, s3_=s2_, e1=-f("o_o1")[0], e2=-f("o_o2")[0], e3=-f("o_o3")[0], m4=f("o_n2")[0], m5=f("o_n3")[0]); S = []
    for p in ("o_", "po_"):
        E = {}
        for n in ("a00", "a01", "a11", "a22", "om"): E[n], E[n + "_"] = f(p + n)
        E["b0"], E["b1"] = f(p + "b0")[0], f(p + "b1")[0]; S.append(E)
    return c, S[0], S[1]
def EO(r, c, F, V1=None):
    """own matrices, END_DERIVATION.md section 3: E in (a,c,v,P,xi v,xi P,eta q), O in (b,q,xi q,eta v,eta P); None = 0"""
    V1 = 1/(r*r) - 1 if V1 is None else V1; E = [[None]*7 for _ in range(7)]; O = [[None]*5 for _ in range(5)]
    def e(i, j, x): E[i][j] = E[j][i] = x
    def o(i, j, x): O[i][j] = O[j][i] = x
    s0, s1, s2, s3, om, om_, b0, b1 = c["s0"], c["s1"], c["s2"], c["s3"], F["om"], F["om_"], F["b0"], F["b1"]; one = r*0 + 1
    e(0, 0, one); e(0, 1, om + 1); e(1, 1, one); e(0, 2, F["a01"]); e(0, 3, F["a11"]); e(0, 4, s1); e(0, 5, s2); e(1, 2, b0); e(1, 3, om_*HALF + b1); e(1, 6, s3)
    e(2, 2, F["a00_"] + F["a00"]/r - V1*s0); e(2, 3, F["a01_"] + (F["a01"] - b0)/r + F["a00"] - V1*s1); e(2, 4, c["s0_"]*HALF); e(2, 5, c["e1"]); e(2, 6, c["e2"])
    e(3, 3, F["a11_"] + (F["a11"] - 2*b1)/r + 2*F["a01"] - 1 - V1*s2); e(3, 4, c["s1_"] + s0 - c["e1"]); e(3, 5, c["s2_"]*HALF + s1); e(3, 6, c["e3"]); e(4, 4, s0); e(4, 5, s1); e(4, 6, c["m4"]); e(5, 5, s2); e(5, 6, c["m5"]); e(6, 6, s3)
    o(0, 0, -2*om); o(0, 1, F["a22"] + b1 - om_*HALF); o(0, 2, s3); o(0, 3, s1); o(0, 4, s2); o(1, 1, F["a22_"] + (F["a22"] + 2*b1)/r + 2*b0 - 1 - V1*s3); o(1, 2, c["s3_"]*HALF); o(1, 3, s0 + s1/r - c["e2"]); o(1, 4, s1 + (s2 - s3)/r - c["e3"])
    o(2, 2, s3); o(2, 3, -c["m4"]); o(2, 4, -c["m5"]); o(3, 3, s0); o(3, 4, s1); o(4, 4, s2); return E, O
# ------------------------------------------------ exact tests of the algebra
def test_algebra():
    import random, sympy as sp
    rnd = random.Random(7); q = lambda: mpq(rnd.randint(-99, 99), rnd.randint(1, 30))
    class N:                                                                       # exact numbers with the operations used in EO
        def __init__(s, x): s.x = mpq(x)
    for _ in range(40):
        # (i) F of END_FORMAT.md section 4 = own matrices, with e1=s1'/2-o1, e2=s1/(2r)-o2, e3=(s2-s3)/(2r)-o3
        r = mpq(rnd.randint(1, 60), 13); n = ["s0", "s1", "s2", "s3", "s0_", "s1_", "s2_", "s3_", "a00", "a01", "a11", "a22", "a00_", "a01_", "a11_", "a22_", "b0", "b1", "om", "om_", "o1", "o2", "o3", "n2", "n3"]; X = {x: q() for x in n}
        c = {x: X[x] for x in n[:8]}; c.update(e1=X["s1_"]/2 - X["o1"], e2=X["s1"]/(2*r) - X["o2"], e3=(X["s2"] - X["s3"])/(2*r) - X["o3"], m4=X["n2"], m5=X["n3"]); E, O = EO(r, c, X)
        v, p, qq, a, b, cc, al, be, ka, mu, nu, ta = [q() for _ in range(12)]; g = lambda x: X[x]; s0, s1, s2, s3 = g("s0"), g("s1"), g("s2"), g("s3"); om = g("om"); sig = s0*v*v + 2*s1*v*p + s2*p*p + s3*qq*qq
        F = (a + cc)**2 - p*p - qq*qq - (1/(r*r) - 1)*sig + s0*(al**2 + mu**2) + 2*s1*(al*be + mu*nu) + s2*(be**2 + nu**2) + s3*(ka**2 + ta**2)
        F += al*(g("s0_")*v + (g("s1_") + 2*s0)*p + 2*s1*a) + be*(g("s1_")*v + (g("s2_") + 2*s1)*p + 2*s2*a) + ka*(g("s3_")*qq + 2*s3*b) + mu*((2*s0 + s1/r)*qq + 2*s1*b) + nu*((2*s1 + (s2 - s3)/r)*qq + 2*s2*b) + ta*(s1/r*v + (s2 - s3)/r*p + 2*s3*cc)
        F += 2*g("o1")*(al*p - be*v) + 2*g("o2")*(qq*mu - v*ta) + 2*g("o3")*(qq*nu - p*ta) + 2*g("n2")*(al*ta - ka*mu) + 2*g("n3")*(be*ta - ka*nu)
        F += (g("a00_") + g("a00")/r)*v*v + 2*(g("a00") + g("a01_") + (g("a01") - g("b0"))/r)*v*p + 2*g("a01")*v*a + 2*g("b0")*v*cc + (2*g("a01") + g("a11_") + (g("a11") - 2*g("b1"))/r)*p*p + 2*g("a11")*p*a + 2*(g("b1") + g("om_")/2)*p*cc + (2*g("b0") + g("a22_") + (g("a22") + 2*g("b1"))/r)*qq*qq + 2*(g("a22") + g("b1") - g("om_")/2)*qq*b + 2*om*(a*cc - b*b)
        x = [a, cc, v, p, al, be, ta]; y = [b, qq, ka, mu, nu]; mine = sum((E[i][j] or 0)*x[i]*x[j] for i in range(7) for j in range(7)) + sum((O[i][j] or 0)*y[i]*y[j] for i in range(5) for j in range(5)); assert mine == F
        # (ii) own matrices = definition in Cartesian coordinates (PROOF_MIDDLE.md (2)), at a point with rational r: exact derivatives of e, e_perp
        m0, n0 = rnd.randint(1, 9), rnd.randint(1, 9); hh = m0*m0 + n0*n0; e = (mpq(m0*m0 - n0*n0, hh), mpq(2*m0*n0, hh)); fr = (-e[1], e[0]); E0, Er, Et = (1, 0, 0), (0, e[0], e[1]), (0, fr[0], fr[1]); sy = lambda A, B: [[(A[i]*B[j] + A[j]*B[i])/mpq(2) for j in range(3)] for i in range(3)]; add = lambda *L: [[sum(co*M[i][j] for co, M in L) for j in range(3)] for i in range(3)]
        dEr = [tuple(x*fr[i]/r for x in Et) for i in (0, 1)]; dEt = [tuple(-x*fr[i]/r for x in Er) for i in (0, 1)]                      # d_i e = e_perp (e_perp)_i / r
        T = add((s0, sy(E0, E0)), (2*s1, sy(E0, Er)), (s2, sy(Er, Er)), (s3, sy(Et, Et))); dT = [add((g("s0_")*e[i], sy(E0, E0)), (2*g("s1_")*e[i], sy(E0, Er)), (2*s1, sy(E0, dEr[i])), (g("s2_")*e[i], sy(Er, Er)), (2*s2, sy(Er, dEr[i])), (g("s3_")*e[i], sy(Et, Et)), (2*s3, sy(Et, dEt[i]))) for i in (0, 1)]
        Ar = add((g("a00"), sy(E0, E0)), (2*g("a01"), sy(E0, Er)), (g("a11"), sy(Er, Er)), (g("a22"), sy(Et, Et))); At = add((2*g("b0"), sy(E0, Et)), (2*g("b1"), sy(Er, Et))); AA = [add((e[i], Ar), (fr[i], At)) for i in (0, 1)]
        # div A = sum_i d_i (e_i A_r + f_i A_t) = A_r/r + e.grad A_r + f.grad A_t   (div e = 1/r, div e_perp = 0)
        dA = add((1/r, Ar), (1, add((g("a00_"), sy(E0, E0)), (2*g("a01_"), sy(E0, Er)), (g("a11_"), sy(Er, Er)), (g("a22_"), sy(Et, Et)))), (1, add((2*g("b0")/r, sy(E0, tuple(-x for x in Er))), (2*g("b1")/r, sy(Et, Et)), (-2*g("b1")/r, sy(Er, Er)))))
        M = [[a*e[i]*e[j] + b*(e[i]*fr[j] + e[j]*fr[i]) + cc*fr[i]*fr[j] for j in (0, 1)] for i in (0, 1)]; P = (p*e[0] + qq*fr[0], p*e[1] + qq*fr[1]); xi, et = q(), q(); W = (xi*e[0] + et*fr[0], xi*e[1] + et*fr[1]); Y = (v,) + P; bl = lambda A, B, S: sum(A[i]*S[i][j]*B[j] for i in range(3) for j in range(3)); dY = [(P[i], M[i][0], M[i][1]) for i in (0, 1)]
        do = (g("om_")*e[0], g("om_")*e[1]); L = (M[0][0] + M[1][1])**2 - P[0]**2 - P[1]**2 - (1/(r*r) - 1)*bl(Y, Y, T) + (W[0]**2 + W[1]**2)*bl(Y, Y, T) + sum(W[i]*(bl(Y, Y, dT[i]) + 2*bl(Y, dY[i], T)) for i in (0, 1)) + bl(Y, Y, dA) + 2*sum(bl(Y, dY[i], AA[i]) for i in (0, 1)) + 2*om*(M[0][0]*M[1][1] - M[0][1]**2) + do[0]*(P[0]*M[1][1] - P[1]*M[0][1]) - do[1]*(P[0]*M[0][1] - P[1]*M[0][0])
        x = [a, cc, v, p, xi*v, xi*p, et*qq]; y = [b, qq, xi*qq, et*v, et*p]; assert L == sum((E[i][j] or 0)*x[i]*x[j] for i in range(7) for j in range(7)) + sum((O[i][j] or 0)*y[i]*y[j] for i in range(5) for j in range(5))
    say("algebra (i): own matrices = F of END_FORMAT.md section 4, 40 random rational points, exact")
    say("algebra (ii): own matrices = Cartesian definition (sigma, w, div of the null Lagrangian), 40 random rational points, exact")
    # (iii) null vector, as an identity of rational functions
    r, t, w, k, T, re_ = sp.symbols("r t w k T re", positive=True)
    class S:
        def __init__(s): s.m = {}
        def __call__(s, n): s.m.setdefault(n, sp.symbols("%s %s_" % (n, n))); return s.m[n]
    f = S(); H = sp.Rational(1, 2); t1 = w*t - 1; w1 = w*w - w/r + 1 - 1/r**2; s0, s0_, s1, s1_, dd, dd_, e2, m4, m5, h, h_, a00, a00_, b0, a22, a22_ = sp.symbols("s0 s0_ s1 s1_ dd dd_ e2 m4 m5 h h_ a00 a00_ b0 a22 a22_"); gs = t*s0 - s1; gs_ = t1*s0 + t*s0_ - s1_; s2 = 1 + 2*t*s1 - t*t*s0; s2_ = 2*(t1*s1 + t*s1_) - 2*t*t1*s0 - t*t*s0_; s3 = s2 + dd; s3_ = s2_ + dd_
    c = dict(s0=s0, s0_=s0_, s1=s1, s1_=s1_, s2=s2, s2_=s2_, s3=s3, s3_=s3_, e1=s0 + s1_ - t*(s0_/2 + w*s0), e2=e2, e3=t*e2 - s3/r + w*t*m4 - w*m5, m4=m4, m5=m5)
    F = dict(om=h - 1, om_=h_, a00=a00, a00_=a00_, a22=a22, a22_=a22_, b0=b0, a01=t*a00 + w*gs, a01_=t1*a00 + t*a00_ + w1*gs + w*gs_, a11=t*t*a00 + 2*w*t*gs - h/r, a11_=2*t*t1*a00 + t*t*a00_ + 2*(w1*t + w*t1)*gs + 2*w*t*gs_ - h_/r + h/r**2, b1=h*w - 1/r + t*b0 - h_/2)
    global HALF; sv = HALF; HALF = H
    try: E, O = EO(r, c, F)
    finally: HALF = sv
    N_ = [w, -1/r, t, -1, w*t, -w, 0]
    for i in range(7): assert sp.cancel(sp.together(sp.expand(sum((E[i][j] if E[i][j] is not None else 0)*N_[j] for j in range(7))))) == 0
    say("algebra (iii): F^e N = 0 identically for N=(a,c,v,p,xi v,xi p,eta q)=(w,-1/r,t,-1,wt,-w,0), all free functions (symbolic); so F^e>=0 iff the block without v (t>0) or without p is >=0")
# ------------------------------------------------ positive definiteness
def pd(M0, M1, M2, h, extra=None):
    """M(s)=M0+M1 s+M2 s^2, |s|<=h.  bound on the row sums of |C M C^T - I|, rigorous"""
    d = M0.a.shape[-1]; m0 = (M0.a + M0.b)/2; lam, Q = np.linalg.eigh(np.nan_to_num(m0)); ok = lam[:, 0] > 0; C = np.where(ok[:, None, None], (Q/np.sqrt(np.where(lam > 0, lam, 1.))[:, None, :]).transpose(0, 2, 1), 0.); aC = np.abs(C); tot = np.zeros_like(m0)
    for n, (M, f) in enumerate(((M0, np.ones(len(h))), (M1, h), (M2, h*h))):
        m = (M.a + M.b)/2; rad = np.maximum(M.b - m, m - M.a)*(1 + 1e-12) + 1e-300; P = C @ m @ C.transpose(0, 2, 1) - (np.eye(d) if n == 0 else 0); tot += (np.abs(P) + 1e-14*(aC @ np.abs(m) @ aC.transpose(0, 2, 1) + 1) + aC @ rad @ aC.transpose(0, 2, 1))*(f*(1 + 1e-12))[:, None, None]
    b = tot.sum(2).max(1)*(1 + 1e-10); return np.where(ok, b, np.inf), lam[:, 0]
def mat(M, keep=None):
    n = len(M); keep = range(n) if keep is None else keep; return [[M[i][j] for j in keep] for i in keep]
def stackTV(M, n):
    d = len(M); out = []
    for c in range(3):
        a = np.zeros((n, d, d)); b = np.zeros((n, d, d))
        for i in range(d):
            for j in range(d):
                if M[i][j] is not None: a[:, i, j] = M[i][j].c[c].a; b[:, i, j] = M[i][j].c[c].b
        out.append(Iv(a, b))
    return out
# ------------------------------------------------ interval pieces
def fI(x): return Iv(*QI(x).fl())
KI = Iv(*KQ.fl()); KiI = KI.inv(); JI = Iv(*((Q1 - TQ*QI(HALF)).fl()))
def tab(cells): M = [[toR(x).iv().fl() for x in mono(c)] for c in cells]; A = np.array(M); return A[..., 0], A[..., 1]
TAB = {n: tab(f) for X in (CI, CO) for n, f in X.items()}
def pieces(ua, ub):
    uc = (ua + ub)/2; h = nx(np.maximum(ub - uc, uc - ua), np.inf); return uc, h
def getter(ua, ub, gname=None):
    uc, h = pieces(ua, ub)
    def f(name):
        br = {"i": ui, "p": ui, "o": uo, "G": ug}[name[0]]; br = uo if name.startswith("po") or name == "GO" else br; bf = np.array([float(x) for x in br]); c = np.clip(np.searchsorted(bf, uc, side="right") - 1, 0, len(bf) - 2); assert np.all(bf[c] <= ua) and np.all(ub <= bf[c + 1])
        lo, hi = TAB[name]; a = [Iv(lo[c, j], hi[c, j]) for j in range(4)]; Hi = [fI(1/(br[i + 1] - br[i])) for i in range(len(br) - 1)]; Hi = Iv(np.array([float(x.a) for x in Hi])[c], np.array([float(x.b) for x in Hi])[c]); th = (Iv(uc) - Iv(bf[c]))*Hi; TH = (Iv(ua, ub) - Iv(bf[c]))*Hi
        c0 = a[0] + th*(a[1] + th*(a[2] + th*a[3])); d0 = a[1] + th*(Iv(2.)*a[2] + Iv(3.)*th*a[3]); e = lambda x: a[2] + Iv(3.)*x*a[3]; v = TV([c0, d0*Hi, e(TH)*Hi*Hi], h); g = Hi*KiI; return v, TV([d0*g, Iv(2.)*e(th)*Hi*g, Iv(3.)*a[3]*Hi*Hi*g], h)
    r = TV([KI*Iv(uc), Iv(KI.a*np.ones_like(uc), KI.b*np.ones_like(uc)), Iv(np.zeros_like(uc))], h); return f, r, h, uc
def disk(ua, ub):
    """t, w on pieces of (0,1)"""
    uc, h = pieces(ua, ub); rc = KI*Iv(uc); rX = KI*Iv(ua, ub); j0c, j1c = bes_iv(rc); E = sym(nx(h*4., np.inf)); j0X, j1X = j0c + E, j1c + E                       # |J0'|,|J1'|<=1, k<4
    p1 = j0c - j1c*rc.inv(); pX = j0X - j1X*rX.inv(); ddX = Iv(0.) - pX*rX.inv() - (Iv(1.) - rX.inv()*rX.inv())*j1X; K2 = KI*KI*Iv(.5); J1 = TV([j1c, KI*p1, K2*ddX], h); J0 = TV([j0c, Iv(0.) - KI*j1c, Iv(0.) - K2*pX], h); return J0, J1
def region(ua, ub, inside, sect):
    f, r, h, uc = getter(ua, ub)
    if inside: J0, J1 = disk(ua, ub); t = (J0 - TV([JI, Iv(0.), Iv(0.)], h))/J1; w = 1/r - J0/J1; below = bool(ub[0] <= float(ue)); assert np.all(ub <= float(ue)) if below else np.all(ua >= float(ue)); c, E, O = inner(r, t, w, f, below)
    else: c, E, O = outer(r, f)
    return f, r, h, uc, c, (E if sect == "e" else O)
def tile(done, lo, hi):
    """the certified intervals have no gap (exact comparison of doubles)"""
    done = sorted(done); assert done[0][0] == lo and done[-1][1] == hi and all(x[1] == y[0] for x, y in zip(done[:-1], done[1:])), "pieces do not tile"
def run_pieces(lo, hi, inside, brk, n0, grade):
    """adaptive bisection on [lo,hi]; returns statistics"""
    res = {}
    for sect in "eo":
        for blk in "EO":
            ends = sorted(set([lo, hi] + [float(b) for b in brk if lo < b < hi])); grid = []
            for a, b in zip(ends[:-1], ends[1:]): grid += list(np.linspace(a, b, n0 + 1)[:-1])
            grid = np.array(grid + [hi]); todo = [(grid[:-1], grid[1:])]; cnt = 0; worst = 0.; depth = 0; lmin = np.inf; done = []
            while todo:
                ua, ub = todo.pop(); fail_a, fail_b = [], []
                for lowpart in (True, False):
                    for s in range(0, len(ua), 4000):
                        A, B = ua[s:s + 4000], ub[s:s + 4000]
                        if inside: m = (B <= float(ue)) if lowpart else (A >= float(ue)); A, B = A[m], B[m]
                        elif lowpart: continue
                        for part in ((0, 1) if inside and sect == "e" and blk == "E" else (0,)):
                            if inside and sect == "e" and blk == "E": m = (A + B)/2 < .5; m = m if part == 0 else ~m; A1, B1 = A[m], B[m]; keep = [0, 1, 3, 4, 5, 6] if part == 0 else [0, 1, 2, 4, 5, 6]
                            else: A1, B1, keep = A, B, None
                            if not len(A1): continue
                            f, r, h, uc, c, F = region(A1, B1, inside, sect); EE, OO = EO(r, c, F); M = mat(EE if blk == "E" else OO, keep); b, lam = pd(*stackTV(M, len(A1)), h); ok = b < .999; cnt += int(ok.sum()); worst = max(worst, b[ok].max() if ok.any() else 0.); lmin = min(lmin, lam.min()); done += list(zip(A1[ok].tolist(), B1[ok].tolist()))
                            if (~ok).any(): fail_a.append(A1[~ok]); fail_b.append(B1[~ok])
                if fail_a:
                    a, b = np.concatenate(fail_a), np.concatenate(fail_b); m = (a + b)/2; depth += 1
                    if depth > MAXD or len(a) > 400000: say("   FAILED near u =", a[:5], sect, blk); return None
                    todo.append((np.r_[a, m], np.r_[m, b]))
            tile(done, lo, hi); res[sect + blk] = (cnt, depth, worst, lmin)
    return res
# ------------------------------------------------ local forms at the four special points
class Local:
    def __init__(s, where, x1):
        TS.X1 = mpq(x1); s.where = where; s.x1 = mpq(x1); x = TS.poly([0, 1]); s.x = x
        s.u = {"0": x, "k-": 1 - x, "k+": 1 + x, "R-": uR - x}[where]; s.sg = {"0": 1, "k-": -1, "k+": 1, "R-": -1}[where]; s.r = s.u*Rk
        X = QI(0, s.x1); n = TS.L
        if where == "0":                                                           # J0, J1 as power series; the tail of the alternating series is (first omitted term)*[0,1]
            assert KQ.b*s.x1 < 1; fc = [mpz(math.factorial(m)) for m in range(n + 2)]; q = lambda m: R({(2*m, 0): mpq((-1)**m, mpz(4)**m)}); a = [q(i//2)*mpq(1, fc[i//2]**2) if i % 2 == 0 else R0_ for i in range(n)]; m = (n + 1)//2; b = [q((i - 1)//2)*Rk*HALF*mpq(1, fc[(i - 1)//2]*fc[(i + 1)//2]) if i % 2 else R0_ for i in range(n)]; m1 = n//2
            J0 = TS(0, a, (q(m)*mpq(1, fc[m]**2)).iv()*QI(0, 1)*TS.X(2*m - n)); J1 = TS(0, b, (q(m1)*Rk*HALF*mpq(1, fc[m1]*fc[m1 + 1])).iv()*QI(0, 1)*TS.X(2*m1 + 1 - n)); s.t = (J0 - 1 + RT*HALF)/J1; s.w = 1/s.r - J0/J1
        if where == "k-":                                                          # P=J0/j, Q=J1/j, j=-J0(k): P'=kQ, (1-x)Q'=-k(1-x)P+Q, P(0)=-1, Q(0)=0
            def rec(p0, q0, y, one, kk, dv, n):
                p, q = [p0], [q0]
                for i in range(n):
                    nq = q[i]*one(i + 1) - kk*y*p[i] + (kk*p[i - 1] if i else q0*one(0)); p.append(kk*q[i]*one(mpq(1, i + 1))); q.append(dv(nq*one(mpq(1, i + 1))))
                return p, q
            p, q = rec(toR(-1), toR(0), toR(1), toR, Rk, lambda z: z, n); Y = QI(1 - s.x1, 1); j = TQ*QI(HALF) - Q1; assert j.a > 0; ji = j.inv(); dl = KQ*QI(s.x1)       # U in [0,dl^2/2], J1 in [0,dl] on [k-dl,k]
            P0 = QI(-1) + QI(0, (dl*dl*QI(HALF)*ji).b); QQ = QI(0, (dl*ji).b); pX, qX = rec(P0, QQ, Y, lambda z: QI(z), KQ, lambda z: z*Y.inv(), n); J0 = TS(0, p[:n], pX[n]); J1 = TS(0, q[:n], qX[n]); s.t = (J0 + 1)/J1; s.w = 1/s.r - J0/J1
    def f(s, name):
        X = CI if name in CI else CO; cells = X[name]; br = ug if name == "GI" else (ui if name in CI else uo); first = s.where in ("0", "k+"); c = cells[0] if first else cells[-1]; h = br[1] - br[0] if first else br[-1] - br[-2]; assert s.x1 <= h; a = mono(c if first else c[::-1]); a = [a[j]*mpq(1, h**j) for j in range(4)]; ki = Rk.inv()*s.sg; return TS.poly(a), TS.poly([a[1]*ki, a[2]*2*ki, a[3]*3*ki])
    def fields(s): return inner(s.r, s.t, s.w, s.f, s.where == "0") if s.where in ("0", "k-") else outer(s.r, s.f)
    def matrices(s, c, F):
        E, O = EO(s.r, c, F)
        z = lambda M, i, j: M[i][j] if M[i][j] is not None else TS.of(0)
        if s.where == "0":
            pE, pO = [0, 0, 0, 0, 1, 1, 1], [0, 0, 1, 1, 1]; return [[z(E, i, j).shift(-pE[i] - pE[j]) for j in range(7)] for i in range(7)], [[z(O, i, j).shift(-pO[i] - pO[j]) for j in range(5)] for i in range(5)]
        # r=k: a=a'/x, xi p=-a'/x+*, c=c'/x, eta q=-c'/x+*;  b=b'/x, xi q=-b'/x+*, eta p=-b'/x+*
        def cong(M, comb, n):
            rows = [comb.get(i, [(i, 1)]) for i in range(n)]; out = [[None]*n for _ in range(n)]
            for i in range(n):
                for j in range(i, n):
                    t = TS.of(0)
                    for a, u in rows[i]:
                        for b, v in rows[j]: t = t + z(M, a, b)*(u*v)
                    out[i][j] = out[j][i] = t.shift(-(i in comb) - (j in comb))
            return out
        return cong(E, {0: [(0, 1), (5, -1)], 1: [(1, 1), (6, -1)]}, 7), cong(O, {0: [(0, 1), (2, -1), (4, -1)]}, 5)
    def table(s, M):
        """entries as polynomials: exact zero of all negative powers is checked"""
        d = len(M); n = min(M[i][j].v + len(M[i][j].c) for i in range(d) for j in range(d)); assert n >= 3, n; lo = np.zeros((n + 1, d, d)); hi = np.zeros((n + 1, d, d))
        for i in range(d):
            for j in range(d):
                e = M[i][j]; assert all(e.get(p).zero() for p in range(e.v, 0)), ("singular entry", s.where, i, j)
                for p in range(n): lo[p, i, j], hi[p, i, j] = e.get(p).iv().fl()
                lo[n, i, j], hi[n, i, j] = e.tail(n).fl()
        return Iv(lo, hi)
    def check(s, M, keep=None, npc=64):
        M = mat(M, keep); T = s.table(M); n = T.a.shape[0] - 1; g = np.linspace(0, 1, npc + 1)*float(s.x1); assert g[-1] >= s.x1; todo = [(g[:-1], g[1:])]; cnt = 0; worst = 0; lmin = np.inf; depth = 0; done = []
        while todo:
            a, b = todo.pop(); xc = (a + b)/2; h = nx(np.maximum(b - xc, xc - a), np.inf); e = lambda v: Iv(v.a[:, None, None], v.b[:, None, None]); X = e(Iv(xc)); XX = e(Iv(a, b)); Z = Iv(np.zeros((len(a),) + T.a.shape[1:])); M0, M1, M2 = Z, Z, Z
            for p in range(n - 1, -1, -1): M0 = M0*X + T[p]
            for p in range(n - 1, 0, -1): M1 = M1*X + T[p]*Iv(float(p))
            for p in range(n - 1, 1, -1): M2 = M2*XX + T[p]*Iv(p*(p - 1)/2.)
            B = Iv(1.)
            for _ in range(n): B = B*e(Iv(np.zeros_like(b), b))
            M0 = M0 + T[n]*B; bd, lam = pd(M0, M1, M2, h); ok = bd < .999; cnt += int(ok.sum()); worst = max(worst, bd[ok].max() if ok.any() else 0); lmin = min(lmin, lam.min()); done += list(zip(a[ok].tolist(), b[ok].tolist()))
            if (~ok).any():
                depth += 1
                if depth > 12: say("   FAILED", s.where, a[~ok][:4], bd[~ok][:4], lam[~ok][:4]); return None
                a, b = a[~ok], b[~ok]; m = (a + b)/2; todo.append((np.r_[a, m], np.r_[m, b]))
        tile(done, 0., g[-1]); return cnt, depth, worst, lmin
# ------------------------------------------------ the walls
def bern_nonpos(c, u0, u1, name, depth=0):
    """(C5): f1<=0 and ue^2 f1+(u^2-ue^2) f2<=0 on [u0,u1], c=(f1,f2) Bernstein coefficients in the ring"""
    f1, f2 = c; b = [u0*u0 - ue*ue, u0*u1 - ue*ue, u1*u1 - ue*ue]; g = []
    for m in range(6):
        t = R0_
        for i in range(3):
            j = m - i
            if 0 <= j <= 3: t = t + f2[j]*mpq(math.comb(2, i)*math.comb(3, j), math.comb(5, m))*b[i]
        g.append(t)
    e = [f1]                                                                       # degree 3 -> 5
    for d in (4, 5): q = e[-1]; e.append([q[0]] + [q[i - 1]*mpq(i, d) + q[i]*mpq(d - i, d) for i in range(1, d)] + [q[-1]])
    g = [g[m] + e[-1][m]*(ue*ue) for m in range(6)]; bad = [x for x in list(f1) + g if not x.zero() and x.iv().b > 0]
    if not bad: return 1, max([x.iv().fl()[1] for x in list(f1) + g if not x.zero()], default=0.)
    if depth > 14: raise AssertionError(("C5 fails", name, float(u0), float(u1), [float(x.iv().b) for x in bad]))
    def split(q): l1 = [(q[i] + q[i + 1])*HALF for i in range(3)]; l2 = [(l1[i] + l1[i + 1])*HALF for i in range(2)]; m = (l2[0] + l2[1])*HALF; return [q[0], l1[0], l2[0], m], [m, l2[1], l1[2], q[3]]
    A, B = split(f1), split(f2); um = (u0 + u1)/2; r1 = bern_nonpos((A[0], B[0]), u0, um, name, depth + 1); r2 = bern_nonpos((A[1], B[1]), um, u1, name, depth + 1); return r1[0] + r2[0], max(r1[1], r2[1])
def wall_odd():
    n = 0; mx = -1.
    for i in range(IE, len(ui) - 1): f1 = CI["pi_a11"][i]; f2 = [x + 2*y for x, y in zip(CI["pi_a22"][i], CI["pi_b1"][i])]; q = bern_nonpos((f1, f2), ui[i], ui[i + 1], "in%d" % i); n += q[0]; mx = max(mx, q[1])
    for i in range(len(uo) - 1): f1 = CO["po_a11"][i]; f2 = [x + 2*y for x, y in zip(CO["po_a22"][i], CO["po_b1"][i])]; q = bern_nonpos((f1, f2), uo[i], uo[i + 1], "out%d" % i); n += q[0]; mx = max(mx, q[1])
    return n, mx
def wall_even_terms(u, r, E, G, G_): p0 = -E["a22"]; p1 = E["a22"] - E["a11"] + 2*E["b1"]; m = E["b0"] - E["a01"] + G; q0 = G/r - E["a00"]; q1 = G_ - 2*G/r; return p0, p1, m, q0, q1, 1 - ue*ue/(u*u)
def quad(p0, p1, m, q0, q1, Y, ny):
    """Bernstein coefficients in y=s^2 of the determinant on ny parts of [0,Y], and the two diagonal entries at the nodes"""
    out = []; D0 = p0*q0; D1 = p0*q1 + p1*q0 - m*m; D2 = p1*q1
    for i in range(ny + 1): y = Y*mpq(i, ny); out += [D0 + y*(D1 + y*D2), p0 + p1*y, q0 + q1*y]
    for i in range(ny): y = Y*mpq(i, ny); out.append(D0 + y*(D1 + y*D2) + Y*mpq(1, 2*ny)*(D1 + 2*y*D2))
    return out
def wall_even(lo, hi, inside, brk, n0=40):
    ends = sorted(set([lo, hi] + [float(b) for b in brk if lo < b < hi])); g = np.concatenate([np.linspace(a, b, n0 + 1)[:-1] for a, b in zip(ends[:-1], ends[1:])] + [[hi]]); todo = [(g[:-1], g[1:], 1)]; cnt = 0; mn = np.inf; depth = 0; done = []
    while todo:
        ua, ub, ny = todo.pop(); f, r, h, uc, c, E = region(ua, ub, inside, "e"); G, G_ = f("GI" if inside else "GO"); u = TV([Iv(uc), Iv(np.ones_like(uc)), Iv(np.zeros_like(uc))], h); low = np.min([q.rng().a*np.ones_like(uc) for q in quad(*wall_even_terms(u, r, E, G, G_), ny)], 0); ok = low > 0; cnt += int(ok.sum()); done += list(zip(ua[ok].tolist(), ub[ok].tolist())); mn = min(mn, low[ok].min() if ok.any() else np.inf)
        if (~ok).any():
            depth += 1
            if depth > 16: say("   (C6) FAILED near u =", ua[~ok][:5], low[~ok][:5]); return None
            a, b = ua[~ok], ub[~ok]; m = (a + b)/2; todo.append((np.r_[a, m], np.r_[m, b], min(2*ny, 16)))
    tile(done, lo, hi); return cnt, depth, mn
def wall_even_local(L, scale, npc=64):
    """local forms: k-, k+ (scale 0) and R0 (all five functions divided by x)"""
    c, E, O = L.fields(); G, G_ = L.f("GI" if L.where == "k-" else "GO"); p0, p1, m, q0, q1, Y = wall_even_terms(L.u, L.r, E, G, G_); p0, p1, m, q0, q1 = [z.shift(-scale) for z in (p0, p1, m, q0, q1)]
    for z in (p0, p1, m, q0, q1): z.lim()
    Y = TS.of(1) - ue*ue*(1/(L.u*L.u)); qs = quad(p0, p1, m, q0, q1, Y, 8); mn = np.inf; g = [L.x1*i/npc for i in range(npc + 1)]
    for z in qs:
        for a, b in zip(g[:-1], g[1:]):
            X = QI(a, b); v = Q0; B = Q1
            for p in range(0, z.v + len(z.c)): v = v + z.get(p).iv()*B; B = B*X
            v = v + z.tail(z.v + len(z.c))*B
            if v.a <= 0: say("   (C6) local FAILED", L.where, float(a), float(v.a)); return None
            mn = min(mn, float(v.a))
    return len(qs)*npc, 0, mn
# ------------------------------------------------ control values, exact statements of (C1)
def controls():
    ref = {(.5, "e"): (.0390332731, .0452537222, .0313552471, -.0928631010, .1970533241, .7269032256, .1947539493, -.1368650050, .6814497566, .1516573931), (.5, "o"): (None, None, None, -.7455530098, -3.3044913217, .8974368500, .1435102560, .6280365091, -.2831888460, .0587705076), (2.9, "e"): (.9859843015, .7855198464, .7880133021, -.7998517879, .0916210031, .4769608302, .3637007810, -.0476684253, .4656072561, .1512385250), (2.9, "o"): (None, None, None, -.8233560729, .2289636066, .4662590817, -.0137432572, .2755857385, .4849288601, -.1715248429),
           (3.5, "e"): (1.2884406345, .9650324119, .9650324119, -.9405205393, -.0778599135, .6351441675, .1943870019, -.1550674776, .5762371284, .0869096147), (3.5, "o"): (None, None, None, -.9347930427, .2708617959, .5403373799, -.0231523026, .1250864466, .6222198572, -.0503101270), (4.5, "e"): (1.7829442772, .9336611851, .9336611851, -.9535768737, -.3570308730, .7670563513, -.1879312975, -.0241640594, .5625235799, .0279248462), (4.5, "o"): (None, None, None, -.9594182193, .5512403603, .6046920070, -.0992831010, -.1243126703, .6079273946, .0383337187)}
    oo = {.5: (-.0158855984, .0458505451), 2.9: (-.4464830384, .0602395292), 3.5: (-.5857578147, .0496733576), 4.5: (-.5945147900, -.1264931375)}; worst = 0.
    for (rr, s), v in ref.items():
        u = np.array([rr/float(KQ.a)]); f, r, h, uc, c, F = region(u, u, rr < 3.8, s); got = [c["s0"], c["s2"], c["s3"], F["om"], F["a00"], F["a01"], F["a11"], F["a22"], F["b0"], F["b1"]]
        for x, y in zip(got, v): worst = max(worst, abs(float(x.c[0].a[0]) - y)) if y is not None else worst
        if s == "e": o1 = (c["s1_"]*HALF - c["e1"]).c[0].a[0]; o3 = ((c["s2"] - c["s3"])/r*HALF - c["e3"]).c[0].a[0]; worst = max(worst, abs(o1 - oo[rr][0]), abs(o3 - oo[rr][1]))
    for rr, a, b in ((3.2, .2481560480, .0364270355), (4.5, .3787660955, -.3426844442)): u = np.array([rr/float(KQ.a)]); g, g_ = getter(u, u)[0]("GI" if rr < 3.8 else "GO"); worst = max(worst, abs(g.c[0].a[0] - a), abs(g_.c[0].a[0] - b))
    return worst
def main():
    t0 = time.time(); allok = True
    say("BLIND CHECK of the END certificate, direct worker (Claude Opus 5.6),", time.strftime("%Y-%m-%d %H:%M")); say("file", os.path.basename(FILE), "sha256", SHA); say("checker sha256", hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest())
    say("READ BEFORE: verifier/END_FORMAT.md; ENDPIECE.md section 1 only (C1-C6); alternative/NOTES.md sections 0-3 (save 00:12), alternative/code/rad1d.py and rad_solve.py (single sector, pin at M, before the split); TEAM_BRIEF.md.")
    say("NOT READ: verifier/endcheck.py, endexport.py, end_log.jsonl, gwall*.py, ENDPIECE.md sections 2-; alternative/code/rad_even*.py, rad_swap.py, swap_check.py, rad_check.py, semi2d.py, polar2d*.py, full2d.py."); say("k in [%s, ...], width %.1e; T=2(1-J0(k)) = %.15f, width %.1e; k is the first positive zero of J1 (J2>0 on (0,4], exact series)" % (float(KQ.a), float(KQ.b - KQ.a), float(TQ.a), float(TQ.b - TQ.a)))
    test_algebra(); mxc = max(max(abs(float(c.iv().a - o.a)) for cc, oo in zip(f, ORIG[n]) for c, o in zip(cc, oo)) for X in (CI, CO) for n, f in X.items()); say("largest change of a stored coefficient by the exact corrections: %.1e;" % mxc, " ".join("%s=%.14f" % (n, float(v.iv().a)) for n, v in VALS.items())); w = controls(); say("control values of END_FORMAT.md section 7: largest difference %.1e" % w); allok &= w < 2e-10
    # (C1) exact limits at 0 and k
    L0 = Local("0", mpq(1, 32)); c0, E0, O0 = L0.fields(); st = lambda z: z.strip().v
    assert min(st(c0[n]) for n in ("s0", "s2", "s3")) == 2 and st(c0["s1"]) >= 3 and all(st(c0[n + "_"]) >= 1 for n in ("s0", "s1", "s2", "s3")); assert all(st(E0[n]) >= 1 for n in ("a00", "a11", "a22", "b1")) and (E0["a01"].lim() - E0["b0"].lim()).zero(); assert (O0["a00"].shift(1).lim() - CC/Rk).zero() and all(st(O0[n]) >= 1 for n in ("a11", "a22", "b1")) and (O0["a01"].lim() - O0["b0"].lim() + CC).zero()
    say("(C1) r->0, exact: s0,s2,s3 = O(r^2), s1 = O(r^3), s_j' = O(r); set e: a00,a11,a22,b1 = O(r), a01(0)=b0(0); set o: a00-C/r, a11, a22, b1 = O(r), C+a01(0)-b0(0)=0")
    Lm = Local("k-", mpq(1, 128)); cm, Em, Om = Lm.fields(); Lp = Local("k+", mpq(1, 128)); cp_, Ep, Op = Lp.fields()
    for a, b, ns in ((cm, cp_, ("s0", "s1", "s2", "s3")), (Em, Ep, ("a00", "a01", "a11", "a22", "om")), (Om, Op, ("a00", "a01", "a11", "a22", "om"))): assert all((a[n].lim() - b[n].lim()).zero() for n in ns)
    assert (CI["GI"][-1][3] - CO["GO"][0][0]).zero(); say("(C1) r=k, exact: s0..s3 and a00,a01,a11,a22,omega of both sets and G are continuous; elsewhere continuity holds by the coefficients (break points) and e^2 is C^1 at r_e"); say("(C3) s1=0, s2=s3 for r>=r_e: by the format, r_e=%.10f, k-r_e=%.17g" % (float((KQ*QI(ue)).a), float((KQ*QI(1 - ue)).a)))
    def rep(tag, q):
        nonlocal allok
        if q is None: allok = False; say(tag, "FAILED")
        else: say(tag, "pieces %d, bisections %d, largest row sum %.4f, smallest eigenvalue (information) %.2e" % q)
    # (C4)
    for L, F_, nm, xt in ((L0, (c0, E0, O0), "0<r<=k/32", 0), (Lm, (cm, Em, Om), "k(1-1/128)<=r<k", 1), (Lp, (cp_, Ep, Op), "k<r<=k(1+1/128)", 2)):
        TS.X1 = L.x1
        for s, F in (("e", F_[1]), ("o", F_[2])): E, O = L.matrices(F_[0], F); keep = None if s == "o" or xt == 2 else ([0, 1, 3, 4, 5, 6] if xt == 0 else [0, 1, 2, 4, 5, 6]); rep("(C4) F^%s %s, 7-block%s:" % (s, nm, "" if keep is None else " without " + ("v" if xt == 0 else "p")), L.check(E, keep)); rep("(C4) F^%s %s, 5-block:" % (s, nm), L.check(O))
    for lo, hi, ins, br, nm in ((1/32, 1 - 1/128, True, ui, "k/32<=r<=k(1-1/128)"), (1 + 1/128, float(uR), False, uo, "k(1+1/128)<=r<=R0")):
        q = run_pieces(lo, hi, ins, br, 24, None)
        for key in ("eE", "eO", "oE", "oO"): rep("(C4) F^%s %s, %s:" % (key[0], nm, "7-block" + (" without v or p" if ins and key == "eE" else "") if key[1] == "E" else "5-block"), None if q is None else q[key])
    # r>=R0: constants, affine in V=1/r^2 in [0,1/R0^2]
    V = upq(1/(KQ.a*uR)**2); Vf = float(V); Vf = Vf if mpq(Vf) >= V else math.nextafter(Vf, 1); h = np.array([Vf/2]); z = TV([Iv(np.zeros(1)), Iv(np.zeros(1)), Iv(np.zeros(1))], h); cst = lambda x: z + toR(x); V1 = TV([Iv(h.copy()), Iv(np.ones(1)), Iv(np.zeros(1))], h) - 1; end = lambda n: cst(CO[n][-1][3])
    class RR:                                                                       # 1/r multiplies only zero functions here; checked below
        pass
    for s, p, w_, c1 in (("e", "o_", SC["ome"], SC["c1e"]), ("o", "po_", SC["omo"], SC["c1o"])):
        for n, v in (("a00", 0), ("a11", 0), ("a22", 0), ("b1", 0), ("a01", c1*HALF), ("b0", c1*HALF), ("om", w_)): assert (CO[p + n][-1][3] - toR(v)).zero()
        assert (CO["o_s0"][-1][3] - SC["tau"]).zero() and (CO["o_s2"][-1][3] - SC["Kinf"]).zero(); c = dict(s0=cst(SC["tau"]), s1=z, s2=cst(SC["Kinf"]), s3=cst(SC["Kinf"]), s0_=z, s1_=z, s2_=z, s3_=z, e1=-end("o_o1"), e2=-end("o_o2"), e3=-end("o_o3"), m4=end("o_n2"), m5=end("o_n3")); F = dict(a00=z, a01=cst(c1*HALF), a11=z, a22=z, om=cst(w_), b0=cst(c1*HALF), b1=z, a00_=z, a01_=z, a11_=z, a22_=z, om_=z); one = z + 1
        E, O = EO(one, c, F, V1)                                                    # r=1 in the 1/r terms: they are (a01-b0)/r, (a11-2b1)/r, ... = 0
        for nm, M in (("7-block", E), ("5-block", O)): b, lam = pd(*stackTV(M, 1), h); rep("(C4) F^%s r>=R0, %s:" % (s, nm), (1, 0, b[0], lam[0]) if b[0] < .999 else None)
    say("(C2) s0>0, s0 s2>s1^2, s3>0 for r>0, and for the limits of s_j/r^2: principal block (xi v, xi p, eta q) of the 7-block of F^o, which is positive definite for all r>0 and, after division by r^2, up to r=0")
    n, mx = wall_odd(); say("(C5) exact Bernstein signs: %d cells, largest nonzero coefficient %.2e" % (n, mx)); allok &= mx < 0
    for tag, q in (("r_e<=r<=k(1-1/128)", wall_even(float(ue), 1 - 1/128, True, list(ui) + list(ug))), ("k(1-1/128)<=r<k", (setattr(TS, "X1", Lm.x1), wall_even_local(Lm, 0))[1]), ("k<r<=k(1+1/128)", (setattr(TS, "X1", Lp.x1), wall_even_local(Lp, 0))[1]), ("k(1+1/128)<=r<=R0-k/32", wall_even(1 + 1/128, float(uR) - 1/32, False, uo)), ("R0-k/32<=r<R0, divided by R0-r", wall_even_local(Local("R-", mpq(float(uR)) - mpq(float(uR) - 1/32)), 1))):
        if q is None: allok = False; say("(C6)", tag, "FAILED")
        else: say("(C6)", tag, ": tests %d, bisections %d, smallest lower bound of the determinant coefficients and diagonals %.2e" % q)
    say("(C5),(C6) for r>=R0: all entries are 0. No condition contains d: the walls are covered for every d>=r_e."); say("ZERO SLACK: F^e has the null vector N for r<k, so int |grad psi|^2+(V-1)psi^2 <= B-G <= 0 may hold with equality. psi is not 0: psi^2=y^T T y, T>0 for r>0 by (C2), and y=(v,grad v)=0 a.e. only for v=0.")
    say("coverage: the certified pieces tile [0,X1] at each special point and every regular interval exactly (asserted)"); say("RESULT:", "ALL CONDITIONS (C1)-(C6) CERTIFIED" if allok else "NOT CERTIFIED", " time %.0f s" % (time.time() - t0)); return allok
if __name__ == "__main__": main()
