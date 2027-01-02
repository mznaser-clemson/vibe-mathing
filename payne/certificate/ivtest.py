"""Verifier.  Tests of ivcheck.py.
identity       exact rational: 12x12 matrix pointF against the scalar statement (PW) with polynomial v, S, A1, A2, omega, differentiated exactly (inside and outside formula, reflection z2 -> -z2)
nets FILE n    control matrices of the fast checker against exact rational evaluation at n random points: the difference must stay below the claimed rounding radius
fail FILE      runs that must NOT be certified
scan FILE n    floating point slack at n random (z,d), to compare with other evaluators"""
import os, sys, time, json, random
sys.dont_write_bytecode = True
from ivcheck import *

class P2(dict):
    """polynomial in (z1,z2), rational coefficients"""
    def __add__(a, b): r = P2(a); [r.__setitem__(k, r.get(k, 0)+v) for k, v in b.items()]; return r
    def __mul__(a, b):
        if not isinstance(b, P2): return P2({k: v*b for k, v in a.items()})
        r = P2()
        for (i, j), v in a.items():
            for (k, l), w in b.items(): r[(i+k, j+l)] = r.get((i+k, j+l), 0)+v*w
        return r
    def __sub__(a, b): return a+b*Fr(-1)
    def d(a, e): return P2({(i-(e == 0), j-(e == 1)): v*((i, j)[e]) for (i, j), v in a.items() if (i, j)[e] > 0})
    def __call__(a, x, y): return sum((v*x**i*y**j for (i, j), v in a.items()), Fr(0))

def rnd(R, n=9): return Fr(R.randint(-n, n), R.randint(1, 5))
def rpol(R, deg): return P2({(i, j): rnd(R) for i in range(deg+1) for j in range(deg+1-i)})

def identity(n=30, seed=1):
    R = random.Random(seed); bad = 0; badr = 0
    for t in range(n):
        inside = t % 2 == 0; v = rpol(R, 5); fld = [rpol(R, 3) for _ in range(19)]; K = Fr(73, 4); PH = [Fr(1), Fr(-1)] if t % 4 < 2 else [Fr(1), Fr(R.randint(-3, 3), 4), Fr(1, 7)]
        p = [v.d(0), v.d(1)]; m11, m12, m22 = p[0].d(0), p[0].d(1), p[1].d(1); y = [v, p[0], p[1]]; ix = {tuple(q): i for i, q in enumerate(PAIR.tolist())}; M = lambda o, i, j: fld[o+ix[(min(i, j), max(i, j))]]
        g = [Fr(0)]*(len(PH)+2)                                                                                                  # g(R)=1-(1-R)^2 P(R)
        for j, c in enumerate(PH):
            for a, x in enumerate((1, -2, 1)): g[j+a] -= c*x
        g[0] += 1; r2 = P2({(2, 0): Fr(1), (0, 2): Fr(1)}); pw = P2({(0, 0): Fr(1)}); h2 = P2()
        for c in g: h2 = h2+pw*c; pw = pw*r2*(1/K)
        if not inside: h2 = P2({(0, 0): Fr(1)})
        quad = lambda o: sum((M(o, i, j)*y[i]*y[j] for i in range(3) for j in range(3)), P2()); shat = quad(0); sig = h2*shat; al1, al2, om = quad(6), quad(12), fld[18]
        Div = al1.d(0)+al2.d(1) + (om*(p[0]*m22-p[1]*m12)).d(0) - (om*(p[0]*m12-p[1]*m11)).d(1)                                  # the divergence itself, third derivatives of v included
        z1, z2, w1, w2, B0 = rnd(R), rnd(R), rnd(R), rnd(R), Fr(R.randint(1, 5), 2)
        if z1 == 0 and z2 == 0: z1 = Fr(1)
        u = z1*z1+z2*z2; V = 1/u; W = (B0/u*(z1*w1-z2*w2), B0/u*(z2*w1+z1*w2)) if inside else (w1, w2)                             # w'=(B0/r)(e w1+e' w2)
        ev = lambda q: q(z1, z2); s = ev(sig); lhs = (ev(m11)+ev(m22))**2-ev(p[0])**2-ev(p[1])**2-(V-1)*s+s*(W[0]**2+W[1]**2)+W[0]*ev(sig.d(0))+W[1]*ev(sig.d(1))+ev(Div)
        Y = [ev(q) for q in y]; q = [ev(m11), ev(m12), ev(m22)]+Y+[w1*x for x in Y]+[w2*x for x in Y]; Qc = [g[j+1]/K**(j+1) for j in range(len(g)-1)]
        val, dv1, dv2 = [[ev(f) for f in L] for L in (fld, [f.d(0) for f in fld], [f.d(1) for f in fld])]; F = pointF(z1, z2, val, dv1, dv2, inside, V, Qc, B0); rhs = sum(q[i]*F[i][j]*q[j] for i in range(12) for j in range(12)); bad += lhs != rhs or any(F[i][j] != F[j][i] for i in range(12) for j in range(12))
        sg = [1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1] if inside else [1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1]                    # reflection: m12,p2 -> -, w2 -> -, so a=w1 y -> (+,+,-), b=w2 y -> (-,-,+)
        F2 = pointF(z1, -z2, [PAR[f]*val[f] for f in range(19)], [PAR[f]*dv1[f] for f in range(19)], [-PAR[f]*dv2[f] for f in range(19)], inside, V, Qc, B0); badr += any(F2[i][j] != sg[i]*sg[j]*F[i][j] for i in range(12) for j in range(12))
        mu = [rnd(R) for _ in range(9)]; bad += sum(m/2*2*(q[a]*q[b]-q[c]*q[d]) for m, (a, b, c, d) in zip(mu, KI.tolist())) != 0
    print("identity: %d random exact instances, %d failures, reflection %d failures" % (n, bad, badr)); return bad == 0 and badr == 0

def nets(fn, n=200, seed=1):
    c = Cert(fn); R = random.Random(seed); st = c.starts(); worst = 0.; big = 0.; bad = 0; cnt = [0, 0]; t = time.time(); deg = {}
    for q in range(n):
        s = st[R.randrange(len(st))]; a1, b1, a2, b2 = s[:4]; i1, i2 = int(s[4]), int(s[5])
        for _ in range(R.randrange(8)):
            if R.random() < .5: m = .5*(a1+b1); a1, b1 = (a1, m) if R.random() < .5 else (m, b1)
            else: m = .5*(a2+b2); a2, b2 = (a2, m) if R.random() < .5 else (m, b2)
        inside = R.random() < .6; e = R.randrange(2); strip = b1 <= -c.dm; d = c.dp if e else c.dm; p0, p1, mp = (0., 0., 0.) if strip and e == 0 else (a1+d, b1+d, max(abs(a1), abs(b1))+abs(d)); lo = c.KA2; hi = max(c.KA2, max(a1*a1, b1*b1)+max(a2*a2, b2*b2))*1.01
        loc = local(c.C[:, i1-3:i1+1, i2-3:i2+1], blossom(c.k1, i1, a1, b1), blossom(c.k2, i2, a2, b2)); F, n1, n2 = assemble(inside, a1, b1, a2, b2, p0, p1, mp, loc, c.Q, c.B0, lo, hi)
        x, y = Fr(R.randint(1, 96), 97), Fr(R.randint(1, 96), 97); z1, z2 = Fr(a1)*(1-x)+Fr(b1)*x, Fr(a2)*(1-y)+Fr(b2)*y; V, V1, V2 = c.exact_fields(z1, z2, -z1 if strip and e == 0 else Fr(d)); ch = (Fr(lo)+Fr(hi)-z1*z1-z2*z2)/(Fr(lo)*Fr(hi))
        G = pointF(z1, z2, V, V1, V2, inside, ch, c.Qx, Fr(c.B0)); B = [comb(n1, i)*x**i*(1-x)**(n1-i)*comb(n2, j)*y**j*(1-y)**(n2-j) for i in range(n1+1) for j in range(n2+1)]; deg[(n1, n2)] = deg.get((n1, n2), 0)+1
        for p in range(12):
            for r in range(p+1):
                D = abs(sum(b*Fr(float(F[0, k, p, r])) for k, b in enumerate(B)) - G[p][r]); m = sum(b*Fr(float(F[1, k, p, r])) for k, b in enumerate(B)); bad += D > Fr(GAMMA)*m; big = max(big, float(m))
                if m > 0: worst = max(worst, float(D/m)/U)
    print("nets %s: %d boxes %s, %d entries outside the rounding radius; largest error = %.1f u x majorant (allowed %d), largest majorant %.3g, %.0fs" % (c.name, n, deg, bad, worst, NOPS, big, time.time()-t)); return bad == 0

def fail(fn):
    c = Cert(fn); f0 = np.load(fn); res = []
    def go(name, **ch): r = certify(fn, quiet=True, **ch); res.append((name, r["CERTIFIED"], r["exact"], r["wall"][0], r.get("pd"))); print("%-62s CERTIFIED=%s exact=%s wall=%s pd=%s" % (name, r["CERTIFIED"], r["exact"], r["wall"][0], r.get("pd")))
    go("unchanged"); C = c.C.copy(); a, b = 5, 11; sym = lambda f, i, j, x: (C.__setitem__((f, i, j), C[f, i, j]+x), C.__setitem__((f, i, C.shape[2]-1-j), PAR[f]*C[f, i, j]) if C.shape[2]-1-j != j else None)
    for f, x in ((0, .5), (3, -.4), (5, .4), (7, .4), (18, .5), (14, .4)): C = c.C.copy(); sym(f, a, b, x); go("one coefficient of %s%d%d changed by %+.2f" % (*FN[f], x), C=C)
    for f in (0, 3, 6, 7, 18): C = c.C.copy(); C[f] = -C[f]; C[f, -1] = c.const[f]; C[f, :, -1] = c.const[f]; C[f, :, 0] = c.const[f]; go("sign of the field %s%d%d reversed" % FN[f], C=C)
    go("slab too wide on the left: dm=%.3f" % max(0., c.dm-.6), dm=max(0., c.dm-.6)); C = c.C.copy(); C[1, 4, 3] += 2**-20; go("parity broken by 2^-20", C=C); C = c.C.copy(); C[0, -1, 9] += 2**-20; go("jump at the edge of the box 2^-20", C=C)
    C = c.C.copy(); C[9, 0, 9:] -= c.C[9, 0, 9]*1.02; C[9, 0, :9] = C[9, 0, :9:-1][:9]; go("(A1)_11 slightly negative on the wall", C=C); rho = c.rho.copy(); rho[2] += .8; go("rho changed", rho=rho); go("rho=0", rho=0*c.rho)
    go("other h: P(0)=1.1", PH=np.array([1.1, -1.])); go("KA2=25 > X1^2", KA2=25.); go("far constants changed", far=c.far*np.array([1, 1, 1, .9, 1]))
    return res

def scan(fn, n=20000, seed=3):
    c = Cert(fn); R = np.random.default_rng(seed); lo = []
    for _ in range(n):
        d = R.uniform(c.dm, c.dp);
        if R.random() < .4: rr = 10**R.uniform(-3, .3); th = R.uniform(0, np.pi/2); z1, z2 = -d+rr*np.cos(th), rr*np.sin(th)
        else: z1, z2 = R.uniform(-d, c.b1[-1]), R.uniform(0, c.b2[-1])
        lo.append((ptslack(c, z1, z2, d), z1+d, z2, d))
    lo.sort(); print("scan %s: smallest slack at %d points: %s" % (c.name, n, [tuple(round(float(x), 5) for x in q) for q in lo[:3]])); return lo[0][0]
def ptslack(c, z1, z2, d):
    """slack of the exact point matrix (floating point): degenerate use of the point formula"""
    i1, i2 = c.cell(c.k1, z1), c.cell(c.k2, z2); from scipy.interpolate import BSpline
    def row(k, x):
        t = k; e = np.eye(4); i = c.cell(k, x); kk = t[i-3:i+5]; B = BSpline(kk, e, 3, extrapolate=True); return i, B(x), B.derivative()(x)
    i, v1, w1 = row(c.k1, z1); j, v2, w2 = row(c.k2, z2); C4 = c.C[:, i-3:i+1, j-3:j+1]; V, V1, V2 = [np.einsum("a,fab,b->f", a, C4, b) for a, b in ((v1, v2), (w1, v2), (v1, w2))]; ph = z1+d
    for f in (1, 4): V[f], V1[f], V2[f] = ph*V[f], V[f]+ph*V1[f], ph*V2[f]
    u = z1*z1+z2*z2; F = pointF(z1, z2, V, V1, V2, u <= c.KA2, 1/u, c.Q, c.B0, 0.); return search(np.array(F, float), np.zeros(9), .02)

if __name__ == "__main__":
    m, a = sys.argv[1], sys.argv[2:]
    if m == "identity": identity(int(a[0]) if a else 30)
    if m == "nets": nets(a[0], int(a[1]) if len(a) > 1 else 200)
    if m == "fail": fail(a[0])
    if m == "scan": scan(a[0], int(a[1]) if len(a) > 1 else 20000)
