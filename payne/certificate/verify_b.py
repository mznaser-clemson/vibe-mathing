"""Independent checker for Part B (Theorem M, 12 slab files) of the written proof.

  python verify_b.py derive            symbolic derivation of the 12x12 form from inequality (2)
  python verify_b.py slab K            full proof run for file K (0..11)
  python verify_b.py chain             slabs join, hashes
  python verify_b.py cross K           sampled cross-check of the matrices against finite differences of (2)
  python verify_b.py sample K          sampled slack and wall minima (information, no proof)
  python verify_b.py damage            damaged inputs, all must be rejected

Rigour: all polynomials are exact over Q (python-flint). Control matrices are rounded to the
grid 2^-44, the rounding is charged to the margin, and positivity is decided by exact integer
fraction-free elimination (all 12 leading minors > 0). The multiplier search is floating point
and has no influence on correctness: any integer multipliers are admissible.
"""
import sys, os, glob, hashlib, time, json, itertools, math
import numpy as np
import sympy as sp
import numba as nb
from gmpy2 import mpz, divexact
from flint import fmpq, fmpz, fmpq_poly, fmpq_mat, fmpq_mpoly_ctx, Ordering

SLABS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "slabs")
OUT = os.path.dirname(os.path.abspath(__file__))
FILES = sorted(glob.glob(os.path.join(SLABS, "*.npz")))
EXPECTED = {  # end points and hashes of table B6
 0: ("0", "1/2", "170ec1c4d19c85c51bff462d8e5e780994371a89c2d85097716d0e017378dcb2"),
 1: ("1/2", "1", "d6e09a3b57c471d26df9f7cb296c20f11ae926c69ce954df14237bbd84e05147"),
 2: ("1", "3/2", "2aa11802f27a1409ccfc12fd53946ac387c2bf181fa55f105183a17288aad88f"),
 3: ("3/2", "15/8", "d310e72a7fa98ee2edd4798949a99c2315b296f013c1d41d81047c817881ea9a"),
 4: ("15/8", "17/8", "944820ac4d541e44bcc8d8050f01a39f936bea68ae2d9cbdbe20e6042ac5b096"),
 5: ("17/8", "19/8", "8149a9f75219d04d024dc743aefda374599be9190227b24fd4a16772f757e23c"),
 6: ("19/8", "21/8", "0f75d34663052416139cdbebe6c9e4a6e475d4ec9b7e5e2d6c7ebabdd017d447"),
 7: ("21/8", "45/16", "32540b42f884e20d5455d1b1f0c3acaa7e0bed5a355a23a63afdfe2e4f12333b"),
 8: ("45/16", "47/16", "acba9489c30d8a7e93c4e924538e8d1aac3d493f77edd59ec2cb10f0bcb2b60c"),
 9: ("47/16", "3", "5dc8dde6a180ec22e8a4c445c51c29159265f27e99e9441ca9a5a0fa856bf15e"),
 10: ("3", "49/16", "588018920510e40898017edc7769021cc4e4a51dea3008c6428935667c04ac5a"),
 11: ("49/16", "25/8", "a03e225d5785854d85886e2c0095cd5560f2ffe416cd3e1260f77ee6bccf2586"),
}
BITS = 44                       # grid of the rounded matrices G = 2F
S_CERT = fmpq(1, 10**7)         # certified s in F + mu.K >= s I
_u = 2 * S_CERT * fmpq(2)**BITS
SHIFT = int(_u.p) // int(_u.q) + 1 + 6   # 2s in grid units, + 12*(1/2) for the entrywise rounding
FIELD = ["S00", "f", "S02", "S11", "g", "S22"] + ["P" + a for a in ("00", "01", "02", "11", "12", "22")] \
        + ["R" + a for a in ("00", "01", "02", "11", "12", "22")] + ["om"]   # P = A_1, R = A_2
SIGN = [1, 1, -1, 1, -1, 1] * 2 + [-1, -1, 1, -1, 1, -1] + [1]  # parity under z2 -> -z2
CTX = fmpq_mpoly_ctx.get(("x", "y"), Ordering.lex)
XX, YY = CTX.gens()


def q_(v):
    n, d = float(v).as_integer_ratio()
    return fmpq(n, d)


class Fail(Exception):
    pass


def need(c, msg):
    if not c:
        raise Fail(msg)


# ------------------------------------------------------------------ symbolic derivation
SYM = {}


def derive(verbose=False):
    """Left side of (2), built with calculus only, turned into q^T F q; returns callables for G = 2F."""
    x, y, ki, V = sp.symbols("x y ki V")
    names = ["S00", "S01", "S02", "S11", "S12", "S22"] + FIELD[6:]
    fn = {n: sp.Function(n)(x, y) for n in names}
    v = sp.Function("v")(x, y)

    def mat(p):
        return sp.Matrix(3, 3, lambda i, j: fn[p + "%d%d" % (min(i, j), max(i, j))])
    Y = sp.Matrix([v, v.diff(x), v.diff(y)])
    S, A1, A2, om = mat("S"), mat("P"), mat("R"), fn["om"]
    sig = (Y.T * S * Y)[0]
    F1 = (Y.T * A1 * Y)[0] + om * (v.diff(x) * v.diff(y, 2) - v.diff(y) * v.diff(x, y))
    F2 = (Y.T * A2 * Y)[0] - om * (v.diff(x) * v.diff(x, y) - v.diff(y) * v.diff(x, 2))
    divF = sp.expand((F1.diff(x) + F2.diff(y)).doit())
    # the displayed formula for D
    dY = [Y.diff(x), Y.diff(y)]
    Dtxt = sum((Y.T * A.diff(c) * Y)[0] + 2 * (Y.T * A * dy)[0] for A, c, dy in ((A1, x, dY[0]), (A2, y, dY[1])))
    Dtxt += 2 * om * (v.diff(x, 2) * v.diff(y, 2) - v.diff(x, y)**2)
    Dtxt += om.diff(x) * (v.diff(x) * v.diff(y, 2) - v.diff(y) * v.diff(x, y)) \
        - om.diff(y) * (v.diff(x) * v.diff(x, y) - v.diff(y) * v.diff(x, 2))
    need(sp.expand(divF - Dtxt) == 0, "D is not div F")
    y0, p1, p2, m11, m12, m22 = Ys = sp.symbols("y0 p1 p2 m11 m12 m22")
    a, b = sp.symbols("a0:3"), sp.symbols("b0:3")
    rep = {v.diff(x, 2): m11, v.diff(x, y): m12, v.diff(y, 2): m22, v.diff(x): p1, v.diff(y): p2, v: y0}
    for n in names:
        rep[fn[n].diff(x)] = sp.Symbol(n + "_x")
        rep[fn[n].diff(y)] = sp.Symbol(n + "_y")
        rep[fn[n]] = sp.Symbol(n)
    q = [m11, m12, m22, y0, p1, p2] + list(a) + list(b)
    w1, w2, o1, o2 = sp.symbols("w1 w2 o1 o2")
    r2 = x**2 + y**2
    out = {}
    for reg in ("in", "out"):
        if reg == "in":
            R = r2 * ki
            h2, VV = 1 - (1 - R)**3, 1 / r2
            W = (2 / r2 * (x * o1 - y * o2), 2 / r2 * (y * o1 + x * o2))
            O = (o1, o2)
        else:
            h2, VV, W, O = sp.Integer(1), V, (w1, w2), (w1, w2)
        ps = h2 * sig
        L = (v.diff(x, 2) + v.diff(y, 2))**2 - v.diff(x)**2 - v.diff(y)**2 - (VV - 1) * ps \
            + ps * (W[0]**2 + W[1]**2) + W[0] * ps.diff(x) + W[1] * ps.diff(y) + divF
        L = sp.expand(L.doit()).xreplace(rep)
        need(not L.atoms(sp.Derivative) and not L.has(v), "leftover derivatives")
        L = sp.expand(L)
        P = sp.Poly(L, *Ys, *O)
        G = sp.zeros(12, 12)
        full = list(Ys[3:]) + list(Ys[:3])      # order m, y
        idx = {s: i for i, s in enumerate(P.gens)}
        Hpart = {}
        for mon, co in P.terms():
            e1, e2 = mon[6], mon[7]
            Hpart.setdefault((e1, e2), []).append((mon[:6], sp.cancel(co)))
        need(set(Hpart) <= {(0, 0), (1, 0), (0, 1), (2, 0), (0, 2)}, "unexpected w-dependence %s" % set(Hpart))
        pos = [3, 4, 5, 0, 1, 2]                # Ys index -> index in q block (m,y)
        for (e1, e2), lst in Hpart.items():
            for mon, co in lst:
                if co == 0:
                    continue
                ii = [pos[i] for i in range(6) for _ in range(mon[i])]
                need(len(ii) == 2, "not quadratic")
                i, j = sorted(ii)
                if (e1, e2) == (0, 0):
                    G[i, j] += co if i != j else 2 * co
                    if i != j:
                        G[j, i] += co
                else:
                    o = 6 if e1 else 9
                    if e1 + e2 == 2:
                        need(i >= 3, "w^2 m term")
                        k, l = i - 3 + o, j - 3 + o
                        G[k, l] += co if k != l else 2 * co
                        if k != l:
                            G[l, k] += co
                    elif i < 3:                 # m_i y_j w -> m_i a_j
                        need(j >= 3, "w m m term")
                        G[i, j - 3 + o] += co
                        G[j - 3 + o, i] += co
                    elif i == j:                # y_i y_i w -> y_i a_i
                        G[i, i - 3 + o] += co
                        G[i - 3 + o, i] += co
                    else:                       # symmetric distribution y_i a_j + y_j a_i
                        for k, l in ((i, j), (j, i)):
                            G[k, l - 3 + o] += co / 2
                            G[l - 3 + o, k] += co / 2
        G = G.applyfunc(lambda t: sp.expand(sp.cancel(sp.together(t))))
        qv = sp.Matrix(q)
        form = (qv.T * G * qv)[0].subs({**{a[i]: O[0] * Ys[i] for i in range(3)}, **{b[i]: O[1] * Ys[i] for i in range(3)}})
        need(sp.simplify(sp.cancel(sp.together(sp.expand(form - 2 * L)))) == 0, "q^T G q != 2 LHS(2)")
        # comparison with the shape in the text: (a,a) = (b,b) = beta S, (a,b) = 0
        beta = 4 * ki * (3 - 3 * r2 * ki + (r2 * ki)**2) if reg == "in" else sp.Integer(1)
        Sm = sp.Matrix(3, 3, lambda i, j: sp.Symbol("S%d%d" % (min(i, j), max(i, j))))
        need((G[6:9, 6:9] - 2 * beta * Sm).expand().is_zero_matrix and (G[9:12, 9:12] - 2 * beta * Sm).expand().is_zero_matrix
             and G[6:9, 9:12].is_zero_matrix, "diagonal blocks are not beta S")
        if reg == "out":
            dV = G.diff(V)
            tgt = sp.zeros(12, 12)
            tgt[3:6, 3:6] = -2 * Sm
            need((dV - tgt).expand().is_zero_matrix, "V does not occur only as -(V-1)S")
        args = [x, y, ki, V] + [sp.Symbol(n) for n in names] + [sp.Symbol(n + "_x") for n in names] + [sp.Symbol(n + "_y") for n in names]
        ent = [(i, j, G[i, j]) for i in range(12) for j in range(i, 12) if G[i, j] != 0]
        for i, j, e in ent:                     # integer coefficients: no float enters through lambdify
            need(all(c.is_Integer for c in sp.Poly(e, *args).coeffs()), "non integer coefficient")
            need(e.free_symbols <= set(args), "free symbol")
        out[reg] = ([(i, j) for i, j, _ in ent], sp.lambdify(args, [e for _, _, e in ent], modules=[{}], cse=True))
        if verbose:
            print(reg, "nonzero upper entries", len(ent))
            for i, j, e in ent:
                print("  2F[%d,%d] = %s" % (i, j, e))
    SYM.update(out)
    # wall: F_1[v] + F_1[v~] + 2 (rho v^2)' = 2 * the form of (4), traces (v, +-p1, v_t)
    t = sp.Symbol("t")
    vv, pp, rh = (sp.Function(n)(t) for n in ("vv", "pp", "rh"))
    A = sp.Matrix(3, 3, lambda i, j: sp.Symbol("P%d%d" % (min(i, j), max(i, j))))
    omv = sp.Symbol("om")
    tr = 0
    for sg in (1, -1):
        Yt = sp.Matrix([vv, sg * pp, vv.diff(t)])
        tr += (Yt.T * A * Yt)[0] + omv * (sg * pp * vv.diff(t, 2) - vv.diff(t) * sg * pp.diff(t))
    form4 = A[1, 1] * pp**2 + A[2, 2] * vv.diff(t)**2 + 2 * (A[0, 2] + rh) * vv * vv.diff(t) + (A[0, 0] + rh.diff(t)) * vv**2
    need(sp.expand(tr + 2 * (rh * vv**2).diff(t) - 2 * form4) == 0, "wall form")
    # h^2 = r^2 Q(r^2)
    Rr = sp.Symbol("R")
    need(sp.expand(Rr * (3 - 3 * Rr + Rr**2) - (1 - (1 - Rr)**3)) == 0, "Q")
    return out


# ------------------------------------------------------------------ data
class Slab:
    def __init__(self, k, raw=None):
        self.raw = raw if raw is not None else dict(np.load(FILES[k], allow_pickle=False))
        z = self.raw
        self.dm, self.dp, self.kap = q_(z["dm"]), q_(z["dp"]), q_(z["KA2"])
        self.b1, self.b2 = [q_(t) for t in z["b1"]], [q_(t) for t in z["b2"]]
        self.full2 = [-t for t in self.b2[:0:-1]] + self.b2
        self.C, self.rho, self.far = z["C"], z["rho"], [q_(t) for t in z["far"]]
        self.X1, self.X2 = self.b1[-1], self.b2[-1]
        self.B1, self.B2, self.B0 = basis(self.b1), basis(self.full2), basis(self.b2)
        self._c = {}

    def structure(self):
        z, C = self.raw, self.C
        need(C.dtype == np.float64 and np.isfinite(C).all() and np.isfinite(self.rho).all(), "dtype")
        need(self.kap == fmpq(73, 4) and list(z["PH"]) == [1.0, -1.0] and float(z["B0"]) == 2.0, "profile constants")
        need(0 <= self.dm < self.dp and self.b1[0] == -self.dp, "strip start")
        need(all(a < b for a, b in zip(self.b1, self.b1[1:])) and all(a < b for a, b in zip(self.b2, self.b2[1:])), "breaks")
        need(self.b2[0] == 0 and self.X1 == fmpq(37, 8) and self.X2 == fmpq(37, 8), "box")
        need(self.X1**2 > self.kap and self.X2**2 > self.kap, "X^2 > kappa")
        for key, b in (("k1", self.b1), ("k2", self.full2), ("k0", self.b2)):
            need([q_(t) for t in z[key]] == [b[0]] * 3 + b + [b[-1]] * 3, "knots " + key)
        n1, n2 = len(self.b1) + 2, len(self.full2) + 2
        need(C.shape == (19, n1, n2) and self.rho.shape == (len(self.b2) + 2,), "shape")
        need(((C * 2.0**30) % 1 == 0).all() and ((self.rho * 2.0**30) % 1 == 0).all(), "grid 2^-30")
        for l in range(19):
            need((C[l] == SIGN[l] * C[l][:, ::-1]).all(), "parity of field " + FIELD[l])
        fv = self.farvals()
        need([64 * t for t in self.far] == [77, 35, 82, -60, 1], "far constants")
        for l in range(19):
            c = float(int(fv[l].p) / int(fv[l].q))
            need(q_(c) == fv[l], "far value not a double")
            need((C[l][-1, :] == c).all() and (C[l][:, 0] == c).all() and (C[l][:, -1] == c).all(), "edge of field " + FIELD[l])
        need(self.rho[-1] == 0.0, "rho(X2)")
        for B, b in ((self.B1, self.b1), (self.B2, self.full2), (self.B0, self.b2)):   # C^2 and partition of unity, exact
            for c in range(len(b) - 1):
                need(sum(B[c].values(), fmpq_poly([0])) == fmpq_poly([1]), "partition")
                if c:
                    for i in set(B[c]) | set(B[c - 1]):
                        p = B[c].get(i, fmpq_poly([0])) - B[c - 1].get(i, fmpq_poly([0]))
                        need(all(e(b[c]) == 0 for e in (p, p.derivative(), p.derivative().derivative())), "C2")

    def farvals(self):
        tau, K, c1, oinf, cw = self.far
        o = fmpq(0)
        return [tau, o, o, K, o, K, cw, c1 / 2, o, cw, o, cw, o, o, c1 / 2, o, o, o, oinf]

    def poly(self, l, i, j):
        """exact polynomial of field l on cell (i,j), j counted in full2"""
        key = (l, i, j)
        if key not in self._c:
            p = CTX.from_dict({})
            for a, pa in self.B1[i].items():
                u = CTX.from_dict({(n, 0): c for n, c in enumerate(pa.coeffs()) if c != 0})
                for b, pb in self.B2[j].items():
                    c = self.C[l, a, b]
                    if c != 0:
                        p += u * CTX.from_dict({(0, n): c_ for n, c_ in enumerate(pb.coeffs()) if c_ != 0}) * q_(c)
            self._c[key] = p
        return self._c[key]


def basis(b):
    """clamped cubic B-splines: list over cells of {index: polynomial}, Cox - de Boor over Q"""
    k = [b[0]] * 3 + list(b) + [b[-1]] * 3
    X = fmpq_poly([0, 1])
    res = []
    for c in range(len(b) - 1):
        m = c + 3
        N = {m: fmpq_poly([1])}
        for p in (1, 2, 3):
            M = {}
            for i in range(m - p, m + 1):
                t = fmpq_poly([0])
                if i in N and k[i + p] != k[i]:
                    t += N[i] * (X - k[i]) * (1 / (k[i + p] - k[i]))
                if i + 1 in N and k[i + p + 1] != k[i + 1]:
                    t += N[i + 1] * (k[i + p + 1] - X) * (1 / (k[i + p + 1] - k[i + 1]))
                M[i] = t
            N = M
        res.append(N)
    return res


def cell_forms(sl, vals, phi, reg, chord=None):
    """G = 2F as polynomials. vals: 19 polynomials; phi: polynomial (z1+d or 0); d1 phi = 1 always."""
    c0 = CTX.constant if hasattr(CTX, "constant") else (lambda t: CTX.from_dict({(0, 0): t}) if t != 0 else CTX.from_dict({}))
    S = list(vals[:6])
    f, g = vals[1], vals[4]
    dx, dy = [p.derivative(0) for p in vals], [p.derivative(1) for p in vals]
    V0 = [vals[0], phi * f, vals[2], vals[3], phi * g, vals[5]] + list(vals[6:])
    Vx = [dx[0], f + phi * dx[1], dx[2], dx[3], g + phi * dx[4], dx[5]] + dx[6:]
    Vy = [dy[0], phi * dy[1], dy[2], dy[3], phi * dy[4], dy[5]] + dy[6:]
    pos, fun = SYM[reg]
    if reg == "in":
        args = [XX, YY, c0(1 / sl.kap), c0(fmpq(0))]
    else:
        args = [XX, YY, c0(fmpq(0)), chord if chord is not None else c0(1 / sl.kap)]
    return pos, fun(*args, *V0, *Vx, *Vy)


def tmat(a, b, n):
    """power basis (degree n) -> Bernstein coefficients on [a,b]"""
    h = b - a
    T = [[fmpq(0)] * (n + 1) for _ in range(n + 1)]
    sub = [[fmpq(math.comb(k, j)) * a**(k - j) * h**j if k >= j else fmpq(0) for k in range(n + 1)] for j in range(n + 1)]
    up = [[fmpq(math.comb(i, j), math.comb(n, j)) if j <= i else fmpq(0) for j in range(n + 1)] for i in range(n + 1)]
    return fmpq_mat(n + 1, n + 1, [c for r in up for c in r]) * fmpq_mat(n + 1, n + 1, [c for r in sub for c in r])


DEG = {"in": (10, 9), "out": (6, 5)}


def coefmat(p, n1, n2):
    M = [fmpq(0)] * ((n1 + 1) * (n2 + 1))
    if not isinstance(p, int):
        for (i, j), c in p.to_dict().items():
            need(i <= n1 and j <= n2, "degree %d %d" % (i, j))
            M[int(i) * (n2 + 1) + int(j)] = c
    else:
        M[0] = fmpq(p)
    return fmpq_mat(n1 + 1, n2 + 1, M)


def rnd(M):
    N, d = M.numer_denom()
    d = int(d)
    return [((int(n) << (BITS + 1)) + d) // (2 * d) for n in N.entries()]


# ------------------------------------------------------------------ multiplier search (not rigorous, not trusted)
PAIRS = [(0, 1), (0, 2), (1, 2)]
KP = np.array([(3 + i, 6 + j, 3 + j, 6 + i) for i, j in PAIRS] + [(3 + i, 9 + j, 3 + j, 9 + i) for i, j in PAIRS]
              + [(6 + i, 9 + j, 6 + j, 9 + i) for i, j in PAIRS], dtype=np.int64)


@nb.njit(cache=True)
def addK(A, mu, KP):
    B = A.copy()
    for l in range(9):
        p, q, r, s = KP[l]
        B[p, q] += mu[l]; B[q, p] += mu[l]; B[r, s] -= mu[l]; B[s, r] -= mu[l]
    return B


@nb.njit(cache=True)
def best_mu(A, mu, target, KP, maxit):
    """method of centres for max lambda_min(A+K(mu)); stops at target or at a numerical dual bound"""
    mu = mu.copy()
    lam = np.linalg.eigvalsh(addK(A, mu, KP))[0]
    if lam >= target:
        return mu, lam, 1
    t = -lam + 0.3 * max(abs(lam), 1e-3)
    best, bmu = lam, mu.copy()
    ub = 1e9
    for it in range(maxit):
        for inner in range(30):
            B = addK(A, mu, KP)
            for i in range(12):
                B[i, i] += t
            P = np.linalg.inv(B)
            g = np.empty(9)
            H = np.empty((9, 9))
            for k in range(9):
                p, q, r, s = KP[k]
                g[k] = 2 * (P[p, q] - P[r, s])
                for l in range(9):
                    a, b, c, d = KP[l]
                    H[k, l] = 2 * (P[p, a] * P[q, b] + P[p, b] * P[q, a] - P[p, c] * P[q, d] - P[p, d] * P[q, c]
                                   - P[r, a] * P[s, b] - P[r, b] * P[s, a] + P[r, c] * P[s, d] + P[r, d] * P[s, c])
            st = np.linalg.solve(H, g)
            dec = np.sqrt(max(np.dot(g, st), 0.0))
            mu = mu + st / (1 + dec if dec > 0.25 else 1.0)
            if dec < 0.1:
                break
        e = np.linalg.eigvalsh(addK(A, mu, KP))[0]
        if e > best:
            best, bmu = e, mu.copy()
        if best >= target:
            return bmu, best, 1
        if dec < 0.1:
            B = addK(A, mu, KP)
            for i in range(12):
                B[i, i] += t
            ub = min(ub, (12 + (1.5 if target < 1e8 else 0.0)) / np.trace(np.linalg.inv(B)) - t)
            if (target < 1e8 and ub < target) or ub - best < 1e-6:
                return bmu, best, 0
        t = t - 0.9 * (e + t)
    return bmu, best, 2


@nb.njit(cache=True)
def search(G, order, mu0, target, KP):
    n = G.shape[0]
    mus = np.zeros((n, 9))
    mu = mu0.copy()
    lo = 1e9
    for k in order:
        mu, lam, st = best_mu(G[k], mu, target, KP, 60)
        if st != 1:
            return mus, lam, k
        mus[k] = mu
        lo = min(lo, lam)
    return mus, lo, -1


def exact_pd(M):
    """M symmetric integer 12x12 (list of lists): exact test of M - SHIFT*I > 0 by fraction-free elimination"""
    A = [[mpz(M[i][j]) for j in range(i + 1)] for i in range(12)]
    for i in range(12):
        A[i][i] -= SHIFT
    prev = mpz(1)
    for k in range(12):
        pk = A[k][k]
        if pk <= 0:
            return False
        for i in range(k + 1, 12):
            Ai, aik = A[i], A[i][k]
            for j in range(k + 1, i + 1):
                Ai[j] = divexact(Ai[j] * pk - aik * A[j][k], prev)
        prev = pk
    return True


TARGET = 1e-6       # for lambda_min of G = 2F in the search (2s = 2e-7 is certified)


def controls(pos, mats, box, n1, n2):
    T1, T2 = tmat(box[0], box[1], n1), tmat(box[2], box[3], n2).transpose()
    I = np.zeros(((n1 + 1) * (n2 + 1), 12, 12), dtype=np.int64)
    for (i, j), M in zip(pos, mats):
        c = rnd(T1 * M * T2)
        need(max(abs(t) for t in c) < 2**52, "magnitude")
        I[:, i, j] = c
        I[:, j, i] = c
    return I


def snake(n1, n2):
    corners = [0, n2, n1 * (n2 + 1), (n1 + 1) * (n2 + 1) - 1]
    path = [i * (n2 + 1) + (j if i % 2 == 0 else n2 - j) for i in range(n1 + 1) for j in range(n2 + 1)]
    return np.array(corners + path, dtype=np.int64)


def certify(I, stats):
    """rigorous: returns True only if every control matrix has exact multipliers"""
    n = I.shape[0]
    G = I.astype(np.float64) / 2.0**BITS
    mus, lam, bad = search(G, stats["order"], stats["mu"], TARGET, KP)
    if bad >= 0:
        stats["last_lam"], stats["bad"] = lam, int(bad)
        return False
    stats["mu"] = mus[0].copy()
    mi = np.rint(mus * 2.0**BITS)
    need(np.abs(mi).max() < 2**61, "multiplier size")
    mi = mi.astype(np.int64)
    for k in range(n):
        M = I[k].tolist()
        for l in range(9):
            p, q, r, s = KP[l]
            m = int(mi[k, l])
            M[p][q] += m; M[q][p] += m; M[r][s] -= m; M[s][r] -= m
        if not exact_pd(M):
            stats["exact_fail"] = stats.get("exact_fail", 0) + 1
            return False
    stats["matrices"] += n
    stats["minlam"] = min(stats["minlam"], lam / 2)
    return True


def sqrange(a, b):
    hi = max(a * a, b * b)
    return (fmpq(0) if a <= 0 <= b else min(a * a, b * b)), hi


def prove_cell(sl, vals, phi, reg, cell, stats, maxdepth=12):
    """tree of bisections; returns exact area accepted for this (phi, regime)"""
    n1, n2 = DEG[reg]
    stats["order"], stats["mu"] = snake(n1, n2), np.zeros(9)
    base = None
    if reg == "in":
        pos, ent = cell_forms(sl, vals, phi, "in")
        base = [coefmat(p, n1, n2) for p in ent]
    area = fmpq(0)
    stack = [(cell, 0)]
    r2 = XX * XX + YY * YY
    while stack:
        box, dep = stack.pop()
        l1, h1 = sqrange(box[0], box[1])
        l2, h2 = sqrange(box[2], box[3])
        u0, u1 = l1 + l2, h1 + h2
        A = (box[1] - box[0]) * (box[3] - box[2])
        if (reg == "in" and u0 > sl.kap) or (reg == "out" and u1 < sl.kap):
            area += A                    # box does not meet the closed region of this regime
            stats["void"] += 1
            continue
        if reg == "out":
            u0 = max(u0, sl.kap)
            pos, ent = cell_forms(sl, vals, phi, "out", (-r2 + (u0 + u1)) * (1 / (u0 * u1)))
            mats = [coefmat(p, n1, n2) for p in ent]
        else:
            mats = base
        if certify(controls(pos, mats, box, n1, n2), stats):
            area += A
            stats["boxes"] += 1
            stats["depth"] = max(stats["depth"], dep)
            continue
        if dep >= maxdepth:
            raise Fail("(3) not certified, regime %s, box %s, lambda_min %.3g" % (reg, [float(t.p) / float(t.q) for t in box], stats.get("last_lam", 0) / 2))
        mid1, mid2 = (box[0] + box[1]) / 2, (box[2] + box[3]) / 2
        if box[1] - box[0] >= box[3] - box[2]:
            kids = [(box[0], mid1, box[2], box[3]), (mid1, box[1], box[2], box[3])]
        else:
            kids = [(box[0], box[1], box[2], mid2), (box[0], box[1], mid2, box[3])]
        stack += [(b, dep + 1) for b in kids]
    return area


def cells(sl):
    """closed cells of the half box z2 >= 0, cut at z1 = -d_-"""
    for i in range(len(sl.b1) - 1):
        a, b = sl.b1[i], sl.b1[i + 1]
        cuts = [a] + ([-sl.dm] if a < -sl.dm < b else []) + [b]
        for a_, b_ in zip(cuts, cuts[1:]):
            for j in range(len(sl.b2) - 1):
                yield i, j + len(sl.b2) - 1, (a_, b_, sl.b2[j], sl.b2[j + 1])


def prove_matrix(sl, stats, maxdepth=12):
    tot = {}
    zero = CTX.from_dict({})
    for i, j, cell in cells(sl):
        vals = [sl.poly(l, i, j) for l in range(19)]
        strip = cell[1] <= -sl.dm                      # z1 <= -d_- on the cell
        need(strip or cell[0] >= -sl.dm, "cell not cut")
        phis = {"lo": zero if strip else XX + sl.dm, "hi": XX + sl.dp}
        for pn, phi in phis.items():
            for reg in ("in", "out"):
                tot[pn, reg] = tot.get((pn, reg), fmpq(0)) + prove_cell(sl, vals, phi, reg, cell, stats, maxdepth)
    want = (sl.X1 + sl.dp) * sl.X2
    need(len(tot) == 4 and all(t == want for t in tot.values()), "area")
    # outside of the box: V = 1/kappa, constant fields
    vals = [CTX.from_dict({(0, 0): c} if c != 0 else {}) for c in sl.farvals()]
    pos, ent = cell_forms(sl, vals, zero, "out")
    I = controls(pos, [coefmat(p, 0, 0) for p in ent], (fmpq(0), fmpq(1), fmpq(0), fmpq(1)), 0, 0)
    st = dict(order=np.zeros(1, dtype=np.int64), mu=np.zeros(9), matrices=0, minlam=1e9)
    need(certify(I, st), "far matrix")
    m, lam, _ = best_mu(I[0] / 2.0**BITS, np.zeros(9), 1e9, KP, 100)
    stats["far_slack"] = lam / 2


def parity_matrix(sl):
    """exact: G(z1,-z2) = E G(z1,z2) E on all cells, both phi, both regimes; K-space is E-invariant"""
    E = [1, -1, 1, 1, 1, -1]
    E = {"in": E + [1, 1, -1] + [-1, -1, 1], "out": E + [1, 1, -1] + [-1, -1, 1]}
    nb2 = len(sl.b2) - 1
    zero = CTX.from_dict({})
    ch = (-(XX * XX + YY * YY) + 60) * (1 / (sl.kap * (60 - sl.kap)))
    n = 0
    for i in range(len(sl.b1) - 1):
        for j in range(nb2):
            vp, vm = [sl.poly(l, i, nb2 + j) for l in range(19)], [sl.poly(l, i, nb2 - 1 - j) for l in range(19)]
            for phi in (zero, XX + sl.dm, XX + sl.dp):
                for reg in ("in", "out"):
                    pos, gp = cell_forms(sl, vp, phi, reg, ch)
                    _, gm = cell_forms(sl, vm, phi, reg, ch)
                    for (r, c), a, b in zip(pos, gp, gm):
                        a, b = (t if not isinstance(t, int) else CTX.from_dict({(0, 0): fmpq(t)}) for t in (a, b))
                        bb = {k: (-v if k[1] % 2 else v) for k, v in b.to_dict().items()}
                        need({k: v * (E[reg][r] * E[reg][c]) for k, v in a.to_dict().items()} == bb, "matrix parity %s %d %d" % (reg, r, c))
                    n += 1
    # K_l -> +-K_l'
    e = E["in"]
    for p, q, r, s in KP:
        need(e[p] * e[q] == e[r] * e[s], "K parity")
    return n


# ------------------------------------------------------------------ wall
def prove_wall(sl, stats, maxdepth=40):
    nb2 = len(sl.b2) - 1
    area, lo = fmpq(0), {"a11": None, "form": None}
    X, W = XX, 0
    for i, j, cell in cells(sl):
        if cell[1] > -sl.dm:             # cells are cut at -d_-, so this one is outside of the strip
            continue
        a = {n: sl.poly(6 + k, i, j) for k, n in enumerate(("00", "01", "02", "11", "12", "22"))}
        rho = sum((p * q_(sl.rho[n]) for n, p in sl.B0[j - nb2].items()), fmpq_poly([0]))
        lift = lambda p: CTX.from_dict({(0, n): c for n, c in enumerate(p.coeffs()) if c != 0})
        c, b = a["00"] + lift(rho.derivative()), a["02"] + lift(rho)
        tests = [("a11", a["11"], 3), ("a22", a["22"], 3), ("a00r", c, 3), ("det", a["22"] * c - b * b, 6)]
        mats = [(n, coefmat(p, dg, dg), dg) for n, p, dg in tests]
        stack = [(cell, 0)]
        while stack:
            box, dep = stack.pop()
            mins = {}
            maxs = {}
            for n, M, dg in mats:
                e = (tmat(box[0], box[1], dg) * M * tmat(box[2], box[3], dg).transpose()).entries()
                mins[n], maxs[n] = min(e), max(e)
            if all(v > 0 for v in mins.values()):
                area += (box[1] - box[0]) * (box[3] - box[2])
                stats["wall_boxes"] += 1
                ev = mins["det"] / (maxs["a22"] + maxs["a00r"])          # lower bound of the smaller eigenvalue
                for n, v in (("a11", mins["a11"]), ("form", ev)):
                    lo[n] = v if lo[n] is None else min(lo[n], v)
                continue
            need(dep < maxdepth and all(v > 0 for v in maxs.values()), "wall (4) fails near %s" % [float(t.p) / float(t.q) for t in box])
            m1, m2 = (box[0] + box[1]) / 2, (box[2] + box[3]) / 2
            if dep % 2 == 0:
                stack += [((box[0], box[1], box[2], m2), dep + 1), ((box[0], box[1], m2, box[3]), dep + 1)]
            else:
                stack += [((box[0], m1, box[2], box[3]), dep + 1), ((m1, box[1], box[2], box[3]), dep + 1)]
    need(area == (sl.dp - sl.dm) * sl.X2, "wall area")
    need(sl.far[4] > 0, "c_w")
    for k in lo:
        stats["wall_" + k] = float(int(lo[k].p) / int(lo[k].q))


def new_stats():
    return dict(boxes=0, void=0, matrices=0, depth=0, minlam=1e9, wall_boxes=0)


def prove_slab(k, raw=None, maxdepth=12, parts="sxwm"):
    sl = Slab(k, raw)
    st = new_stats()
    if "s" in parts:
        sl.structure()
    if "x" in parts:
        st["parity_blocks"] = parity_matrix(sl)
    if "w" in parts:
        prove_wall(sl, st)
    if "m" in parts:
        prove_matrix(sl, st, maxdepth)
    return {a: b for a, b in st.items() if a not in ("order", "mu", "last_lam", "bad")}


def chain():
    prev = fmpq(0)
    need(len(FILES) == 12, "12 files")
    for k, f in enumerate(FILES):
        h = hashlib.sha256(open(f, "rb").read()).hexdigest()
        lo, hi, hh = EXPECTED[k]
        z = np.load(f)
        a, b = q_(z["dm"]), q_(z["dp"])
        fr = lambda t: fmpq(*[int(u) for u in (t.split("/") + ["1"])[:2]])
        need(h == hh, "hash %d" % k)
        need(a == fr(lo) and b == fr(hi) and a == prev and a < b, "chain %d" % k)
        prev = b
    need(prev == fmpq(25, 8), "end")
    return "12 hashes = table B6; closed slabs chain exactly from 0 to 25/8"


# ------------------------------------------------------------------ sampled cross-check against (2)
def direct_lhs(raw, z, d, cv, w):
    """left side of (2) at z from the definitions, by 4th order differences of psi^2 and of the flux;
    v = cubic polynomial with coefficients cv around z, fields by scipy"""
    from scipy.interpolate import BSpline
    k1, k2 = raw["k1"], raw["k2"]
    kap = float(raw["KA2"])
    pw = [(i, j) for i in range(4) for j in range(4 - i)]

    def vd(x, y, a, b):
        s = 0.0
        for c, (i, j) in zip(cv, pw):
            if i >= a and j >= b:
                s += c * math.perm(i, a) * math.perm(j, b) * (x - z[0])**(i - a) * (y - z[1])**(j - b)
        return s

    def fields(x, y):
        bx = BSpline.design_matrix(np.array([x]), k1, 3).toarray()[0]
        by = BSpline.design_matrix(np.array([y]), k2, 3).toarray()[0]
        return np.einsum("lij,i,j->l", raw["C"], bx, by)

    def sym(e):
        return np.array([[e[0], e[1], e[2]], [e[1], e[3], e[4]], [e[2], e[4], e[5]]])

    def psi2(x, y):
        c = fields(x, y)[:6].copy()
        c[1] *= x + d
        c[4] *= x + d
        Y = np.array([vd(x, y, 0, 0), vd(x, y, 1, 0), vd(x, y, 0, 1)])
        R = (x * x + y * y) / kap
        return (1 - (1 - R)**3 if R <= 1 else 1.0) * (Y @ sym(c) @ Y)

    def flux(x, y):
        c = fields(x, y)
        Y = np.array([vd(x, y, 0, 0), vd(x, y, 1, 0), vd(x, y, 0, 1)])
        m11, m12, m22 = vd(x, y, 2, 0), vd(x, y, 1, 1), vd(x, y, 0, 2)
        return (Y @ sym(c[6:12]) @ Y + c[18] * (Y[1] * m22 - Y[2] * m12), Y @ sym(c[12:18]) @ Y - c[18] * (Y[1] * m12 - Y[2] * m11))
    h = 1e-3

    def dif(fn, ax):
        g = lambda t: fn(z[0] + t * (ax == 0), z[1] + t * (ax == 1))
        return (8 * (g(h) - g(-h)) - g(2 * h) + g(-2 * h)) / (12 * h)
    p2 = psi2(*z)
    lap = vd(*z, 2, 0) + vd(*z, 0, 2)
    gr = vd(*z, 1, 0)**2 + vd(*z, 0, 1)**2
    r2 = z[0]**2 + z[1]**2
    return lap**2 - gr - (1 / r2 - 1) * p2 + p2 * (w @ w) + w[0] * dif(psi2, 0) + w[1] * dif(psi2, 1) \
        + dif(lambda x, y: flux(x, y)[0], 0) + dif(lambda x, y: flux(x, y)[1], 1)


def bern(n, t):
    return np.array([math.comb(n, i) * t**i * (1 - t)**(n - i) for i in range(n + 1)])


def cross(k, N=400, seed=0):
    rng = np.random.default_rng(seed + k)
    sl = Slab(k)
    raw = sl.raw
    fl = lambda t: float(int(t.p) / int(t.q))
    kap, dm, dp = fl(sl.kap), fl(sl.dm), fl(sl.dp)
    cl = list(cells(sl))
    nb2 = len(sl.b2) - 1
    worst, cnt = 0.0, {"in": 0, "out": 0, "neg": 0, "nearA": 0}
    for it in range(N):
        i, j, cell = cl[rng.integers(len(cl))]
        if it % 10 == 0:
            cand = [c for c in cl if c[2][0] <= 0 <= c[2][1] and c[2][2] == 0]
            i, j, cell = cand[rng.integers(len(cand))]
        neg = rng.random() < 0.5
        if neg:                                   # mirrored cell, negative z2
            j = 2 * nb2 - 1 - j
            cell = (cell[0], cell[1], -cell[3], -cell[2])
        c = [fl(t) for t in cell]
        z = np.array([rng.uniform(c[0], c[1]), rng.uniform(c[2], c[3])])
        if it % 10 == 0:
            z = np.array([rng.uniform(-.05, .05), rng.uniform(.004, .05) * (-1 if neg else 1)])
            if not (c[0] + .003 < z[0] < c[1] - .003):
                continue
            cnt["nearA"] += 1
        r2 = z @ z
        if min(z[0] - c[0], c[1] - z[0], z[1] - c[2], c[3] - z[1]) < 3e-3 or abs(math.sqrt(r2) - math.sqrt(kap)) < 4e-3:
            continue
        d = rng.uniform(max(dm, -z[0]), dp)
        strip = cell[1] <= -sl.dm
        phis = [CTX.from_dict({}) if strip else XX + sl.dm, XX + sl.dp]
        p0 = 0.0 if strip else z[0] + dm
        th = (z[0] + d - p0) / (z[0] + dp - p0)
        reg = "in" if r2 < kap else "out"
        vals = [sl.poly(l, i, j) for l in range(19)]
        n1, n2 = DEG[reg]
        l, h = sqrange(cell[0], cell[1]), sqrange(cell[2], cell[3])
        u0, u1 = max(l[0] + h[0], sl.kap), l[1] + h[1]
        ch = (-(XX * XX + YY * YY) + (u0 + u1)) * (1 / (u0 * u1))
        bx, by = bern(n1, (z[0] - c[0]) / (c[1] - c[0])), bern(n2, (z[1] - c[2]) / (c[3] - c[2]))
        G = 0
        for wgt, phi in zip((1 - th, th), phis):
            pos, ent = cell_forms(sl, vals, phi, reg, ch)
            I = controls(pos, [coefmat(p, n1, n2) for p in ent], cell, n1, n2) / 2.0**BITS
            G = G + wgt * np.einsum("a,akl->kl", np.outer(bx, by).ravel(), I)
        cv, w = rng.normal(size=10), rng.normal(size=2)
        pw = [(a, b) for a in range(4) for b in range(4 - a)]
        D = {p: c_ * math.factorial(p[0]) * math.factorial(p[1]) for p, c_ in zip(pw, cv)}
        y = np.array([D[0, 0], D[1, 0], D[0, 1]])
        m = np.array([D[2, 0], D[1, 1], D[0, 2]])
        if reg == "in":
            om = np.array([w @ z, w @ np.array([-z[1], z[0]])]) / 2
        else:
            om = w
        q = np.concatenate([m, y, om[0] * y, om[1] * y])
        val = q @ G @ q / 2
        if reg == "out":                          # undo the chord
            S = G[6:9, 6:9] / 2
            val += ((fl(u0) + fl(u1) - r2) / (fl(u0) * fl(u1)) - 1 / r2) * (y @ S @ y)
        ref = direct_lhs(raw, z, d, cv, w)
        worst = max(worst, abs(val - ref) / (1 + abs(ref)))
        cnt[reg] += 1
        cnt["neg"] += neg
    return worst, cnt


def sample(k, n=7):
    """informative only: sampled minimum over z of the best lambda_min(F + mu.K), and of the wall quantities"""
    sl = Slab(k)
    fl = lambda t: float(int(t.p) / int(t.q))
    lo, at, w11, wf = 1e9, None, 1e9, 1e9
    for i, j, cell in cells(sl):
        vals = [sl.poly(l, i, j) for l in range(19)]
        c = [fl(t) for t in cell]
        strip = cell[1] <= -sl.dm
        for pn, phi in (("lo", CTX.from_dict({}) if strip else XX + sl.dm), ("hi", XX + sl.dp)):
            I = {}
            for reg in ("in", "out"):
                pos, ent = cell_forms(sl, vals, phi, reg)
                I[reg] = controls(pos, [coefmat(p, *DEG[reg]) for p in ent], cell, *DEG[reg]) / 2.0**BITS
            for s_, t_ in itertools.product(np.linspace(0, 1, n), repeat=2):
                z = (c[0] + s_ * (c[1] - c[0]), c[2] + t_ * (c[3] - c[2]))
                r2 = z[0]**2 + z[1]**2
                reg = "in" if r2 <= fl(sl.kap) else "out"
                G = np.einsum("a,akl->kl", np.outer(bern(DEG[reg][0], s_), bern(DEG[reg][1], t_)).ravel(), I[reg])
                if reg == "out":
                    G[3:6, 3:6] += (1 / fl(sl.kap) - 1 / r2) * G[6:9, 6:9]
                lam = best_mu(G, np.zeros(9), 1e9, KP, 200)[1] / 2
                if lam < lo:
                    lo, at = lam, (round(z[0], 3), round(z[1], 3), pn, reg)
        if strip:
            r0 = sum((p * q_(sl.rho[m]) for m, p in sl.B0[j - len(sl.b2) + 1].items()), fmpq_poly([0]))
            r1 = r0.derivative()
            for a_ in np.linspace(c[0], c[1], 9):
                for t in np.linspace(c[2], c[3], 60):
                    e = {m: fl(vals[6 + m](q_(a_), q_(t))) for m in (0, 2, 3, 5)}
                    b, d0 = e[2] + fl(r0(q_(t))), e[0] + fl(r1(q_(t)))
                    w11 = min(w11, e[3])
                    wf = min(wf, np.linalg.eigvalsh(np.array([[e[5], b], [b, d0]]))[0])
    return "sampled slack %.5f at %s (stored key slack %.5f); sampled wall minima a11 %.2e, form %.2e" % (lo, at, float(sl.raw["slack"]), w11, wf)


def selftest():
    """exact_pd against matrices of known signature (margin a few grid units around the threshold)"""
    rng = np.random.default_rng(1)
    for _ in range(300):
        L = np.tril(rng.integers(-2**20, 2**20, (12, 12))).astype(object)
        r = int(rng.integers(6, 13))
        B = L[:, :r] @ L[:, :r].T                   # rank r, exact integers, positive semidefinite
        for add, ok in ((SHIFT + 1, True), (SHIFT, r == 12), (SHIFT - 1, None)):
            A = [[int(B[i, j]) + (add if i == j else 0) for j in range(12)] for i in range(12)]
            res = exact_pd(A)
            if ok is not None:
                need(res == (ok and (r < 12 or all(L[i, i] != 0 for i in range(12)) or add > SHIFT)), "exact_pd self test")
            elif r < 12:
                need(not res, "exact_pd accepts an indefinite matrix")
    return "exact_pd self test passed (300 integer Gram matrices, threshold sharp to one grid unit)"


# ------------------------------------------------------------------ damage tests
def witness(raw, zs, seed=0):
    """search (z,d,m,y,w') with (2) negative, confirmed by direct_lhs"""
    from scipy.optimize import minimize
    sl = Slab(0, raw)
    fl = lambda t: float(int(t.p) / int(t.q))
    best = (1e9,)
    b1, b2 = [fl(t) for t in sl.b1], [fl(t) for t in sl.full2]
    for z in zs:
        i, j = np.searchsorted(b1, z[0]) - 1, np.searchsorted(b2, z[1]) - 1
        for d in (fl(sl.dp), max(fl(sl.dm), -z[0] + 1e-6)):
            vals = [sl.poly(l, int(i), int(j)) for l in range(19)]
            r2 = z @ z
            reg = "in" if r2 < fl(sl.kap) else "out"
            pos, ent = cell_forms(sl, vals, XX + q_(d), reg, CTX.from_dict({(0, 0): q_(1 / r2)}))
            G = np.zeros((12, 12))
            zq = (q_(z[0]), q_(z[1]))
            for (r, c), p in zip(pos, ent):
                G[r, c] = G[c, r] = fl(p(*zq)) if not isinstance(p, int) else p

            def small(o):
                T = np.zeros((12, 6))
                T[:6, :6] = np.eye(6)
                T[6:9, 3:6], T[9:12, 3:6] = o[0] * np.eye(3), o[1] * np.eye(3)
                return np.linalg.eigh(T.T @ G @ T)
            for o0 in itertools.product((-1.5, -.5, 0, .5, 1.5), repeat=2):
                if small(o0)[0][0] < best[0] + .05:
                    s = minimize(lambda o: small(o)[0][0], o0, method="Nelder-Mead", options=dict(maxiter=200))
                    if s.fun < best[0]:
                        vec = small(s.x)[1][:, 0]
                        w = s.x if reg == "out" else 2 / r2 * (s.x[0] * z + s.x[1] * np.array([-z[1], z[0]]))
                        best = (s.fun, z, d, vec, w)
        if best[0] < -1e-3:
            break
    _, z, d, vec, w = best
    pw = [(a, b) for a in range(4) for b in range(4 - a)]
    dv = {(2, 0): vec[0] / 2, (1, 1): vec[1], (0, 2): vec[2] / 2, (0, 0): vec[3], (1, 0): vec[4], (0, 1): vec[5]}
    val = direct_lhs(raw, z, d, [dv.get(p, 0.0) for p in pw], w)
    return "witness z=(%.4f,%.4f) d=%.4f: LHS(2) = %.4g with |(m,y)|=1" % (z[0], z[1], d, val)


def damage():
    rows = []

    def load(k):
        return {a: b.copy() for a, b in np.load(FILES[k]).items()}

    def run(name, raw, parts, k, wit=None):
        t = time.time()
        try:
            prove_slab(k, raw, maxdepth=7, parts=parts)
            res = "ACCEPTED (!)"
        except Fail as e:
            res = "rejected: " + str(e)
        if wit is not None:
            res += " | " + witness(raw, wit)
        rows.append((name, res))
        print("%-60s %s  [%.0fs]" % (name, res, time.time() - t), flush=True)
    e = 2.0**-30
    r = load(3); r["C"][0, 5, 4] += e; run("parity: S00 one coefficient +2^-30", r, "s", 3)
    r = load(3); r["C"][3, -1, 5] += e; r["C"][3, -1, -6] += e; run("edge: S11 on z1=X1 +2^-30 (parity kept)", r, "s", 3)
    r = load(3); r["rho"][-1] = e; run("rho(X2) = 2^-30", r, "s", 3)
    r = load(3); r["b1"][3] += .01; run("inner knot moved, stored knots not", r, "s", 3)
    r = load(3); r["C"][12] = r["C"][12][:, ::-1] + 0; r["C"][12, 5, 5] += .1; r["C"][12, 5, -6] += .1
    run("A2_00 even instead of odd: matrix parity test alone", r, "x", 3)
    r = load(5); r["C"][9, :3, 6:13] -= .1; run("wall: A1_11 lowered by .1 near the wall", r, "w", 5)
    r = load(5); r["rho"] = -r["rho"]; run("wall: rho -> -rho", r, "w", 5)
    r = load(5); r["C"][6, :3, 6:13] -= .02; run("wall: A1_00 lowered by .02 near the wall", r, "w", 5)
    g = np.random.default_rng(5)

    def pts(raw, n=60, box=None):
        a = box or (float(raw["b1"][0]), 4.6, 0.0, 4.6)
        return [np.array([g.uniform(a[0], a[1]), g.uniform(a[2], a[3])]) for _ in range(n)]
    r = load(11); n = r["C"].shape[2]; r["C"][0, 6, n // 2 - 1:n // 2 + 2] += .15
    run("slab 12: S00 bump +.15 near A", r, "m", 11, pts(r, 80, (-1.5, 1.5, .02, 1.5)))
    r = load(11); r["C"][18] = -r["C"][18]; run("slab 12: omega -> -omega", r, "m", 11, pts(r))
    r = load(11); r["C"][3, 6:9, n // 2 - 3:n // 2 + 4] -= .25; run("slab 12: S11 dent -.25", r, "m", 11, pts(r, 80, (-1.5, 2, .02, 2)))
    r = load(11); r["KA2"] = np.array(16.0); run("slab 12: kappa 16 instead of 18.25", r, "m", 11, pts(r, 120))
    r = load(11); r["dm"] = np.array(2.0); run("slab 12 fields claimed for d in [2, 25/8]", r, "wm", 11, pts(r, 80))
    r = load(0); r["C"][13:15] = 0; r["C"][14] = 0; run("slab 1: A2_01 = A2_02 = 0", r, "m", 0, pts(r, 60))
    r = load(0); r["C"][1] = -r["C"][1] * 3; run("slab 1: f -> -3f", r, "m", 0, pts(r, 80))
    ok = all("ACCEPTED" not in x[1] for x in rows)
    print("all %d damaged inputs rejected: %s" % (len(rows), ok))
    return ok


def main():
    mode = sys.argv[1]
    t0 = time.time()
    if mode == "chain":
        print("CHAIN PROVED:", chain())
        return
    derive(verbose=(mode == "derive"))
    print("symbolic: D = div F; q^T(2F)q = 2*LHS(2) in both regimes; blocks beta*S; V only in -(V-1)S; wall form (4)  [%.0fs]" % (time.time() - t0), flush=True)
    if mode == "slab":
        k = int(sys.argv[2])
        try:
            st = prove_slab(k)
            print("PROVED", os.path.basename(FILES[k]), "s=%s" % S_CERT, json.dumps(st), "%.0fs" % (time.time() - t0))
        except Fail as e:
            print("NOT PROVED", os.path.basename(FILES[k]), e, "%.0fs" % (time.time() - t0))
    elif mode == "cross":
        for k in (range(12) if sys.argv[2] == "all" else [int(sys.argv[2])]):
            print("cross", k, "max relative difference %.2e, samples %s" % cross(k), flush=True)
    elif mode == "sample":
        print("sample", sys.argv[2], sample(int(sys.argv[2])))
    elif mode == "damage":
        print(selftest())
        damage()


if __name__ == "__main__":
    main()
