#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""_build_fmirror.py — FLOAT mirror of the exact box machinery.

SCREENING ONLY. Nothing computed here is ever certified or written to a
certificate: the builder uses these fast float replicas to decide WHICH
exact computation to attempt on each box; every recorded action is then
re-derived with _lib_exact rationals (and re-proved again by the
certifier). A wrong float answer can only waste time (failed exact
attempt) or grow the tree (missed prune) — never break soundness.

Mirrors: FStat (per-n float constants), FCore (BoxCore), ffloor_terms,
ffloor_kernel, fgrad, fhess, ftaylor, fkraw (Krawczyk verdict screen),
ftrace (SPD trace floor screen), fhessinv_center (float preconditioner).
"""
import math

FMOM_CACHE = {}


def fmom(e):
    if e & 1:
        return 0.0
    v = FMOM_CACHE.get(e)
    if v is None:
        v = 2.0 / (e + 1)
        FMOM_CACHE[e] = v
    return v


def fadd(A, B):
    return (A[0] + B[0], A[1] + B[1])


def fsub(A, B):
    return (A[0] - B[1], A[1] - B[0])


def fneg(A):
    return (-A[1], -A[0])


def fmul(A, B):
    p1 = A[0] * B[0]
    p2 = A[0] * B[1]
    p3 = A[1] * B[0]
    p4 = A[1] * B[1]
    lo = p1 if p1 < p2 else p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    hi = p1 if p1 > p2 else p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    return (lo, hi)


def fsq(A):
    lo, hi = A
    if lo >= 0.0:
        return (lo * lo, hi * hi)
    if hi <= 0.0:
        return (hi * hi, lo * lo)
    a, b = lo * lo, hi * hi
    return (0.0, a if a > b else b)


def fscale(A, c):
    if c >= 0.0:
        return (c * A[0], c * A[1])
    return (c * A[1], c * A[0])


def fdiv(N, D):
    if D[0] > 0.0 or D[1] < 0.0:
        c = (N[0] / D[0], N[0] / D[1], N[1] / D[0], N[1] / D[1])
        return (min(c), max(c))
    return None


def frecip(D):
    return fdiv((1.0, 1.0), D)


def fpeval(p, Xv):
    lo, hi = 0.0, 0.0
    for c in reversed(p):
        lo, hi = fadd(fmul((lo, hi), Xv), (c, c))
    return (lo, hi)


class FStat(object):
    """Float constants derived once from the exact Static."""

    def __init__(self, st):
        self.n = st.n
        self.legs = st.legsf
        self.legs_d = [[float(c) for c in p] for p in st.legs_d]
        self.kdiag = [float(c) for c in st.kdiag]
        self.kcap = float(st.kcap)
        self.mu = float(st.mu)
        self.cs = float(st.cs_floor)

    def kdiag_max(self, Xv):
        v = fpeval(self.kdiag, Xv)[1]
        return v if v < self.kcap else self.kcap


def _flinmul(P, Xv):
    out = [(0.0, 0.0)] * (len(P) + 1)
    nX = fneg(Xv)
    for i, c in enumerate(P):
        out[i] = fadd(out[i], fmul(c, nX))
        out[i + 1] = fadd(out[i + 1], c)
    return out


def _fmulp(P, Q):
    out = [(0.0, 0.0)] * (len(P) + len(Q) - 1)
    for i, a in enumerate(P):
        for j, b in enumerate(Q):
            out[i + j] = fadd(out[i + j], fmul(a, b))
    return out


def _fbilin(P, Q):
    s = (0.0, 0.0)
    for i, a in enumerate(P):
        for j, b in enumerate(Q):
            m = fmom(i + j)
            if m:
                s = fadd(s, fscale(fmul(a, b), m))
    return s


def _fsyndiv(P, Xv):
    d = len(P) - 1
    q = [(0.0, 0.0)] * d
    carry = P[d]
    for i in range(d - 1, -1, -1):
        q[i] = carry
        carry = fadd(P[i], fmul(carry, Xv))
    return q


class FCore(object):
    __slots__ = ("n", "X", "L", "momL", "N", "D", "T", "sep", "deg")

    def __init__(self, fst, fbox):
        n = fst.n
        self.n = n
        self.X = fbox
        self.sep = all(fbox[i + 1][0] - fbox[i][1] > 0.0
                       for i in range(n - 1))
        pre = [[(1.0, 1.0)]]
        for j in range(n):
            pre.append(_flinmul(pre[-1], fbox[j]))
        suf = [[(1.0, 1.0)]]
        for j in range(n - 1, -1, -1):
            suf.append(_flinmul(suf[-1], fbox[j]))
        suf.reverse()
        self.L = []
        self.momL = []
        self.N = []
        self.D = []
        self.T = []
        degenerate = False
        for k in range(n):
            Lk = _fmulp(pre[k], suf[k + 1])
            self.L.append(Lk)
            ml = []
            for i in range(n):
                s = (0.0, 0.0)
                for j, c in enumerate(Lk):
                    m = fmom(i + j)
                    if m:
                        s = fadd(s, fscale(c, m))
                ml.append(s)
            self.momL.append(ml)
            Nk = (0.0, 0.0)
            for j, c in enumerate(Lk):
                Nk = fadd(Nk, fmul(c, ml[j]))
            if Nk[0] < fst.mu:
                Nk = (fst.mu, Nk[1] if Nk[1] > fst.mu else fst.mu)
            self.N.append(Nk)
            Dk = (1.0, 1.0)
            for j in range(n):
                if j != k:
                    Dk = fmul(Dk, fsq(fsub(fbox[k], fbox[j])))
            self.D.append(Dk)
            if Dk[1] <= 0.0:
                degenerate = True
                self.T.append(None)
            elif Dk[0] > 0.0:
                self.T.append(fdiv(Nk, Dk))
            else:
                self.T.append(None)
        self.deg = degenerate


def _fkentry(fst, LP, a, b):
    s = (0.0, 0.0)
    for i in range(fst.n):
        v = fmul(LP[i][a], LP[i][b]) if a != b else fsq(LP[i][a])
        s = fadd(s, fscale(v, (2 * i + 1) * 0.5))
    return s


def _fkdmax(fst, hull):
    s = 0.0
    for i in range(fst.n):
        v = fpeval(fst.legs[i], hull)
        d = fpeval(fst.legs_d[i], hull)
        va = max(-v[0], v[1])
        da = max(-d[0], d[1])
        s += (2 * i + 1) * 0.5 * va * da
    return s


def _fhorner(p, x):
    acc = 0.0
    for c in reversed(p):
        acc = acc * x + c
    return acc


class FTight(object):
    """Float mirror of _TightCtx (fmt2 centered-form entry tightening)."""
    __slots__ = ("n", "c", "r", "PC", "PV", "PD", "kdd")

    def __init__(self, fst, Xb, LP):
        n = fst.n
        self.n = n
        self.c = [(Xb[k][0] + Xb[k][1]) * 0.5 for k in range(n)]
        self.r = [(Xb[k][1] - Xb[k][0]) * 0.5 for k in range(n)]
        self.PC = [[_fhorner(fst.legs[i], self.c[k]) for k in range(n)]
                   for i in range(n)]
        self.PV = [[max(-LP[i][k][0], LP[i][k][1]) for k in range(n)]
                   for i in range(n)]
        self.PD = [[None] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                d = fpeval(fst.legs_d[i], Xb[k])
                self.PD[i][k] = max(-d[0], d[1])
        self.kdd = {}

    def kd(self, a, b):
        v = self.kdd.get((a, b))
        if v is None:
            v = sum((2 * i + 1) * 0.5 * self.PD[i][a] * self.PV[i][b]
                    for i in range(self.n))
            self.kdd[(a, b)] = v
        return v


def _fkentry_tight(fst, LP, a, b, tc):
    """Float mirror of _kentry_tight.  Screening only: on a (numerically)
    empty intersection fall back to the product enclosure instead of
    failing — the exact side fail-closes."""
    iv = _fkentry(fst, LP, a, b)
    kc = sum((2 * i + 1) * 0.5 * tc.PC[i][a] * tc.PC[i][b]
             for i in range(fst.n))
    w = tc.r[a] * tc.kd(a, b) + tc.r[b] * tc.kd(b, a)
    lo = max(iv[0], kc - w)
    hi = min(iv[1], kc + w)
    if lo > hi:
        return iv
    return (lo, hi)


def _fpairs(fst, X, s, LP, tc=None):
    n = fst.n
    best = None
    for off in (0, 1):
        tot = 0.0
        used = [False] * n
        j = off
        while j + 1 < n:
            a, b = j, j + 1
            delta = X[b][1] - X[a][0]
            if delta < 0.0:
                return None
            if tc is not None:
                Kaa = _fkentry_tight(fst, LP, a, a, tc)
                Kbb = _fkentry_tight(fst, LP, b, b, tc)
                Kab = _fkentry_tight(fst, LP, a, b, tc)
            else:
                Kaa = _fkentry(fst, LP, a, a)
                Kbb = _fkentry(fst, LP, b, b)
                Kab = _fkentry(fst, LP, a, b)
            k2lo = fsq(Kab)[0]
            hull = (min(X[a][0], X[b][0]), max(X[a][1], X[b][1]))
            m = max(Kaa[0], Kbb[0]) - delta * _fkdmax(fst, hull)
            if m > 0.0 and m * m > k2lo:
                k2lo = m * m
            det_hi = fmul(Kaa, Kbb)[1] - k2lo
            if det_hi <= 0.0:
                return None
            pairlb = s[a] + s[b]
            tr_lo = (Kaa[0] + Kbb[0]) / det_hi
            if tr_lo > pairlb:
                pairlb = tr_lo
            tot += pairlb
            used[a] = used[b] = True
            j += 2
        for k in range(n):
            if not used[k]:
                tot += s[k]
        if best is None or tot > best:
            best = tot
    if fst.cs > best:
        best = fst.cs
    return best


def ffloor_terms(fst, fc, tight=False):
    """Float mirror of floor_terms (no early exit — cheap enough)."""
    n = fst.n
    s = []
    for k in range(n):
        if fc.D[k][1] <= 0.0:
            return None
        cand = fc.N[k][0] / fc.D[k][1]
        km = fst.kdiag_max(fc.X[k])
        if km > 0.0:
            r = 1.0 / km
            if r > cand:
                cand = r
        s.append(cand)
    LP = [[fpeval(fst.legs[i], fc.X[k]) for k in range(n)]
          for i in range(n)]
    tc = FTight(fst, fc.X, LP) if tight else None
    return _fpairs(fst, fc.X, s, LP, tc)


def ffloor_kernel(fst, fbox, tight=False):
    """Float mirror of floor_kernel."""
    n = fst.n
    s = []
    for k in range(n):
        km = fst.kdiag_max(fbox[k])
        if km <= 0.0:
            return None
        s.append(1.0 / km)
    LP = [[fpeval(fst.legs[i], fbox[k]) for k in range(n)]
          for i in range(n)]
    tc = FTight(fst, fbox, LP) if tight else None
    return _fpairs(fst, fbox, s, LP, tc)


def fgrad(fst, fc):
    n = fst.n
    X = fc.X
    G = [(0.0, 0.0) for _ in range(n)]
    for k in range(n):
        T = fc.T[k]
        if T is None:
            return None
        u = {}
        sig = (0.0, 0.0)
        for j in range(n):
            if j != k:
                uj = frecip(fsub(X[k], X[j]))
                if uj is None:
                    return None
                u[j] = uj
                sig = fadd(sig, uj)
        G[k] = fadd(G[k], fscale(fmul(T, sig), -2.0))
        for m in range(n):
            if m == k:
                continue
            Rm = _fsyndiv(fc.L[k], X[m])
            Np = (0.0, 0.0)
            for i, c in enumerate(Rm):
                Np = fadd(Np, fmul(c, fc.momL[k][i]))
            Np = fscale(Np, -2.0)
            q = fdiv(Np, fc.D[k])
            if q is None:
                return None
            G[m] = fadd(G[m], fadd(q, fscale(fmul(T, u[m]), 2.0)))
    return G


def fhess(fst, fc):
    n = fst.n
    X = fc.X
    H = [[(0.0, 0.0) for _ in range(n)] for _ in range(n)]
    for k in range(n):
        T = fc.T[k]
        if T is None:
            return None
        D = fc.D[k]
        u = {}
        sig = (0.0, 0.0)
        tau2 = (0.0, 0.0)
        for j in range(n):
            if j != k:
                uj = frecip(fsub(X[k], X[j]))
                if uj is None:
                    return None
                u[j] = uj
                sig = fadd(sig, uj)
                tau2 = fadd(tau2, fsq(uj))
        R = {}
        Np = {}
        for m in range(n):
            if m == k:
                continue
            Rm = _fsyndiv(fc.L[k], X[m])
            R[m] = Rm
            s = (0.0, 0.0)
            for i, c in enumerate(Rm):
                s = fadd(s, fmul(c, fc.momL[k][i]))
            Np[m] = fscale(s, -2.0)
        H[k][k] = fadd(H[k][k], fadd(fscale(fmul(T, fsq(sig)), 4.0),
                                     fscale(fmul(T, tau2), 2.0)))
        for m in range(n):
            if m == k:
                continue
            qm = fdiv(Np[m], D)
            if qm is None:
                return None
            v = fadd(fadd(fscale(fmul(sig, qm), -2.0),
                          fscale(fmul(fmul(T, sig), u[m]), -4.0)),
                     fscale(fmul(T, fsq(u[m])), -2.0))
            H[k][m] = fadd(H[k][m], v)
            H[m][k] = fadd(H[m][k], v)
            Npp = fscale(_fbilin(R[m], R[m]), 2.0)
            q2 = fdiv(Npp, D)
            if q2 is None:
                return None
            v = fadd(fadd(q2, fscale(fmul(u[m], qm), 4.0)),
                     fscale(fmul(T, fsq(u[m])), 6.0))
            H[m][m] = fadd(H[m][m], v)
            for p in range(m + 1, n):
                if p == k:
                    continue
                Rmp = _fsyndiv(R[m], X[p])
                intLRmp = (0.0, 0.0)
                for i, c in enumerate(Rmp):
                    intLRmp = fadd(intLRmp, fmul(c, fc.momL[k][i]))
                Nmp = fadd(fscale(_fbilin(R[m], R[p]), 2.0),
                           fscale(intLRmp, 2.0))
                q3 = fdiv(Nmp, D)
                qp = fdiv(Np[p], D)
                if q3 is None or qp is None:
                    return None
                v = fadd(fadd(q3, fscale(fmul(u[p], qm), 2.0)),
                         fadd(fscale(fmul(u[m], qp), 2.0),
                              fscale(fmul(fmul(T, u[m]), u[p]), 4.0)))
                H[m][p] = fadd(H[m][p], v)
                H[p][m] = fadd(H[p][m], v)
    return H


def ftaylor(fst, fc, Hf=None):
    """Float mirror of taylor_floor. Returns (floor, center_val_hi) or
    None."""
    n = fst.n
    X = fc.X
    c = [(iv[0] + iv[1]) * 0.5 for iv in X]
    for i in range(n - 1):
        if not (c[i] < c[i + 1]):
            return None
    cc = FCore(fst, tuple((v, v) for v in c))
    Ic = (0.0, 0.0)
    for k in range(n):
        if cc.T[k] is None:
            return None
        Ic = fadd(Ic, cc.T[k])
    g = fgrad(fst, cc)
    if g is None:
        return None
    lin = 0.0
    for i in range(n):
        wlo = X[i][0] - c[i]
        whi = X[i][1] - c[i]
        lin += min(g[i][0] * wlo, g[i][0] * whi,
                   g[i][1] * wlo, g[i][1] * whi)
    H = Hf if Hf is not None else fhess(fst, fc)
    if H is None:
        return None
    lam = None
    for i in range(n):
        row = H[i][i][0]
        for j in range(n):
            if j != i:
                a = abs(H[i][j][0])
                b = abs(H[i][j][1])
                row -= a if a > b else b
        if lam is None or row < lam:
            lam = row
    r2 = sum(max(X[i][1] - c[i], c[i] - X[i][0]) ** 2 for i in range(n))
    quad = lam * r2 * 0.5 if lam < 0.0 else 0.0
    return (Ic[0] + lin + quad, Ic[1])


def fhessinv_center(fst, fbox, free):
    """Float H^{-1} at box center restricted to free vars (screen +
    preconditioner proposal). Returns float matrix or None."""
    n = fst.n
    c = [(iv[0] + iv[1]) * 0.5 for iv in fbox]
    for i in range(n - 1):
        if not (c[i] < c[i + 1]):
            return None
    cc = FCore(fst, tuple((v, v) for v in c))
    H = fhess(fst, cc)
    if H is None:
        return None
    d = len(free)
    M = [[H[free[i]][free[j]][0] for j in range(d)]
         + [1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
    for col in range(d):
        piv = max(range(col, d), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(d):
            if r != col and M[r][col]:
                f0 = M[r][col]
                M[r] = [a - f0 * b for a, b in zip(M[r], M[col])]
    return [[M[i][d + j] for j in range(d)] for i in range(d)]


def fkraw(fst, fc, free, Cf):
    """Float mirror of the Krawczyk verdict. Returns 'empty' | 'inside' |
    'none' (screen only)."""
    d = len(free)
    X = fc.X
    y = [(X[f][0] + X[f][1]) * 0.5 for f in free]
    ybox = list(X)
    for idx, f in enumerate(free):
        ybox[f] = (y[idx], y[idx])
    yc = FCore(fst, tuple(ybox))
    if not yc.sep:
        return "none"
    gy_full = fgrad(fst, yc)
    if gy_full is None:
        return "none"
    gy = [gy_full[f] for f in free]
    Hf = fhess(fst, fc)
    if Hf is None:
        return "none"
    H = [[Hf[a][b] for b in free] for a in free]
    inside = True
    for i in range(d):
        acc = (0.0, 0.0)
        for j in range(d):
            acc = fadd(acc, fscale(gy[j], Cf[i][j]))
        Ki = fsub((y[i], y[i]), acc)
        for j in range(d):
            m = (0.0, 0.0)
            for l in range(d):
                m = fadd(m, fscale(H[l][j], Cf[i][l]))
            eij = (1.0, 1.0) if i == j else (0.0, 0.0)
            m = fsub(eij, m)
            dj = fsub(X[free[j]], (y[j], y[j]))
            Ki = fadd(Ki, fmul(m, dj))
        f0 = free[i]
        if Ki[1] < X[f0][0] or Ki[0] > X[f0][1]:
            return "empty"
        if not (X[f0][0] < Ki[0] and Ki[1] < X[f0][1]):
            inside = False
    return "inside" if inside else "none"


def ftrace(fst, fbox):
    """Float mirror of trace_floor: 2 tr(Y) - sup tr(YKY) with Y from the
    float center inverse. Returns float or None."""
    n = fst.n
    c = [(b[0] + b[1]) * 0.5 for b in fbox]
    eps = 1e-9
    for i in range(1, n):
        if c[i] <= c[i - 1] + eps:
            c[i] = c[i - 1] + eps
    lf = fst.legs
    V = []
    for i in range(n):
        row = []
        for a in range(n):
            acc = 0.0
            for co in reversed(lf[i]):
                acc = acc * c[a] + co
            row.append(acc)
        V.append(row)
    K = [[sum((2 * i + 1) * 0.5 * V[i][a] * V[i][b] for i in range(n))
          for b in range(n)] for a in range(n)]
    A = [K[r][:] + [1.0 if r2 == r else 0.0 for r2 in range(n)]
         for r in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) < 1e-300:
            return None
        A[col], A[piv] = A[piv], A[col]
        dv = A[col][col]
        A[col] = [v / dv for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0.0:
                f0 = A[r][col]
                A[r] = [v - f0 * w for v, w in zip(A[r], A[col])]
    Y = [[(A[a][n + b] + A[b][n + a]) * 0.5 for b in range(n)]
         for a in range(n)]
    if any(not math.isfinite(Y[a][b]) for a in range(n) for b in range(n)):
        return None
    M = [[sum(Y[a][k] * Y[k][b] for k in range(n)) for b in range(n)]
         for a in range(n)]
    LP = [[fpeval(fst.legs[i], fbox[a]) for a in range(n)]
          for i in range(n)]
    hi = 0.0
    for a in range(n):
        hi += fscale(_fkentry(fst, LP, a, a), M[a][a])[1]
        for b in range(a + 1, n):
            hi += fscale(_fkentry(fst, LP, a, b), 2.0 * M[a][b])[1]
    T = sum(Y[a][a] for a in range(n))
    fl = 2.0 * T - hi
    if hi > 0.0 and T > 0.0:
        fl2 = T * T / hi
        if fl2 > fl:
            fl = fl2
    return fl
