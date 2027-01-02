#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""_lib_exact.py — C6 engine exact core (Erdős #1131). EXACT-ONLY module:
every function here uses Fraction / int arithmetic with OUTWARD rounding where
enclosures are produced. Imported by both builders (which may add floats for
search ordering only) and certifiers (fail-closed). No floats participate in
any certified quantity.

Objective: I(x_1..x_n) = ∫_{-1}^{1} Σ_k l_k(t)² dt, nodes -1 ≤ x_1 < ... < x_n ≤ 1.

Mathematical facts used (each re-verified by _certify_controls.py):
 (F1) partition of unity Σ l_k ≡ 1.
 (F2) monic floor: monic p of degree d has ∫_{-1}^{1} p² ≥ MU[d]
      = (2/(2d+1))·(2^d (d!)² / (2d)!)², the squared L² norm of the monic
      Legendre polynomial (orthogonal projection argument).
 (F3) Christoffel–Darboux floor: deg l_k ≤ n-1, l_k(x_k)=1 ⇒
      ∫ l_k² ≥ 1/K_{n-1}(x_k,x_k), K_{n-1}(x,y) = Σ_{i<n} P_i(x)P_i(y)(2i+1)/2.
 (F4) Gram identity: G_{jk} := ∫ l_j l_k = (K^{-1})_{jk} where
      K_{jk} = K_{n-1}(x_j,x_k). Hence I = tr(K^{-1}) and for any index block
      B: Σ_{k∈B,j∈B} pattern ⇒ tr((K^{-1})_{BB}) ≥ tr((K_{BB})^{-1})
      (Schur complement / principal-submatrix inequality for PD matrices).
      Used for the adjacent-pair floor tr2 = (K_jj+K_kk)/(K_jjK_kk-K_jk²).
 (F5) reflection invariance I(x) = I(-x reversed) ⇒ WLOG x_1 + x_n ≤ 0.
 (F6) mean value / Taylor with Lagrange remainder on separated boxes (I is a
      rational function, smooth where nodes stay distinct).

Derivative formulas (T_k = N_k/D_k, N_k = ∫ L_k², L_k = Π_{j≠k}(t-x_j),
D_k = Π_{j≠k}(x_k-x_j)²; u_j = 1/(x_k-x_j), σ = Σ u_j, τ2 = Σ u_j²;
R_m = L_k/(t-x_m), R_mp = L_k/((t-x_m)(t-x_p)); N'_m = ∂N_k/∂x_m = -2∫L_k R_m,
N''_mm = 2∫R_m², N''_mp = 2∫R_m R_p + 2∫L_k R_mp):
  ∂T/∂x_k   = -2 T σ
  ∂T/∂x_m   = N'_m/D + 2 T u_m                       (m ≠ k)
  ∂²T/∂x_k² = 4 T σ² + 2 T τ2
  ∂²T/∂x_k∂x_m = -2 σ N'_m/D - 4 T σ u_m - 2 T u_m²  (m ≠ k)
  ∂²T/∂x_m² = N''_mm/D + 4 u_m N'_m/D + 6 T u_m²     (m ≠ k)
  ∂²T/∂x_m∂x_p = N''_mp/D + 2 u_p N'_m/D + 2 u_m N'_p/D + 4 T u_m u_p
All verified against an independent univariate-polynomial path in controls.
"""

from fractions import Fraction as PyF

# Exact rational backend.  gmpy2.mpq is GMP-backed exact rational
# arithmetic (~6.5x faster on the box-floor workload, benchmarked
# 2026-08-12, values bit-identical to Fraction on the same code path;
# float(mpq) verified correctly-rounded on 200k adversarial cases).
# Pure-Python Fraction remains a drop-in fallback.  Soundness is
# unaffected either way: both are exact rationals.
try:
    from gmpy2 import mpq as F
    _RAT_TYPES = (type(F(0)), PyF)
except ImportError:                       # pragma: no cover
    F = PyF
    _RAT_TYPES = (PyF,)

ZERO = F(0)
ONE = F(1)
COMP_BITS = 120          # outward dyadic compression resolution


def limden(v, maxden):
    """Deterministic best-rational approximation with denominator
    <= maxden, identical to Fraction.limit_denominator (computed via
    Fraction for bit-exact reproducibility), returned as an F."""
    q = PyF(v).limit_denominator(maxden)
    return F(q.numerator, q.denominator)


class CertFail(Exception):
    """Fail-closed abort."""


# ---------------------------------------------------------------------------
# exact polynomial helpers (dense Fraction coeff lists, index = degree)
# ---------------------------------------------------------------------------

def pmul(p, q):
    out = [ZERO] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    out[i + j] += a * b
    return out


def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else ZERO) + (q[i] if i < len(q) else ZERO)
            for i in range(n)]


def peval(p, x):
    acc = ZERO
    for c in reversed(p):
        acc = acc * x + c
    return acc


def pdiff(p):
    return [F(i) * p[i] for i in range(1, len(p))] or [ZERO]


def pint_sym(p):
    """∫_{-1}^{1} p(t) dt exactly."""
    return sum((F(2, i + 1) * c for i, c in enumerate(p) if i % 2 == 0), ZERO)


def mom(e):
    """∫_{-1}^{1} t^e dt."""
    return F(2, e + 1) if e % 2 == 0 else ZERO


# ---------------------------------------------------------------------------
# Legendre machinery (exact)
# ---------------------------------------------------------------------------

_LEG_CACHE = {}


def legendre(i):
    """Exact Legendre P_i via recurrence (i+1)P_{i+1}=(2i+1)xP_i - iP_{i-1}."""
    if i in _LEG_CACHE:
        return _LEG_CACHE[i]
    if i == 0:
        p = [ONE]
    elif i == 1:
        p = [ZERO, ONE]
    else:
        a = pmul([ZERO, F(2 * i - 1, i)], legendre(i - 1))
        b = [F(i - 1, i) * c for c in legendre(i - 2)]
        p = padd(a, [-c for c in b])
    _LEG_CACHE[i] = p
    return p


def monic_floor(d):
    """MU[d] = min over monic degree-d p of ∫_{-1}^{1} p² (see F2)."""
    if d == 0:
        return F(2)
    lead = legendre(d)[d]                     # (2d)! / (2^d (d!)²)
    return F(2, 2 * d + 1) / (lead * lead)


def kdiag_poly(n):
    """K_{n-1}(x,x) = Σ_{i<n} P_i(x)² (2i+1)/2 as exact polynomial."""
    p = [ZERO]
    for i in range(n):
        p = padd(p, [F(2 * i + 1, 2) * c for c in pmul(legendre(i),
                                                       legendre(i))])
    return p


def bern_max_ub(p, a, b, depth):
    """Certified upper bound on max of polynomial p over [a,b] via Bernstein
    coefficient hull with dyadic subdivision to given depth. Exact rational.
    Soundness: on [a,b], p(x) = Σ b_j B_j(x) with B_j ≥ 0, Σ B_j = 1, hence
    p ≤ max b_j. Subdivision only tightens."""
    d = len(p) - 1
    # Taylor shift to [0,1]: q(u) = p(a + (b-a)u)
    best = None
    stack = [(a, b, depth)]
    # binomials
    C = [[0] * (d + 1) for _ in range(d + 1)]
    for i in range(d + 1):
        C[i][0] = 1
        for j in range(1, i + 1):
            C[i][j] = C[i - 1][j - 1] + (C[i - 1][j] if j <= i - 1 else 0)
    while stack:
        lo, hi, dep = stack.pop()
        if dep > 0:
            mid = (lo + hi) / 2
            stack.append((lo, mid, 0))
            stack.append((mid, hi, 0))
            # deeper subdivision only near ends where extrema live is a
            # refinement choice; uniform depth keeps this simple:
            if dep > 1:
                stack.pop()
                stack.pop()
                stack.append((lo, mid, dep - 1))
                stack.append((mid, hi, dep - 1))
            continue
        w = hi - lo
        # q coefficients: q_i = Σ_{m≥i} p_m C(m,i) lo^{m-i} w^i
        q = []
        for i in range(d + 1):
            s = ZERO
            for m in range(i, d + 1):
                if p[m]:
                    s += p[m] * C[m][i] * (lo ** (m - i))
            q.append(s * (w ** i))
        bmax = None
        for j in range(d + 1):
            s = ZERO
            for i in range(j + 1):
                if q[i]:
                    s += q[i] * F(C[j][i], C[d][i])
            if bmax is None or s > bmax:
                bmax = s
        if best is None or bmax > best:
            best = bmax
    return best


# ---------------------------------------------------------------------------
# gates + exact evaluator (general n)
# ---------------------------------------------------------------------------

def validate_nodes(nodes):
    xs = tuple(nodes)
    if len(xs) < 2:
        raise ValueError("need at least 2 nodes")
    out = []
    for v in xs:
        if isinstance(v, bool):
            raise ValueError("bool node rejected: %r" % (v,))
        if isinstance(v, int):
            v = F(v)
        elif isinstance(v, _RAT_TYPES):
            v = F(v)
        else:
            raise ValueError("non-rational node rejected: %r (%s)"
                             % (v, type(v).__name__))
        if not (F(-1) <= v <= F(1)):
            raise ValueError("node outside [-1,1]: %r" % (v,))
        out.append(v)
    for a, b in zip(out, out[1:]):
        if not (a < b):
            raise ValueError("nodes not strictly increasing: %r >= %r"
                             % (a, b))
    return tuple(out)


def I_exact(nodes):
    """Exact rational I via per-k polynomial route (prefix/suffix products)."""
    xs = validate_nodes(nodes)
    n = len(xs)
    pre = [[ONE]]
    for j in range(n):
        pre.append(pmul(pre[-1], [-xs[j], ONE]))
    suf = [[ONE]]
    for j in range(n - 1, -1, -1):
        suf.append(pmul(suf[-1], [-xs[j], ONE]))
    suf.reverse()
    total = ZERO
    for k in range(n):
        L = pmul(pre[k], suf[k + 1])          # Π_{j≠k}(t - x_j)
        D = peval(L, xs[k])                   # Π_{j≠k}(x_k - x_j)
        total += pint_sym(pmul(L, L)) / (D * D)
    return total


def I_gram_exact(nodes):
    """Independent path: I = tr(K^{-1}), K_{jk} = K_{n-1}(x_j,x_k) (F4).
    Exact Fraction Gauss–Jordan inverse trace. Control use only."""
    xs = validate_nodes(nodes)
    n = len(xs)
    P = [legendre(i) for i in range(n)]
    V = [[peval(P[i], x) for x in xs] for i in range(n)]
    K = [[sum(F(2 * i + 1, 2) * V[i][a] * V[i][b] for i in range(n))
          for b in range(n)] for a in range(n)]
    # Gauss-Jordan
    A = [row[:] + [ONE if r == c else ZERO for c in range(n)]
         for r, row in enumerate(K)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise CertFail("K matrix singular — degenerate nodes slipped gate")
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [c / pv for c in A[col]]
        for r in range(n):
            if r != col and A[r][col]:
                f = A[r][col]
                A[r] = [a - f * b for a, b in zip(A[r], A[col])]
    return sum(A[i][n + i] for i in range(n))


def certify_value_claim(nodes, claimed):
    if isinstance(claimed, bool) or not isinstance(
            claimed, (int,) + _RAT_TYPES):
        return False
    return I_exact(nodes) == claimed


# ---------------------------------------------------------------------------
# exact interval arithmetic with outward dyadic compression
# ---------------------------------------------------------------------------

def ival(x):
    return (x, x)


def iadd(A, B):
    return (A[0] + B[0], A[1] + B[1])


def isub(A, B):
    return (A[0] - B[1], A[1] - B[0])


def ineg(A):
    return (-A[1], -A[0])


def imul(A, B):
    p1, p2, p3, p4 = A[0] * B[0], A[0] * B[1], A[1] * B[0], A[1] * B[1]
    return (min(p1, p2, p3, p4), max(p1, p2, p3, p4))


def isq(A):
    lo, hi = A
    if lo >= 0:
        return (lo * lo, hi * hi)
    if hi <= 0:
        return (hi * hi, lo * lo)
    return (ZERO, max(lo * lo, hi * hi))


def iscale(A, c):
    if c >= 0:
        return (c * A[0], c * A[1])
    return (c * A[1], c * A[0])


def idiv(N, D):
    """Fail-closed: denominator must be sign-definite."""
    if D[0] > 0 or D[1] < 0:
        c = (N[0] / D[0], N[0] / D[1], N[1] / D[0], N[1] / D[1])
        return (min(c), max(c))
    raise CertFail("idiv: denominator interval contains 0")


def irecip(D):
    return idiv((ONE, ONE), D)


def _floor_dy(x, bits):
    return F((x.numerator << bits) // x.denominator, 1 << bits)


def _ceil_dy(x, bits):
    return F(-((-x.numerator << bits) // x.denominator), 1 << bits)


def icomp(A, bits=COMP_BITS):
    """Outward dyadic compression: enclosure only widens; caps bit growth."""
    return (_floor_dy(A[0], bits), _ceil_dy(A[1], bits))


def ipt_comp(x, bits=COMP_BITS):
    """Point → thin dyadic enclosure."""
    return (_floor_dy(x, bits), _ceil_dy(x, bits))


def ihull(A, B):
    return (min(A[0], B[0]), max(A[1], B[1]))


def iwidth(A):
    return A[1] - A[0]


def ipeval(p, X):
    """Interval Horner of exact-coefficient polynomial at interval X."""
    acc = (ZERO, ZERO)
    for c in reversed(p):
        acc = iadd(imul(acc, X), (c, c))
    return acc


# ---------------------------------------------------------------------------
# per-n static data
# ---------------------------------------------------------------------------

class Static(object):
    """Exact per-n constants: Legendre values, K-diagonal poly, its certified
    global max (KCAP), monic floor MU for degree n-1, C-S floor."""

    def __init__(self, n):
        self.n = n
        self.legs = [legendre(i) for i in range(n)]
        self.legs_d = [pdiff(p) for p in self.legs]
        self.kdiag = kdiag_poly(n)
        self.kcap = bern_max_ub(self.kdiag, F(-1), F(1), 5)
        self.mu = monic_floor(n - 1)
        # C-S floor: I ≥ (Σ_k ∫l_k)²/(n·2) = 4/(2n) = 2/n (by QM-AM + F1)
        self.cs_floor = F(2, n)

    def kdiag_max(self, X):
        """Certified upper bound of K_{n-1}(x,x) for x ∈ X."""
        v = ipeval(self.kdiag, X)[1]
        return v if v < self.kcap else self.kcap

    @property
    def legsf(self):
        """Float Legendre coefficients (lazy; used only to build Y matrices
        whose quality — never soundness — depends on them)."""
        if not hasattr(self, "_legsf"):
            self._legsf = [[float(c) for c in p] for p in self.legs]
        return self._legsf


# ---------------------------------------------------------------------------
# box machinery
# ---------------------------------------------------------------------------

def contract_box(box, wlog):
    """Weak-order closure + (optional) WLOG x_1+x_n ≤ 0. None if empty."""
    n = len(box)
    los = [iv[0] for iv in box]
    his = [iv[1] for iv in box]
    for _ in range(2):
        for i in range(1, n):
            if los[i] < los[i - 1]:
                los[i] = los[i - 1]
        for i in range(n - 2, -1, -1):
            if his[i] > his[i + 1]:
                his[i] = his[i + 1]
        if wlog:
            if his[0] > -los[n - 1]:
                his[0] = -los[n - 1]
            if his[n - 1] > -los[0]:
                his[n - 1] = -los[0]
    for i in range(n):
        if los[i] > his[i]:
            return None
    return tuple((los[i], his[i]) for i in range(n))


def separated(box):
    return all(box[i + 1][0] - box[i][1] > 0 for i in range(len(box) - 1))


def strictly_interior(box):
    return box[0][0] > F(-1) and box[-1][1] < F(1)


class BoxCore(object):
    """Shared per-box quantities for bounds/gradient/Hessian, all enclosures.
    Only valid fields are populated; degenerate boxes flagged."""

    __slots__ = ("n", "X", "deg", "L", "momL", "N", "D", "T", "sep")

    def __init__(self, st, box):
        n = st.n
        self.n = n
        self.X = box
        self.sep = separated(box)
        # prefix/suffix interval polynomials of Π(t - x_j)
        pre = [[(ONE, ONE)]]
        for j in range(n):
            pre.append(_ip_linmul(pre[-1], box[j]))
        suf = [[(ONE, ONE)]]
        for j in range(n - 1, -1, -1):
            suf.append(_ip_linmul(suf[-1], box[j]))
        suf.reverse()
        self.L = []
        self.momL = []
        self.N = []
        self.D = []
        self.T = []
        degenerate = False
        for k in range(n):
            Lk = _ip_mul(pre[k], suf[k + 1])
            Lk = [icomp(c) for c in Lk]
            self.L.append(Lk)
            # momL[i] = ∫ L_k(t) t^i dt, i = 0..n-1
            ml = []
            for i in range(n):
                s = (ZERO, ZERO)
                for j, c in enumerate(Lk):
                    m = mom(i + j)
                    if m:
                        s = iadd(s, iscale(c, m))
                ml.append(icomp(s))
            self.momL.append(ml)
            # N_k = ∫L² = Σ_j L_j · momL[j]; floor at monic MU (F2)
            Nk = (ZERO, ZERO)
            for j, c in enumerate(Lk):
                Nk = iadd(Nk, imul(c, ml[j]))
            Nk = icomp(Nk)
            if Nk[1] < st.mu:
                raise CertFail("N upper < monic floor — enclosure bug")
            Nk = (Nk[0] if Nk[0] > st.mu else st.mu, Nk[1])
            self.N.append(Nk)
            Dk = (ONE, ONE)
            for j in range(n):
                if j != k:
                    Dk = imul(Dk, isq(isub(box[k], box[j])))
            Dk = icomp(Dk)
            self.D.append(Dk)
            if Dk[1] <= 0:
                degenerate = True
                self.T.append(None)
            elif Dk[0] > 0:
                self.T.append(icomp(idiv(Nk, Dk)))
            else:
                self.T.append(None)      # unbounded above; floor via N/D_hi
        self.deg = degenerate


def _ip_linmul(P, X):
    """Interval-coeff poly times (t - X)."""
    out = [(ZERO, ZERO)] * (len(P) + 1)
    nX = ineg(X)
    for i, c in enumerate(P):
        out[i] = iadd(out[i], imul(c, nX))
        out[i + 1] = iadd(out[i + 1], c)
    return out


def _ip_mul(P, Q):
    out = [(ZERO, ZERO)] * (len(P) + len(Q) - 1)
    for i, a in enumerate(P):
        for j, b in enumerate(Q):
            out[i + j] = iadd(out[i + j], imul(a, b))
    return out


def _ip_bilin(P, Q):
    """∫ P(t) Q(t) dt for interval-coeff polys via Hankel moments."""
    s = (ZERO, ZERO)
    for i, a in enumerate(P):
        for j, b in enumerate(Q):
            m = mom(i + j)
            if m:
                s = iadd(s, iscale(imul(a, b), m))
    return s


def _syndiv(P, X):
    """Quotient enclosure of P(t)/(t - x) for x ∈ X (exact division for each
    fixed x; interval propagation is an enclosure of the true quotient)."""
    d = len(P) - 1
    q = [(ZERO, ZERO)] * d
    carry = P[d]
    for i in range(d - 1, -1, -1):
        q[i] = carry
        carry = iadd(P[i], imul(carry, X))
    return q


# ---------------------------------------------------------------------------
# floors (bulk value bounds)
# ---------------------------------------------------------------------------

def floor_terms(st, core, early=None, tight=False):
    """Per-term floors s_k = max(N_lo/D_hi, 1/Kmax(X_k)) (F2+F3), summed with
    adjacent-pair 2x2 Gram upgrades (F4). Returns (floor, LPvals) where
    LPvals[i][k] = interval of P_i(x_k) (cached for pair floor).
    +∞ (None) if box entirely degenerate. If early is given and the plain
    per-term sum already reaches it, returns (sum, None) without the pair
    stage (sound: pair stage only increases the floor)."""
    n = st.n
    X = core.X
    s = []
    for k in range(n):
        if core.D[k][1] <= 0:
            return None, None
        cand = core.N[k][0] / core.D[k][1]
        km = st.kdiag_max(X[k])
        if km > 0:
            r = ONE / km
            if r > cand:
                cand = r
        s.append(cand)
    if early is not None:
        tot = sum(s)
        if tot >= early:
            return tot, None
    # Legendre value cache
    LP = [[ipeval(st.legs[i], X[k]) for k in range(n)] for i in range(n)]
    tc = _TightCtx(st, X, LP) if tight else None
    # adjacent-pair floors (coalescence-sharpened), both pairings
    best = None
    for off in (0, 1):
        tot = ZERO
        used = [False] * n
        j = off
        while j + 1 < n:
            pairlb = _pair_floor(st, X, LP, s, j, j + 1, tc)
            if pairlb is None:
                return None, LP          # entire pair region coalescent
            tot += pairlb
            used[j] = used[j + 1] = True
            j += 2
        for k in range(n):
            if not used[k]:
                tot += s[k]
        if best is None or tot > best:
            best = tot
    if st.cs_floor > best:
        best = st.cs_floor
    return best, LP


def _kentry(st, LP, a, b):
    s = (ZERO, ZERO)
    for i in range(st.n):
        v = imul(LP[i][a], LP[i][b]) if a != b else isq(LP[i][a])
        s = iadd(s, iscale(v, F(2 * i + 1, 2)))
    return s


def _kd_abs_max(st, hull):
    """Certified upper bound of |∂K_{n-1}(x,y)/∂y| (= |∂/∂x| by symmetry
    of the coefficient formula) for x, y ∈ hull."""
    s = ZERO
    for i in range(st.n):
        v = ipeval(st.legs[i], hull)
        d = ipeval(st.legs_d[i], hull)
        va = max(-v[0], v[1])
        da = max(-d[0], d[1])
        s += F(2 * i + 1, 2) * va * da
    return s


class _TightCtx(object):
    """Per-box cache for the centered-form (mean-value) K-entry
    tightening (fmt2 floors): exact Legendre values at the box centers
    plus certified sup|P_i| / sup|P_i'| per coordinate.  Measured on the
    n=6 frontier (run_lb_diag_n6.log, 25 boxes): lifts the worst pair
    floor 0.94 -> 1.22 and the mean 1.12 -> 1.57; 3x3 principal-block
    bounds were also prototyped and NEVER beat pairs+singles on any
    frontier box (dead end, 2026-08-12) — hence pairs only."""
    __slots__ = ("n", "c", "r", "PC", "PV", "PD", "kdd")

    def __init__(self, st, Xb, LP):
        n = st.n
        self.n = n
        self.c = [(Xb[k][0] + Xb[k][1]) / 2 for k in range(n)]
        self.r = [(Xb[k][1] - Xb[k][0]) / 2 for k in range(n)]
        self.PC = [[peval(st.legs[i], self.c[k]) for k in range(n)]
                   for i in range(n)]
        self.PV = [[max(-LP[i][k][0], LP[i][k][1]) for k in range(n)]
                   for i in range(n)]
        self.PD = [[None] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                d = ipeval(st.legs_d[i], Xb[k])
                self.PD[i][k] = max(-d[0], d[1])
        self.kdd = {}

    def kd(self, a, b):
        """Certified sup over the box of |∂/∂x_a K_{n-1}(x_a, x_b)|."""
        v = self.kdd.get((a, b))
        if v is None:
            v = sum((F(2 * i + 1, 2) * self.PD[i][a] * self.PV[i][b]
                     for i in range(self.n)), ZERO)
            self.kdd[(a, b)] = v
        return v


def _kentry_tight(st, LP, a, b, tc):
    """fmt2 entry enclosure: intersection of the per-polynomial product
    enclosure of K_ab with the centered (mean-value) enclosure
    K(c_a, c_b) ± (r_a·sup|∂1K| + r_b·sup|∂2K|).  For a == b the square
    X_a × X_a contains the diagonal, so the bivariate enclosure is valid
    for K(x, x) as well.  Both forms enclose the same function on the
    same box; an empty intersection is an implementation bug -> fail
    closed."""
    iv = _kentry(st, LP, a, b)
    kc = sum((F(2 * i + 1, 2) * tc.PC[i][a] * tc.PC[i][b]
              for i in range(st.n)), ZERO)
    w = tc.r[a] * tc.kd(a, b) + tc.r[b] * tc.kd(b, a)
    lo = kc - w
    hi = kc + w
    if iv[0] > lo:
        lo = iv[0]
    if iv[1] < hi:
        hi = iv[1]
    if lo > hi:
        raise CertFail("tight K-entry enclosures disjoint")
    return (lo, hi)


def _pair_floor(st, X, LP, s, a, b, tc=None):
    """Adjacent-pair 2x2 Gram-block floor: max(s_a+s_b,
    (Kaa_lo+Kbb_lo)/det_hi), with det_hi sharpened by the coalescence
    bound: for ordered x_a < x_b in the box, x_b - x_a <= delta =
    X_b.hi - X_a.lo, and by the mean value theorem in one kernel argument
    Kab >= max(Kaa, Kbb)_lo - delta*M with M = sup|∂K| on the pair hull;
    when that is positive, Kab^2 >= m^2 pushes det_hi toward 0 and the
    floor toward the true coalescence blow-up ~ 1/(delta*M).
    Returns None when no admissible configuration exists in the pair
    (det_hi <= 0 or delta < 0)."""
    delta = X[b][1] - X[a][0]
    if delta < 0:
        return None
    if tc is not None:
        Kaa = _kentry_tight(st, LP, a, a, tc)
        Kbb = _kentry_tight(st, LP, b, b, tc)
        Kab = _kentry_tight(st, LP, a, b, tc)
    else:
        Kaa = _kentry(st, LP, a, a)
        Kbb = _kentry(st, LP, b, b)
        Kab = _kentry(st, LP, a, b)
    k2lo = isq(Kab)[0]
    hull = (min(X[a][0], X[b][0]), max(X[a][1], X[b][1]))
    Mh = _kd_abs_max(st, hull)
    m = max(Kaa[0], Kbb[0]) - delta * Mh
    if m > 0 and m * m > k2lo:
        k2lo = m * m
    det_hi = imul(Kaa, Kbb)[1] - k2lo
    if det_hi <= 0:
        return None
    pairlb = s[a] + s[b]
    tr_lo = (Kaa[0] + Kbb[0]) / det_hi
    if tr_lo > pairlb:
        pairlb = tr_lo
    return pairlb


def floor_kernel(st, box, early=None, tight=False):
    """Kernel-only exact floor — needs NO BoxCore (cheap): per-term
    Christoffel floors 1/Kmax(X_k) (F3) with adjacent-pair 2x2 Gram-block
    upgrades (F4) and the C-S floor.  Always <= floor_terms on the same box
    (floor_terms per-term cand includes max with N_lo/D_hi), so any claim
    this floor certifies, floor_terms would too.  Returns None only when a
    principal 2x2 minor is nonpositive throughout the box (certified: no
    admissible configuration)."""
    n = st.n
    s = []
    for k in range(n):
        km = st.kdiag_max(box[k])
        if km <= 0:
            return None                      # defensive; K(x,x) >= 1/2
        s.append(ONE / km)
    if early is not None and sum(s) >= early:
        return sum(s)
    LP = [[ipeval(st.legs[i], box[k]) for k in range(n)] for i in range(n)]
    tc = _TightCtx(st, box, LP) if tight else None
    best = None
    for off in (0, 1):
        tot = ZERO
        used = [False] * n
        j = off
        while j + 1 < n:
            pairlb = _pair_floor(st, box, LP, s, j, j + 1, tc)
            if pairlb is None:
                return None
            tot += pairlb
            used[j] = used[j + 1] = True
            j += 2
        for k in range(n):
            if not used[k]:
                tot += s[k]
        if best is None or tot > best:
            best = tot
    if st.cs_floor > best:
        best = st.cs_floor
    return best


def trace_floor(st, box):
    """SPD trace floor (valid on ANY box, wide or narrow, separated or not).

    For every ADMISSIBLE configuration x in the box (strictly increasing
    nodes), the kernel matrix K(x)_{jk} = K_{n-1}(x_j, x_k) is symmetric
    positive definite (K = ΦΦ^T with Φ the generalized Vandermonde of the
    orthonormal Legendre basis, invertible at distinct nodes), and
    I(x) = tr(K(x)^{-1})  (identity F4, controlled by A1).  For ANY
    symmetric rational matrix Y,
        (Y - K^{-1}) K (Y - K^{-1}) ⪰ 0   =>   K^{-1} ⪰ 2Y - YKY,
    hence  I(x) >= 2 tr(Y) - tr(Y K(x) Y).  We take Y ≈ K(center)^{-1}
    (deterministic float Gauss-Jordan, dyadic-rounded, symmetrized) and
    bound tr(Y K(x) Y) = Σ_{a,b} K(x)_{ab} (Y²)_{ab} from above by exact
    interval arithmetic.  The bound is tangent to I at the center (its
    K-derivative matches -K^{-1} dK K^{-1} there), so it is second-order
    tight in the box width, yet needs no separation and no Hessians.

    Y quality affects only tightness, never soundness.  Y is a
    deterministic pure function of the box (IEEE-double Horner + GJ with
    partial pivoting, then exact dyadic rounding), so builder and
    certifier reproduce it bit-identically.  Returns a Fraction floor,
    or None when the float inverse is unavailable (never unsound)."""
    n = st.n
    # deterministic center with a separation nudge (any center is legal)
    c = [float(b[0] + b[1]) / 2.0 for b in box]
    eps = 1e-9
    for i in range(1, n):
        if c[i] <= c[i - 1] + eps:
            c[i] = c[i - 1] + eps
    # float kernel matrix at center
    lf = st.legsf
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
    # float Gauss-Jordan with partial pivoting (deterministic)
    A = [K[r][:] + [1.0 if r2 == r else 0.0 for r2 in range(n)]
         for r in range(n)]
    for col in range(n):
        piv, pv = None, 0.0
        for r in range(col, n):
            if abs(A[r][col]) > pv:
                piv, pv = r, abs(A[r][col])
        if piv is None or pv < 1e-300:
            return None
        A[col], A[piv] = A[piv], A[col]
        d = A[col][col]
        A[col] = [v / d for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0.0:
                f0 = A[r][col]
                A[r] = [v - f0 * w for v, w in zip(A[r], A[col])]
    try:
        Yf = [[limden(A[r][n + s2], 1 << 26)
               for s2 in range(n)] for r in range(n)]
    except (OverflowError, ValueError):
        return None
    # exact symmetrization and M = Y²
    Y = [[(Yf[a][b] + Yf[b][a]) / 2 for b in range(n)] for a in range(n)]
    M = [[sum(Y[a][k] * Y[k][b] for k in range(n)) for b in range(n)]
         for a in range(n)]
    # interval Legendre values on the box
    LP = [[icomp(ipeval(st.legs[i], box[a])) for a in range(n)]
          for i in range(st.n)]
    # upper bound of tr(YKY) = Σ_ab K_ab M_ab   (M symmetric)
    hi = ZERO
    for a in range(n):
        hi += iscale(_kentry(st, LP, a, a), M[a][a])[1]
        for b in range(a + 1, n):
            hi += iscale(_kentry(st, LP, a, b), 2 * M[a][b])[1]
    T = sum(Y[a][a] for a in range(n))
    fl = 2 * T - hi
    # scaled variant: Y -> aY gives floor 2a*T - a^2*S for any fixed
    # rational a; with a = T/S_hi (S_hi = certified upper bound hi > 0)
    # the floor is T^2/S_hi, which >= 2T - hi by AM-GM and degrades like
    # 1/S instead of linearly on wide boxes.  Both are sound; take max.
    if hi > 0 and T > 0:
        fl2 = T * T / hi
        if fl2 > fl:
            fl = fl2
    return _floor_dy(fl, COMP_BITS)


# ---------------------------------------------------------------------------
# gradient / Hessian enclosures (separated boxes only)
# ---------------------------------------------------------------------------

def grad_enclosure(st, core):
    """G[m] ∋ ∂I/∂x_m over the box; requires separated box (fail-closed)."""
    n = st.n
    if not core.sep:
        raise CertFail("gradient on non-separated box")
    X = core.X
    G = [(ZERO, ZERO) for _ in range(n)]
    for k in range(n):
        if core.T[k] is None:
            raise CertFail("gradient: term enclosure unavailable")
        T = core.T[k]
        u = {}
        sig = (ZERO, ZERO)
        for j in range(n):
            if j != k:
                uj = irecip(isub(X[k], X[j]))
                u[j] = uj
                sig = iadd(sig, uj)
        G[k] = iadd(G[k], iscale(imul(T, sig), F(-2)))
        for m in range(n):
            if m == k:
                continue
            Rm = _syndiv(core.L[k], X[m])
            # N'_m = -2 ∫ L R_m = -2 Σ_i Rm_i momL[i]
            Np = (ZERO, ZERO)
            for i, c in enumerate(Rm):
                Np = iadd(Np, imul(c, core.momL[k][i]))
            Np = iscale(Np, F(-2))
            G[m] = iadd(G[m], iadd(idiv(Np, core.D[k]),
                                   iscale(imul(T, u[m]), F(2))))
    return [icomp(g) for g in G]


def hess_enclosure(st, core):
    """H[m][p] ∋ ∂²I/∂x_m∂x_p over the box (separated only)."""
    n = st.n
    if not core.sep:
        raise CertFail("hessian on non-separated box")
    X = core.X
    H = [[(ZERO, ZERO) for _ in range(n)] for _ in range(n)]
    for k in range(n):
        T = core.T[k]
        if T is None:
            raise CertFail("hessian: term enclosure unavailable")
        D = core.D[k]
        u = {}
        sig = (ZERO, ZERO)
        tau2 = (ZERO, ZERO)
        for j in range(n):
            if j != k:
                uj = irecip(isub(X[k], X[j]))
                u[j] = uj
                sig = iadd(sig, uj)
                tau2 = iadd(tau2, isq(uj))
        R = {}
        Np = {}
        for m in range(n):
            if m == k:
                continue
            Rm = [icomp(c) for c in _syndiv(core.L[k], X[m])]
            R[m] = Rm
            s = (ZERO, ZERO)
            for i, c in enumerate(Rm):
                s = iadd(s, imul(c, core.momL[k][i]))
            Np[m] = icomp(iscale(s, F(-2)))
        # kk
        H[k][k] = iadd(H[k][k], iadd(iscale(imul(T, isq(sig)), F(4)),
                                     iscale(imul(T, tau2), F(2))))
        for m in range(n):
            if m == k:
                continue
            # k,m: -2σ N'_m/D - 4 T σ u_m - 2 T u_m²
            v = iadd(iadd(iscale(imul(sig, idiv(Np[m], D)), F(-2)),
                          iscale(imul(imul(T, sig), u[m]), F(-4))),
                     iscale(imul(T, isq(u[m])), F(-2)))
            H[k][m] = iadd(H[k][m], v)
            H[m][k] = iadd(H[m][k], v)
            # mm: N''_mm/D + 4 u_m N'_m/D + 6 T u_m²
            Npp = iscale(_ip_bilin(R[m], R[m]), F(2))
            v = iadd(iadd(idiv(Npp, D),
                          iscale(imul(u[m], idiv(Np[m], D)), F(4))),
                     iscale(imul(T, isq(u[m])), F(6)))
            H[m][m] = iadd(H[m][m], v)
            for p in range(m + 1, n):
                if p == k:
                    continue
                # mp: N''_mp/D + 2u_p N'_m/D + 2u_m N'_p/D + 4T u_m u_p
                Rmp = _syndiv(R[m], X[p])
                intLRmp = (ZERO, ZERO)
                for i, c in enumerate(Rmp):
                    intLRmp = iadd(intLRmp, imul(c, core.momL[k][i]))
                Nmp = iadd(iscale(_ip_bilin(R[m], R[p]), F(2)),
                           iscale(intLRmp, F(2)))
                v = iadd(iadd(idiv(Nmp, D),
                              iscale(imul(u[p], idiv(Np[m], D)), F(2))),
                         iadd(iscale(imul(u[m], idiv(Np[p], D)), F(2)),
                              iscale(imul(imul(T, u[m]), u[p]), F(4))))
                H[m][p] = iadd(H[m][p], v)
                H[p][m] = iadd(H[p][m], v)
    return [[icomp(H[m][p]) for p in range(n)] for m in range(n)]


# ---------------------------------------------------------------------------
# second-order (centered Taylor) floor
# ---------------------------------------------------------------------------

def taylor_floor(st, core, Hfull=None):
    """I ≥ I(c) + Σ min g_i·δ_i + ½·min(0, λmin_lb)·Σ w_i² on a separated box.
    c = dyadic center. λmin_lb via Gershgorin on the interval Hessian.
    Returns (floor, I_center_interval, center) — center value enclosure feeds
    UB improvement in the builder (never certified as UB without exact eval).
    """
    if not core.sep:
        raise CertFail("taylor floor on non-separated box")
    X = core.X
    n = st.n
    c = tuple(_floor_dy((iv[0] + iv[1]) / 2, 64) for iv in X)
    for i in range(n - 1):
        if not (c[i] < c[i + 1]):
            raise CertFail("taylor: center not strictly increasing")
    cbox = tuple((v, v) for v in c)
    ccore = BoxCore(st, cbox)
    Ic = (ZERO, ZERO)
    for k in range(n):
        if ccore.T[k] is None:
            raise CertFail("taylor: center term missing")
        Ic = iadd(Ic, ccore.T[k])
    Ic = icomp(Ic)
    g = grad_enclosure(st, ccore)
    lin = ZERO
    for i in range(n):
        wlo = X[i][0] - c[i]
        whi = X[i][1] - c[i]
        lin += min(g[i][0] * wlo, g[i][0] * whi,
                   g[i][1] * wlo, g[i][1] * whi)
    H = Hfull if Hfull is not None else hess_enclosure(st, core)
    lam = None
    for i in range(n):
        row = H[i][i][0]
        for j in range(n):
            if j != i:
                row -= max(abs(H[i][j][0]), abs(H[i][j][1]))
        if lam is None or row < lam:
            lam = row
    r2 = sum(max(X[i][1] - c[i], c[i] - X[i][0]) ** 2 for i in range(n))
    quad = lam * r2 / 2 if lam < 0 else ZERO
    return Ic[0] + lin + quad, Ic, c


# ---------------------------------------------------------------------------
# Krawczyk operator (free-variable stationarity system)
# ---------------------------------------------------------------------------

def krawczyk(st, core, free, Cmat):
    """K(X) for the system ∂I/∂x_f = 0, f ∈ free, over the box (fixed vars are
    thin intervals inside core.X). Cmat = exact d×d rational preconditioner
    (any matrix is sound; quality only affects contraction).
    Returns (list of K intervals per free var, verdict) with verdict in
    {'empty', 'inside', 'none'}:
      empty  — K(X)∩X = ∅ for some coordinate ⇒ NO stationary point in box.
      inside — K(X) ⊂ int(X) ⇒ exactly one stationary point, inside K(X).
    Soundness (Krawczyk/Moore–Nickel): standard, needs C¹ on box (separated).
    """
    d = len(free)
    X = core.X
    y = tuple(_floor_dy((X[f][0] + X[f][1]) / 2, 64) for f in free)
    ybox = list(X)
    for idx, f in enumerate(free):
        ybox[f] = (y[idx], y[idx])
    ycore = BoxCore(st, tuple(ybox))
    if not ycore.sep:
        raise CertFail("krawczyk: center not separated")
    gy_full = grad_enclosure(st, ycore)
    gy = [gy_full[f] for f in free]
    H_full = hess_enclosure(st, core)
    H = [[H_full[a][b] for b in (free)] for a in (free)]
    # K = y - C·g(y) + (I - C·H)(X - y)
    Ky = []
    for i in range(d):
        acc = (ZERO, ZERO)
        for j in range(d):
            acc = iadd(acc, iscale(gy[j], Cmat[i][j]))
        Ki = isub((y[i], y[i]), acc)
        for j in range(d):
            # (I - C·H)_{ij}
            m = (ZERO, ZERO)
            for l in range(d):
                m = iadd(m, iscale(H[l][j], Cmat[i][l]))
            eij = (ONE, ONE) if i == j else (ZERO, ZERO)
            m = isub(eij, m)
            dj = isub(X[free[j]], (y[j], y[j]))
            Ki = iadd(Ki, imul(m, dj))
        Ky.append(icomp(Ki))
    verdict = "none"
    inside = True
    for i, f in enumerate(free):
        if Ky[i][1] < X[f][0] or Ky[i][0] > X[f][1]:
            return Ky, "empty"
        if not (X[f][0] < Ky[i][0] and Ky[i][1] < X[f][1]):
            inside = False
    if inside:
        verdict = "inside"
    return Ky, verdict


def box_I_lo(st, box):
    """Direct interval lower bound of I over a (tiny) separated box."""
    core = BoxCore(st, box)
    tot = (ZERO, ZERO)
    for k in range(st.n):
        if core.T[k] is None:
            raise CertFail("box_I_lo: degenerate")
        tot = iadd(tot, core.T[k])
    return icomp(tot)


# ---------------------------------------------------------------------------
# serialization helpers (witness files)
# ---------------------------------------------------------------------------

def fr_str(x):
    return "%d/%d" % (x.numerator, x.denominator)


def parse_fr(s):
    if "/" in s:
        a, b = s.split("/")
        num, den = int(a), int(b)
        if den <= 0:
            raise CertFail("bad fraction: %s" % s)
        return F(num, den)
    return F(int(s))


def dec_str(fr, places=12, mode="floor"):
    scale = 10 ** places
    num = fr.numerator * scale
    den = fr.denominator
    q = num // den if mode == "floor" else -((-num) // den)
    sign = "-" if q < 0 else ""
    q = abs(q)
    return "%s%d.%0*d" % (sign, q // scale, places, q % scale)
