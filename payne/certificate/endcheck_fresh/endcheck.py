"""Rigorous checker for conditions (C1)-(C6) of Theorem E. Ball arithmetic (flint.arb, 256 bit); tiles are exact rationals in u=r/k."""
import sys, os, time, hashlib, json
import numpy as np
from flint import arb, arb_poly, arb_mat, fmpq, fmpq_poly, ctx
from tm import *
from formulas import *
HERE = os.path.dirname(os.path.abspath(__file__))
SHA = 'a36f38aefd47ac0833a23b95d59f72516c2b8b7b84e98accb6760d0a07246daf'
HALF = fmpq(1, 2)
def ex(x):
    """IEEE double -> exact rational"""
    a, b = float(x).as_integer_ratio(); return fmpq(a, b)
def _bj(n, x):
    """power series with rigorous tail (|x|<=8): sum (-1)^m (x/2)^(2m+n)/m!/(m+n)!"""
    x = arb(x); h = x / 2; t = arb(1)
    for i in range(1, n + 1): t = t * h / i
    s = arb(0)
    for m in range(80):
        s += t; t = -t * h * h / ((m + 1) * (m + n + 1))
    T = abs(t).upper()   # alternating, ratio < 1/2 from here on
    return s + ball(-2 * T, 2 * T)
def find_k():
    """first positive zero of J1: J1>0 on (0,3.83] by enclosure, sign change and J1'<0 on the last interval"""
    lo, hi = fmpq(383, 100), fmpq(384, 100)
    N = 400; l0 = fmpq(34, 10)
    for i in range(N):   # J1(r)/r > 0 on tiles of [0,3.4]
        X = ball(fmpq(i, N) * l0, fmpq(i + 1, N) * l0); h2 = X * X / 4
        t = arb(1) / 2; s = arb(0)
        for m in range(60): s += t; t = -t * h2 / ((m + 1) * (m + 2))
        s += ball(-2 * abs(t).upper(), 2 * abs(t).upper()); assert s > 0
    for i in range(N):   # J1' < 0 on [3.4,3.84], so exactly one zero there
        X = ball(l0 + fmpq(i, N) * (hi - l0), l0 + fmpq(i + 1, N) * (hi - l0)); assert _bj(0, X) - _bj(1, X) / X < 0
    assert _bj(1, lo) > 0 and _bj(1, hi) < 0
    for _ in range(400):
        m = (lo + hi) / 2; m = fmpq((m * 2**260).floor(), 1) / fmpq(2)**260 if hi - lo < fmpq(1, 2**230) else m
        v = _bj(1, m)
        if v > 0: lo = m
        elif v < 0: hi = m
        else: break
    return ball(lo, hi)

class Cert:
    def __init__(s, path=None, mutate_raw=None, mutate=None, check_sha=True):
        path = path or os.path.join(HERE, '..', 'END_eps0.8.npz')
        s.sha = hashlib.sha256(open(path, 'rb').read()).hexdigest()
        if check_sha: assert s.sha == SHA
        z = np.load(path, allow_pickle=False); d = {n: np.array(z[n]) for n in z.files}
        if mutate_raw: mutate_raw(d)
        for a in d.values():
            if a.dtype.kind == 'f': assert np.isfinite(a).all()
        s.k = k = find_k(); s.J = _bj(0, k); s.T0 = 2 * (1 - s.J)
        s.ui = [ex(x) for x in d['ui']]; s.uo = [ex(x) for x in d['uo']]; s.ug = [ex(x) for x in d['ug']]
        s.ie = int(d['ie']); s.ue = s.ui[s.ie]
        for U in (s.ui, s.uo, s.ug): assert all(x < y for x, y in zip(U, U[1:])), 'knots'
        assert s.ui[0] == 0 and s.ui[-1] == 1 and s.uo[0] == 1 and s.ug[0] == s.ue and s.ug[-1] == 1, 'tiling'
        s.uR = s.uo[-1]
        def tab(A, names, m):
            assert A.shape == (len(names), m, 4), 'shape'
            return {str(n): [[arb(ex(c)) for c in row] for row in A[i]] for i, n in enumerate(names)}
        s.F = tab(d['I'], d['I_names'], len(s.ui) - 1); s.F.update(tab(d['O'], d['O_names'], len(s.uo) - 1))
        s.F['GI'] = tab(d['GI'][None], ['G'], len(s.ug) - 1)['G']; s.F['GO'] = tab(d['GO'][None], ['G'], len(s.uo) - 1)['G']
        s.con = {n: arb(ex(d[n])) for n in ('tau', 'Kinf', 'c1e', 'c1o', 'ome', 'omo')}
        s.raw = {n: [list(r) for r in t] for n, t in s.F.items()}
        s.correct()
        if mutate: mutate(s)
    def kn(s, n): return s.ug if n == 'GI' else (s.uo if n[0] in 'oG' or n.startswith('po') else s.ui)
    def correct(s):
        F, k, T0 = s.F, s.k, s.T0; con = s.con
        def Hc(n, i): u = s.kn(n); return k * (u[i + 1] - u[i])
        def L(n, val=None, sl=None):
            c = F[n][0]
            if val is not None: c[0] = arb(val)
            if sl is not None: c[1] = c[0] + Hc(n, 0) * sl / 3
        def Rr(n, val=None, sl=None):
            c = F[n][-1]
            if val is not None: c[3] = arb(val)
            if sl is not None: c[2] = c[3] - Hc(n, len(F[n]) - 1) * sl / 3
        for n, t in F.items():
            for i in range(1, len(t)): t[i][0] = t[i - 1][3]
        om0 = T0 * T0 * F['i_a00'][0][0] - 3
        L('i_om', (1 + om0) / k, (1 + om0) / k**2); L('i_b0', (om0 + 2) / T0)
        for n in ('i_a00', 'i_b0', 'i_a22'): L(n, None, arb(0))
        s.C = F['pi_b0'][0][0] - F['pi_a01'][0][0]; s.om0 = om0
        sv = k**4 * F['i_s0'][-1][3] + k**2 / T0**2; g = F['i_om'][-1][3]; a = 2 / k - 3 * g; be = F['i_b0'][-1][3]
        Rr('i_n3', -g / k**2); Rr('i_o2', -be / k**2); Rr('i_n2', 0); Rr('i_a22', a / k)
        Rr('pi_om', -1, -g); Rr('pi_b0', be); Rr('pi_a22', a / k); Rr('pi_b1', -a / (2 * k)); Rr('pi_a11', 0); Rr('pi_a01', sv / 2)
        L('o_s0', sv); L('o_s2', 1, arb(0)); L('o_om', -1); L('po_om', -1)
        eta = 3 * (F['o_om'][0][1] - F['o_om'][0][0]) / Hc('o_om', 0)
        L('po_om', None, eta); L('o_n3', 0, -eta); L('o_n2', 0)
        L('o_a00', k * F['i_a00'][-1][3]); L('po_a00', s.C / k + k * F['pi_a00'][-1][3])
        L('o_a01', sv / 2); L('po_a01', sv / 2); L('o_o1', -sv / 2); L('o_a11', 0); L('po_a11', 0)
        bp = F['o_b0'][0][0]; L('po_b0', bp); L('o_o2', -bp)
        L('o_a22', a); L('po_a22', a); L('o_b1', -a / 2); L('po_b1', -a / 2); L('o_o3', a / 2 - eta / 2)
        F['GO'][0][0] = F['GI'][-1][3]
        Rr('o_s0', con['tau']); Rr('o_s2', con['Kinf']); Rr('o_om', con['ome']); Rr('po_om', con['omo'])
        for n in ('o_a01', 'o_b0'): Rr(n, con['c1e'] / 2)
        for n in ('po_a01', 'po_b0'): Rr(n, con['c1o'] / 2)
        for q in ('o_', 'po_'):
            for n in ('a00', 'a11', 'a22', 'b1'): Rr(q + n, 0)
        Rr('GO', 0, arb(0))
        s.vals = dict(s=sv, g=g, a=a, eta=eta, C=s.C, om0=om0, beta=be, beta_plus=bp)
        s.maxcorr = max(abs(x - y).upper() for n in F for r1, r2 in zip(F[n], s.raw[n]) for x, y in zip(r1, r2))
        s.k_ = k
    # ---- evaluation
    def cell(s, n, a, b):
        u = s.kn(n)
        for i in range(len(u) - 1):
            if u[i] <= a and b <= u[i + 1]: return i
        raise AssertionError('tile crosses a knot')
    def fn(s, n, D):
        """(f, f') of a stored function as TM"""
        i = s.cell(n, D.a, D.b); u = s.kn(n); h = u[i + 1] - u[i]
        th = fmpq_poly([(D.c - u[i]) / h, 1 / h]); om = 1 - th; c = s.F[n][i]
        P = arb_poly([])
        for j, B in enumerate((om**3, 3 * th * om**2, 3 * th**2 * om, th**3)): P = P + arb_poly(B) * c[j]
        return TM.poly(D, P), TM.poly(D, P.derivative() * (1 / s.k))
    def rTM(s, D): return TM.poly(D, arb_poly([s.k * D.c, s.k]))
    def disk(s, D):
        """t, w as TM"""
        k, n = s.k, D.n + 2
        if D.c == 0:
            f = [arb(0)] * (n + 1); g = [arb(0)] * (n + 1); tt = arb(1)
            for m in range(0, n + 1):
                if m % 2 == 0: f[m] = _j0c(m)
                else: g[m] = _j1c(m)
        else:
            rho = k * D.c
            if D.c == 1: f, g = [s.J], [arb(0)]
            else: f, g = [_bj(0, rho)], [_bj(1, rho)]
            for j in range(n):
                f.append(-g[j] / (j + 1)); g.append((rho * f[j] + (f[j - 1] if j else 0) - (j + 1) * g[j]) / (rho * (j + 1)))
        # Lagrange remainder: |J_m^{(n)}|<=1 on R
        fac = arb(1)
        for i in range(1, n + 1): fac = fac * k / i
        E = ball(-fac.upper(), fac.upper())
        pk = [k**j for j in range(n)]
        j0 = TM(D, 0, arb_poly([f[j] * pk[j] for j in range(n)]), n, E)
        j1 = TM(D, 0, arb_poly([g[j] * pk[j] for j in range(n)]), n, E)
        num = TM(D, 0, arb_poly([arb(0) if D.c == 1 else f[0] - s.J] + [f[j] * pk[j] for j in range(1, n)]), n, E)
        ij1 = j1.inv()
        return num * ij1, 1 / s.rTM(D) - j0 * ij1
    def inner(s, D):
        r = s.rTM(D); t, w = s.disk(D)
        st = {n: s.fn(n, D) for n in s.F if n.startswith('i_') or n.startswith('pi_')}
        e = TM.poly(D, arb_poly([s.k * (s.ue - D.c), -s.k])) if D.b <= s.ue else 0
        assert D.b <= s.ue or D.a >= s.ue
        delta = TM.poly(D, arb_poly([s.k * (1 - D.c), -s.k]))
        cm = inner_common(st, r, t, w, 1 / s.T0**2, e, HALF)
        inner_mult(cm, st, r, t, w, delta, HALF)
        return cm, inner_e(cm, st, r, t, w, delta, HALF), inner_o(st, r, s.C, cm['ir']), t, w
    def outer(s, D):
        r = s.rTM(D); st = {n: s.fn(n, D) for n in s.F if n.startswith('o_') or n.startswith('po_')}
        zero = r * 0
        return outer_common(st, r, zero), outer_set(st, 'o_'), outer_set(st, 'po_')
def _j0c(m):
    h = m // 2; f = 1
    for i in range(1, h + 1): f *= i
    return arb(fmpq((-1)**h, 2**m * f * f))
def _j1c(m):
    h = m // 2; f = 1
    for i in range(1, h + 1): f *= i
    return arb(fmpq((-1)**h, 2**m * f * f * (h + 1)))

class Violation(Exception): pass
class Undecided(Exception): pass

def pd_test(D, A, singular):
    """A: matrix of TM. Rigorous proof that A(x) is positive definite on the whole tile. Returns margin or None.
    singular: coefficients of negative powers are zero by symbolic.py (asserted, dropped)."""
    n = len(A); lead = 0
    B = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            a = A[i][j]
            if isinstance(a, int): a = TM(D, 0, arb_poly([arb(a)]), D.n, arb(0))
            a = a.kill(0) if singular else a
            if not singular: assert a.v == 0
            B[i][j] = a
    N = min(B[i][j].v + B[i][j].n for i in range(n) for j in range(i, n))
    N = min(N, D.n)
    co = [[None] * n for _ in range(n)]; Er = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            a = B[i][j]
            q = arb_poly([arb(0)] * a.v + [a.p[m] for m in range(a.p.length())])
            q, e = D.fold(q, N); e = e + a.E * D.pw[a.v + a.n - N]
            if D.mid != 0: q = q(arb_poly([arb(D.mid), 1]))
            co[i][j] = co[j][i] = q; Er[i][j] = Er[j][i] = e * D.pw[N]
    M0 = np.array([[float(co[i][j][0].mid()) for j in range(n)] for i in range(n)])
    dg = np.sqrt(np.abs(np.diag(M0)))
    if not (np.diag(M0) > 0).all(): return None, M0
    try: Lc = np.linalg.cholesky(M0 / np.outer(dg, dg))
    except np.linalg.LinAlgError: return None, M0
    W = np.linalg.inv(Lc) / dg[None, :]
    if not np.isfinite(W).all(): return None, M0
    Wa = arb_mat([[arb(float(x)) for x in row] for row in W]); Wt = Wa.transpose()
    tot = [[arb(0)] * n for _ in range(n)]
    rad = arb(D.rad)
    for m in range(N + 1):
        X = arb_mat([[co[i][j][m] if m < N else Er[i][j] for j in range(n)] for i in range(n)])
        Y = Wa * X * Wt; f = rad**m if m < N else arb(1)
        for i in range(n):
            for j in range(n):
                y = Y[i, j] - (1 if (m == 0 and i == j) else 0)
                tot[i][j] += abs(y).upper() * f
    nm = max(float(sum(tot[i], arb(0)).upper()) for i in range(n))
    if not (max((sum(tot[i], arb(0)) for i in range(n)), key=lambda z: float(z.upper())) < 1): return None, M0
    for i in range(n): 
        if not sum(tot[i], arb(0)) < 1: return None, M0
    lam = np.linalg.eigvalsh(M0 / np.outer(dg, dg))[0]
    return (1 - nm, lam), M0

ORD = 14
class Runner:
    def __init__(s, cert, log=print, maxdepth=26, verbose=True):
        s.c = cert; s.log = log; s.stat = {}; s.maxdepth = maxdepth
    def centre(s, a, b, ends):
        if a in ends: return a, True
        if b in ends: return b, True
        return (a + b) / 2, False
    def cover(s, name, knots, ends, test):
        """bisect every knot cell until test(D,singular) proves the claim; asserts exact tiling"""
        t0 = time.time(); tiles = []; worst = (9e9, None); lam = (9e9, None)
        for a0, b0 in zip(knots, knots[1:]):
            stack = [(a0, b0, 0)]
            while stack:
                a, b, dep = stack.pop()
                c, sg = s.centre(a, b, ends)
                try: ok = test(Dom(a, b, c, ORD), sg)
                except ZeroDivisionError: ok = None
                if ok is None:
                    if dep >= s.maxdepth: raise Undecided(f'{name}: tile u=[{float(a):.17g},{float(b):.17g}] depth {dep}')
                    m = (a + b) / 2; m = fmpq((m * 2**(dep + 40)).floor(), 1) / fmpq(2)**(dep + 40); assert a < m < b
                    stack += [(m, b, dep + 1), (a, m, dep + 1)]
                else:
                    tiles.append((a, b))
                    if ok[0] < worst[0]: worst = (ok[0], float(a))
                    if len(ok) > 1 and ok[1] < lam[0]: lam = (ok[1], float(a))
        tiles.sort()
        assert tiles[0][0] == knots[0] and tiles[-1][1] == knots[-1] and all(x[1] == y[0] for x, y in zip(tiles, tiles[1:])), 'tiling'
        s.stat[name] = dict(tiles=len(tiles), worst=worst, lam=lam, time=time.time() - t0)
        s.log(f'PROVED {name}: {len(tiles)} tiles, u in [{float(knots[0]):.6f},{float(knots[-1]):.6f}], min tile margin {worst[0]:.3g} at u={worst[1]:.5f}'
              + (f', min eig of unit-diagonal mid matrix {lam[0]:.3g} at u={lam[1]:.5f}' if lam[1] is not None else '') + f', {time.time()-t0:.1f}s')
        return True
    # ---- C1 / C3 / constants
    def exact(s):
        c = s.c; F = c.F; k = c.k
        assert c.maxcorr < arb(10)**-14, f'corrections too large: {c.maxcorr}'
        for n, t in F.items():
            for i in range(1, len(t)):
                if not (t[i][0] - t[i - 1][3]).contains(0) or not abs(t[i][0] - t[i - 1][3]).upper() < arb(2)**-150: raise Violation(f'C1: {n} jumps at knot {i}: {t[i-1][3].str(10)} -> {t[i][0].str(10)}')
        # continuity at k and R0 of s_j, a_ij, omega, G : identities checked as balls (exact identity by D2 definitions / symbolic.py 4f)
        def z(lab, x):
            if not (x.contains(0) and abs(x).upper() < arb(2)**-150): raise Violation(f'C1/C3: {lab}: {x.str(12)}')
        sv = k**4 * F['i_s0'][-1][3] + k**2 / c.T0**2
        z('s0 at k', F['o_s0'][0][0] - sv); z('s2 at k', F['o_s2'][0][0] - 1)
        z('a00e at k', k * F['i_a00'][-1][3] - F['o_a00'][0][0]); z('a00o at k', c.C / k + k * F['pi_a00'][-1][3] - F['po_a00'][0][0])
        z('a01e at k', sv / 2 - F['o_a01'][0][0]); z('a01o at k', F['pi_a01'][-1][3] - F['po_a01'][0][0])
        z('a11e at k', F['o_a11'][0][0]); z('a11o at k', k * F['pi_a11'][-1][3] - F['po_a11'][0][0])
        z('a22e at k', k * F['i_a22'][-1][3] - F['o_a22'][0][0]); z('a22o at k', k * F['pi_a22'][-1][3] - F['po_a22'][0][0])
        z('om e at k', F['o_om'][0][0] + 1); z('om o at k', F['po_om'][0][0] - F['pi_om'][-1][3]); z('G at k', F['GO'][0][0] - F['GI'][-1][3])
        con = c.con
        for n, v in (('o_s0', con['tau']), ('o_s2', con['Kinf']), ('o_om', con['ome']), ('po_om', con['omo']), ('o_a01', con['c1e'] / 2), ('o_b0', con['c1e'] / 2),
                     ('po_a01', con['c1o'] / 2), ('po_b0', con['c1o'] / 2), ('GO', 0)): z(n + ' at R0', F[n][-1][3] - v)
        for q in ('o_', 'po_'):
            for n in ('a00', 'a11', 'a22', 'b1'): z(q + n + ' at R0', F[q + n][-1][3])
        z('G prime at R0', F['GO'][-1][2])
        z("a01o-b0o+C at 0", c.C + F['pi_a01'][0][0] - F['pi_b0'][0][0])
        s.log(f'PROVED C1/C3 (continuity at knots, k, R0; constants; s1=0,s2=s3 for u>=ue by formula); max correction {float(c.maxcorr):.3g}')
    # ---- C2
    def C2(s):
        c = s.c
        def pos(D, l):
            m = min(float(x.range().lower()) if x.v == 0 else -1 for x in l)
            for x in l:
                if not x.range() > 0: return None
            return (m,)
        def ti(D, sg):
            cm, *_ = c.inner(D)
            if D.c == 0:   # divide by powers of u
                s0 = cm['s0'].kill(2).shift(-2); s2 = cm['s2'].kill(2).shift(-2); s3 = cm['s3'].kill(2).shift(-2); s1 = cm['s1'].kill(2).shift(-2)
            else: s0, s1, s2, s3 = (cm[n].kill(0) if cm[n].v < 0 else cm[n] for n in ('s0', 's1', 's2', 's3'))
            return pos(D, [s0 + 0 * s0, s2 + 0 * s0, s3 + 0 * s0, s0 * s2 - s1 * s1 + 0 * s0])
        s.cover('C2 inner (s_j/r^2 at 0)', c.ui, (fmpq(0), fmpq(1)), ti)
        def to(D, sg):
            cm, *_ = c.outer(D); return pos(D, [cm['s0'], cm['s2']])
        s.cover('C2 outer', c.uo, (), to)
        assert c.con['tau'] > 0 and c.con['Kinf'] > 0
    # ---- C4
    def mats(s, D, sg, inner, which):
        """list of alternative congruent matrices whose positive definiteness proves the claim"""
        c = s.c; kind, blk = which
        if inner:
            cm, fe, fo, t, w = c.inner(D); M = form(cm, fe if kind == 'e' else fo, HALF)
        else:
            cm, fe, fo = c.outer(D); M = form(cm, fe if kind == 'e' else fo, HALF)
        one = c.rTM(D) * 0 + 1; xi = one.shift(-1)
        ker = inner and kind == 'e' and blk == 7
        if D.c == 0: return [congr(M, cols_zero(xi, blk, 'v' if ker else None))]           # N_v=t>0 on (0,k)
        if D.c == 1:
            if ker: assert (w * (-xi.shift(2))).kill(0).range() > 0 or (_ for _ in ()).throw(ZeroDivisionError())  # w>0
            return [congr(M, cols_k(xi, blk, not ker))]
        vs = V7 if blk == 7 else V5
        if not ker: return [congr(M, [{v: 1} for v in vs])]
        out = [congr(M, [{v: 1} for v in vs if v != 'p'])]                                   # N_p=-1
        out.append(congr(M, [{v: 1} for v in vs if v != 'v']))
        if not w.range().contains(0): out.append(congr(M, [{v: 1} for v in vs if v != 'a']))  # N_a=w
        return out
    def C4(s, parts=(('e', 7), ('e', 5), ('o', 7), ('o', 5)), regions=('in', 'out', 'tail')):
        c = s.c
        for kind, blk in parts:
            def t_(inner):
                def f(D, sg):
                    best = None
                    for A in s.mats(D, sg, inner, (kind, blk)):
                        ok, M0 = pd_test(D, A, sg)
                        if ok and (best is None or ok[0] > best[0]): best = ok
                        if best: break
                    return best
                return f
            if 'in' in regions: s.cover(f'C4 F^{kind} {blk}-form, 0<r<=k-', c.ui, (fmpq(0), fmpq(1)), t_(True))
            if 'out' in regions: s.cover(f'C4 F^{kind} {blk}-form, k+<=r<=R0', c.uo, (fmpq(1),), t_(False))
            if 'tail' in regions: s.tail(kind, blk)
    def tail_mat(s, kind, blk, u):
        c = s.c; con = c.con; D = Dom(u, u + fmpq(1, 10**6), u, 3); r = c.rTM(D); K = lambda x: TM.poly(D, arb_poly([arb(x)]))
        z0 = K(0); cm = dict(s0=K(con['tau']), s0p=z0, s1=z0, s1p=z0, s2=K(con['Kinf']), s2p=z0, s3=K(con['Kinf']), s3p=z0, ir=1 / r)
        for n in ('o1', 'o2', 'o3', 'n2', 'n3'): cm[n] = K(c.F['o_' + n][-1][3])
        c1 = con['c1' + kind] / 2
        f = dict(a00=z0, a00p=z0, a01=K(c1), a01p=z0, a11=z0, a11p=z0, a22=z0, a22p=z0, b0=K(c1), b1=z0, om=K(con['om' + kind]), omp=z0)
        A = congr(form(cm, f, HALF), [{v: 1} for v in (V7 if blk == 7 else V5)])
        return A
    def tail(s, kind, blk):
        """r>=R0: F(r)=F(R0)+(1/R0^2-1/r^2) diag(tau,K,K) (symbolic.py 5), so one matrix at R0 suffices"""
        A = s.tail_mat(kind, blk, s.c.uR); n = len(A)
        P = arb_mat([[(arb(A[i][j]) if isinstance(A[i][j], int) else A[i][j].p[0]) for j in range(n)] for i in range(n)])
        # exact LDL^t in balls
        X = [[P[i, j] for j in range(n)] for i in range(n)]; piv = []
        for i in range(n):
            if not X[i][i] > 0: raise Undecided(f'C4 tail F^{kind} {blk}: pivot {i} = {X[i][i].str(10)}')
            piv.append(float(X[i][i].mid()))
            for a in range(i + 1, n):
                q = X[a][i] / X[i][i]
                for b in range(n): X[a][b] = X[a][b] - q * X[i][b]
        s.log(f'PROVED C4 F^{kind} {blk}-form, R0<=r<infinity: LDL pivots at R0 all >0, min {min(piv):.4g}')
    # ---- C5, C6
    def wall_f(s, D, inner):
        c = s.c
        if inner: _, fe, fo, *_ = c.inner(D); G, Gp = c.fn('GI', D)
        else: _, fe, fo = c.outer(D); G, Gp = c.fn('GO', D)
        return fe, fo, G, Gp
    def sgn(s, D, f):
        """divide by |x| at a degenerate end (value 0 there: assert) """
        f = f.kill(1).shift(-1); return f if D.c == D.a else -f
    def C5(s):
        c = s.c; ue2 = c.ue**2
        def t_(inner):
            def f(D, sg):
                _, fo, *_ = s.wall_f(D, inner); u = TM.poly(D, arb_poly([arb(D.c), 1]))
                f1 = -fo['a11']; f2 = -(ue2 * fo['a11'] + (u * u - ue2) * (fo['a22'] + 2 * fo['b1']))
                if sg: f1, f2 = s.sgn(D, f1), s.sgn(D, f2)
                else: f1, f2 = (x.kill(0) if x.v < 0 else x for x in (f1, f2))
                R = [f1.range(), f2.range()]
                return (min(float(x.lower()) for x in R),) if all(x > 0 for x in R) else None
            return f
        s.cover('C5 r_e<=r<=k- (c^2=1 and c^2=r_e^2/r^2; divided by |r-k| at k)', sorted(set(c.ui[c.ie:]) | set(c.ug)), (fmpq(1),), t_(True))
        s.cover('C5 k+<=r<=R0 (divided by |r-k|, R0-r at the ends)', c.uo, (fmpq(1), c.uR), t_(False))
        s.log('PROVED C5 r>=R0: all fields of C5 are 0')
    def C6data(s, D, inner, sg):
        c = s.c; fe, fo, G, Gp = s.wall_f(D, inner); r = c.rTM(D); u = TM.poly(D, arb_poly([arb(D.c), 1])); ir = 1 / r
        m = 1 - c.ue**2 / (u * u)
        A = -fe['a22']; B = -(fe['a11'] - 2 * fe['b1'] - fe['a22']); C = -fe['a00'] + G * ir; Dd = Gp - 2 * G * ir; g = fe['b0'] - fe['a01'] + G
        return m, A, B, C, Dd, g
    def C6(s):
        c = s.c
        def t_(inner):
            def f(D, sg):
                m, A, B, C, Dd, g = s.C6data(D, inner, sg)
                if D.c == c.uR: A, B, C, Dd, g = (s.sgn(D, x) for x in (A, B, C, Dd, g))
                else: A, B, C, Dd, g = (x.kill(0) if x.v < 0 else x for x in (A, B, C, Dd, g))
                worst = 9e9
                L = [A, C, A + B * m, C + Dd * m]
                for x in L:
                    R = x.range()
                    if not R > 0: return None
                    worst = min(worst, float(R.lower()))
                q0 = A * C; q1 = (A * Dd + B * C - g * g) * m; q2 = B * Dd * m * m
                stack = [(fmpq(0), fmpq(1), 0)]
                while stack:   # Bernstein coefficients in s^2/m on [a,b]
                    a, b, dep = stack.pop(); h = b - a
                    b0 = q0 + q1 * a + q2 * (a * a); b1 = b0 + (q1 + q2 * (2 * a)) * (h / 2); b2 = q0 + q1 * b + q2 * (b * b)
                    Rb = [x.range() for x in (b0, b1, b2)]
                    if all(x > 0 for x in Rb): worst = min(worst, *(float(x.lower()) for x in Rb)); continue
                    if dep >= 5: return None
                    mm = (a + b) / 2; stack += [(a, mm, dep + 1), (mm, b, dep + 1)]
                return (worst,)
            return f
        kn = sorted(set(c.ui[c.ie:]) | set(c.ug))
        s.cover('C6 r_e<=r<=k-', kn, (fmpq(1),), t_(True))
        s.cover('C6 k+<=r<=R0 (divided by R0-r at R0)', c.uo, (c.uR,), t_(False))
        s.log('PROVED C6 r>=R0: matrix is identically 0 (a01=b0, G=0)')

def controls(c, log=print):
    exp = {(0.5,'e'):'.0390332731 .0452537222 .0313552471 -.0158855984 .0458505451 -.0928631010 .1970533241 .7269032256 .1947539493 -.1368650050 .6814497566 .1516573931',
     (0.5,'o'):'-.7455530098 -3.3044913217 .8974368500 .1435102560 .6280365091 -.2831888460 .0587705076',
     (2.9,'e'):'.9859843015 .7855198464 .7880133021 -.4464830384 .0602395292 -.7998517879 .0916210031 .4769608302 .3637007810 -.0476684253 .4656072561 .1512385250',
     (2.9,'o'):'-.8233560729 .2289636066 .4662590817 -.0137432572 .2755857385 .4849288601 -.1715248429',
     (3.5,'e'):'1.2884406345 .9650324119 .9650324119 -.5857578147 .0496733576 -.9405205393 -.0778599135 .6351441675 .1943870019 -.1550674776 .5762371284 .0869096147',
     (3.5,'o'):'-.9347930427 .2708617959 .5403373799 -.0231523026 .1250864466 .6222198572 -.0503101270',
     (4.5,'e'):'1.7829442772 .9336611851 .9336611851 -.5945147900 -.1264931375 -.9535768737 -.3570308730 .7670563513 -.1879312975 -.0241640594 .5625235799 .0279248462',
     (4.5,'o'):'-.9594182193 .5512403603 .6046920070 -.0992831010 -.1243126703 .6079273946 .0383337187'}
    nc = ['s0', 's2', 's3', 'o1', 'o3']; nf = ['om', 'a00', 'a01', 'a11', 'a22', 'b0', 'b1']; worst = 0; cnt = 0
    def at(r): 
        u = arb(r) / c.k; m = fmpq((u.mid() * arb(2)**200).floor().unique_fmpz(), 1) / fmpq(2)**200
        return Dom(m, m + fmpq(1, 2**190), m, 6)
    def cmp(lab, x, sv):
        nonlocal worst, cnt
        d = abs(x.p[0] - arb(sv.replace('-.', '-0.') if sv.startswith('-.') else ('0' + sv if sv[0] == '.' else sv))); cnt += 1; worst = max(worst, float(d.upper()))
        if not d < arb('5.1e-11'): log(f'  control mismatch {lab}: mine {x.p[0].str(12)} file {sv}')
    for (r, kind), row in exp.items():
        rr = fmpq(int(round(r * 10)), 10); D = at(rr); row = row.split()
        if r < 3.8: cm, fe, fo, *_ = c.inner(D)
        else: cm, fe, fo = c.outer(D)
        if kind == 'e':
            for n, v in zip(nc, row): cmp((r, n), cm[n], v)
            row = row[5:]
        for n, v in zip(nf, row): cmp((r, kind, n), (fe if kind == 'e' else fo)[n], v)
    cm = c.inner(at(fmpq(1, 2)))[0]
    for n, v in (('s1', '.0218178963'), ('o2', '.0241903650'), ('n2', '-.0067318617'), ('n3', '-.0138424739')): cmp((.5, n), cm[n], v)
    for r, nm, a, b in ((fmpq(32, 10), 'GI', '.2481560480', '.0364270355'), (fmpq(37, 10), 'GI', '.3325661889', None), (fmpq(45, 10), 'GO', '.3787660955', '-.3426844442')):
        G, Gp = c.fn(nm, at(r)); cmp((r, 'G'), G, a)
        if b: cmp((r, "G'"), Gp, b)
    log(f'control values D7: {cnt} numbers compared, largest difference {worst:.3g}')
    for n, v in (('s', '1.53704483848876'), ('g', '.187288771170600'), ('a', '-.0399055953485308'), ('eta', '-.0917657302807968'), ('C', '-1.99686695241407')):
        log(f'  D2 value {n}: mine {c.vals[n].str(16)}  file {v}')

if __name__ == '__main__':
    t0 = time.time(); lf = open(os.path.join(HERE, 'endcheck.log'), 'w', encoding='utf8')
    def log(m): print(m, flush=True); lf.write(m + '\n'); lf.flush()
    for f in ('tm.py', 'formulas.py', 'endcheck.py', 'symbolic.py'): log(f'sha256 {f} {hashlib.sha256(open(os.path.join(HERE, f), "rb").read()).hexdigest()}')
    c = Cert(); log('sha256 data ' + c.sha); log(f'k = {c.k.str(40)}\nJ0(k) = {c.J.str(40)}\nr_e = {(c.k*c.ue).str(20)}  R0 = {(c.k*c.uR).str(20)}')
    controls(c, log)
    R = Runner(c, log); R.exact(); R.C2(); R.C5(); R.C6(); R.C4()
    log(f'ALL CONDITIONS PROVED, total {time.time()-t0:.1f}s')
