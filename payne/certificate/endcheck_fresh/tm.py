"""Taylor models with rigorous remainder over arb: f(x) = x^v ( sum_{j<n} p_j x^j + E x^n ), x in X.
X is a ball containing the tile (relative to the centre). Negative v allowed (Laurent)."""
from flint import arb, arb_poly, arb_mat, fmpq, fmpq_poly, ctx
ctx.prec = 256
Q = fmpq
def ball(lo, hi):
    lo, hi = arb(lo), arb(hi); return lo.union(hi)

class Dom:
    """tile [a,b] (exact rationals, variable u), centre c (exact)"""
    def __init__(s, a, b, c, n):
        assert a <= c <= b and a < b
        s.a, s.b, s.c, s.n = a, b, c, n
        lo, hi = a - c, b - c
        m = max(-lo, hi)
        s.pw = [arb(1)]
        for j in range(1, 40):
            if lo == 0: s.pw.append(ball(0, hi**j))
            elif hi == 0: s.pw.append(ball(0, (-lo)**j) * (-1)**j)
            else:
                M = arb(m**j).upper(); s.pw.append(ball(0 if j % 2 == 0 else -M, M))
        s.lo, s.hi = lo, hi
        s.mid = (lo + hi) / 2; s.rad = (hi - lo) / 2
    def fold(s, p, n):
        """arb_poly p -> (p mod x^n, ball E with p = low + E x^n)"""
        L = p.length()
        if L <= n: return p, arb(0)
        E = arb(0)
        for j in range(n, L): E += p[j] * s.pw[j - n]
        return arb_poly([p[j] for j in range(n)]), E

class TM:
    __slots__ = ('d', 'v', 'p', 'n', 'E')
    def __init__(s, d, v, p, n, E): s.d, s.v, s.p, s.n, s.E = d, v, p, n, E
    @staticmethod
    def poly(d, p):
        q, E = d.fold(p, d.n); return TM(d, 0, q, d.n, E)
    def lift(s, o):
        if isinstance(o, TM):
            assert o.d is s.d; return o
        return TM(s.d, 0, arb_poly([arb(o)]), s.d.n, arb(0))
    def __add__(s, o):
        if isinstance(o, int) and o == 0: return s
        o = s.lift(o); v = min(s.v, o.v); top = min(s.v + s.n, o.v + o.n); n = top - v
        assert n >= 1, 'order exhausted'
        P = arb_poly([]); E = arb(0)
        for f in (s, o):
            sh = f.v - v
            q = arb_poly([arb(0)] * sh + [f.p[j] for j in range(f.p.length())]) if sh else f.p
            q, e = s.d.fold(q, n)
            P = P + q; E += e + f.E * s.d.pw[f.v + f.n - top]
        return TM(s.d, v, P, n, E)
    __radd__ = __add__
    def __neg__(s): return TM(s.d, s.v, -s.p, s.n, -s.E)
    def __sub__(s, o): return s + (-o if isinstance(o, TM) else -arb(o))
    def __rsub__(s, o): return (-s) + o
    def rng(s, p):
        """crude range of polynomial p on X"""
        r = arb(0)
        for j in range(p.length()): r += p[j] * s.d.pw[j]
        return r
    def __mul__(s, o):
        if not isinstance(o, TM): return TM(s.d, s.v, s.p * arb(o), s.n, s.E * arb(o))
        assert o.d is s.d
        n = min(s.n, o.n); q, E = s.d.fold(s.p * o.p, n); pw = s.d.pw
        E += s.E * pw[s.n - n] * s.rng(o.p) + o.E * pw[o.n - n] * s.rng(s.p) + s.E * o.E * pw[s.n + o.n - n]
        return TM(s.d, s.v + o.v, q, n, E)
    __rmul__ = __mul__
    def strip(s):
        """remove EXACTLY zero leading coefficients"""
        m = 0
        while m < s.n - 1 and s.p[m].is_zero(): m += 1
        if m == 0: return s
        return TM(s.d, s.v + m, arb_poly([s.p[j] for j in range(m, s.n)]), s.n - m, s.E)
    def inv(s):
        g = s.strip(); n = g.n
        assert not g.p[0].contains(0), 'inverse: leading coefficient contains 0'
        q = [1 / g.p[0]]
        for j in range(1, n): q.append(-sum((g.p[i] * q[j - i] for i in range(1, j + 1)), arb(0)) * q[0])
        q = arb_poly(q); full = q * g.p       # = 1 + O(x^n) exactly for the true coefficients
        hi = arb(0)
        for j in range(n, full.length()): hi += full[j] * g.d.pw[j - n]
        G = g.range0()
        if G.contains(0): raise ZeroDivisionError('range contains 0')
        return TM(g.d, -g.v, q, n, -(hi + g.rng(q) * g.E) / G)
    def __rtruediv__(s, o): return s.inv() * arb(o)
    def __truediv__(s, o): return s * o.inv()
    def shift(s, m): return TM(s.d, s.v + m, s.p, s.n, s.E)
    def range0(s):
        """range of the bracket (v ignored), recentred at the middle of the tile"""
        d = s.d
        q = s.p(arb_poly([arb(d.mid), 1])) if d.mid != 0 else s.p
        r = arb(0); R = arb(0); rad = arb(d.rad)
        for j in range(q.length()):
            r += q[j] if j == 0 else q[j] * (ball(0, rad**j) if j % 2 == 0 else ball(-(rad**j).upper(), (rad**j).upper()))
        return r + s.E * d.pw[s.n]
    def range(s):
        if s.v == 0: return s.range0()
        assert s.v > 0; return s.range0() * s.d.pw[s.v]
    def kill(s, upto, log=None, tol=None):
        """Coefficients of x^m, m<upto are zero by symbolic.py. Assert the balls agree and drop them."""
        tol = tol or arb(2)**-120
        s2 = s
        while s2.v < upto:
            c = s2.p[0]
            if not (c.contains(0) and abs(c).upper() < tol): raise StructError(f'claimed zero coefficient x^{s2.v} is {c.str(8)}')
            assert s2.n > 1, 'order exhausted'
            s2 = TM(s2.d, s2.v + 1, arb_poly([s2.p[j] for j in range(1, s2.n)]), s2.n - 1, s2.E)
        return s2
class StructError(Exception): pass
