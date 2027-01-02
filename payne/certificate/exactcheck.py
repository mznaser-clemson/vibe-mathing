"""Verifier.  Second checker for (227), rational arithmetic only (no rounding analysis), other algebra than ivcheck.py:
the matrix of (PW) is evaluated exactly at tensor nodes (pointF, statement), Bernstein control matrices by the exact inverse Bernstein-Vandermonde matrix,
multipliers are dyadic numbers proposed by a floating search, positive definiteness by leading minors in integers (Bareiss) of the matrix rounded to 2^-40 minus 2^-36 I.
Wall and far field: ivcheck.Cert.wall_test, far_test (already rational).
usage: python exactcheck.py FILE.. [procs=8] [log=..]"""
import os, sys, time, json
sys.dont_write_bytecode = True
from gmpy2 import mpq, mpz
from ivcheck import *
from multiprocessing import Pool

def bvinv(n):
    """exact inverse of V[k][i]=B_i^n(k/n)"""
    A = [[mpq(comb(n, i))*mpq(k, n)**i*(1-mpq(k, n))**(n-i) for i in range(n+1)] + [mpq(int(k == j)) for j in range(n+1)] for k in range(n+1)]
    for c in range(n+1):
        p = next(r for r in range(c, n+1) if A[r][c] != 0); A[c], A[p] = A[p], A[c]; x = A[c][c]; A[c] = [v/x for v in A[c]]
        for r in range(n+1):
            if r != c and A[r][c] != 0: f = A[r][c]; A[r] = [u-f*v for u, v in zip(A[r], A[c])]
    return [r[n+1:] for r in A]

def row(k, i, x):
    """values and derivatives of the four splines i-3..i at x in the cell [k_i,k_i+1] (exact)"""
    e = lambda a: [mpq(int(a == b)) for b in range(4)]; v = [e(a) for a in range(4)]; w = [None]*4
    for a in range(1, 4): j = i-3+a; f = 3/(k[j+3]-k[j]); w[a] = [f*(int(a == b)-int(a-1 == b)) for b in range(4)]
    for r in range(1, 4):
        for a in range(3, r-1, -1): j = i-3+a; lo, hi = k[j], k[j+4-r]; f = (x-lo)/(hi-lo); v[a] = [(1-f)*p+f*q for p, q in zip(v[a-1], v[a])]
    for r in range(1, 3):
        for a in range(3, r, -1): j = i-3+a; lo, hi = k[j], k[j+3-r]; f = (x-lo)/(hi-lo); w[a] = [(1-f)*p+f*q for p, q in zip(w[a-1], w[a])]
    return v[3], w[3]

def minors_positive(A):
    """A integer symmetric: all leading minors > 0 (fraction free elimination)"""
    n = len(A); A = [list(r) for r in A]; prev = mpz(1)
    for k in range(n):
        if A[k][k] <= 0: return False
        for i in range(k+1, n):
            for j in range(k+1, i+1): A[i][j] = (A[k][k]*A[i][j]-A[i][k]*A[j][k])//prev; A[j][i] = A[i][j]
        prev = A[k][k]
    return True

class X:
    def __init__(s, fn, kw):
        c = s.c = Cert(fn, **kw); q = lambda a: [mpq(float(x)) for x in a]; s.k1, s.k2 = q(c.k1), q(c.k2); s.C = [[[mpq(float(x)) for x in r] for r in f] for f in c.C]; s.K = mpq(c.KA2); s.Q = [mpq(x.numerator, x.denominator) for x in c.Qx]; s.B0 = mpq(c.B0); s.dm, s.dp = mpq(c.dm), mpq(c.dp); s.inv = {n: bvinv(n) for n in (5, 6, 2*len(s.Q)+3, 2*len(s.Q)+4)}
    def net(s, inside, a1, b1, a2, b2, i1, i2, dval, u0, u1):
        """exact control matrices; dval=None means z1+d=0"""
        n1, n2 = (2*len(s.Q)+4, 2*len(s.Q)+3) if inside else (6, 5); R2 = []
        for l in range(n2+1):
            z = a2+(b2-a2)*l/n2; v, w = row(s.k2, i2, z); R2.append((z, [[sum(v[b]*s.C[f][i1-3+a][i2-3+b] for b in range(4)) for a in range(4)] for f in range(19)], [[sum(w[b]*s.C[f][i1-3+a][i2-3+b] for b in range(4)) for a in range(4)] for f in range(19)]))
        G = []
        for k in range(n1+1):
            z1 = a1+(b1-a1)*k/n1; v, w = row(s.k1, i1, z1); ph = mpq(0) if dval is None else z1+dval; L = []
            for z2, T, Td in R2:
                val = [sum(v[a]*T[f][a] for a in range(4)) for f in range(19)]; d1 = [sum(w[a]*T[f][a] for a in range(4)) for f in range(19)]; d2 = [sum(v[a]*Td[f][a] for a in range(4)) for f in range(19)]
                for f in (1, 4): val[f], d1[f], d2[f] = ph*val[f], val[f]+ph*d1[f], ph*d2[f]
                L.append(pointF(z1, z2, val, d1, d2, inside, None if inside else (u0+u1-z1*z1-z2*z2)/(u0*u1), s.Q, s.B0, mpq(0)))
            G.append(L)
        I1, I2 = s.inv[n1], s.inv[n2]; out = [[[None]*12 for _ in range(12)] for _ in range((n1+1)*(n2+1))]
        for p in range(12):
            for q in range(p+1):
                E = [[G[k][l][p][q] for l in range(n2+1)] for k in range(n1+1)]
                if all(x == 0 for r in E for x in r): H = E
                else:
                    H1 = [[sum(I2[j][l]*r[l] for l in range(n2+1)) for j in range(n2+1)] for r in E]; H = [[sum(I1[i][k]*H1[k][j] for k in range(n1+1)) for j in range(n2+1)] for i in range(n1+1)]
                for i in range(n1+1):
                    for j in range(n2+1): out[i*(n2+1)+j][p][q] = out[i*(n2+1)+j][q][p] = H[i][j]
        return out
    def box(s, a1, b1, a2, b2, i1, i2, cnt):
        lo = lambda a, b: mpq(0) if a <= 0 <= b else min(a*a, b*b); rlo, rhi = lo(a1, b1)+lo(a2, b2), max(a1*a1, b1*b1)+max(a2*a2, b2*b2); strip = b1 <= -s.dm; mu = np.zeros(9)
        for inside in (True, False):
            if (inside and rlo > s.K) or (not inside and rhi < s.K): continue
            u0 = max(rlo, s.K); u1 = max(rhi, u0*(1+mpq(1, 2**20)))
            for e in (0, 1):
                for F in s.net(inside, a1, b1, a2, b2, i1, i2, (None if strip else s.dm) if e == 0 else s.dp, u0, u1):
                    cnt[1] += 1; Ff = np.array([[float(x) for x in r] for r in F])
                    if not s.pd(F, mu):
                        sl = search(Ff, mu, .6)
                        if sl <= 0 or not s.pd(F, mu): return False
        return True
    @staticmethod
    def pd(F, mu):
        """F + sum mu K > 0 for the dyadic mu: rounding to 2^-40 changes the norm by at most 12*2^-41 < 2^-36"""
        N = 2**40; A = [[mpz(round(x*N)) for x in r] for r in F]
        for l, (p, q, r, t) in enumerate(KI.tolist()): m = mpz(round(float(mu[l])*2**20))*2**19; A[p][q] += m; A[q][p] += m; A[r][t] -= m; A[t][r] -= m
        for i in range(12): A[i][i] -= 16
        return minors_positive(A)
_x = None
def init(fn, kw): global _x; _x = X(fn, kw)
def work(st):
    a = [mpq(float(x)) for x in st[:4]]; S = [(*a, 0)]; cnt = [0, 0, 0, mpq(0)]
    while S:
        a1, b1, a2, b2, lev = S.pop()
        if _x.box(a1, b1, a2, b2, int(st[4]), int(st[5]), cnt): cnt[0] += 1; cnt[2] = max(cnt[2], lev); cnt[3] += (b1-a1)*(b2-a2); continue
        if lev >= 14: return False, cnt, [float(x) for x in (a1, b1, a2, b2)]
        if b1-a1 >= b2-a2: m = (a1+b1)/2; S += [(a1, m, a2, b2, lev+1), (m, b1, a2, b2, lev+1)]
        else: m = (a2+b2)/2; S += [(a1, b1, a2, m, lev+1), (a1, b1, m, b2, lev+1)]
    return True, cnt, None

def certify_exact(fn, procs=8, **kw):
    c = Cert(fn, **kw); t = time.time(); r = dict(file=c.name, sha256=c.sha, checker=hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()[:16], dm=c.dm, dp=c.dp, arithmetic="rational", exact=c.exact_conditions(), far=c.far_test(), wall=c.wall_test())
    if not r["exact"]:
        with Pool(procs, init, (fn, kw)) as P: L = P.map(work, list(c.starts()), chunksize=1)
        area = sum(x[1][3] for x in L) == (mpq(float(c.b1[-1]))+mpq(c.dp))*mpq(float(c.b2[-1])); r.update(pd=all(x[0] for x in L) and bool(area), tiling=bool(area), boxes=sum(x[1][0] for x in L), matrices=sum(x[1][1] for x in L), level=max(x[1][2] for x in L), bad=[x[2] for x in L if not x[0]][:4])
    r["CERTIFIED"] = bool(not r["exact"] and r["far"][0] and r["wall"][0] and r.get("pd", False)); r["sec"] = round(time.time()-t, 1); r["procs"] = procs; return r

if __name__ == "__main__":
    a = sys.argv[1:]; o = dict(x.split("=", 1) for x in a if "=" in x)
    for fn in [x for x in a if "=" not in x]:
        r = certify_exact(fn, int(o.get("procs", 8))); print(json.dumps(r), flush=True)
        if "log" in o: open(o["log"], "a", encoding="utf-8").write(json.dumps(dict(r, time=time.strftime("%Y-%m-%d %H:%M:%S"))) + "\n")
