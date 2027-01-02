"""Box certificates for the Lean check of Theorem 5.

For one data file this program records what the Lean test needs and cannot search for itself:
  cuts   the cut points in z1 of the start boxes (integers n for n / 2^30),
  cells  for every start box (z1 intervals outside, z2 intervals inside) the tree of halvings; a leaf
         carries one list of multiplier vectors for each net of control matrices of the box,
  wall   the same trees for the strip at the mediator (leaves carry no data),
  far    the multipliers for the matrix of the unbounded region.
A multiplier vector is nine integers m with mu_l = m_l / 2^20.

The acceptance test of a control matrix F with multipliers mu is the one of the Lean file:
floor(2^40 (F + sum mu_l N_l)) - 16 I has positive leading minors.  The control matrices come from
exactcheck.py (rational numbers), the multipliers from the floating point search of ivcheck.py.
Nothing in the output is trusted by Lean: it tests every box again.

usage: python -B export_boxes.py FILE.npz OUT.json [procs=8]
"""
import sys, os, json, time
sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction as Fr
from gmpy2 import mpq, mpz
from multiprocessing import Pool
# exactcheck.py and ivcheck.py are in the certificate folder, beside the folder `slabs` of the data file
for _a in sys.argv[1:2]:
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(_a))))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "certificate"))
import exactcheck as ec
from ivcheck import Cert, search, KI, pointF

SC = 2**30
KIL = KI.tolist()

def fl(x, N=2**40):
    x = mpq(x) * N
    return mpz(x.numerator // x.denominator)

def pd(A0, m):
    """A0 = floor(2^40 F); m nine integers; the test of the Lean file"""
    A = [list(r) for r in A0]
    for l, (p, q, r, t) in enumerate(KIL):
        k = mpz(m[l]) * 2**19
        A[p][q] += k; A[q][p] += k; A[r][t] -= k; A[t][r] -= k
    for i in range(12): A[i][i] -= 16
    return ec.minors_positive(A)

_x = None
def init(fn):
    global _x
    _x = ec.X(fn, {})

def box(a1, b1, a2, b2, i1, i2, cnt):
    """one list of multiplier vectors for each net that the box needs (inside: two ends, outside: two ends);
    in each net the test starts with mu = 0 and takes the next vector of its list when a matrix fails"""
    s = _x
    lo = lambda a, b: mpq(0) if a <= 0 <= b else min(a*a, b*b)
    rlo, rhi = lo(a1, b1) + lo(a2, b2), max(a1*a1, b1*b1) + max(a2*a2, b2*b2)
    strip = b1 <= -s.dm
    out = []
    for inside in (True, False):
        if (inside and rlo > s.K) or (not inside and rhi < s.K): continue
        u0 = max(rlo, s.K); u1 = max(rhi, u0*(1 + mpq(1, 2**20)))
        for e in (0, 1):
            cur = [0]*9; used = []
            for F in s.net(inside, a1, b1, a2, b2, i1, i2, (None if strip else s.dm) if e == 0 else s.dp, u0, u1):
                cnt[1] += 1
                A0 = [[fl(x) for x in r] for r in F]
                if pd(A0, cur): continue
                mu = np.array(cur, float) / 2**20
                sl = search(np.array([[float(x) for x in r] for r in F]), mu, .6)
                if sl <= 0: return None
                cand = [int(round(float(v) * 2**20)) for v in mu]
                if not pd(A0, cand): return None
                cur = cand; used.append(cand); cnt[2] += 1
            out.append(used)
    return out

def tree(a1, b1, a2, b2, i1, i2, lev, cnt):
    r = box(a1, b1, a2, b2, i1, i2, cnt)
    if r is not None:
        cnt[0] += 1; cnt[3] = max(cnt[3], lev)
        return {"m": r}
    if lev >= 14: raise SystemExit("box not proved at level 14: %r" % ([float(x) for x in (a1, b1, a2, b2)],))
    if b1 - a1 >= b2 - a2:
        m = (a1 + b1) / 2
        return {"d": 1, "l": tree(a1, m, a2, b2, i1, i2, lev+1, cnt), "r": tree(m, b1, a2, b2, i1, i2, lev+1, cnt)}
    m = (a2 + b2) / 2
    return {"d": 2, "l": tree(a1, b1, a2, m, i1, i2, lev+1, cnt), "r": tree(a1, b1, m, b2, i1, i2, lev+1, cnt)}

def work(st):
    a = [mpq(float(x)) for x in st[:4]]; cnt = [0, 0, 0, 0]
    t = tree(*a, int(st[4]), int(st[5]), 0, cnt)
    return t, cnt

def wall(c):
    """the boxes of Cert.wall_test as trees, and the smallest control value of a11"""
    assert c.dm < c.dp
    cuts = sorted({Fr(-c.dp), Fr(-c.dm)} | {Fr(float(x)) for x in c.b1 if -c.dp < x < -c.dm})
    low = [None]; n = [0]
    def rec(a1, b1, a2, b2):
        i, j, l = c.cell(c.k1, (a1+b1)/2), c.cell(c.k2, (a2+b2)/2), c.cell(c.k0, (a2+b2)/2)
        W1, W2, W0 = c.bernx(c.k1, i, a1, b1), c.bernx(c.k2, j, a2, b2), c.bernx(c.k0, l, a2, b2)
        T = lambda f: [[sum(W1[p][a]*W2[q][b]*Fr(float(c.C[f, i-3+a, j-3+b])) for a in range(4) for b in range(4)) for q in range(4)] for p in range(4)]
        a11, a22, a02, a00 = T(9), T(11), T(8), T(6)
        rh = [sum(W0[q][b]*Fr(float(c.rho[l-3+b])) for b in range(4)) for q in range(4)]
        dr = [3*(rh[q+1]-rh[q])/(b2-a2) for q in range(3)]; r1 = [dr[0], (dr[0]+2*dr[1])/3, (2*dr[1]+dr[2])/3, dr[2]]
        M = [(a22[p][q], a02[p][q]+rh[q], a00[p][q]+r1[q]) for p in range(4) for q in range(4)]
        w1 = min(x for r in a11 for x in r); n[0] += 1
        if w1 > 0 and all(x > 0 and y > 0 and x*y > cc*cc for x, cc, y in M):
            low[0] = w1 if low[0] is None else min(low[0], w1)
            return {"m": []}
        if b2 - a2 < Fr(1, 2**14): raise SystemExit("wall not proved")
        if b1 - a1 > b2 - a2:
            m = (a1+b1)/2
            return {"d": 1, "l": rec(a1, m, a2, b2), "r": rec(m, b1, a2, b2)}
        m = (a2+b2)/2
        return {"d": 2, "l": rec(a1, b1, a2, m), "r": rec(a1, b1, m, b2)}
    trees = [rec(cuts[i], cuts[i+1], Fr(float(c.b2[j])), Fr(float(c.b2[j+1]))) for i in range(len(cuts)-1) for j in range(len(c.b2)-1)]
    return [int(x*SC) for x in cuts], trees, low[0], n[0]

def far(c):
    cst = [Fr(float(x)) for x in c.const]; o = [Fr(0)]*19
    F = pointF(Fr(0), Fr(0), cst, o, o, False, 1/Fr(c.KA2), c.Qx, Fr(c.B0))
    mu = np.zeros(9); search(np.array([[float(x) for x in r] for r in F]), mu, .5)
    m = [int(round(float(v)*2**20)) for v in mu]
    A0 = [[fl(mpq(x.numerator, x.denominator)) for x in r] for r in F]
    assert pd(A0, m), "far field"
    return m

def export(fn, out, procs=8):
    t = time.time(); c = Cert(fn)
    assert not c.exact_conditions()
    st = c.starts()
    c1 = sorted({-c.dp, -c.dm} | {float(x) for x in c.b1 if x > -c.dp})
    n2 = len(c.b2) - 1
    assert len(st) == (len(c1)-1)*n2
    with Pool(procs, init, (fn,)) as P: L = P.map(work, list(st), chunksize=1)
    wc, wt, wlow, wn = wall(c)
    d = {"cuts": [int(Fr(x)*SC) for x in c1], "cells": [x[0] for x in L], "wallcuts": wc, "wall": wt, "far": far(c)}
    info = dict(file=os.path.basename(fn), boxes=sum(x[1][0] for x in L), matrices=sum(x[1][1] for x in L), multipliers=sum(x[1][2] for x in L),
                level=max(x[1][3] for x in L), start=len(st), wall_boxes=wn, wall_a11=[int(wlow.numerator), int(wlow.denominator)], sec=round(time.time()-t, 1))
    with open(out, "w", encoding="ascii", newline="\n") as g: g.write(json.dumps(d, separators=(",", ":")) + "\n")
    return info

if __name__ == "__main__":
    a = sys.argv[1:]; o = dict(x.split("=", 1) for x in a if "=" in x); a = [x for x in a if "=" not in x]
    r = export(a[0], a[1], int(o.get("procs", 8)))
    r["bytes"] = os.path.getsize(a[1])
    print(json.dumps(r), flush=True)
