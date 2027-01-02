#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""_build_ub.py — UB witnesses for I*_n, n in argv (default 2..10).
BUILDER: floats PROPOSE node systems (symmetric parametrization for search
only + full-dimensional asymmetry polish); exact rationals CERTIFY.
Writes witness_ub_n{n}.txt: rational nodes + exact I as a fraction.
"""
import os
import sys
import random
from _lib_exact import F

import _lib_exact as X

BASE = os.path.dirname(os.path.abspath(__file__))
random.seed(20260811)


def I_float(xs):
    xs = list(map(float, xs))
    n = len(xs)
    total = 0.0
    for k in range(n):
        num = [1.0]
        den = 1.0
        for j in range(n):
            if j != k:
                new = [0.0] * (len(num) + 1)
                for i, c in enumerate(num):
                    new[i] += c * (-xs[j])
                    new[i + 1] += c
                num = new
                den *= (xs[k] - xs[j])
        sq = [0.0] * (2 * len(num) - 1)
        for i, a in enumerate(num):
            for j, b in enumerate(num):
                sq[i + j] += a * b
        total += sum(2.0 * c / (i + 1) for i, c in enumerate(sq)
                     if i % 2 == 0) / (den * den)
    return total


def sym_nodes(params, n):
    """params = interior half-nodes 0 < a_1 < ... < a_m (< 1), endpoints
    pinned at ±1; odd n adds the center 0."""
    a = sorted(min(max(p, 1e-9), 1.0 - 1e-9) for p in params)
    half = a + [1.0]
    nodes = [-v for v in reversed(half)] + ([0.0] if n % 2 else []) + half
    for i in range(len(nodes) - 1):
        if nodes[i + 1] - nodes[i] < 1e-12:
            nodes[i + 1] = nodes[i] + 1e-12
    return nodes


def nelder_mead(f, x0, step, tol=1e-16, itmax=4000):
    d = len(x0)
    if d == 0:
        return list(x0), f(x0)
    pts = [list(x0)]
    for i in range(d):
        p = list(x0)
        p[i] += step
        pts.append(p)
    vals = [f(p) for p in pts]
    for _ in range(itmax):
        order = sorted(range(d + 1), key=lambda i: vals[i])
        pts = [pts[i] for i in order]
        vals = [vals[i] for i in order]
        if abs(vals[-1] - vals[0]) < tol:
            break
        cen = [sum(p[i] for p in pts[:-1]) / d for i in range(d)]
        xr = [cen[i] + (cen[i] - pts[-1][i]) for i in range(d)]
        fr_ = f(xr)
        if fr_ < vals[0]:
            xe = [cen[i] + 2 * (cen[i] - pts[-1][i]) for i in range(d)]
            fe = f(xe)
            pts[-1], vals[-1] = (xe, fe) if fe < fr_ else (xr, fr_)
        elif fr_ < vals[-2]:
            pts[-1], vals[-1] = xr, fr_
        else:
            xc = [cen[i] + 0.5 * (pts[-1][i] - cen[i]) for i in range(d)]
            fc = f(xc)
            if fc < vals[-1]:
                pts[-1], vals[-1] = xc, fc
            else:
                for i in range(1, d + 1):
                    pts[i] = [(pts[i][j] + pts[0][j]) / 2 for j in range(d)]
                    vals[i] = f(pts[i])
    ib = min(range(d + 1), key=lambda i: vals[i])
    return pts[ib], vals[ib]


def coord_golden(f, x, iters=3):
    gr = (5 ** 0.5 - 1) / 2
    for _ in range(iters):
        for i in range(len(x)):
            lo = x[i] - 0.02
            hi = x[i] + 0.02
            c = hi - gr * (hi - lo)
            d = lo + gr * (hi - lo)
            def g(t):
                y = list(x)
                y[i] = t
                return f(y)
            fc, fd = g(c), g(d)
            for _ in range(80):
                if fc < fd:
                    hi, d, fd = d, c, fc
                    c = hi - gr * (hi - lo)
                    fc = g(c)
                else:
                    lo, c, fc = c, d, fd
                    d = lo + gr * (hi - lo)
                    fd = g(d)
            x[i] = c if fc < fd else d
    return x, f(x)


def build_n(n):
    m = (n - 2 + (n % 2 == 0)) // 2 if n > 2 else 0
    m = (n - 2) // 2  # interior half-node count with endpoints pinned
    fsym = lambda p: I_float(sym_nodes(p, n))
    # multistart: BT-style spreads
    best = (None, float("inf"))
    for spread in (0.6, 0.75, 0.9):
        p0 = [spread * (i + 1) / (m + 1) for i in range(m)]
        p, v = nelder_mead(fsym, p0, 0.02)
        if v < best[1]:
            best = (p, v)
    p, v = coord_golden(fsym, list(best[0]))
    nodes_f = sym_nodes(p, n)
    # full-dim asymmetric polish (search only)
    def ffull(q):
        y = sorted(min(1.0, max(-1.0, t)) for t in q)
        for i in range(len(y) - 1):
            if y[i + 1] - y[i] < 1e-9:
                y[i + 1] = y[i] + 1e-9
        return I_float(y)
    q, v4 = nelder_mead(ffull, list(nodes_f), 0.004)
    improved = v4 < v - 1e-12
    print("  n=%d float sym I=%.15f full I=%.15f (%s)"
          % (n, v, v4, "asym improved" if improved else "sym holds"))
    # rational snap ladder; enforce exact symmetry and endpoints for the
    # symmetric candidate (structure preserved exactly in the witness)
    cands = []
    for dl in (10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8):
        half = sorted(X.limden(t, dl) for t in p)
        if all(0 < a for a in half) and all(a < b for a, b in
                                            zip(half, half[1:])) \
                and (not half or half[-1] < 1):
            hv = half + [F(1)]
            nod = [-t for t in reversed(hv)] + ([F(0)] if n % 2 else []) + hv
            cands.append(tuple(nod))
        if improved:
            nod = tuple(sorted(X.limden(t, dl) for t in q))
            if len(set(nod)) == n and F(-1) <= nod[0] and nod[-1] <= F(1):
                cands.append(nod)
    best_nodes, best_val = None, None
    for nod in cands:
        try:
            val = X.I_exact(nod)
        except ValueError:
            continue
        if best_val is None or val < best_val:
            best_nodes, best_val = nod, val
    if best_val is None:
        raise RuntimeError("no rational candidate survived gates at n=%d" % n)
    path = os.path.join(BASE, "witness_ub_n%d.txt" % n)
    with open(path, "w", encoding="ascii") as f:
        f.write("# C6 UB witness n=%d (floats proposed, exact certified)\n"
                % n)
        f.write("n %d\n" % n)
        f.write("nodes %s\n" % " ".join(X.fr_str(v) for v in best_nodes))
        f.write("I %s\n" % X.fr_str(best_val))
        f.write("# I dec (12dp ceil) %s\n" % X.dec_str(best_val, 12, "ceil"))
    print("  n=%d UB = %s  nodes=%s" % (n, X.dec_str(best_val, 12, "ceil"),
                                        [str(t) for t in best_nodes]))
    return best_val


def main():
    ns = [int(a) for a in sys.argv[1:]] or list(range(2, 11))
    for n in ns:
        build_n(n)
    return 0


if __name__ == "__main__":
    sys.exit(main())
