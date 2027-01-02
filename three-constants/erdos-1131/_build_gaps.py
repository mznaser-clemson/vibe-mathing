#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""_build_gaps.py — node-family gap witnesses (deliverable 3).

Families (algebraic definitions; BT97 compared these against their optimum):
  FEK  — Fekete / Legendre-integral nodes: {-1, 1} + roots of P'_{n-1}
         (equivalently roots of (1-x²)P'_{n-1}; ESVV closed form
         I = 2 - 2/(2n-1)).
  XCH  — extended Chebyshev: y_k/y_max where y_k = roots of T_n (Chebyshev),
         y_max the largest.
For each n and family: float-propose root brackets, verify sign change
exactly, shrink by exact bisection to width 2^-80, write witness_gaps.txt
with the claimed strict gap  g = I_lo(family) - I(UB witness) > 0.
The exact statement proven is printed by _certify_gaps.py.
"""
import math
import os
import sys
from _lib_exact import F

import _lib_exact as X

BASE = os.path.dirname(os.path.abspath(__file__))
BITS = 80


def cheb(n):
    a, b = [F(1)], [F(0), F(1)]
    if n == 0:
        return a
    for _ in range(n - 1):
        a, b = b, X.padd(X.pmul([F(0), F(2)], b), [-c for c in a])
    return b


def isolate(poly, approx):
    """Exact bisection bracket of width 2^-BITS around a float root proposal.
    Returns (lo, hi) with exact sign change, or None."""
    w = F(1, 1 << 20)
    lo = X.limden(approx, 1 << 30) - w
    hi = lo + 2 * w
    slo = X.peval(poly, lo)
    shi = X.peval(poly, hi)
    if slo == 0 or shi == 0 or (slo > 0) == (shi > 0):
        return None
    for _ in range(BITS + 21):
        mid = (lo + hi) / 2
        sm = X.peval(poly, mid)
        if sm == 0:
            lo, hi = mid - F(1, 1 << (BITS + 5)), mid + F(1, 1 << (BITS + 5))
            break
        if (sm > 0) == (slo > 0):
            lo, slo = mid, sm
        else:
            hi, shi = mid, sm
        if hi - lo < F(1, 1 << BITS):
            break
    return (lo, hi)


def family_nodes(n, fam):
    """Returns list of per-node items: either ('X', frac) exact node or
    ('B', lo, hi) bracket of a defining-polynomial root, plus the polynomial
    tag used ('dP' for P'_{n-1}, 'T' for T_n) and a scale spec."""
    if fam == "FEK":
        dp = X.pdiff(X.legendre(n - 1))       # degree n-2, roots interior
        roots = []
        for k in range(1, n - 1):
            # float proposals via Newton from Chebyshev starts
            t = math.cos(math.pi * (n - 1 - k) / (n - 1))
            for _ in range(60):
                f0 = float(X.peval(dp, X.limden(t, 1 << 40)))
                f1 = float(X.peval(X.pdiff(dp),
                                   X.limden(t, 1 << 40)))
                if f1 == 0:
                    break
                t -= f0 / f1
            br = isolate(dp, t)
            if br is None:
                raise RuntimeError("FEK root isolation failed n=%d" % n)
            roots.append(br)
        items = [("X", F(-1))] + [("B", lo, hi) for lo, hi in roots] \
            + [("X", F(1))]
        return items, "dP"
    if fam == "XCH":
        T = cheb(n)
        brs = []
        for k in range(n):
            t = math.cos(math.pi * (2 * (n - k) - 1) / (2 * n))
            br = isolate(T, t)
            if br is None:
                raise RuntimeError("XCH root isolation failed n=%d" % n)
            brs.append(br)
        return [("B", lo, hi) for lo, hi in brs], "T"
    raise ValueError(fam)


def read_ub(n):
    path = os.path.join(BASE, "witness_ub_n%d.txt" % n)
    with open(path, "r", encoding="ascii") as f:
        for line in f:
            t = line.split()
            if t and t[0] == "I":
                return X.parse_fr(t[1])
    raise RuntimeError("no UB witness n=%d" % n)


def main():
    ns = [int(a) for a in sys.argv[1:]] or list(range(4, 11))
    out = [("# C6 gap witnesses: strict I(UB witness) < I(family)\n"
            "# fam FEK: nodes -1,1 + roots of P'_{n-1}; XCH: roots of T_n "
            "scaled by 1/y_max\n")]
    st_cache = {}
    for n in ns:
        st = st_cache.setdefault(n, X.Static(n))
        ub = read_ub(n)
        for fam in ("FEK", "XCH"):
            items, tag = family_nodes(n, fam)
            # build interval box (XCH: divide by largest-root interval)
            if fam == "XCH":
                ymax = (items[-1][1], items[-1][2])
                box = []
                for it in items:
                    iv = (it[1], it[2])
                    q = X.idiv(iv, ymax)
                    q = (max(q[0], F(-1)), min(q[1], F(1)))
                    box.append(q)
                box[-1] = (F(1), F(1))
            else:
                box = [(it[1], it[1]) if it[0] == "X" else (it[1], it[2])
                       for it in items]
            v = X.box_I_lo(st, tuple(box))
            gap = v[0] - ub
            if gap <= 0:
                raise RuntimeError("gap not positive: n=%d %s" % (n, fam))
            fek_cf = 2 - F(2, 2 * n - 1)
            note = ""
            if fam == "FEK":
                if not (v[0] <= fek_cf <= v[1]):
                    raise RuntimeError("FEK enclosure misses closed form")
                note = " closedform-inside"
            out.append("n %d fam %s gap %s Ilo %s Ihi %s%s\n"
                       % (n, fam, X.fr_str(gap), X.fr_str(v[0]),
                          X.fr_str(v[1]), note))
            for it in items:
                if it[0] == "X":
                    out.append("node X %s\n" % X.fr_str(it[1]))
                else:
                    out.append("node B %s %s\n"
                               % (X.fr_str(it[1]), X.fr_str(it[2])))
            print("n=%d %s: I in [%s, %s]  gap=%.6g%s"
                  % (n, fam, X.dec_str(v[0], 10, "floor"),
                     X.dec_str(v[1], 10, "ceil"), float(gap), note))
    with open(os.path.join(BASE, "witness_gaps.txt"), "w",
              encoding="ascii") as f:
        f.writelines(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
