#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""_certify_gaps.py — fail-closed verifier for witness_gaps.txt.

EXACT ONLY. For each (n, family) record it re-proves, without trusting the
builder:
  1. Root completeness: the recorded brackets are pairwise disjoint,
     increasing, each shows an EXACT sign change of the defining polynomial
     (P'_{n-1} for FEK interior nodes, T_n for XCH), and their count equals
     the polynomial degree — hence every real root is captured, one per
     bracket (no cherry-picking).
  2. Family construction: FEK box = {-1} + brackets + {+1}; XCH box =
     brackets / (largest bracket), endpoints pinned to the exact values
     +-1 (y_1 = -y_n by T_n symmetry, verified exactly via poly parity).
  3. Enclosure: I over the interval box via X.box_I_lo, giving
     [I_lo, I_hi] containing I(family nodes).
  4. Strict gap: I_lo - I(UB witness) >= claimed gap > 0, with the UB
     witness value recomputed exactly from its own file.
  5. FEK sanity: closed form 2 - 2/(2n-1) lies inside the enclosure.
Prints the exact theorem statement per record. Any failure aborts (exit 1).
"""
import os
import sys
from _lib_exact import F

import _lib_exact as X

BASE = os.path.dirname(os.path.abspath(__file__))


def cheb(n):
    """Chebyshev T_n, exact coefficients (independent of the builder)."""
    a, b = [F(1)], [F(0), F(1)]
    if n == 0:
        return a
    for _ in range(n - 1):
        a, b = b, X.padd(X.pmul([F(0), F(2)], b), [-c for c in a])
    return b


def fail(msg):
    print("CERTIFY FAIL: %s" % msg)
    sys.exit(1)


def read_ub(n):
    path = os.path.join(BASE, "witness_ub_n%d.txt" % n)
    nodes = None
    val = None
    with open(path, "r", encoding="ascii") as f:
        for line in f:
            t = line.split()
            if not t or t[0].startswith("#"):
                continue
            if t[0] == "nodes":
                nodes = tuple(X.parse_fr(s) for s in t[1:])
            elif t[0] == "I":
                val = X.parse_fr(t[1])
    if nodes is None or val is None or len(nodes) != n:
        fail("UB witness unreadable n=%d" % n)
    if not X.certify_value_claim(nodes, val):
        fail("UB witness does not recompute n=%d" % n)
    return val


def check_brackets(poly, brs, need):
    """Exact root-completeness proof: len == degree, disjoint increasing,
    sign change on each."""
    deg = len(poly) - 1
    while deg > 0 and poly[deg] == 0:
        deg -= 1
    if deg != need or len(brs) != need:
        fail("bracket count %d != degree %d" % (len(brs), deg))
    prev_hi = None
    for lo, hi in brs:
        if not (lo < hi):
            fail("empty bracket")
        if prev_hi is not None and not (lo >= prev_hi):
            fail("brackets overlap / not increasing")
        prev_hi = hi
        slo = X.peval(poly, lo)
        shi = X.peval(poly, hi)
        if slo == 0 or shi == 0 or (slo > 0) == (shi > 0):
            fail("no exact sign change in bracket")


def main():
    path = os.path.join(BASE, "witness_gaps.txt")
    recs = []
    with open(path, "r", encoding="ascii") as f:
        cur = None
        for line in f:
            t = line.split()
            if not t or t[0].startswith("#"):
                continue
            if t[0] == "n":
                cur = {"n": int(t[1]), "fam": t[3],
                       "gap": X.parse_fr(t[5]), "Ilo": X.parse_fr(t[7]),
                       "Ihi": X.parse_fr(t[9]), "items": []}
                recs.append(cur)
            elif t[0] == "node":
                if t[1] == "X":
                    cur["items"].append(("X", X.parse_fr(t[2])))
                else:
                    cur["items"].append(("B", X.parse_fr(t[2]),
                                         X.parse_fr(t[3])))
    if not recs:
        fail("no records")
    st_cache = {}
    ub_cache = {}
    for r in recs:
        n, fam = r["n"], r["fam"]
        st = st_cache.setdefault(n, X.Static(n))
        ub = ub_cache.setdefault(n, read_ub(n))
        items = r["items"]
        if len(items) != n:
            fail("n=%d %s: %d nodes recorded" % (n, fam, len(items)))
        if fam == "FEK":
            if items[0] != ("X", F(-1)) or items[-1] != ("X", F(1)):
                fail("n=%d FEK: endpoints not exactly +-1" % n)
            brs = [(it[1], it[2]) for it in items[1:-1]]
            for it in items[1:-1]:
                if it[0] != "B":
                    fail("n=%d FEK: interior node not a bracket" % n)
            dp = X.pdiff(X.legendre(n - 1))
            check_brackets(dp, brs, n - 2)
            box = tuple([(F(-1), F(-1))]
                        + [(lo, hi) for lo, hi in brs]
                        + [(F(1), F(1))])
        elif fam == "XCH":
            for it in items:
                if it[0] != "B":
                    fail("n=%d XCH: non-bracket node" % n)
            brs = [(it[1], it[2]) for it in items]
            T = cheb(n)
            # verify parity: T_n(-x) = (-1)^n T_n(x) exactly, so the root
            # set is symmetric and y_1 = -y_n, giving x_1 = -1, x_n = 1.
            for i, c in enumerate(T):
                if i % 2 != n % 2 and c != 0:
                    fail("n=%d XCH: T_n parity broken" % n)
            check_brackets(T, brs, n)
            if not (brs[-1][0] > 0):
                fail("n=%d XCH: largest root bracket not positive" % n)
            ymax = brs[-1]
            box = []
            for lo, hi in brs:
                q = X.idiv((lo, hi), ymax)
                box.append((max(q[0], F(-1)), min(q[1], F(1))))
            # exact endpoints: x_n = y_n/y_n = 1; x_1 = -y_n/y_n = -1
            # (parity verified above => y_1 = -y_n exactly)
            box[0] = (F(-1), F(-1))
            box[-1] = (F(1), F(1))
            box = tuple(box)
        else:
            fail("unknown family %s" % fam)
        v = X.box_I_lo(st, box)
        if v[0] < r["Ilo"]:
            fail("n=%d %s: claimed I_lo not reproduced" % (n, fam))
        if r["gap"] <= 0:
            fail("n=%d %s: nonpositive claimed gap" % (n, fam))
        if v[0] - ub < r["gap"]:
            fail("n=%d %s: claimed gap not reproduced" % (n, fam))
        if fam == "FEK":
            cf = 2 - F(2, 2 * n - 1)
            if not (v[0] <= cf <= v[1]):
                fail("n=%d FEK: closed form outside enclosure" % n)
        print("THEOREM n=%d %s: I(UB witness) = %s < %s <= I(%s nodes); "
              "certified gap >= %s"
              % (n, fam, X.dec_str(ub, 12, "ceil"),
                 X.dec_str(v[0], 12, "floor"), fam,
                 X.dec_str(r["gap"], 8, "floor")))
    print("ALL GAP THEOREMS CERTIFIED (%d records)" % len(recs))
    return 0


if __name__ == "__main__":
    sys.exit(main())
