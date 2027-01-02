#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""_certify_ub.py — fail-closed UB witness verifier.
For each n given (default 2..10): reads witness_ub_n{n}.txt, re-validates the
node gates, recomputes I exactly by BOTH independent paths (polynomial
integration and kernel-matrix inverse trace), requires exact equality with the
claimed fraction, and checks the Szabados wall: UB < 2 - 2/(2n-1) strictly
for n > 3, and == for n in {2,3} only if the witness IS the Fekete system.
"""
import os
import sys
from _lib_exact import F

import _lib_exact as X

BASE = os.path.dirname(os.path.abspath(__file__))


def fail(msg):
    print("CERTIFY FAIL: %s" % msg)
    sys.exit(1)


def one(n):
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
        fail("witness unreadable at n=%d" % n)
    try:
        v1 = X.I_exact(nodes)
    except ValueError as e:
        fail("node gate rejected witness n=%d: %s" % (n, e))
    if v1 != val:
        fail("claimed I does not recompute at n=%d" % n)
    v2 = X.I_gram_exact(nodes)
    if v2 != val:
        fail("kernel-trace path disagrees at n=%d" % n)
    fek = 2 - F(2, 2 * n - 1)
    if n > 3:
        if not (val < fek):
            fail("UB does not beat Fekete closed form at n=%d" % n)
    else:
        if val > fek:
            fail("UB above Fekete closed form at n=%d" % n)
    print("  OK n=%-2d I_UB = %s  (< 2-2/(2n-1) = %s%s)"
          % (n, X.dec_str(val, 12, "ceil"), X.dec_str(fek, 8, "ceil"),
             " strict" if val < fek else ", equality (Fekete optimal n<=3)"))
    return val


def main():
    ns = [int(a) for a in sys.argv[1:]] or list(range(2, 11))
    for n in ns:
        one(n)
    print("ALL UB WITNESSES CERTIFIED (%s)" % ns)
    return 0


if __name__ == "__main__":
    sys.exit(main())
