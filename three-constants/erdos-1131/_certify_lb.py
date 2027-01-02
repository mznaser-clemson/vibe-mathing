#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""_certify_lb.py — fail-closed verifier for witness_lb_n{n}.txt.gz.

EXACT ONLY (imports _lib_exact; no floats touch any verdict). Re-derives the
box tree from the recorded actions and re-proves every step:

  root      must equal contract(([-1,1])^n, wlog).  WLOG legitimacy rests on
            reflection invariance (re-verified as a control here at random
            rational nodes, exact equality).
  S m mid   children = contract of the two halves; a dropped child ('x') must
            re-derive to an EMPTY contraction, else FAIL (dropped-box tamper).
  C m L|H   collapse: re-computes the interval gradient on the box and checks
            the recorded sign condition (>=0 for L, <=0 for H) and that the
            box is separated; child re-derived by contraction of the face.
  V F/T fl  recomputes the named floor exactly; requires recomputed >= fl and
            fl >= prune = ub - tau.  (V F may be re-proved by the cheaper
            kernel-only floor first; both are valid floors on their own.)
  V G fl    recomputes the SPD trace floor (trace_floor) >= fl >= prune.
  V D       recomputes that the box is entirely degenerate (floor +inf).
  P fl      recomputes direct interval value floor >= fl.
  KE/KI     re-runs the Krawczyk operator with the RECORDED preconditioner C
            (exact rationals from the certificate) and checks the claimed
            verdict, the strictness side conditions (separated box, no
            interior-value fixes, free vars strictly inside (-1,1) when vars
            1/n are free), and for KI replays the contraction and requires
            box_I_lo(final) >= fl.
  U fl      unresolved leaf: recomputes floor_terms >= fl (budget-run only).
  final     every node must be resolved; every leaf floor >= lb claim, i.e.
            lb <= min(prune, min leaf floors). Any violation aborts (exit 1).

Also re-certifies the UB witness (exact recomputation) so the bracket
[lb, ub] printed here is certified end-to-end by this single process.
"""
import gzip
import os
import sys
from _lib_exact import F

import _lib_exact as X

BASE = os.path.dirname(os.path.abspath(__file__))


def fail(msg):
    print("CERTIFY FAIL: %s" % msg)
    sys.exit(1)


def check_reflection(n):
    import random
    random.seed(1234 + n)
    for _ in range(2):
        while True:
            xs = tuple(sorted(F(random.randint(-999, 999), 1001)
                              for _ in range(n)))
            if len(set(xs)) == n:
                break
        refl = tuple(sorted(-v for v in xs))
        if X.I_exact(xs) != X.I_exact(refl):
            fail("reflection invariance broken at n=%d" % n)


def main():
    if len(sys.argv) < 2:
        fail("usage: _certify_lb.py <n> [certpath]")
    n = int(sys.argv[1])
    path = sys.argv[2] if len(sys.argv) > 2 else \
        os.path.join(BASE, "witness_lb_n%d.txt.gz" % n)
    st = X.Static(n)
    check_reflection(n)

    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt", encoding="ascii") as f:
        header = f.readline().split()
        if (len(header) < 3 or header[0] != "C6LB"
                or header[1] not in ("fmt1", "fmt2")):
            fail("bad header")
        # fmt2 = centered-form (mean-value) tightened pair floors.  The
        # flag is dispatched from the certificate header so that frozen
        # fmt1 certificates replay under the exact floors they were
        # built with (keeps the B7 floor-tamper control meaningful).
        tight = header[1] == "fmt2"
        if header[2] != "n=%d" % n:
            fail("n mismatch")
        if header[3] != "wlog=1":
            fail("unknown wlog mode")
        kv = {}
        for _ in range(3):
            t = f.readline().split()
            kv[t[0]] = X.parse_fr(t[1])
        ub, tau, lb = kv["ub"], kv["tau"], kv["lb"]
        if tau <= 0:
            fail("nonpositive tau")
        prune = ub - tau
        # UB witness re-certification
        wpath = os.path.join(BASE, "witness_ub_n%d.txt" % n)
        nodes = None
        uval = None
        with open(wpath, "r", encoding="ascii") as wf:
            for line in wf:
                t = line.split()
                if not t or t[0].startswith("#"):
                    continue
                if t[0] == "nodes":
                    nodes = tuple(X.parse_fr(s) for s in t[1:])
                elif t[0] == "I":
                    uval = X.parse_fr(t[1])
        if nodes is None or uval is None or len(nodes) != n:
            fail("UB witness unreadable at n=%d" % n)
        if not X.certify_value_claim(nodes, uval):
            fail("UB witness value does not recompute")
        if uval != ub:
            fail("certificate ub != witness ub")

        full = tuple((F(-1), F(1)) for _ in range(n))
        root = X.contract_box(full, True)
        boxes = {0: (root, False)}          # id -> (box, interior_fix)
        min_leaf = None                     # min over leaf floors
        nodes_seen = 0
        resolved = set()
        for line in f:
            t = line.split()
            if not t:
                continue
            if t[0] == "end":
                break
            bid = int(t[0])
            if bid not in boxes:
                fail("node %d not derivable (orphan)" % bid)
            box, iflag = boxes.pop(bid)
            resolved.add(bid)
            nodes_seen += 1
            act = t[1]
            if act == "S":
                m = int(t[2])
                mid = X.parse_fr(t[3])
                lo, hi = box[m]
                if not (lo < mid < hi):
                    fail("node %d: split point outside interval" % bid)
                for part, tok in (((lo, mid), t[4]), ((mid, hi), t[5])):
                    ch = X.contract_box(box[:m] + (part,) + box[m + 1:],
                                        True)
                    if tok == "x":
                        if ch is not None:
                            fail("node %d: dropped child is nonempty" % bid)
                    else:
                        cid = int(tok)
                        if cid in boxes or cid in resolved:
                            fail("node %d: child id %d reused" % (bid, cid))
                        if ch is None:
                            fail("node %d: recorded child is empty" % bid)
                        boxes[cid] = (ch, iflag)
            elif act == "C":
                m = int(t[2])
                side = t[3]
                cid = int(t[4])
                core = X.BoxCore(st, box)
                if not core.sep:
                    fail("node %d: collapse on non-separated box" % bid)
                g = X.grad_enclosure(st, core)
                lo, hi = box[m]
                if lo == hi:
                    fail("node %d: collapse of thin variable" % bid)
                if side == "L":
                    if m == n - 1:
                        fail("node %d: forbidden L-collapse of x_n "
                             "(WLOG-safety)" % bid)
                    if not (g[m][0] >= 0):
                        fail("node %d: collapse-L sign not certified" % bid)
                    val = lo
                elif side == "H":
                    if m == 0:
                        fail("node %d: forbidden H-collapse of x_1 "
                             "(WLOG-safety)" % bid)
                    if not (g[m][1] <= 0):
                        fail("node %d: collapse-H sign not certified" % bid)
                    val = hi
                else:
                    fail("node %d: bad collapse side" % bid)
                ch = X.contract_box(box[:m] + ((val, val),) + box[m + 1:],
                                    True)
                if ch is None:
                    fail("node %d: collapse child empty" % bid)
                if cid in boxes or cid in resolved:
                    fail("node %d: child id reused" % bid)
                boxes[cid] = (ch, False)
            elif act == "V":
                kind = t[2]
                if kind == "D":
                    core = X.BoxCore(st, box)
                    fl, _ = X.floor_terms(st, core, tight=tight)
                    if fl is not None:
                        fail("node %d: V D but box not degenerate" % bid)
                    continue
                claimed = X.parse_fr(t[3])
                if claimed < prune:
                    fail("node %d: V floor below prune" % bid)
                if kind == "F":
                    # cheap kernel-only floor first (a valid floor on its
                    # own); full terms floor as fallback
                    fk = X.floor_kernel(st, box, early=claimed, tight=tight)
                    if fk is None or fk < claimed:
                        core = X.BoxCore(st, box)
                        fl, _ = X.floor_terms(st, core, early=claimed,
                                              tight=tight)
                        if fl is None or fl < claimed:
                            fail("node %d: V F floor not reproduced" % bid)
                elif kind == "G":
                    tr = X.trace_floor(st, box)
                    if tr is None or tr < claimed:
                        fail("node %d: V G floor not reproduced" % bid)
                elif kind == "T":
                    core = X.BoxCore(st, box)
                    if not core.sep:
                        fail("node %d: V T on non-separated box" % bid)
                    tf, _, _ = X.taylor_floor(st, core)
                    if tf < claimed:
                        fail("node %d: V T floor not reproduced" % bid)
                else:
                    fail("node %d: unknown V kind" % bid)
            elif act == "P":
                claimed = X.parse_fr(t[2])
                v = X.box_I_lo(st, box)
                if v[0] < claimed:
                    fail("node %d: P floor not reproduced" % bid)
                if min_leaf is None or claimed < min_leaf:
                    min_leaf = claimed
            elif act in ("KE", "KI"):
                d = int(t[2])
                core = X.BoxCore(st, box)
                if not core.sep:
                    fail("node %d: Krawczyk on non-separated box" % bid)
                free = [m for m in range(n) if box[m][0] != box[m][1]]
                if len(free) != d:
                    fail("node %d: free count mismatch" % bid)
                if 0 in free and not (box[0][0] > F(-1)):
                    fail("node %d: x1 free but touches -1" % bid)
                if (n - 1) in free and not (box[n - 1][1] < F(1)):
                    fail("node %d: xn free but touches +1" % bid)
                C = [[X.parse_fr(t[3 + i * d + j]) for j in range(d)]
                     for i in range(d)]
                Ky, verdict = X.krawczyk(st, core, free, C)
                if act == "KE":
                    if verdict != "empty":
                        fail("node %d: KE verdict not reproduced" % bid)
                    continue
                if verdict != "inside":
                    fail("node %d: KI verdict not reproduced" % bid)
                if t[3 + d * d] != "F":
                    fail("node %d: KI missing floor" % bid)
                claimed = X.parse_fr(t[4 + d * d])
                cur = list(box)
                for _ in range(60):
                    for i, f0 in enumerate(free):
                        lo = max(cur[f0][0], Ky[i][0])
                        hi = min(cur[f0][1], Ky[i][1])
                        if lo > hi:
                            fail("node %d: KI contraction emptied box"
                                 % bid)
                        cur[f0] = (lo, hi)
                    if max(cur[f0][1] - cur[f0][0]
                           for f0 in free) < F(1, 1 << 100):
                        break
                    core2 = X.BoxCore(st, tuple(cur))
                    try:
                        Ky, v2 = X.krawczyk(st, core2, free, C)
                    except X.CertFail:
                        break
                    if v2 == "empty":
                        break
                v = X.box_I_lo(st, tuple(cur))
                if v[0] < claimed:
                    fail("node %d: KI floor not reproduced" % bid)
                if min_leaf is None or claimed < min_leaf:
                    min_leaf = claimed
            elif act == "U":
                if t[2] == "D":
                    core = X.BoxCore(st, box)
                    fl, _ = X.floor_terms(st, core, tight=tight)
                    if fl is not None:
                        fail("node %d: U D but box not degenerate" % bid)
                    continue
                claimed = X.parse_fr(t[2])
                ok = False
                fk = X.floor_kernel(st, box, early=claimed, tight=tight)
                if fk is not None and fk >= claimed:
                    ok = True
                if not ok:
                    tr = X.trace_floor(st, box)
                    if tr is not None and tr >= claimed:
                        ok = True
                if not ok:
                    core = X.BoxCore(st, box)
                    fl, _ = X.floor_terms(st, core, early=claimed,
                                          tight=tight)
                    if fl is not None and fl >= claimed:
                        ok = True
                if not ok:
                    fail("node %d: U floor not reproduced" % bid)
                if min_leaf is None or claimed < min_leaf:
                    min_leaf = claimed
            else:
                fail("node %d: unknown action %s" % (bid, act))
        if boxes:
            fail("unresolved boxes remain (%d) — incomplete cover"
             	 % len(boxes))
        cover_lb = prune if min_leaf is None else min(prune, min_leaf)
        if lb > cover_lb:
            fail("claimed lb exceeds certified cover floor")
        print("CERTIFIED n=%d: I*_%d in [%s, %s]  (nodes=%d)"
              % (n, n, X.dec_str(lb, 12, "floor"),
                 X.dec_str(ub, 12, "ceil"), nodes_seen))
        dlo, dhi = n * (2 - ub), n * (2 - lb)
        print("  c_%d in [%s, %s]  width %.3g" %
              (n, X.dec_str(dlo, 12, "floor"), X.dec_str(dhi, 12, "ceil"),
               float(dhi - dlo)))
        return 0


if __name__ == "__main__":
    sys.exit(main())
