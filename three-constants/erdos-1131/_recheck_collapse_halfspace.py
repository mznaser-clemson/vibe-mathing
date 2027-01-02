"""ADDITIVE re-check: the half-space side condition on monotone collapse.

This file is NEW.  It modifies nothing and writes nothing, so every hash in
_FREEZE_c6.txt is unaffected by its presence.  It is read-only by construction:
it opens the frozen transcripts, imports the frozen library, and prints.

------------------------------------------------------------------ the issue
The search runs on

    Omega = { -1 <= x_1 <= ... <= x_n <= 1 }  cap  { x_1 + x_n <= 0 },

the half-space being the reflection reduction (Lemma "Reflection invariance").
A monotone collapse at coordinate m replaces the box by one of its faces and
maps each x in B cap Omega to a partner with x_m moved to lo_m (side L) or to
hi_m (side H).  Soundness of the induction needs the partner to stay in Omega.

Separation gives the ORDER half of that.  It does not give the half-space half:

  * side L moves x_m DOWN, so x_1 + x_n can only decrease.
    L-collapse is therefore safe at EVERY coordinate, unconditionally.

  * side H moves x_m UP.  For interior m the sum x_1 + x_n is untouched, so H
    is safe there too.  For m in {0, n-1} the sum increases, and the partner
    can leave Omega.  A sufficient, box-checkable condition is

        hi_1 + hi_n <= 0,

    since the partner's sum is hi_1 + x_n <= hi_1 + hi_n (m = 0) or
    x_1 + hi_n <= hi_1 + hi_n (m = n-1).

Contraction does NOT supply that condition.  contract_box(., wlog=True)
enforces hi_1 + lo_n <= 0 and hi_n + lo_1 <= 0 -- the two interval projections
of the half-space -- which do not imply hi_1 + hi_n <= 0.  See --demo.

The shipped certifier _certify_lb.py forbids the L-collapse at m = n-1 and the
H-collapse at m = 0.  Comparing with the analysis above, that is over-guarded in
one direction (L needs no guard anywhere) and under-guarded in the other: the
H-collapse at m = n-1 is permitted with no half-space test, and it is exactly
the operation that can move a point out of Omega.

------------------------------------------------------------------ what this
------------------------------------------------------------------ checks
For n = 2,3,4,5 the transcript is replayed from the root box so that the actual
box is available at every C record, and every extreme-coordinate H-collapse is
tested against hi_1 + hi_n <= 0.

For n = 6 the transcript is 1.5 GB gzipped and no replay is needed: safety of a
C record is decidable from the record alone unless it is an H-collapse at an
extreme coordinate.  The stream asserts that no such record occurs; if one ever
did, this script says so and refuses to conclude.

Exit status is 0 only if no unsafe operation exists in any transcript.

  python _recheck_collapse_halfspace.py            # n = 2..5, then n = 6
  python _recheck_collapse_halfspace.py --quick    # skip the n = 6 stream
  python _recheck_collapse_halfspace.py --demo     # exhibit the gap concretely
"""
from __future__ import print_function

import gzip
import hashlib
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import _lib_exact as X  # noqa: E402

# sizes and SHA-256 as pinned by _FREEZE_c6.txt; a transcript that does not
# match is not the certified one and this script refuses to report on it.
FROZEN = {
    2: (613, "4be9df15a191e053c74c02ecad0767414d8e75b59e71b42b5de6f8837bc20982"),
    3: (6632, "7871ccc74b90a377094ec997aaba06419df6a1c8b1fc7518087d29776b16a7ca"),
    4: (339319, "2e0266a97189607da3817efefb83569fbd17bc47be77728f48ac0754ee9b6df0"),
    5: (41250918, "e495e3fe903a020ecf81830cb1af565de3b18f19875ca0c14875fe6ede9ed289"),
    6: (1512769168, "fc02a38173b2657606771a201e17f22fce674da1943af4389e1179449590a31f"),
}


def path_for(n):
    return os.path.join(HERE, "witness_lb_n%d.txt.gz" % n)


def verify_frozen(n):
    p, (want_sz, want_sha) = path_for(n), FROZEN[n]
    sz = os.path.getsize(p)
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    got = h.hexdigest()
    ok = (sz == want_sz and got == want_sha)
    print("  frozen check n=%d: size %d %s, sha256 %s"
          % (n, sz, "ok" if sz == want_sz else "MISMATCH",
             "ok" if got == want_sha else "MISMATCH -> " + got))
    return ok


# --------------------------------------------------------------------- replay
def replay(n):
    """Reconstruct the box at every C record.  Returns (records, unsafe)."""
    recs, unsafe = [], []
    with gzip.open(path_for(n), "rt") as f:
        f.readline()                       # header
        for _ in range(3):
            f.readline()                   # ub / tau / lb
        root = X.contract_box(tuple((F(-1), F(1)) for _ in range(n)), True)
        boxes = {0: root}
        for line in f:
            t = line.split()
            if not t or t[0] == "end":
                break
            bid = int(t[0])
            if bid not in boxes:
                continue
            box = boxes.pop(bid)
            act = t[1]
            if act == "S":
                m = int(t[2])
                mid = X.parse_fr(t[3])
                lo, hi = box[m]
                for part, tok in (((lo, mid), t[4]), ((mid, hi), t[5])):
                    if tok == "x":
                        continue
                    boxes[int(tok)] = X.contract_box(
                        box[:m] + (part,) + box[m + 1:], True)
            elif act == "C":
                m, side, cid = int(t[2]), t[3], int(t[4])
                val = box[m][0] if side == "L" else box[m][1]
                boxes[cid] = X.contract_box(
                    box[:m] + ((val, val),) + box[m + 1:], True)
                extreme = m in (0, n - 1)
                recs.append((m, side, extreme))
                if side == "H" and extreme:
                    s = box[0][1] + box[n - 1][1]
                    if s > 0:
                        unsafe.append((bid, m, s))
    return recs, unsafe


# ------------------------------------------------------------------ n=6 stream
def stream_n6():
    """No replay: only an extreme-coordinate H-collapse could be unsafe."""
    n, total, ccount, extreme_h = 6, 0, 0, []
    by_kind = {}
    with gzip.open(path_for(6), "rt") as f:
        for line in f:
            total += 1
            if " C " not in line:
                continue
            t = line.split()
            if len(t) < 5 or t[1] != "C":
                continue
            m, side = int(t[2]), t[3]
            ccount += 1
            by_kind[(m, side)] = by_kind.get((m, side), 0) + 1
            if side == "H" and m in (0, n - 1):
                extreme_h.append((int(t[0]), m))
    return total, ccount, by_kind, extreme_h


# ----------------------------------------------------------------------- demo
def demo():
    """Exhibit a contracted box on which the unguarded H-collapse is unsound."""
    print("A box that survives contraction yet has hi_1 + hi_n > 0, n = 3:")
    box = X.contract_box(((F(-1, 2), F(-1, 10)),
                          (F(0), F(1, 20)),
                          (F(1, 5), F(2, 5))), True)
    print("   contracted box      :", [(str(a), str(b)) for a, b in box])
    print("   hi_1 + lo_n         :", box[0][1] + box[2][0], "(<= 0, enforced)")
    print("   hi_n + lo_1         :", box[2][1] + box[0][0], "(<= 0, enforced)")
    print("   hi_1 + hi_n         :", box[0][1] + box[2][1], "(> 0, NOT enforced)")
    x = (F(-1, 4), F(1, 50), F(11, 50))
    print("   a point x in B      :", [str(v) for v in x],
          " x_1 + x_n =", x[0] + x[2], "<= 0, so x is in Omega")
    partner = (x[0], x[1], box[2][1])
    print("   H-collapse partner  :", [str(v) for v in partner],
          " x_1 + x_n =", partner[0] + partner[2], "> 0, so it LEAVES Omega")
    face = X.contract_box(box[:2] + ((box[2][1], box[2][1]),), True)
    print("   contracted face     :", [(str(a), str(b)) for a, b in face])
    keeps = face is not None and face[0][0] <= x[0] <= face[0][1]
    print("   face still holds x_1=%s ? %s" % (x[0], keeps))
    print("   -> the partner is discarded, so x has no representative in the")
    print("      child and the induction step fails.  The L-collapse at the")
    print("      same coordinate moves x_n DOWN and is unconditionally safe.")

    # This demo is cited in the paper as evidence that the gap is real, so it
    # asserts rather than narrates: if any of these ever stops holding, the
    # demo must fail loudly instead of printing the same conclusion anyway.
    assert box[0][1] + box[2][0] <= 0 and box[2][1] + box[0][0] <= 0, \
        "demo box does not survive contraction"
    assert box[0][1] + box[2][1] > 0, "demo box does not violate hi_1+hi_n<=0"
    assert box[0][0] <= x[0] <= box[0][1] and box[1][0] <= x[1] <= box[1][1] \
        and box[2][0] <= x[2] <= box[2][1], "demo point is not in the box"
    assert x[0] < x[1] < x[2] and x[0] + x[2] <= 0, "demo point is not in Omega"
    assert partner[0] + partner[2] > 0, "demo partner does not leave Omega"
    assert not keeps, "demo face retains x_1: the gap did not reproduce"
    print("   [asserts pass: gap reproduced]")


# ----------------------------------------------------------------------- main
def main():
    quick = "--quick" in sys.argv
    if "--demo" in sys.argv:
        demo()
        return 0

    print("=" * 74)
    print("Half-space safety of monotone collapse -- additive re-check")
    print("=" * 74)

    bad = False
    grand_unsafe = []

    print("\nFrozen-transcript verification")
    for n in (2, 3, 4, 5) + ((6,) if not quick else ()):
        if not verify_frozen(n):
            print("  REFUSING to report on n=%d: not the frozen transcript" % n)
            bad = True

    print("\nReplay, n = 2..5 (box reconstructed at every C record)")
    for n in (2, 3, 4, 5):
        recs, unsafe = replay(n)
        eh = [r for r in recs if r[1] == "H" and r[2]]
        el = [r for r in recs if r[1] == "L" and r[2]]
        print("  n=%d : C records %-6d | extreme-coord H %-3d | extreme-coord L %-3d"
              " | UNSAFE %d" % (n, len(recs), len(eh), len(el), len(unsafe)))
        for bid, m, s in unsafe[:10]:
            print("        UNSAFE node %d at m=%d : hi_1+hi_n = %s > 0" % (bid, m, s))
        grand_unsafe += unsafe

    if not quick:
        print("\nStream, n = 6 (safety decidable from the record alone)")
        total, ccount, by_kind, extreme_h = stream_n6()
        print("  records read : %d" % total)
        print("  C records    : %d" % ccount)
        for (m, side), c in sorted(by_kind.items()):
            print("     coord %d side %s : %d" % (m, side, c))
        print("  extreme-coordinate H-collapses : %d" % len(extreme_h))
        if extreme_h:
            print("  -> replay required before any conclusion; NOT decided here")
            bad = True
    else:
        print("\nStream, n = 6 : SKIPPED (--quick)")

    print("\n" + "=" * 74)
    if grand_unsafe or bad:
        print("RESULT: NOT CLEAN -- %d unsafe collapse(s) found" % len(grand_unsafe))
        print("=" * 74)
        return 1
    print("RESULT: CLEAN.  No transcript of record contains a collapse whose")
    print("partner can leave Omega.  Every certified #1131 number stands as")
    print("printed.  The certifier's guard is nevertheless misplaced: it blocks")
    print("L at m=n-1 (never needed) and permits H at m=n-1 (the real hazard).")
    print("=" * 74)
    return 0


if __name__ == "__main__":
    sys.exit(main())
