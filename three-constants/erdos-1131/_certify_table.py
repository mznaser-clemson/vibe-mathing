#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""_certify_table.py — core-table assembler (deliverables 1 and 2).

TRUST BASE: the LB certificates must have been verified by _certify_lb.py
(full fail-closed replay); this assembler re-proves only the cheap facts:
UB witness exact recomputation (both integration and kernel-trace paths),
lb <= ub, tau > 0. It then emits, per n:

  [lb, ub] on I*_n (outward decimals), c_n = n(2 - I*_n) enclosure and
  width, the 8e-5 width gate AND the frozen-endpoint pin, the BT97
  'Optimal' column verdict (printed-value inside/outside our bracket,
  plus 6dp-rounding consistency), and membership of the contested
  constants {1, 1.094219, 2} in the c_n enclosure.

EXIT STATUS attests exactly the claim of record and nothing more.  These
three are the WHOLE surface: every failure path below routes through
fail(), and main() is wrapped in a total handler at the bottom of this
file, so the script never exits by uncaught traceback.
  0  EVERY row of CLAIM_TWO_SIDED was requested, came back two-sided,
     reproduced its frozen c_n endpoints (CLAIM_C_ENCLOSURE) and passed
     the CLAIM_C_WIDTH gate; and NO two-sided row outside the claim was
     certified.  One-sided rungs, whose LB is the Cauchy-Schwarz floor
     2/n, are named but neither gated nor pinned.
  1  a two-sided row failed the width gate, OR any fail() fired — the
     fail() paths are hard integrity checks (certificate header mismatch,
     LB or UB certificate present but unreadable OR not readable through
     to gzip EOF, UB witness recomputation mismatch, lb > ub, tau <= 0, lb
     below the Cauchy-Schwarz floor 2/n, a requested row of
     CLAIM_TWO_SIDED that did not come back two-sided, a two-sided row
     OUTSIDE CLAIM_TWO_SIDED, a row whose c_n endpoints differ from the
     frozen record, and usage errors in the command-line arguments) and
     every one of them exits 1
  2  this run does not assert the claim of record.  Nothing FAILED; the
     run simply declines to claim, because no LB certificate was read, or
     every row read was a one-sided rung, or only PART of CLAIM_TWO_SIDED
     was requested (`6`, `7 8 9 10`, and `2` alone all land here).  A run
     that asks for the WHOLE claim and fails to certify it exits 1, not 2,
     because a claim was made and not met.

CLAIM DISCIPLINE: nothing here determines lim c_n; this is certified
adjudication of finite-n evidence.
"""
import gzip
import os
import sys
from _lib_exact import F

import _lib_exact as X

BASE = os.path.dirname(os.path.abspath(__file__))
CANDS = [("Erdos_1", F(1)), ("BT_1.094219", F(1094219, 1000000)),
         ("Rafik_2", F(2))]

# THE CLAIM OF RECORD: the rows the frozen table asserts a TWO-SIDED bracket
# for.  n=6 is deliberately absent — it is a one-sided rung.  Authority:
# PROBLEM.md:419 and the VERIFICATION block of _FREEZE_c6.txt ("VERDICT:
# CERTIFIED — two-sided rows [2, 3, 4, 5] ...").
#
# Without this pin, exit 0 attested strictly less than the claim: if an LB
# certificate silently degraded to the Cauchy-Schwarz floor, its row would be
# reclassified as a one-sided rung, exempted from the width gate, and the run
# would still print CERTIFIED and exit 0 — on a SILENTLY NARROWER table.  The
# gate is a property of the rows it happens to find; the claim is a property
# of the rows we published, and only the second is what exit 0 may attest.
#
# This literal is not itself an unattested second claim: _certify_table.py is
# one of the 42 files in the FREEZE manifest, so editing this tuple changes
# the file's SHA-256 and breaks the freeze — the drift is loud, not silent.
# Deriving the set from core_table_final.log instead was considered and
# rejected: that log is this script's own stdout, so the documented
# regeneration (`_certify_table.py > core_table_final.log`) truncates it
# before the process could read it, and the certifier would deadlock.
CLAIM_TWO_SIDED = (2, 3, 4, 5)

# WHAT IS CLAIMED ABOUT THOSE ROWS.  CLAIM_TWO_SIDED pins WHICH rows the table
# claims; these two pin WHAT it claims about them, which the width gate alone
# did not.
#
# CLAIM_C_WIDTH is the width the frozen table actually achieves, not a looser
# target it merely clears.  Every two-sided row has ub - lb = 1/(12500 n)
# exactly, so every c_n = n(2 - I*_n) enclosure has width exactly 1/12500 =
# 8e-5.  The gate was 1e-4 — a 25% slack the record never uses — and that slack
# was live, not cosmetic: degrading only the n=3 LB by 1e-6 widened c_3 to
# 8.3e-5 and the full run still exited 0.
#
# CLAIM_C_ENCLOSURE pins the ENDPOINTS, because a width gate is blind in one
# direction: a forged LB that makes the bracket NARROWER, or one that slides
# the whole enclosure sideways, passes any width test ever written.  The pin
# reads: the frozen printer X.dec_str, applied to this row's exact enclosure,
# yields these digits.  It is not circular with the log these strings were read
# off, even though that log is this script's own stdout — the comparison is
# against endpoints recomputed from the WITNESSES on this run, so a tampered
# witness fails the pin no matter what the log says.
#
# The 12-decimal outward strings are used rather than the exact rationals
# deliberately: c_5's endpoints are 38- and 43-digit fractions, and a pin that
# no human can check by eye is itself an unattested claim.  These four lines
# are eye-checkable against core_table_final.log:6,9,14,19.
CLAIM_C_WIDTH = F(1, 12500)
CLAIM_C_ENCLOSURE = {
    2: ("1.333333333333", "1.333413333334"),
    3: ("1.200000000000", "1.200080000000"),
    4: ("1.156967570395", "1.157047570396"),
    5: ("1.136953300231", "1.137033300232"),
}


def fail(msg):
    print("TABLE FAIL: %s" % msg)
    sys.exit(1)


def parse_dec(s):
    """Exact fraction from a decimal literal string."""
    if "." not in s:
        return F(int(s))
    a, b = s.split(".")
    sign = -1 if a.startswith("-") else 1
    a = a.lstrip("-")
    return sign * (F(int(a)) + F(int(b), 10 ** len(b)))


def read_lb_header(n):
    path = os.path.join(BASE, "witness_lb_n%d.txt.gz" % n)
    # FAIL CLOSED OVER THE WHOLE CERTIFICATE.  Reading only the first four
    # lines left the gzip CRC32 and ISIZE trailer unread, and those are the
    # only integrity the container has — so a certificate truncated or
    # corrupted ANYWHERE past its header verified clean.  Measured, on this
    # tree: a CRC-corrupted n=2, a half-truncated n=2 and a tail-truncated n=5
    # all exited 0, while a full read of the very same bytes raised
    # BadGzipFile or EOFError.  The drain below forces the decompressor to the
    # end of every member, which is where those checks fire.
    #
    # The cost is real, bounded, and cheap against what it defends: ~0.5 s at
    # n=5 (131 MB) and ~16 s at n=6 (3.69 GB decompressed), against a trust
    # base (_certify_lb.py, a full replay) that already reads every byte and
    # takes hours.  readline is capped so a forged newline-free stream cannot
    # be pulled into memory whole — a short read just fails the header check.
    with gzip.open(path, "rb") as f:
        header = f.readline(4096).decode("ascii").split()
        if (header[:1] != ["C6LB"] or header[1] not in ("fmt1", "fmt2")
                or header[2] != "n=%d" % n):
            fail("bad certificate header n=%d" % n)
        kv = {}
        for _ in range(3):
            t = f.readline(4096).decode("ascii").split()
            kv[t[0]] = X.parse_fr(t[1])
        while f.read(1 << 22):
            pass
    return kv["ub"], kv["tau"], kv["lb"]


def recert_ub(n):
    path = os.path.join(BASE, "witness_ub_n%d.txt" % n)
    nodes = val = None
    # Fail closed, same rule as the LB path below.  This function is reached
    # only for a row whose LB certificate WAS read, so a UB witness that is
    # missing or does not parse is a DAMAGED row, never an uncertified one.
    # The bare open() this replaces raised an uncaught FileNotFoundError (and
    # X.parse_fr an uncaught ValueError) and exited 1 through neither
    # documented status.  fail() raises SystemExit, which is BaseException and
    # so is not swallowed here.
    try:
        with open(path, "r", encoding="ascii") as f:
            for line in f:
                t = line.split()
                if not t or t[0].startswith("#"):
                    continue
                if t[0] == "nodes":
                    nodes = tuple(X.parse_fr(s) for s in t[1:])
                elif t[0] == "I":
                    val = X.parse_fr(t[1])
    except FileNotFoundError:
        fail("UB witness MISSING at n=%d, yet this row's LB certificate was "
             "read — a certified row cannot lose its UB witness" % n)
    except Exception as e:
        fail("UB witness present but unreadable at n=%d: %s: %s"
             % (n, type(e).__name__, e))
    if nodes is None or val is None or len(nodes) != n:
        fail("UB witness unreadable n=%d" % n)
    # The exact recomputation sat OUTSIDE the reader's handler above, so a
    # witness that PARSED but was degenerate never reached fail(): duplicate
    # nodes make the Gram matrix singular and I_gram_exact raised an uncaught
    # ValueError, exiting 1 through none of the three documented conditions.
    try:
        recomputes = X.I_exact(nodes) == val and X.I_gram_exact(nodes) == val
    except Exception as e:
        fail("UB witness at n=%d parsed but does not admit exact "
             "recomputation: %s: %s" % (n, type(e).__name__, e))
    if not recomputes:
        fail("UB witness does not recompute n=%d" % n)
    return val


def main():
    # Argument validation is part of the exit-status contract.  The bare
    # int(a) this replaces let `_certify_table.py abc` die with an uncaught
    # ValueError, and `_certify_table.py 0` with a ZeroDivisionError from the
    # 2/n Cauchy-Schwarz floor below — both exiting 1 through none of the
    # documented conditions.  Usage errors now route through fail().
    ns = []
    for a in sys.argv[1:]:
        try:
            v = int(a)
        except ValueError:
            fail("bad argument %r: each argument must be an integer n >= 2"
                 % a)
        if v < 2:
            fail("bad argument %r: n must be >= 2 — the table starts at n=2 "
                 "and the Cauchy-Schwarz floor 2/n is undefined at n=0" % a)
        ns.append(v)
    if not ns:
        ns = list(range(2, 11))
    bt = {}
    try:
        with open(os.path.join(BASE, "bt_table3.txt"), "r",
                  encoding="ascii") as f:
            for line in f:
                t = line.split()
                if not t or not t[0].isdigit():
                    continue
                bt[int(t[0])] = parse_dec(t[5])
    except FileNotFoundError:
        fail("bt_table3.txt missing")
    except Exception as e:
        # The OSError-only handler this replaces let malformed CONTENT escape
        # by uncaught traceback: non-ASCII bytes raised UnicodeDecodeError and
        # a short row raised IndexError on t[5].  A reference table that is
        # present but does not parse is damaged data, not absent data, and it
        # is read here only to adjudicate the BT97 column — so it refuses
        # rather than being silently skipped.
        fail("bt_table3.txt present but unreadable: %s: %s"
             % (type(e).__name__, e))
    eps = F(5, 10 ** 7)
    ok = True
    rows = []
    # Carry-over of C7/#1045 audit finding F3 ("exit status claims more than
    # was verified"): a run in which every requested n is skipped used to
    # print "ALL PASS" and exit 0 having certified NOTHING.  Skips are normal
    # here (the default sweep asks for n=2..10 but LB certificates exist only
    # for the built rows), so they are recorded and reported rather than made
    # fatal — but a table with zero certified rows now REFUSES.
    skipped = []
    one_sided = []
    print("=" * 78)
    print("C6 CORE TABLE  (I*_n bracket, c_n = n(2-I*_n) enclosure)")
    print("  [trust base: run _certify_lb.py <n> for each row first]")
    print("=" * 78)
    prev = None
    for n in ns:
        try:
            ub, tau, lb = read_lb_header(n)
        except FileNotFoundError:
            print("n=%-2d  no LB certificate on disk — skipped" % n)
            skipped.append(n)
            continue
        except Exception as e:
            # FAIL CLOSED.  Only a MISSING certificate is a skip.  The blanket
            # `except OSError` this replaces also caught gzip.BadGzipFile and
            # zlib.error — both OSError subclasses — so a CORRUPT certificate
            # was reported as "no LB certificate on disk" and silently
            # downgraded to an uncertified row, leaving the run free to exit 0
            # on the rows that survived.  A file that exists but does not read
            # back is damaged evidence, not absent evidence.  Everything else
            # the reader can raise (EOFError on a truncated stream,
            # UnicodeDecodeError, IndexError on a short header line, KeyError
            # on a missing field, ValueError from X.parse_fr) lands here too.
            # fail() raises SystemExit (BaseException), so the header check
            # inside read_lb_header still propagates rather than being caught.
            fail("LB certificate present but unreadable at n=%d: %s: %s"
                 % (n, type(e).__name__, e))
        uval = recert_ub(n)
        if uval != ub:
            fail("cert ub != witness ub at n=%d" % n)
        if not (0 < tau and lb <= ub):
            fail("degenerate bracket at n=%d" % n)
        clo, chi = n * (2 - ub), n * (2 - lb)
        cw = chi - clo
        # WHICH ROWS CARRY A TWO-SIDED CLAIM.  floor_kernel bottoms out at the
        # Cauchy-Schwarz constant cs_floor = 2/n (PROBLEM.md:226-227); a row
        # whose LB is exactly that floor is a ONE-SIDED rung — its c_n upper
        # end is the trivial n(2 - 2/n) and carries no information, so the
        # width target is not a property it ever claimed.  Gating the
        # exit status on such a row conflates two different things: soundness
        # of each certified row (holds for all of them) and the tightness
        # target (claimed only for the two-sided rows).  The gate is therefore
        # applied to exactly the rows of record, and the one-sided rungs are
        # named in the verdict so a silently degenerated LB cannot hide in the
        # exemption.
        cs_floor = F(2, n)
        if lb < cs_floor:
            fail("LB below the Cauchy-Schwarz floor 2/n at n=%d" % n)
        two_sided = lb > cs_floor
        gate = cw <= CLAIM_C_WIDTH
        if two_sided:
            ok = ok and gate
        else:
            one_sided.append(n)
        clo_s, chi_s = X.dec_str(clo, 12, "floor"), X.dec_str(chi, 12, "ceil")
        print("n=%-2d  I* in [%s, %s]  (w=%.2e)"
              % (n, X.dec_str(lb, 12, "floor"), X.dec_str(ub, 12, "ceil"),
                 float(ub - lb)))
        print("      c_%d in [%s, %s]  width %.3g  gate<=%.0e: %s"
              % (n, clo_s, chi_s, float(cw), float(CLAIM_C_WIDTH),
                 "PASS" if gate else "FAIL"))
        # THE ENCLOSURE PIN.  Checked after the row is printed so the operator
        # sees the offending numbers, and it fail()s rather than folding into
        # the width gate: a c_n enclosure that differs from the record is
        # tampered or regenerated evidence, which is a different thing from a
        # row that merely missed a tightness target.
        if two_sided and n in CLAIM_C_ENCLOSURE:
            want = CLAIM_C_ENCLOSURE[n]
            if (clo_s, chi_s) != want:
                fail("c_%d does not reproduce the enclosure of record: got "
                     "[%s, %s], record [%s, %s] — the endpoints are pinned, "
                     "so a witness that shifts the bracket or NARROWS it is "
                     "refused even when its width still passes the gate"
                     % (n, clo_s, chi_s, want[0], want[1]))
        if not two_sided:
            print("      ONE-SIDED RUNG: LB is exactly the Cauchy-Schwarz "
                  "floor 2/%d, so the c_%d upper end is the trivial "
                  "%s and the width target does not apply to this row."
                  % (n, n, X.dec_str(chi, 12, "ceil")))
        if n in bt:
            v = bt[n]
            inside = lb <= v <= ub
            rc = not (v + eps < lb or v - eps > ub)
            print("      BT97 Optimal %s: printed value %s our bracket; "
                  "6dp-rounding %s"
                  % (X.dec_str(v, 6, "floor"),
                     "INSIDE" if inside else "OUTSIDE",
                     "consistent" if rc else "INCONSISTENT"))
        mem = [name for name, c in CANDS if clo <= c <= chi]
        print("      contested constants inside c_%d enclosure: %s"
              % (n, mem if mem else "none"))
        if prev is not None:
            pn, pclo, pchi, pcw = prev
            # c_n is decreasing on the certified rows: the certified
            # lower bound on the DECREASE c_pn - c_n is pclo - chi.
            dec_lo = pclo - chi
            if dec_lo > 0:
                print("      movement c_%d -> c_%d: certified strict "
                      "decrease >= %.4g  (max bracket width / decrease "
                      "= %.3g)"
                      % (pn, n, float(dec_lo),
                         float(max(cw, pcw) / dec_lo)))
            else:
                print("      movement c_%d -> c_%d: NOT resolved by the "
                      "brackets (enclosures overlap or widen)" % (pn, n))
        prev = (n, clo, chi, cw)
        rows.append((n, lb, ub, clo, chi))
    print("=" * 78)
    print("rows certified: %s" % ([r[0] for r in rows] if rows else "NONE"))
    if skipped:
        print("requested but absent from disk (not certified): %s" % skipped)
    two_sided_rows = [r[0] for r in rows if r[0] not in one_sided]
    print("two-sided rows (c_n width gate applies): %s"
          % (two_sided_rows if two_sided_rows else "NONE"))
    if one_sided:
        print("one-sided rungs (LB = Cauchy-Schwarz floor 2/n, width gate "
              "not applicable): %s" % one_sided)
    # THE PIN.  Two-sided vs one-sided is decided per row from the data
    # (lb > 2/n), so without these checks the exit status attests whatever the
    # run happened to find rather than what the table claims.  Three distinct
    # ways to exit 0 on something that is not the frozen table were live:
    #
    #  (a) a silently degraded LB moved its row into the untested one-sided
    #      exemption and the run still printed CERTIFIED — `unmet` below;
    #  (b) the claim was INTERSECTED with argv, so `_certify_table.py 2` exited
    #      0 having reproduced one of the four claimed rows.  A narrow
    #      invocation could satisfy the claim vacuously.  The intersection is
    #      gone: a run that does not ask for the whole claim REFUSES with 2
    #      instead of attesting a quarter of it;
    #  (c) a two-sided row OUTSIDE the claim — a planted n=7 certificate —
    #      exited 0, the table silently WIDER than the one frozen; `extra`.
    #
    # (b) is what keeps the documented partial invocations honest rather than
    # merely intact: `6` and `7 8 9 10` still refuse with 2, and so now does
    # any strict subset of the claim.
    extra = [n for n in two_sided_rows if n not in CLAIM_TWO_SIDED]
    if extra:
        fail("two-sided rows %s lie OUTSIDE the claim of record "
             "(CLAIM_TWO_SIDED = %s), so this tree is not the frozen "
             "deliverable and no exit status of this script speaks for it. "
             "Nothing here says those rows are wrong — only that they are "
             "not what was frozen." % (extra, list(CLAIM_TWO_SIDED)))
    asked_whole_claim = all(c in ns for c in CLAIM_TWO_SIDED)
    if asked_whole_claim:
        unmet = [c for c in CLAIM_TWO_SIDED if c not in two_sided_rows]
        if unmet:
            fail("rows %s carry the two-sided claim of record "
                 "(CLAIM_TWO_SIDED) but this run did not certify them as "
                 "two-sided: %s — the claimed table was NOT reproduced"
                 % (list(CLAIM_TWO_SIDED), unmet))
    if not rows:
        print("VERDICT: REFUSED — no LB certificate was read, so not a "
              "single row was certified; this run claims no table.")
        return 2
    if not two_sided_rows:
        print("VERDICT: REFUSED — every certified row is a one-sided rung, "
              "so no two-sided bracket is claimed by this run.")
        return 2
    if not asked_whole_claim:
        print("VERDICT: REFUSED — this run requested %s, only part of the "
              "claim of record %s.  A partial run cannot attest the frozen "
              "table; nothing here failed, the run declines to claim."
              % ([c for c in CLAIM_TWO_SIDED if c in ns],
                 list(CLAIM_TWO_SIDED)))
        return 2
    print("width gate on two-sided rows: %s"
          % ("ALL PASS" if ok else "FAILURES PRESENT"))
    if not ok:
        print("VERDICT: REFUSED — at least one two-sided row failed the c_n "
              "width gate; no core table is claimed by this run.")
        return 1
    print("VERDICT: CERTIFIED — two-sided rows %s each passed the c_n width "
          "gate; one-sided rungs %s are reported without a tightness claim."
          % (two_sided_rows, one_sided if one_sided else "(none)"))
    return 0


if __name__ == "__main__":
    # TOTAL HANDLER.  The exit contract at the top of this file is an absolute
    # claim — "never exits by uncaught traceback" — and closing reachable
    # sites one at a time has now failed that claim twice: round 1 found a
    # bare open(), round 2 found an OSError-only bt reader and an exact
    # recomputation sitting outside its handler.  Enumerating handlers proves
    # the sites you thought of; this makes the contract true by construction.
    #
    # SystemExit (raised by fail() and by the normal return path) passes
    # through untouched.  KeyboardInterrupt is deliberately NOT converted: an
    # operator abort must stay an abort, and must never be reported as a
    # verdict this script reached on the evidence.
    try:
        sys.exit(main())
    except (SystemExit, KeyboardInterrupt):
        raise
    except BaseException as e:
        fail("unexpected %s: %s" % (type(e).__name__, e))
