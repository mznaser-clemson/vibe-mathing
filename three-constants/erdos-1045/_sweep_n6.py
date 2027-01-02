#!/usr/bin/env python3.11
"""_sweep_n6.py — C7 (Erdos #1045) phase 2: full 10-case certified UB sweep, n = 6.

Certifies, fail-closed, for EVERY case in the certified Theorem-10 case list
(`_cases_n6.txt`, 10 isomorphism classes), an upper bound
    sup { Delta(z) : diam(z) <= 2, all case edges at distance exactly 2 } <= T
with T = 67275 raw, verified exactly < 1.1 x the certified LB
2^33 (2-sqrt3)^9.  The union of the 10 case sets covers every maximizer
(Theorem 10: a maximizer's diameter graph is one of the 10 classes; the
relabeling quotient is certified in _enum_cases_n6.py; "edges at exactly 2 +
everything <= 2" is a SUPERSET of "diameter graph equals the case" — sound).
Hence: all 10 certified  =>  Delta_max(6) <= max over cases of the certified
case bounds, giving the final per-n bracket.  Claim is the per-n bracket
ONLY — this does not resolve #1045 and never uses CDDHT26 Conjecture 4.

PARAMETRIZATION (per case).  Each case pins one graph edge (or the whole
triangle for the C3 cases) and hangs the remaining vertices on chains:
    z_v = C_v + 2 * sum_{a in chain(v)} u_a,
u_a a unit vector in half-angle chart (sigma_a, t_a), t_a in [-1, 1].
Pinning WLOG: the pinned edge/triangle has all its distances exactly 2 in
every config of the case set, so a translation+rotation (+reflection for the
triangle, which is needed to hit both labeled chiralities and is valid since
Delta and the constraints are reflection-invariant) maps any config onto the
pinned frame; tree/C5 cases do not quotient reflection (both mirror copies
stay in the family — superset, sound).  Chains realize every graph edge
except the pinned ones and (C5 only) one CLOSING edge, which is imposed as a
constraint: boxes whose enclosure of that pair's d^2 excludes 4 are
discarded, and the pair contributes exactly 4 to the product on the case set.

PAIR ENCLOSURES (the phase-2 generalization of the v2 engine).  For vertices
v, w the shared chain prefix cancels exactly:
    z_v - z_w = DC + 2 sum_{i in I} u_i - 2 sum_{j in J} u_j,
    d^2 = |DC|^2 + 4(|I|+|J|) + 4 sum_I DC.u_i - 4 sum_J DC.u_j
          + 8 [ sum_{i<i', I} + sum_{j<j', J} - sum_{I x J} ] u.u'.
Every term has an EXACT range (arc_range for DC.u, bilinear_range for u.u',
both from _ub_engine_v2), so each pair is dispatched by structure:
  EDGE  — chain-automatic or pinned: d^2 = 4 exactly (asserted at build).
  LIN   — |I|+|J| = 1, DC != 0: single arc term, enclosure EXACT.
  BIL   — |I|+|J| = 2, DC = 0: d^2 = 8 +- 8 u.u', enclosure EXACT.  This is
          the shared-anchor (w = 0) pendant-pendant case: it needs no pp_cap
          (the |w| = 2 pp_cap contract stays asserted and untouched).
  PP2   — |I| = |J| = 1, |DC|^2 = 4: exact cap via pp_cap_dx (critical-point
          enumeration) + term-sum lower bound for pruning.
  GEN   — deeper chain pairs: outward term-sum enclosure (each term exact;
          the SUM is an enclosure, first-order but sound).
  CLOSE — the C5 closing edge: term-sum enclosure used as a containment gate.
Caps: cap = min(4, hi); prune when lo > 4 (some pair certainly > 2).
Product: P = 4^{#edges} * prod caps, outward-rounded at scale 2^48; a box
retires when P <= T * 2^48.  All certified arithmetic is integer.

CONTROLS (all must pass before any sweep number is reported): S0 case specs
== the case list of record (parsed from _cases_n6.txt); S1 descriptor-vs-
direct-positions equivalence fuzz (catches wrong chains/DC/signs); S2
containment fuzz (sampled d^2 inside every pair enclosure; also justifies
discards); S3 candidate-box soundness on G0 through the SWEEP path; S4
must-refuse on G0 with T = 61000 < LB; S5 type gates; B0 exact threshold
margin 10 T < 11 cand; plus the full inherited _ub_engine_v2 battery.

Tier T0: internal must-fail controls only; no Codex.
"""
import ast
import heapq
import itertools
import os
import re
import sys
import time
from math import isfinite, sqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import _ub_engine_v2 as eng  # noqa: E402  (module-level V1-V3 gates run here)

S = eng.S
SH = eng.SH
FOUR_S = eng.FOUR_S
S3F = sqrt(3.0)

HERE = os.path.dirname(os.path.abspath(__file__))
CASES_TXT = os.path.join(HERE, "_cases_n6.txt")
RESULTS_TXT = os.path.join(HERE, "_sweep_results_n6.txt")
# A REFUSED run writes HERE instead, never over RESULTS_TXT (see run_sweep()).
RESULTS_REFUSED_TXT = os.path.join(HERE, "_sweep_results_n6_REFUSED.txt")

# FREEZE-v8 CHANGE (2026-08-14).  T_RAW 65000 -> 63000.  That literal is again
# the ONLY value that changed from v7; the generation-date literal further down
# does not move, because v6, v7 and v8 were all cut the same day.  Against the
# last AUDITED bytes (v5, T_RAW = 67275, dated 2026-08-12) exactly two constant
# literals differ, and that is checked mechanically, not by reading --
# audit/codex_verify/c7_1045/prove_v6_diff.py.
#
# WHY 63000, AND WHY THE COST COLUMN IS NOW BOXES.  Four runs of record exist.
# The earlier version of this table carried a CPU-seconds column and drew a
# conclusion from it; both are gone, for a reason worth stating.  CPU SECONDS DO
# NOT REPRODUCE.  Two runs of byte-identical source agree digit-for-digit on
# every box count and every certified bound and still differ by ~4.5% in wall
# and CPU, because seconds measure this machine's load, not the mathematics.
# BOXES REPRODUCE EXACTLY; they are the only honest cost column, and a box count
# that fails to reproduce is a finding about determinism, not a number to patch.
#
#     T        ratio UB/LB    boxes          factor vs previous
#     67275    1.0999976       8,397,594      --
#     66000    1.0791504      10,178,870      x1.21
#     65000    1.0627997      12,390,544      x1.22
#     63000    1.0300982      24,828,626      x2.00
#
# An earlier note here read that curve as "NOT smooth", on the strength of a
# x1.85 jump at the 66000 step.  That x1.85 was the CPU ratio; in boxes the same
# step is x1.21, indistinguishable from the x1.22 that follows it.  The
# roughness was in the column that does not reproduce.  That reading is
# WITHDRAWN.  In boxes the first three steps are smooth and the fourth is not:
# the last 2000 of threshold cost as much as the preceding 4275 did, and all of
# that growth is in case 4 (5,542,972 -> 16,142,576 boxes, x2.91).  Extrapolate
# below 63000 at your own risk; the next section says what happens when you do.
#
# THE LOW SIDE IS NOW MEASURED.  Every previous version of this note said the
# frontier "lies somewhere below T and is UNMEASURED".  A full run at T = 61500,
# same source but for the one literal and the same raised caps, has now probed
# it.  Retained as audit/codex_verify/c7_1045/_sweep_results_T61500_certfb_probe
# .txt with its log.  Read that run precisely, because its own verdict line will
# mislead you (see HOW TO READ THE STATUS COLUMN below):
#
#   - PASS 1 STALLED ON THE BUDGET for case 4 (spider S(1,2,2)).  Two of that
#     case's charts consumed 32,000,016 boxes BETWEEN THEM against a per-chart
#     cap of 16,000,000.  That figure is an aggregate and the per-chart split is
#     NOT recoverable from it; do not restate it as "16,000,000 each".  The cap
#     fired -- the mathematics did not say no.  This bounds this budget, not the
#     method.
#   - THE REMAINING GAP WAS LARGE.  After those 32M boxes the worst live upper
#     bound was still ~62505.9, i.e. nowhere near 61500.  Certification somewhere
#     in [62506, 63000] looks plausible with more budget; 61500 does not.
#   - THE RUN THEN PRINTED A CERTIFICATE ANYWAY.  Pass 2 certified case 4 at a
#     FALLBACK wall of 65632 (~5% above the stall point), the row reads CERT-FB,
#     and the summary line reads "ALL 10 CASES CERTIFIED".  That certificate is
#     sound and is NOT at 61500.  Its bracket ratio is 1.0731333335, i.e. WORSE
#     than this file's 1.0300981680: the probe below our threshold bought a
#     wider bracket than the one it was meant to beat.
#
# TWO POINTS, NO CURVE.  At 16,000,000 boxes per chart this engine certifies
# T = 63000 and fails to certify T = 61500.  Nothing between was probed, and
# certifiability is NOT claimed to be monotone in T -- an earlier version of this
# note wrote the pair as an interval "(61500, 63000]", which asserts both.  That
# reading is WITHDRAWN.  63000 is where the bracket is cut; do not read it as a
# limit of the method -- only as the tightest wall measured to certify.
#
# THE CAPS WERE RAISED FOR THIS RUN, as for v7: --budget=16000000 --tmax=14400
# against defaults of 4,000,000 boxes and 2,700 s PER CHART, so that a refusal
# would mean the mathematics is expensive rather than that a default cap fired.
# The per-case aggregation caveat below still applies in full, and applies more
# sharply here: case 4's 16,142,576 boxes are spread over its 16 charts, its
# worst chart is NOT recoverable from that total, and at T = 61500 two charts
# hit the cap between them.  The defaults are certainly NOT sufficient at this
# threshold, and how much headroom the worst chart had is unknown.
#
# HOW TO READ THE STATUS COLUMN -- a hazard this file does NOT fix in code.
# When pass 1 refuses, pass 2 certifies at a loosened fallback wall and the row
# reads CERT-FB, but `all_ok` counts that case as not-refused, so the run still
# prints "VERDICT: CERTIFIED".  The verdict line is true (every case was
# certified AT SOME wall) and misleading (the global bound did not come from
# T_RAW).  ALWAYS READ THE TABLE, NOT THE VERDICT LINE: a CERT-FB row means the
# threshold in the header was not achieved.  This is documented rather than
# repaired because the repair is an if/else, and prove_v6_diff.py proves the
# certifier's AST is structurally identical to the last audited bytes; buying
# clearer wording with that proof would be a bad trade.  The run of record has
# no CERT-FB row, so the hazard does not touch the artifact -- only a reader of
# some future refused run.  See PROBLEM.md.  See _FREEZE_n6.txt, FREEZE-v8.
#
# ---- superseded FREEZE-v7 note, retained; v7's results file is replaced ----
# FREEZE-v7 CHANGE (2026-08-14).  T_RAW 66000 -> 65000, and this is the ONLY
# value that changed from v6; the generation-date literal further down does not
# move, because v6 and v7 were cut the same day.  Against the last AUDITED bytes
# (v5, T_RAW = 67275, dated 2026-08-12) exactly two constant literals differ,
# and that is checked mechanically, not by reading --
# audit/codex_verify/c7_1045/prove_v6_diff.py.
#
# WHY 65000 AND WHAT IT COST.  65000 was not derived; it was measured.  Three
# runs of record now exist, and the cost curve between them is NOT smooth:
#
#     T        ratio UB/LB    boxes        CPU-s     factor vs previous
#     67275    1.0999976       8,397,594    2,876.3   --
#     66000    1.0791504      10,178,870    5,316.3   x1.85
#     65000    1.0627997      12,390,544    6,498.8   x1.22
#
# An earlier note here predicted the 66000 -> 65000 step would cost at least
# another x1.85 on the grounds that cases 1-3 discard just under 66000 and so
# "begin doing real work" below it.  They do -- 0.9/3.3/4.8 CPU-s became
# 1.0/5.0/7.3 -- but the prediction was wrong by a wide margin because those
# cases are three orders of magnitude cheaper than the binding one.  Single-step
# extrapolation of this curve is unreliable in both directions; that prediction
# is WITHDRAWN and the measured factors above replace it.
#
# THE CAPS WERE RAISED FOR THIS RUN.  It was run with --budget=16000000
# --tmax=7200 against defaults of 4,000,000 boxes and 2,700 s PER CHART, so that
# a refusal would mean the mathematics is expensive rather than that a default
# cap fired.  Because _run_pass aggregates PER CASE, the run does not say
# whether the defaults would have sufficed: the binding case (4, spider
# S(1,2,2)) spent 5,542,972 boxes and 2,780.1 s across its 16 charts, so its
# worst chart lies somewhere in [346,436, 5,542,972] boxes and [173.8, 2,780.1]
# seconds -- intervals that STRADDLE both defaults.  Do not claim the defaults
# suffice at this threshold; they are not known to.
#
# 65000 IS NOT KNOWN TO BE THE FRONTIER, for the same reason 66000 was not.
# What a clean pass establishes about the caps is exactly this and no more: a
# chart REFUSES on reaching its budget or its wall (both in bnb_chart, the two
# "REFUSED:" returns), a refusal propagates -- _run_pass appends it, the case
# reports REFUSED and the pass-2 fallback fires -- and neither happened, so all
# 136 charts finished strictly inside the caps THEY WERE GIVEN.  The per-chart
# maximum is still not recoverable from a per-case total.  The true frontier
# lies somewhere below 65000 and is UNMEASURED; do not read this constant as a
# limit of the method.  See _FREEZE_n6.txt, FREEZE-v7.
#
# ---- superseded FREEZE-v6 note, retained because v6 stays pinned ----
# FREEZE-v6 CHANGE (2026-08-14).  The r1 record used T_RAW = 67275, which was
# chosen as the LARGEST integer passing the exact B0 gate 10*T < 11*LB -- i.e.
# the loosest threshold that still yields a 10% bracket, because looser is
# cheaper.  It was never evidence that a tighter wall is unreachable.  A
# measurement run at the record budget (4,000,000 boxes / 2,700 s PER CHART)
# certified all ten cases at T = 66000 in pass 1, with no fallback wall.
#
# 66000 IS NOT KNOWN TO BE THE FRONTIER.  What the run of record establishes
# about the resource caps is exactly this, and no more: a chart REFUSES on
# reaching its budget or its wall (both in bnb_chart, the two "REFUSED:"
# returns), a refusal propagates -- _run_pass appends it, the case reports
# REFUSED and the pass-2 fallback fires -- and NEITHER happened, so all 136
# charts finished strictly inside both caps.
#
# It establishes nothing about HOW MUCH headroom the worst chart had left,
# because _run_pass aggregates boxes PER CASE: a single chart could have
# burned 3.9M of its own 4M cap and case 4's total would read the same.  An
# earlier version of this comment inferred "no chart came near its budget"
# from case 4 spending ~6% of 16 x 4,000,000; that inference does not follow
# from a per-case total and is WITHDRAWN.  The per-chart maximum is not
# recoverable from the run of record.
#
# So the true frontier lies somewhere below 66000 and is UNMEASURED; do not
# read this constant as a limit of the method.  T_RAW and the generation-date
# literal further down are the ONLY values that changed; no certifier logic
# was touched, and that is proven mechanically rather than by reading --
# audit/codex_verify/c7_1045/prove_v6_diff.py.  See _FREEZE_n6.txt, FREEZE-v6.
T_RAW = 63000                     # global per-case threshold (B0-checked)

# int-Q3 points ((a,b),(c,d)) = (a + b*sqrt3, c + d*sqrt3)
P00 = ((0, 0), (0, 0))
P20 = ((2, 0), (0, 0))
Z1 = ((0, 1), (1, 0))
Z2 = P00
Z3 = ((0, 1), (-1, 0))
TRI_PINS = ((1, 2), (1, 3), (2, 3))


def _sub2(p, q):
    return ((p[0][0] - q[0][0], p[0][1] - q[0][1]),
            (p[1][0] - q[1][0], p[1][1] - q[1][1]))


# ----------------------------------------------------------------- case specs
# Labels ARE the representative labelings from _cases_n6.txt (S0 enforces it).
SPECS = (
    dict(name="K15 star", nang=4, pin_edges=((1, 2),),
         rep_edges=((1, 2), (1, 3), (1, 4), (1, 5), (1, 6)),
         pos={1: (P00, ()), 2: (P20, ()), 3: (P00, (0,)), 4: (P00, (1,)),
              5: (P00, (2,)), 6: (P00, (3,))}),
    dict(name="broom deg-4", nang=4, pin_edges=((1, 2),),
         rep_edges=((1, 2), (1, 4), (1, 5), (1, 6), (2, 3)),
         pos={1: (P00, ()), 2: (P20, ()), 3: (P20, (0,)), 4: (P00, (1,)),
              5: (P00, (2,)), 6: (P00, (3,))}),
    dict(name="double star S(2,2)", nang=4, pin_edges=((1, 2),),
         rep_edges=((1, 2), (1, 5), (1, 6), (2, 3), (2, 4)),
         pos={1: (P00, ()), 2: (P20, ()), 3: (P20, (0,)), 4: (P20, (1,)),
              5: (P00, (2,)), 6: (P00, (3,))}),
    dict(name="spider S(1,2,2)", nang=4, pin_edges=((1, 2),),
         rep_edges=((1, 2), (1, 3), (1, 6), (2, 5), (3, 4)),
         pos={1: (P00, ()), 2: (P20, ()), 5: (P20, (0,)), 3: (P00, (1,)),
              4: (P00, (1, 2)), 6: (P00, (3,))}),
    dict(name="path5+leaf", nang=4, pin_edges=((1, 3),),
         rep_edges=((1, 3), (1, 5), (1, 6), (2, 3), (2, 4)),
         pos={1: (P00, ()), 3: (P20, ()), 5: (P00, (0,)), 6: (P00, (1,)),
              2: (P20, (2,)), 4: (P20, (2, 3))}),
    dict(name="path P6", nang=4, pin_edges=((3, 4),),
         rep_edges=((1, 4), (1, 6), (2, 3), (2, 5), (3, 4)),
         pos={4: (P00, ()), 3: (P20, ()), 1: (P00, (0,)), 6: (P00, (0, 1)),
              2: (P20, (2,)), 5: (P20, (2, 3))}),
    dict(name="C3+(3,0,0)", nang=3, pin_edges=TRI_PINS,
         rep_edges=((1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3)),
         pos={1: (Z2, ()), 2: (Z1, ()), 3: (Z3, ()), 4: (Z2, (0,)),
              5: (Z2, (1,)), 6: (Z2, (2,))}),
    dict(name="C3+(2,1,0)", nang=3, pin_edges=TRI_PINS,
         rep_edges=((1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4)),
         pos={1: (Z2, ()), 2: (Z1, ()), 3: (Z3, ()), 5: (Z2, (0,)),
              6: (Z2, (1,)), 4: (Z1, (2,))}),
    dict(name="C3+(1,1,1) = G0", nang=3, pin_edges=TRI_PINS,
         rep_edges=((1, 2), (1, 3), (1, 6), (2, 3), (2, 5), (3, 4)),
         pos={1: (Z1, ()), 2: (Z3, ()), 3: (Z2, ()), 4: (Z2, (0,)),
              5: (Z3, (1,)), 6: (Z1, (2,))}),
    dict(name="C5+pendant", nang=4, pin_edges=((1, 5),),
         closing=((2, 3),),
         rep_edges=((1, 4), (1, 5), (1, 6), (2, 3), (2, 5), (3, 4)),
         pos={1: (P00, ()), 5: (P20, ()), 4: (P00, (0,)), 3: (P00, (0, 1)),
              2: (P20, (2,)), 6: (P00, (3,))}),
)
G0_IDX = 8                        # SPECS index of the spike case


class BuildError(Exception):
    pass


class Pair:
    __slots__ = ("v", "w", "kind", "DC", "DCf", "W2", "w2_lb", "w2_ub",
                 "m", "lin", "bil", "I", "J", "wub", "wubf", "terms")

    def __init__(self, **kw):
        for k, val in kw.items():
            setattr(self, k, val)


class Built:
    __slots__ = ("name", "nang", "pairs", "pconst", "n_edges", "edges",
                 "posf", "spec")


def build_case(spec):
    pos = spec["pos"]
    nang = spec["nang"]
    if set(pos) != set(range(1, 7)):
        raise BuildError("pos must cover vertices 1..6")
    # each angle owned by exactly one vertex (chain tail)
    owners = {}
    for v, (C, ch) in pos.items():
        for a in ch:
            if type(a) is not int or not (0 <= a < nang):
                raise BuildError("bad angle index")
        if ch:
            if ch[-1] in owners:
                raise BuildError("angle owned twice")
            owners[ch[-1]] = v
    if set(owners) != set(range(nang)):
        raise BuildError("angles not in bijection with chain tails")
    # derive edges: chain-automatic + pinned + closing; must equal the rep
    auto = set()
    for v, (C, ch) in pos.items():
        if ch:
            par = [u for u, (C2, ch2) in pos.items()
                   if C2 == C and ch2 == ch[:-1]]
            if len(par) != 1:
                raise BuildError(f"vertex {v}: parent not unique")
            auto.add(frozenset((v, par[0])))
    pin_e = set(frozenset(e) for e in spec["pin_edges"])
    closing = set(frozenset(e) for e in spec.get("closing", ()))
    edges = auto | pin_e | closing
    if edges != set(frozenset(e) for e in spec["rep_edges"]):
        raise BuildError(f"{spec['name']}: derived edges != representative")
    if len(edges) != len(spec["rep_edges"]):
        raise BuildError("edge count mismatch")
    for e in pin_e:                # pinned edges join pins at distance 2
        a, b = tuple(e)
        Ca, cha = pos[a]
        Cb, chb = pos[b]
        if cha or chb or eng.w2_pair(_sub2(Ca, Cb)) != (4, 0):
            raise BuildError("pin edge not between distance-2 pins")
    pairs = []
    for v in range(1, 7):
        for w in range(v + 1, 7):
            fv = frozenset((v, w))
            Cv, chv = pos[v]
            Cw, chw = pos[w]
            I = tuple(a for a in chv if a not in chw)
            J = tuple(a for a in chw if a not in chv)
            DC = _sub2(Cv, Cw)
            W2 = eng.w2_pair(DC)
            m = len(I) + len(J)
            lin = ([] if W2 == (0, 0) else
                   [(a, 1) for a in I] + [(a, -1) for a in J])
            bil = ([(I[x], I[y], 1) for x in range(len(I))
                    for y in range(x + 1, len(I))] +
                   [(J[x], J[y], 1) for x in range(len(J))
                    for y in range(x + 1, len(J))] +
                   [(i, j, -1) for i in I for j in J])
            if fv in closing:
                kind = "CLOSE"
            elif fv in edges:
                if not ((m == 1 and W2 == (0, 0)) or
                        (m == 0 and W2 == (4, 0))):
                    raise BuildError(f"edge {v}-{w} not exact-4")
                kind = "EDGE"
            elif m == 0:
                raise BuildError(f"non-edge constant pair {v}-{w}")
            elif len(lin) == 1 and not bil:
                kind = "LIN"
            elif not lin and len(bil) == 1:
                if W2 != (0, 0) or m != 2:
                    raise BuildError("BIL classification inconsistent")
                kind = "BIL"
            elif W2 == (4, 0) and len(I) == 1 and len(J) == 1:
                kind = "PP2"       # exact pp_cap_dx applies (|DC| = 2)
            else:
                kind = "GEN"
            DCf = (DC[0][0] + DC[0][1] * S3F, DC[1][0] + DC[1][1] * S3F)
            wub = (2 * S if W2 == (4, 0) else
                   (0 if W2 == (0, 0) else eng.wabs_ub_scaled(DC)))
            pairs.append(Pair(v=v, w=w, kind=kind, DC=DC, DCf=DCf, W2=W2,
                              w2_lb=eng.q3s_lb(W2[0], W2[1], 1),
                              w2_ub=eng.q3s_ub(W2[0], W2[1], 1),
                              m=m, lin=tuple(lin), bil=tuple(bil),
                              I=I, J=J, wub=wub,
                              wubf=sqrt(W2[0] + W2[1] * S3F),
                              terms=(tuple((a, 1) for a in I) +
                                     tuple((a, -1) for a in J))))
    if len(pairs) != 15:
        raise BuildError("pair count != 15")
    b = Built()
    b.name = spec["name"]
    b.nang = nang
    b.pairs = tuple(pairs)
    b.n_edges = len(edges)
    b.pconst = 4 ** len(edges)
    b.edges = edges
    b.posf = {v: ((C[0][0] + C[0][1] * S3F, C[1][0] + C[1][1] * S3F), ch)
              for v, (C, ch) in pos.items()}
    b.spec = spec
    return b


BUILT = tuple(build_case(sp) for sp in SPECS)


# ------------------------------------------------------------- exact backend
def pair_enclosure_exact(pr, sigmas, boxes, arc_cache, bil_cache):
    """Outward-rounded scaled-int (lo, hi) for one pair's d^2 over the box."""
    lo = pr.w2_lb + 4 * pr.m * S
    hi = pr.w2_ub + 4 * pr.m * S
    for a, sgn in pr.lin:
        key = (a, pr.DC)
        r = arc_cache.get(key)
        if r is None:
            r = eng.arc_range(pr.DC, pr.wub, sigmas[a], boxes[a])
            arc_cache[key] = r
        al, ah = r
        if sgn > 0:
            lo += 4 * al
            hi += 4 * ah
        else:
            lo -= 4 * ah
            hi -= 4 * al
    for i, j, sgn in pr.bil:
        key = (i, j) if i < j else (j, i)
        r = bil_cache.get(key)
        if r is None:
            r = eng.bilinear_range(sigmas[key[0]], boxes[key[0]],
                                   sigmas[key[1]], boxes[key[1]])
            bil_cache[key] = r
        bl, bh = r
        if sgn > 0:
            lo += 8 * bl
            hi += 8 * bh
        else:
            lo -= 8 * bh
            hi -= 8 * bl
    return lo, hi


def eval_box_exact(built, sigmas, boxes):
    """Certified scaled-int upper bound for Delta on the feasible part of the
    box, or None if the box certainly contains no feasible point."""
    for s in sigmas:
        eng.typegate_sig(s)
    for b in boxes:
        eng.typegate_box(b)
    arc_cache = {}
    bil_cache = {}
    P = built.pconst * S
    for pr in built.pairs:
        if pr.kind == "EDGE":
            continue               # exactly 4, inside pconst
        lo, hi = pair_enclosure_exact(pr, sigmas, boxes, arc_cache, bil_cache)
        if pr.kind == "CLOSE":
            if lo > FOUR_S or hi < FOUR_S:
                return None        # closing edge cannot be satisfied here
            continue               # exactly 4 on the case set, inside pconst
        if lo > FOUR_S:
            return None            # diameter constraint certainly violated
        if pr.kind == "PP2":
            i, j = pr.I[0], pr.J[0]
            cap = eng.pp_cap_dx(pr.DC, sigmas[i], boxes[i],
                                sigmas[j], boxes[j])
        elif pr.kind == "GEN":
            cap = hi if hi < FOUR_S else FOUR_S
            cc = eng.chain_cap(pr.DC, pr.terms, sigmas, boxes)
            # RUNTIME ORACLE for the chain_fire branch (audit round-3).
            #
            # Four audit rounds have now produced the same shape of finding:
            # a deletion of the `if chain_fire(...): return FOUR_S` branch of
            # chain_cap, RESTRICTED by some predicate the pinned fixtures do
            # not span.  Round 2 restricted on m == 4; round 3 restricted on
            # "m == 3 and the angle descriptor is nonmonotone"; round 4 on a
            # live BOX, reached through the shared helper.  Pinning one more
            # fixture per incident does not converge, because the restriction
            # is chosen after seeing the fixtures -- arity, ordering,
            # descriptor identity, sign pattern and box region are all
            # available to it, and the last of those is not finite.
            #
            # WHAT THIS GUARD CLOSES, AND WHAT IT DOES NOT.  Corrected after
            # round 4; the claim that stood here was FALSE and is struck.
            #   IT CLOSES the box coordinate against a weakening of
            # chain_cap's BODY.  The spec says a firing chain caps at FOUR_S,
            # so `cc < FOUR_S` with `chain_fire` TRUE is the forbidden state,
            # and if a body-level restriction admits ANY box this run reaches,
            # the run aborts here.  A restriction admitting no reachable box
            # cannot alter a certified bound and is an equivalent mutant by
            # definition.
            #   IT DOES NOT close that class "whatever predicate a weakening
            # hides behind" -- the struck wording.  The test below calls
            # `eng.chain_fire`, the SAME helper the guarded branch calls at
            # _ub_engine_v2.py:615, so a weakening of `chain_fire` itself
            # silences the branch and this oracle together.  Round 4 exhibited
            # exactly that, restricted to a live box, with the full B0-S7
            # battery still passing.  See _FREEZE_n6.txt, "SCOPE, CORRECTED
            # AFTER ROUND 4".
            #
            # Cost is one extra chain_fire on the calls that return below the
            # ceiling, and only those; when cc == FOUR_S the branch cannot have
            # been skipped in any way that changes the answer.  Note the guard
            # can only ABORT, never alter cc -- bounds and box counts are
            # bit-identical with it present, which is what makes it safe to add
            # to a frozen certified path.  Both properties are checked rather
            # than asserted: the FREEZE-v4 confirmation sweep re-ran the full
            # 10-case certification with this guard live and compared box
            # counts and both bound endpoints, case by case, against the
            # then-frozen file, and they matched.  THAT comparison is what
            # establishes inertness; it was made at T = 67275 and it stands,
            # because whether the guard can alter cc does not depend on the
            # threshold.
            #
            # This sentence used to end "and its wall time is the one the
            # freeze records".  STRUCK IN v6: the freeze now records FREEZE-v6's
            # wall, from a run at T = 66000 that produced a NEW certificate
            # instead of reproducing an old one, so no single run is both the
            # inertness comparison and the recorded wall.  A reader comparing
            # the two numbers is reading correctly -- they are different runs.
            #
            # ON THE OMITTED `ends` ARGUMENT.  chain_cap computes
            # ends = _chain_ends(terms, boxes) once and threads it into both
            # helpers; the call below omits it, so chain_fire recomputes it
            # from its own `ends is None` path.  Those agree because
            # _chain_ends is a pure function of (terms, boxes) with no state,
            # no caching and no float arithmetic, and both call it on the SAME
            # (terms, boxes) -- so the recomputed value is not merely
            # equivalent but identical, and no alternate code path is taken.
            # This matters more than it looks: an oracle that recomputed a
            # DIFFERENT ends would both false-alarm and false-clear, on the
            # certified path.  Recomputing is preferred to reaching inside
            # chain_cap for its local, because the oracle must depend only on
            # the helpers' public contract -- that independence is the whole
            # reason it can witness a mutation of chain_cap's body.
            if cc < FOUR_S and eng.chain_fire(pr.DC, pr.terms, sigmas, boxes):
                raise ArithmeticError(
                    f"chain_cap ORACLE VIOLATION on {pr.v}-{pr.w}: "
                    f"chain_fire TRUE but cap {cc} < FOUR_S {FOUR_S} "
                    f"(Dx={pr.DC} terms={pr.terms} sigmas={sigmas} "
                    f"boxes={boxes})")
            if cc < cap:
                cap = cc               # exact chain cap (phase-2 upgrade)
        else:
            cap = hi if hi < FOUR_S else FOUR_S
        if cap < 0:
            raise ArithmeticError("negative cap (impossible if sound)")
        P = eng.ceil_div(P * cap, S)
    return P


# ------------------------------------------------------------- float backend
# Float replica for probing (floats PROPOSE, never certify).  Branch
# decisions (interior-critical presence, arc intersections, direction
# containment) reuse the exact integer tests so the replica mirrors the
# exact engine's control flow; only the VALUES are floats.
def _uf(sig, t):
    den = 1.0 + t * t
    return (sig * (1 - t * t) / den, sig * 2 * t / den)


def fl_arc_range(pr_DC, DCf, sig, box):
    lo_n, hi_n, k = box
    vals = []
    for p in (lo_n, hi_n):
        t = p / (1 << k)
        ux, uy = _uf(sig, t)
        vals.append(DCf[0] * ux + DCf[1] * uy)
    lo, hi = min(vals), max(vals)
    sl = eng._g_sign(pr_DC, lo_n, k)
    sh = eng._g_sign(pr_DC, hi_n, k)
    if sl * sh < 0:
        wabs = sqrt(DCf[0] ** 2 + DCf[1] ** 2)
        if -sig * sl > 0:
            hi = wabs
        else:
            lo = -wabs
    return lo, hi


def fl_bilinear(si, bi, sj, bj):
    vals = []
    for pi in (bi[0], bi[1]):
        vi = _uf(si, pi / (1 << bi[2]))
        for pj in (bj[0], bj[1]):
            vj = _uf(sj, pj / (1 << bj[2]))
            vals.append(vi[0] * vj[0] + vi[1] * vj[1])
    lo, hi = min(vals), max(vals)
    if eng.arcs_intersect(si, bi, sj, bj):
        hi = 1.0
    if eng.arcs_intersect(si, bi, -sj, bj):
        lo = -1.0
    return lo, hi


def fl_ppcap(pr, si, bi, sj, bj):
    DC, DCf = pr.DC, pr.DCf
    mx = 0.0
    for pi in (bi[0], bi[1]):
        vi = _uf(si, pi / (1 << bi[2]))
        for pj in (bj[0], bj[1]):
            vj = _uf(sj, pj / (1 << bj[2]))
            dx = DCf[0] + 2 * vi[0] - 2 * vj[0]
            dy = DCf[1] + 2 * vi[1] - 2 * vj[1]
            d2 = dx * dx + dy * dy
            if d2 > mx:
                mx = d2
    if mx >= 4.0:
        return 4.0
    for p in (bi[0], bi[1]):
        if eng.dir_in_arc_neg(*eng._endpoint_rel_dx(DC, si, p, bi[2]),
                              sj, bj):
            return 4.0
    nDC = eng._neg2(DC)
    for p in (bj[0], bj[1]):
        if eng.dir_in_arc_neg(*eng._endpoint_rel_dx(nDC, sj, p, bj[2]),
                              si, bi):
            return 4.0
    def _in(arcsig, arcbox):
        return (eng.dir_in_arc_neg(nDC[0][0], nDC[0][1], nDC[1][0],
                                   nDC[1][1], arcsig, arcbox) or
                eng.dir_in_arc_neg(DC[0][0], DC[0][1], DC[1][0], DC[1][1],
                                   arcsig, arcbox))
    if _in(si, bi) and _in(sj, bj):
        return 4.0
    return mx


def fl_chain_cap(pr, sigmas, boxes):
    """Float replica of chain_cap: float corner values, EXACT integer fire
    tests (same control flow as the certified path).

    WHY THIS COPY OF THE FIRE BRANCH CARRIES NO RUNTIME ORACLE.  The branch
    below mirrors the one in chain_cap, so it is fair to ask why the oracle
    guarding the certified path (eval_box_exact) has no counterpart here.  The
    answer is that this function is not on the certified path at all, and the
    call graph is a chain of single call sites that says so:

        fl_chain_cap      <- eval_box_float only                 (one site)
        eval_box_float    <- bnb_chart, and only when exact=False (one site)
        bnb_chart(exact=False)
                          <- float_probe only                    (one site)
        float_probe       <- the CLI dispatch only; it RETURNS NOTHING and its
                             sole effect is printing, under a banner that reads
                             "proposes only; nothing here is certified"

    So no value computed here is read by eval_box_exact, by bnb_chart's exact
    mode, or by the exact driver; the float replica is a fast human-facing
    proposal pass that runs before certification and feeds it no state.  A
    fire-branch deletion restricted to this copy therefore cannot move a
    certified bound or discard a box from a certified run — it can only make
    the printed probe optimistic.  That is a claim about the call graph, which
    is checkable by grep, and NOT the weaker (and insufficient) argument that
    "floats never certify": the point is not that the numbers are inexact, it
    is that nothing consumes them.

    Note also that the fire TEST itself is not duplicated here.  The line below
    calls the shipped eng.chain_fire on the EXACT integer inputs, so a mutation
    inside chain_fire is seen by both paths; only the branch is a second copy.
    """
    m = len(pr.terms)
    mx = 0.0
    for corner in itertools.product((0, 1), repeat=m):
        x, y = pr.DCf
        for f in range(m):
            a, e = pr.terms[f]
            b = boxes[a]
            v = _uf(sigmas[a], b[corner[f]] / (1 << b[2]))
            x += 2 * e * v[0]
            y += 2 * e * v[1]
        F = x * x + y * y
        if F > mx:
            mx = F
    if mx >= 4.0:
        return 4.0
    if eng.chain_fire(pr.DC, pr.terms, sigmas, boxes):
        return 4.0
    return mx


def eval_box_float(built, sigmas, boxes):
    arc_cache = {}
    bil_cache = {}
    P = float(built.pconst)
    for pr in built.pairs:
        if pr.kind == "EDGE":
            continue
        base = pr.W2[0] + pr.W2[1] * S3F + 4 * pr.m
        lo = hi = base
        for a, sgn in pr.lin:
            key = (a, pr.DC)
            r = arc_cache.get(key)
            if r is None:
                r = fl_arc_range(pr.DC, pr.DCf, sigmas[a], boxes[a])
                arc_cache[key] = r
            if sgn > 0:
                lo += 4 * r[0]
                hi += 4 * r[1]
            else:
                lo -= 4 * r[1]
                hi -= 4 * r[0]
        for i, j, sgn in pr.bil:
            key = (i, j) if i < j else (j, i)
            r = bil_cache.get(key)
            if r is None:
                r = fl_bilinear(sigmas[key[0]], boxes[key[0]],
                                sigmas[key[1]], boxes[key[1]])
                bil_cache[key] = r
            if sgn > 0:
                lo += 8 * r[0]
                hi += 8 * r[1]
            else:
                lo -= 8 * r[1]
                hi -= 8 * r[0]
        if pr.kind == "CLOSE":
            if lo > 4.0 + 1e-12 or hi < 4.0 - 1e-12:
                return None
            continue
        if lo > 4.0 + 1e-12:
            return None
        if pr.kind == "PP2":
            cap = fl_ppcap(pr, sigmas[pr.I[0]], boxes[pr.I[0]],
                           sigmas[pr.J[0]], boxes[pr.J[0]])
        elif pr.kind == "GEN":
            cap = hi if hi < 4.0 else 4.0
            cc = fl_chain_cap(pr, sigmas, boxes)
            if cc < cap:
                cap = cc
        else:
            cap = hi if hi < 4.0 else 4.0
        if cap <= 0.0:
            return None
        P *= cap
    return P


# ------------------------------------------------------------------- B&B
def bnb_chart(built, sigmas, threshold, budget, max_seconds, exact,
              quiet=True, label=""):
    """Certify sup <= threshold on ONE sign chart (full t-boxes at root).
    exact=True: integer path, threshold raw int, bound scaled int.
    exact=False: float replica, threshold float, bound float."""
    if exact and type(threshold) is not int:
        raise TypeError("exact threshold must be int")
    TS = (threshold << SH) if exact else float(threshold)
    ev = eval_box_exact if exact else eval_box_float
    t0 = time.time()
    heap = []
    counter = 0
    n_eval = 0
    retired_max = None
    root = ((-1, 1, 0),) * built.nang
    ub = ev(built, sigmas, root)
    n_eval += 1
    if ub is not None:
        heapq.heappush(heap, (-(ub / S if exact else ub), 0, root, ub))
    while heap:
        nf, _c, tb, ub = heapq.heappop(heap)
        if ub <= TS:
            if retired_max is None or ub > retired_max:
                retired_max = ub
            continue
        if n_eval >= budget:
            return dict(cert=False, n=n_eval, bound=None, worst=-nf,
                        note=f"REFUSED: budget {budget} exhausted; "
                             f"worst live ub ~= {-nf:.1f}", t=time.time() - t0)
        if time.time() - t0 > max_seconds:
            return dict(cert=False, n=n_eval, bound=None, worst=-nf,
                        note=f"REFUSED: time cap {max_seconds}s; "
                             f"worst live ub ~= {-nf:.1f}", t=time.time() - t0)
        widths = [(h - l) / (1 << k) for (l, h, k) in tb]
        dim = max(range(built.nang), key=lambda d: widths[d])
        lo, hi, k = tb[dim]
        if k + 1 > 64:
            return dict(cert=False, n=n_eval, bound=None, worst=-nf,
                        note=f"REFUSED: depth limit dim {dim}",
                        t=time.time() - t0)
        m = lo + hi
        for child in (eng._norm_box(2 * lo, m, k + 1),
                      eng._norm_box(m, 2 * hi, k + 1)):
            ntb = tuple(child if d == dim else tb[d]
                        for d in range(built.nang))
            cub = ev(built, sigmas, ntb)
            n_eval += 1
            if cub is not None:
                counter += 1
                heapq.heappush(
                    heap, (-(cub / S if exact else cub), counter, ntb, cub))
        if not quiet and n_eval % 100000 < 2:
            print(f"    [{label}] {n_eval} boxes, {time.time() - t0:.0f}s, "
                  f"worst ~= {-nf:.1f}", flush=True)
    return dict(cert=True, n=n_eval, bound=retired_max,
                note="queue empty", t=time.time() - t0)


def charts(nang):
    return tuple(itertools.product((1, -1), repeat=nang))


# ------------------------------------------------------------------- controls
def control_S0_speclist():
    """Case specs must match the case list of record, parsed from
    _cases_n6.txt (not from anything hard-coded here)."""
    with open(CASES_TXT, "r", encoding="utf-8") as fh:
        txt = fh.read()
    reps = []
    for line in txt.splitlines():
        mm = re.match(r"\s*\d+\s{2,}.*?(\(\(.*\)\))", line)
        if mm:
            reps.append(ast.literal_eval(mm.group(1)))
    if len(reps) != 10:
        return f"parsed {len(reps)} representatives from case list, want 10"
    for k, (b, rep) in enumerate(zip(BUILT, reps)):
        if set(frozenset(e) for e in rep) != b.edges:
            return f"case {k + 1} ({b.name}): edges != case list of record"
    return None


def control_S1_descriptor(rng, ncfg=400, tol=1e-9):
    """Descriptor expansion == direct positions, at random configurations.
    Also: every EDGE pair must evaluate to exactly 4 (chain construction)."""
    for b in BUILT:
        for _ in range(ncfg):
            sig = tuple(rng.choice((1, -1)) for _ in range(b.nang))
            ts = tuple(rng.uniform(-1, 1) for _ in range(b.nang))
            us = [_uf(sig[a], ts[a]) for a in range(b.nang)]
            zpos = {}
            for v, (Cf, ch) in b.posf.items():
                x, y = Cf
                for a in ch:
                    x += 2 * us[a][0]
                    y += 2 * us[a][1]
                zpos[v] = (x, y)
            for pr in b.pairs:
                dx = zpos[pr.v][0] - zpos[pr.w][0]
                dy = zpos[pr.v][1] - zpos[pr.w][1]
                direct = dx * dx + dy * dy
                desc = pr.W2[0] + pr.W2[1] * S3F + 4 * pr.m
                for a, sgn in pr.lin:
                    desc += 4 * sgn * (pr.DCf[0] * us[a][0] +
                                       pr.DCf[1] * us[a][1])
                for i, j, sgn in pr.bil:
                    desc += 8 * sgn * (us[i][0] * us[j][0] +
                                       us[i][1] * us[j][1])
                if abs(direct - desc) > tol:
                    return (f"{b.name} pair {pr.v}-{pr.w}: descriptor "
                            f"{desc} != direct {direct}")
                if pr.kind == "EDGE" and abs(direct - 4.0) > tol:
                    return f"{b.name} edge {pr.v}-{pr.w}: d^2 != 4"
    return None


def control_S2_containment(rng, nbox=40, nsamp=60, tol=1e-7):
    """Sampled d^2 must lie inside every exact pair enclosure; PP2 sampled
    min(4, d^2) must lie under the exact cap.  (Containment also justifies
    discards: lo > 4S is only reported when true d^2 > 4 everywhere.)"""
    for b in BUILT:
        for _ in range(nbox):
            sig = tuple(rng.choice((1, -1)) for _ in range(b.nang))
            boxes = tuple(eng._rand_box(rng) for _ in range(b.nang))
            arc_cache = {}
            bil_cache = {}
            encl = {}
            for pr in b.pairs:
                if pr.kind == "EDGE":
                    continue
                lohi = pair_enclosure_exact(pr, sig, boxes, arc_cache,
                                            bil_cache)
                if pr.kind == "PP2":
                    cap = eng.pp_cap_dx(pr.DC, sig[pr.I[0]], boxes[pr.I[0]],
                                        sig[pr.J[0]], boxes[pr.J[0]])
                elif pr.kind == "GEN":
                    cap = eng.chain_cap(pr.DC, pr.terms, sig, boxes)
                    three = lohi[1] if lohi[1] < eng.FOUR_S else eng.FOUR_S
                    if cap > three + 4:
                        return (f"{b.name} {pr.v}-{pr.w}: chain_cap exceeds "
                                f"the term-sum cap (consistency gate)")
                else:
                    cap = None
                encl[(pr.v, pr.w)] = (lohi, cap)
            for _ in range(nsamp):
                ts = [boxes[a][0] / (1 << boxes[a][2]) +
                      rng.random() * (boxes[a][1] - boxes[a][0]) /
                      (1 << boxes[a][2]) for a in range(b.nang)]
                us = [_uf(sig[a], ts[a]) for a in range(b.nang)]
                zpos = {}
                for v, (Cf, ch) in b.posf.items():
                    x, y = Cf
                    for a in ch:
                        x += 2 * us[a][0]
                        y += 2 * us[a][1]
                    zpos[v] = (x, y)
                for pr in b.pairs:
                    if pr.kind == "EDGE":
                        continue
                    dx = zpos[pr.v][0] - zpos[pr.w][0]
                    dy = zpos[pr.v][1] - zpos[pr.w][1]
                    d2 = dx * dx + dy * dy
                    (lo, hi), cap = encl[(pr.v, pr.w)]
                    if not (lo / S - tol <= d2 <= hi / S + tol):
                        return (f"{b.name} {pr.v}-{pr.w} ({pr.kind}): "
                                f"d2={d2} outside [{lo / S}, {hi / S}]")
                    if cap is not None and min(4.0, d2) > cap / S + tol:
                        return (f"{b.name} {pr.v}-{pr.w} ({pr.kind}): "
                                f"cap violated (d2={d2}, cap={cap / S})")
    return None


def control_S3_PB1():
    """Candidate-box soundness THROUGH THE SWEEP PATH (G0 case): the sweep's
    exact bound on the candidate's box must be >= the exact candidate."""
    P = eval_box_exact(BUILT[G0_IDX], (1, -1, -1),
                       ((-1, 1, 7), (-74, -73, 7), (73, 74, 7)))
    if P is None:
        return "sweep G0 candidate box declared infeasible"
    if eng.iq3_sign(P - eng.CAND_A * S, -eng.CAND_B * S) < 0:
        return "sweep G0 candidate box bound BELOW the exact candidate"
    return None


def control_S4_PB2():
    """Must-refuse: on the chart containing the candidate, a threshold below
    the certified LB can never certify (budget-typed refusal expected)."""
    r = bnb_chart(BUILT[G0_IDX], (1, -1, -1), 61000, 4000, 600, exact=True)
    if r["cert"]:
        return "UNSOUND: sweep certified T=61000 < candidate LB"
    return None


def control_S5_typegate():
    try:
        eval_box_exact(BUILT[0], (1, 1, 1, 1),
                       ((0.5, 1, 1),) + ((-1, 1, 0),) * 3)
        return "float box endpoint NOT rejected by sweep path"
    except TypeError:
        return None


def control_S6_ppcap_contract():
    """Must-fail: the pp_cap |Dx|^2 = 4 contract gate must FIRE (raise) on
    non-distance-2 and shared-anchor differences — this is the fail-closed
    gate behind the PP2 dispatch (the phase-2 'generalize pp_cap' TODO was
    resolved by DISPATCH: pp_cap only ever sees |Dx| = 2 pairs; w = 0 pairs
    are BIL, deeper chains are GEN).  Also audits the dispatch invariants on
    every built pair."""
    fullbox = (-1, 1, 0)
    bad = ((1, 0), (0, 0))                           # Dx = (1, 0): |Dx|^2 = 1
    try:
        eng.pp_cap_dx(bad, 1, fullbox, 1, fullbox)
        return "pp_cap_dx did NOT refuse |Dx|^2 = 1 != 4"
    except ArithmeticError:
        pass
    zero = ((0, 0), (0, 0))                          # shared anchor, Dx = 0
    try:
        eng.pp_cap_dx(zero, 1, fullbox, -1, fullbox)
        return "pp_cap_dx did NOT refuse the shared-anchor Dx = 0 case"
    except ArithmeticError:
        pass
    for b in BUILT:
        for pr in b.pairs:
            if pr.kind == "PP2":
                if pr.W2 != (4, 0) or len(pr.I) != 1 or len(pr.J) != 1:
                    return (f"{b.name} {pr.v}-{pr.w}: PP2 dispatch violates "
                            f"the pp_cap contract (W2={pr.W2})")
            elif pr.kind == "BIL":
                if pr.W2 != (0, 0) or pr.m != 2:
                    return f"{b.name} {pr.v}-{pr.w}: BIL dispatch inconsistent"
            elif pr.kind == "EDGE":
                if not ((pr.m == 1 and pr.W2 == (0, 0)) or
                        (pr.m == 0 and pr.W2 == (4, 0))):
                    return f"{b.name} {pr.v}-{pr.w}: EDGE dispatch inconsistent"
    return None


def _sample_chain_max(Dx, terms, sigmas, boxes, n):
    """Float grid max of F = |Dx + sum 2 e u|^2 (control sampling only)."""
    DCf = (Dx[0][0] + Dx[0][1] * S3F, Dx[1][0] + Dx[1][1] * S3F)
    grids = []
    for a, e in terms:
        lo, hi, k = boxes[a]
        grids.append([(lo + (hi - lo) * i / n) / (1 << k)
                      for i in range(n + 1)])
    mx = 0.0
    for combo in itertools.product(*grids):
        x, y = DCf
        for f, (a, e) in enumerate(terms):
            v = _uf(sigmas[a], combo[f])
            x += 2 * e * v[0]
            y += 2 * e * v[1]
        F = x * x + y * y
        if F > mx:
            mx = F
    return mx


# PINNED fire-branch fixtures, ONE PER REACHABLE CLASS (audit rounds 1-3).
#
# Each entry is (Dx, terms, sigmas, boxes) with chain_fire TRUE and
# chain_corners_ub STRICTLY below FOUR_S, so chain_cap can only reach FOUR_S
# through the chain_fire branch of _ub_engine_v2.chain_cap.  Deleting that
# branch returns the corner max instead, and every assertion in clause (e)
# fails.  These are CONTROL fixtures only — nothing certified depends on them.
#
# WHY THE TABLE IS GENERATED RATHER THAN CHOSEN.  Three audit rounds found the
# same defect at three different grains.  Round 1: the branch deleted outright.
# Round 2: deleted only for m == 4, which the then-table missed because it
# pinned m = 3 alone.  Round 3: deleted only for m == 3 with a NONMONOTONE
# angle descriptor, which the repaired table missed because its three m = 3
# fixtures were all monotone — and, worse, were synthetic descriptors that no
# case actually produces.  Each round was answered by adding one fixture, and
# each following round picked a predicate the enlarged table still did not
# span.  That loop cannot terminate by construction: the restriction is chosen
# after the table is published.
#
# What ends it is that the restriction's domain is almost entirely FINITE.  The
# term structure of a chain_cap call is fixed by the BUILT cases, not by the
# box, so arity, term order and descriptor identity are all pinned by a static
# list of GEN pairs, and the sign pattern contributes only 2^m per pair.  That
# product is 88 classes.  Every one of them is now either pinned below or named
# in S7_NO_ISOLATING_CLASSES, and clause (f) FAILS if any reachable class is in
# neither — so the cover is checked against the code rather than trusted.
#
# HOW THESE WERE FOUND, and why the boxes look different from the old ones.
# The driver subdivides each angle coordinate from the root (-1, 1, 0) by
# child(lo,hi,k) = (2lo, lo+hi, k+1) and (lo+hi, 2hi, k+1), so the only boxes a
# certified run can ever hand chain_cap are nodes of that tree.  These fixtures
# were taken by EXHAUSTIVELY enumerating that tree (depth 8 at m = 2, depth 5
# at m = 3, depth 4 at m = 4) against every sign pattern, so each one is a real
# subdivision-tree node rather than an arbitrary integer triple — the same
# standard of evidence the round-3 auditor held its own reproducer to.  The
# same enumeration is what establishes the negative recorded below.
#
# 31 of the 88 classes admit an isolating node and are pinned here.
#
# THE 57 CLASSES THAT ADMIT NONE (S7_NO_ISOLATING_CLASSES).  For those, the
# exhaustive enumeration covered 18,841,717 combinations, of which 1,756,116
# had corner max STRICTLY below FOUR_S, and NOT ONE of those fired.  The shape
# of that claim matters and is stated precisely, because getting it wrong is
# what produced the round-2 defect (d) correction earlier in this project:
#   - it is a CONDITIONAL zero, conditioned on landing below FOUR_S, and the
#     conditioning set has 1,756,116 members, so it is not vacuous — had every
#     combination reached the ceiling, the search would have proved nothing
#     about chain_fire at all;
#   - it is EXHAUSTIVE over the enumerated depth, not sampled.  That is the
#     distinction that matters: the round-3 auditor accepted the m = 2 negative
#     because it was exhaustive over a bounded complete set (1,300,500
#     combinations), not because it was large.  Isolating nodes turn up at
#     roughly 1 per 400,000 random draws, so no sampled negative at any
#     plausible size would carry weight here;
#   - it is BOUNDED BY DEPTH, and that bound is real.  A class could in
#     principle admit an isolating node deeper than the enumerated levels.
# The consequence is a DISJUNCTION, not a claim that these chains always reach
# FOUR_S: each enumerated combination satisfies at least one of two disjuncts —
# either the corner max already reaches FOUR_S, so chain_cap returns before the
# fire branch is consulted, or chain_fire is FALSE, so the branch is a no-op.
# Under either disjunct the branch cannot change the return value, so a
# deletion restricted to these classes is an EQUIVALENT mutant, with no branch
# output to pin.  chain_fire is not dead at these classes either — it fires
# copiously on the whole sample — but that total is over ALL combinations, not
# the below-FOUR_S ones, and is quoted only to rule out an inert branch.
#
# WHAT NO FIXTURE TABLE CAN DO.  Everything above closes restrictions
# expressible over descriptor and sign pattern, because those are finite.  The
# BOX coordinate is not finite, and a deletion restricted to one specific box
# region — or to nodes below the enumerated depth — would still slip past every
# fixture here.  That axis is closed at a different level, by the runtime
# oracle in eval_box_exact: it re-derives this branch's contract from the
# shipped helpers on EVERY chain_cap call of EVERY certified run, so a deletion
# restricted to any box a real run reaches aborts that run, and one restricted
# to boxes no run reaches cannot move a certified bound.  The two layers are
# complementary and neither is sufficient alone — the fixtures are cheap and
# run in every 20-second control pass, the oracle is exact but only sees what a
# given run happens to reach.
S7_FIRE_FIXTURES = (
    # case 4 pair 4-5  m=3  sigma(-1, 1, -1)  corners=401005446272716
    (((-2, 0), (0, 0)), ((1, 1), (2, 1), (0, -1)),
     (-1, -1, 1), ((-7, -6, 4), (-16, -15, 4), (-7, -6, 4))),
    # case 4 pair 4-5  m=3  sigma(1, -1, -1)  corners=401005446272716
    (((-2, 0), (0, 0)), ((1, 1), (2, 1), (0, -1)),
     (-1, 1, -1), ((-7, -6, 4), (-7, -6, 4), (-16, -15, 4))),
    # case 4 pair 4-5  m=3  sigma(1, 1, -1)  corners=900719925474100
    (((-2, 0), (0, 0)), ((1, 1), (2, 1), (0, -1)),
     (-1, 1, 1), ((3, 4, 3), (-16, -15, 4), (0, 1, 0))),
    # case 4 pair 4-5  m=3  sigma(1, 1, 1)  corners=401005446272716
    (((-2, 0), (0, 0)), ((1, 1), (2, 1), (0, -1)),
     (1, 1, 1), ((-16, -15, 4), (-7, -6, 4), (-7, -6, 4))),
    # case 5 pair 4-5  m=3  sigma(-1, -1, -1)  corners=401005446272716
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1)),
     (-1, 1, -1, -1), ((-16, -15, 4), (-1, 1, 0), (-7, -6, 4), (-7, -6, 4))),
    # case 5 pair 4-5  m=3  sigma(-1, -1, 1)  corners=900719925474100
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1)),
     (1, 1, -1, -1), ((3, 4, 3), (-1, 1, 0), (-16, -15, 4), (0, 1, 0))),
    # case 5 pair 4-5  m=3  sigma(-1, 1, 1)  corners=401005446272716
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1)),
     (1, 1, -1, 1), ((-7, -6, 4), (-1, 1, 0), (-7, -6, 4), (-16, -15, 4))),
    # case 5 pair 4-5  m=3  sigma(1, -1, 1)  corners=401005446272716
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1)),
     (1, 1, 1, -1), ((-7, -6, 4), (-1, 1, 0), (-16, -15, 4), (-7, -6, 4))),
    # case 5 pair 4-6  m=3  sigma(-1, -1, -1)  corners=401005446272716
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (1, -1)),
     (1, -1, -1, -1), ((-1, 1, 0), (-16, -15, 4), (-7, -6, 4), (-7, -6, 4))),
    # case 5 pair 4-6  m=3  sigma(-1, -1, 1)  corners=900719925474100
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (1, -1)),
     (1, 1, -1, -1), ((-1, 1, 0), (3, 4, 3), (-16, -15, 4), (0, 1, 0))),
    # case 5 pair 4-6  m=3  sigma(-1, 1, 1)  corners=401005446272716
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (1, -1)),
     (1, 1, -1, 1), ((-1, 1, 0), (-7, -6, 4), (-7, -6, 4), (-16, -15, 4))),
    # case 5 pair 4-6  m=3  sigma(1, -1, 1)  corners=401005446272716
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (1, -1)),
     (1, 1, 1, -1), ((-1, 1, 0), (-7, -6, 4), (-16, -15, 4), (-7, -6, 4))),
    # case 6 pair 1-5  m=3  sigma(-1, -1, -1)  corners=401005446272716
    (((-2, 0), (0, 0)), ((0, 1), (2, -1), (3, -1)),
     (-1, 1, -1, -1), ((-16, -15, 4), (-1, 1, 0), (-7, -6, 4), (-7, -6, 4))),
    # case 6 pair 1-5  m=3  sigma(1, -1, -1)  corners=900719925474100
    (((-2, 0), (0, 0)), ((0, 1), (2, -1), (3, -1)),
     (1, 1, -1, -1), ((-16, -15, 4), (-1, 1, 0), (0, 1, 0), (3, 4, 3))),
    # case 6 pair 1-5  m=3  sigma(1, -1, 1)  corners=401005446272716
    (((-2, 0), (0, 0)), ((0, 1), (2, -1), (3, -1)),
     (1, 1, -1, 1), ((-7, -6, 4), (-1, 1, 0), (-7, -6, 4), (-16, -15, 4))),
    # case 6 pair 1-5  m=3  sigma(1, 1, -1)  corners=401005446272716
    (((-2, 0), (0, 0)), ((0, 1), (2, -1), (3, -1)),
     (1, 1, 1, -1), ((-7, -6, 4), (-1, 1, 0), (-16, -15, 4), (-7, -6, 4))),
    # case 6 pair 2-6  m=3  sigma(-1, -1, 1)  corners=401005446272716
    (((2, 0), (0, 0)), ((2, 1), (0, -1), (1, -1)),
     (-1, 1, -1), ((-16, -15, 4), (-7, -6, 4), (-7, -6, 4))),
    # case 6 pair 2-6  m=3  sigma(-1, 1, -1)  corners=401005446272716
    (((2, 0), (0, 0)), ((2, 1), (0, -1), (1, -1)),
     (1, -1, -1), ((-7, -6, 4), (-16, -15, 4), (-7, -6, 4))),
    # case 6 pair 2-6  m=3  sigma(-1, 1, 1)  corners=900719925474100
    (((2, 0), (0, 0)), ((2, 1), (0, -1), (1, -1)),
     (1, 1, -1), ((0, 1, 0), (3, 4, 3), (-16, -15, 4))),
    # case 6 pair 2-6  m=3  sigma(1, 1, 1)  corners=401005446272716
    (((2, 0), (0, 0)), ((2, 1), (0, -1), (1, -1)),
     (1, 1, 1), ((-7, -6, 4), (-7, -6, 4), (-16, -15, 4))),
    # case 6 pair 5-6  m=4  sigma(-1, -1, -1, -1)  corners=460089238350578
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1), (1, -1)),
     (-1, -1, -1, -1), ((-8, -7, 3), (-8, -7, 3), (-8, -7, 3), (-3, -2, 3))),
    # case 6 pair 5-6  m=4  sigma(-1, -1, -1, 1)  corners=396790336768588
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1), (1, -1)),
     (-1, 1, -1, -1), ((-8, -7, 3), (1, 2, 2), (-8, -7, 3), (-8, -7, 3))),
    # case 6 pair 5-6  m=4  sigma(-1, -1, 1, -1)  corners=396790336768588
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1), (1, -1)),
     (1, -1, -1, -1), ((1, 2, 2), (-8, -7, 3), (-8, -7, 3), (-8, -7, 3))),
    # case 6 pair 5-6  m=4  sigma(-1, -1, 1, 1)  corners=585467951558165
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1), (1, -1)),
     (1, 1, -1, -1), ((1, 2, 1), (2, 3, 2), (-8, -7, 3), (-8, -7, 3))),
    # case 6 pair 5-6  m=4  sigma(-1, 1, -1, 1)  corners=460089238350578
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1), (1, -1)),
     (-1, 1, -1, 1), ((-8, -7, 3), (-3, -2, 3), (-8, -7, 3), (-8, -7, 3))),
    # case 6 pair 5-6  m=4  sigma(-1, 1, 1, -1)  corners=460089238350578
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1), (1, -1)),
     (1, -1, -1, 1), ((-3, -2, 3), (-8, -7, 3), (-8, -7, 3), (-8, -7, 3))),
    # case 6 pair 5-6  m=4  sigma(-1, 1, 1, 1)  corners=396790336768588
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1), (1, -1)),
     (1, 1, -1, 1), ((-8, -7, 3), (1, 2, 2), (-8, -7, 3), (-8, -7, 3))),
    # case 6 pair 5-6  m=4  sigma(1, -1, -1, 1)  corners=460089238350578
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1), (1, -1)),
     (-1, 1, 1, -1), ((-8, -7, 3), (-3, -2, 3), (-8, -7, 3), (-8, -7, 3))),
    # case 6 pair 5-6  m=4  sigma(1, -1, 1, -1)  corners=460089238350578
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1), (1, -1)),
     (1, -1, 1, -1), ((-3, -2, 3), (-8, -7, 3), (-8, -7, 3), (-8, -7, 3))),
    # case 6 pair 5-6  m=4  sigma(1, -1, 1, 1)  corners=396790336768588
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1), (1, -1)),
     (1, 1, 1, -1), ((-8, -7, 3), (1, 2, 2), (-8, -7, 3), (-8, -7, 3))),
    # case 6 pair 5-6  m=4  sigma(1, 1, 1, 1)  corners=460089238350578
    (((2, 0), (0, 0)), ((2, 1), (3, 1), (0, -1), (1, -1)),
     (1, 1, 1, 1), ((-8, -7, 3), (-3, -2, 3), (-8, -7, 3), (-8, -7, 3))),
)


# The 57 classes above that admit NO isolating subdivision-tree node, listed
# as (case number, v, w, sign pattern over `terms`).  Kept as case/pair rather
# than as raw descriptors so clause (f) can check them against BUILT and fail
# if a named pair stops existing or changes arity — a table like this rots by
# staying plausible while the case list moves out from under it.
S7_NO_ISOLATING_CLASSES = (
    # case 4 pair 2-4
    (4, 2, 4, (1, 1)),
    (4, 2, 4, (1, -1)),
    (4, 2, 4, (-1, 1)),
    (4, 2, 4, (-1, -1)),
    # case 4 pair 4-5
    (4, 4, 5, (1, -1, 1)),
    (4, 4, 5, (-1, 1, 1)),
    (4, 4, 5, (-1, -1, 1)),
    (4, 4, 5, (-1, -1, -1)),
    # case 4 pair 4-6
    (4, 4, 6, (1, 1, 1)),
    (4, 4, 6, (1, 1, -1)),
    (4, 4, 6, (1, -1, 1)),
    (4, 4, 6, (1, -1, -1)),
    (4, 4, 6, (-1, 1, 1)),
    (4, 4, 6, (-1, 1, -1)),
    (4, 4, 6, (-1, -1, 1)),
    (4, 4, 6, (-1, -1, -1)),
    # case 5 pair 1-4
    (5, 1, 4, (1, 1)),
    (5, 1, 4, (1, -1)),
    (5, 1, 4, (-1, 1)),
    (5, 1, 4, (-1, -1)),
    # case 5 pair 4-5
    (5, 4, 5, (1, 1, 1)),
    (5, 4, 5, (1, 1, -1)),
    (5, 4, 5, (1, -1, -1)),
    (5, 4, 5, (-1, 1, -1)),
    # case 5 pair 4-6
    (5, 4, 6, (1, 1, 1)),
    (5, 4, 6, (1, 1, -1)),
    (5, 4, 6, (1, -1, -1)),
    (5, 4, 6, (-1, 1, -1)),
    # case 6 pair 1-5
    (6, 1, 5, (1, 1, 1)),
    (6, 1, 5, (-1, 1, 1)),
    (6, 1, 5, (-1, 1, -1)),
    (6, 1, 5, (-1, -1, 1)),
    # case 6 pair 2-6
    (6, 2, 6, (1, 1, -1)),
    (6, 2, 6, (1, -1, 1)),
    (6, 2, 6, (1, -1, -1)),
    (6, 2, 6, (-1, -1, -1)),
    # case 6 pair 3-6
    (6, 3, 6, (1, 1)),
    (6, 3, 6, (1, -1)),
    (6, 3, 6, (-1, 1)),
    (6, 3, 6, (-1, -1)),
    # case 6 pair 5-6
    (6, 5, 6, (1, 1, 1, -1)),
    (6, 5, 6, (1, 1, -1, 1)),
    (6, 5, 6, (1, 1, -1, -1)),
    (6, 5, 6, (1, -1, -1, -1)),
    (6, 5, 6, (-1, 1, -1, -1)),
    # case 10 pair 3-5
    (10, 3, 5, (1, 1)),
    (10, 3, 5, (1, -1)),
    (10, 3, 5, (-1, 1)),
    (10, 3, 5, (-1, -1)),
    # case 10 pair 3-6
    (10, 3, 6, (1, 1, 1)),
    (10, 3, 6, (1, 1, -1)),
    (10, 3, 6, (1, -1, 1)),
    (10, 3, 6, (1, -1, -1)),
    (10, 3, 6, (-1, 1, 1)),
    (10, 3, 6, (-1, 1, -1)),
    (10, 3, 6, (-1, -1, 1)),
    (10, 3, 6, (-1, -1, -1)),
)


def _gen_fire_classes():
    """Every (Dx, terms, sign-pattern) class a certified run can present to
    chain_cap, ENUMERATED FROM `BUILT` rather than listed by hand.

    This is the hinge of the round-3 repair, so it is worth being exact about
    why enumeration is possible here at all.  A restricted deletion of the
    chain_fire branch is invisible to any fixture that does not satisfy the
    restriction, and the restriction is chosen after the fixtures are
    published — so pinning one more fixture per incident cannot converge.  What
    breaks the regress is that the RESTRICTION'S DOMAIN is mostly finite: the
    term structure of a chain_cap call is fixed by the built cases, not by the
    box, so arity, term ordering and descriptor identity are all determined by
    a static list of GEN pairs, and the sign pattern adds only 2^m per pair.
    That whole product can be enumerated and each class either pinned or shown
    to admit no isolating box, which closes every restriction expressible over
    those coordinates at once — not just the one an auditor happened to send.

    The box coordinate is NOT finite and is deliberately not claimed here; it
    is closed instead by the runtime oracle in eval_box_exact, which checks the
    invariant on every chain_cap call of a real certified run.

    Deriving this from BUILT rather than hardcoding a count is the point: if a
    case is ever added or a pair's terms change, the new classes appear here
    automatically and clause (e)'s completeness check fails until they are
    accounted for.  A literal count would silently go stale instead."""
    out = []
    seen = set()
    for case in BUILT:
        for p in case.pairs:
            if p.kind != "GEN":
                continue
            key = (p.DC, p.terms)
            if key in seen:
                continue
            seen.add(key)
            for sgn in itertools.product((1, -1), repeat=len(p.terms)):
                out.append((p.DC, p.terms, sgn))
    return out


def _class_of(Dx, terms, sigmas):
    """The (descriptor, sign-pattern) class of a concrete chain_cap input.
    Only the signs of the angles the chain actually uses matter — chain_cap
    reads sigmas[a] and boxes[a] only for a in terms."""
    return (Dx, terms, tuple(sigmas[a] for a, _e in terms))


def control_S7_chain(rng, tol=1e-7):
    """Chain-cap battery (the phase-2 generalization's own controls):
    (a) directed fire-branch coverage: chain_fire TRUE on an instance with a
        designed in-arc away direction; FALSE on a designed all-outside
        instance, where the cap must equal the exact corner max (tightness);
    (b) must-fail gates: duplicated angle / float box -> TypeError, empty
        terms -> ArithmeticError;
    (c) cross-validation vs the phase-1-proven pp_cap_dx on |Dx| = 2 mixed
        pairs: chain_cap <= pp_cap_dx ALWAYS (chain's fire set is a subset);
    (d) two-sided soundness fuzz over corner<4 instances:
        - no-fire instances must dominate a dense float sample (cap exactness),
          with a POWER check that a broken first-corner-only cap is caught;
        - FIRE instances must ALSO dominate the sample under the shipped cap
          (audit round-1 finding F1: the fire path was never sampled at all);
    (e) PINNED mutation control for the corners-only weakening (finding F1):
        instances with chain_fire TRUE and chain_corners_ub STRICTLY below 4,
        where the fire branch is the only thing that can produce the cap —
        at m = 3 AND m = 4 (round-2 finding 1: an m = 3-only pin missed a
        four-term branch deletion).  m = 2 is also a reachable GEN arity but
        admits no isolating box; see WHY NO m = 2 FIXTURE above."""
    # (a) directed: mixed m=2, box_j around the away direction of the
    # t_i = +1/4 edge endpoint (validated numerically at build time)
    Dx2 = ((2, 0), (0, 0))
    tm = ((0, 1), (1, -1))
    sg = (-1, -1)
    bx = ((-1, 1, 2), (-29, -19, 5))
    if not eng.chain_fire(Dx2, tm, sg, bx):
        return "chain_fire FALSE on the designed in-arc away instance"
    if eng.chain_cap(Dx2, tm, sg, bx) != eng.FOUR_S:
        return "chain_cap != 4 on a >=4 instance"
    Z0 = ((0, 0), (0, 0))
    tm3 = ((0, 1), (1, 1), (2, 1))
    sg3 = (1, -1, -1)
    bx3 = ((-1, 1, 4), (-19, -17, 5), (17, 19, 5))
    if eng.chain_fire(Z0, tm3, sg3, bx3):
        return "chain_fire TRUE on the designed all-outside instance"
    cap = eng.chain_cap(Z0, tm3, sg3, bx3)
    corn = eng.chain_corners_ub(Z0, tm3, sg3, bx3)
    if cap != corn or cap >= eng.FOUR_S:
        return "no-fire cap != exact corner max (tightness lost)"
    smax = _sample_chain_max(Z0, tm3, sg3, bx3, 24)
    if not (smax <= cap / S + tol):
        return "no-fire cap BELOW sampled max (UNSOUND)"
    # (b) must-fail gates
    try:
        eng.chain_cap(Dx2, ((0, 1), (0, -1)), sg, bx)
        return "duplicated angle NOT rejected"
    except TypeError:
        pass
    try:
        eng.chain_cap(Dx2, (), sg, bx)
        return "empty terms NOT rejected"
    except ArithmeticError:
        pass
    try:
        eng.chain_cap(Dx2, tm, sg, ((-1, 1, 2), (0.5, 1, 1)))
        return "float box NOT rejected by chain_cap"
    except TypeError:
        pass
    # (c) chain <= pp on random |Dx| = 2 mixed instances
    anchor_pairs = ((eng.Z2, eng.Z3), (eng.Z2, eng.Z1), (eng.Z3, eng.Z1),
                    (((0, 0), (0, 0)), ((2, 0), (0, 0))),
                    (((1, 0), (0, 0)), ((1, 0), (2, 0))))
    for _ in range(500):
        Ai, Aj = anchor_pairs[rng.randrange(len(anchor_pairs))]
        D = eng._wsub(Ai, Aj)
        si, sj = rng.choice((1, -1)), rng.choice((1, -1))
        bi, bj = eng._rand_box(rng), eng._rand_box(rng)
        pp = eng.pp_cap_dx(D, si, bi, sj, bj)
        ch = eng.chain_cap(D, ((0, 1), (1, -1)), (si, sj), (bi, bj))
        if ch > pp:
            return (f"chain_cap > pp_cap_dx on {D} {si} {bi} {sj} {bj}: "
                    f"{ch} > {pp}")
    # (d) no-fire soundness fuzz + broken-cap power check
    DXS = (((2, 0), (0, 0)), ((0, 1), (1, 0)), ((0, 0), (0, 0)),
           ((0, -1), (1, 0)))
    checked = 0
    caught_broken = 0
    fire_checked = 0
    it = 0
    while (checked < 120 or fire_checked < 12) and it < 60000:
        it += 1
        m = rng.choice((2, 3, 3, 4))
        Dx = DXS[rng.randrange(len(DXS))]
        if Dx == Z0 and m == 2:
            continue
        terms = tuple((f, rng.choice((1, -1))) for f in range(m))
        sig = tuple(rng.choice((1, -1)) for _ in range(m))
        boxes = tuple(eng._rand_box(rng) for _ in range(m))
        corn = eng.chain_corners_ub(Dx, terms, sig, boxes)
        if corn >= eng.FOUR_S:
            continue
        fire = eng.chain_fire(Dx, terms, sig, boxes)
        n = 10 if m >= 4 else (14 if m == 3 else 24)
        smax = _sample_chain_max(Dx, terms, sig, boxes, n)
        if not fire:
            checked += 1
            if min(4.0, smax) > corn / S + tol:
                return (f"UNSOUND no-fire chain cap: {Dx} {terms} {sig} "
                        f"{boxes}: sampled {smax} > cap {corn / S}")
        else:
            # AUDIT ROUND-1 FINDING F1, soundness half.  The FIRE path was
            # never sampled by this fuzz at all — only no-fire instances were.
            # The SHIPPED cap must dominate the sample here as well.  (The
            # POWER half of F1 cannot live here; it is the pinned mutation
            # control (e) below.  Measured reachability: fire instances are
            # ~4% of the corn<4 survivors, i.e. ~17 per 30k raw iterations,
            # which is why any threshold near 60 starves.)
            fire_checked += 1
            cap_fire = eng.chain_cap(Dx, terms, sig, boxes)
            if min(4.0, smax) > cap_fire / S + tol:
                return (f"UNSOUND fire chain cap: {Dx} {terms} {sig} "
                        f"{boxes}: sampled {smax} > cap {cap_fire / S}")
        # power: a BROKEN cap (first corner only) must be caught by this fuzz
        first = None
        for corner in (tuple(0 for _ in range(m)),):
            x, y = (Dx[0][0] + Dx[0][1] * S3F, Dx[1][0] + Dx[1][1] * S3F)
            for f, (a, e) in enumerate(terms):
                b = boxes[a]
                v = _uf(sig[a], b[corner[f]] / (1 << b[2]))
                x += 2 * e * v[0]
                y += 2 * e * v[1]
            first = x * x + y * y
        if min(4.0, smax) > min(4.0, first) + 1e-3:
            caught_broken += 1
    if checked < 120:
        return f"no-fire fuzz starved ({checked} instances)"
    if fire_checked < 5:
        return f"fire-path fuzz starved ({fire_checked} instances)"
    if caught_broken < 20:
        return (f"fuzz power too low: broken first-corner-only cap caught on "
                f"only {caught_broken} instances")
    # (e) AUDIT ROUND-1 FINDING F1, power half — deterministic mutation
    # control for the corners-only weakening (deleting the chain_fire branch
    # in chain_cap and returning the corner max instead).
    #
    # The directed case (a) cannot catch that weakening: its corner max
    # already reaches 4, so chain_cap returns at the `mx >= FOUR_S` line and
    # the fire branch never executes.  Each fixture below has
    # chain_corners_ub STRICTLY below 4 with chain_fire TRUE, so the fire
    # branch is the ONLY thing that can produce the cap; the weakened cap
    # returns the corner max and every assertion here fails.
    #
    # Why a mutation control and not a detection count: chain_fire is an
    # over-inclusive necessary-condition test, so on the reachable population
    # its firings are conservative.  A dense float sweep of 80 fire instances
    # put the sampled max exactly AT the corner max in every case (worst
    # ratio 1.000000000), and 200k wide-arc draws produced no instance where
    # the corner-only bound fails to dominate.  For m = 1 that is structural:
    # a chart arc spans less than half the circle, so if the away direction
    # is interior to it then some endpoint lies within 90 degrees of that
    # direction and the corner max is already >= 4.  A power check that
    # counted "instances where the weakening is observably UNSOUND" would
    # therefore starve forever, so the branch's OUTPUT is asserted instead.
    # This tests the same weakening without depending on a witness that the
    # reachable population does not contain.  Recorded in PROBLEM.md.
    for k, (Dxf, tmf, sgf, bxf) in enumerate(S7_FIRE_FIXTURES):
        cornf = eng.chain_corners_ub(Dxf, tmf, sgf, bxf)
        if cornf >= eng.FOUR_S:
            return (f"S7 fixture {k} no longer isolates the fire branch: "
                    f"corner max {cornf} >= FOUR_S {eng.FOUR_S}")
        if not eng.chain_fire(Dxf, tmf, sgf, bxf):
            return f"S7 fixture {k}: chain_fire FALSE (fixture stale)"
        capf = eng.chain_cap(Dxf, tmf, sgf, bxf)
        if capf != eng.FOUR_S:
            return (f"S7 fixture {k}: corners-only weakening NOT caught — "
                    f"chain_cap returned {capf}, expected FOUR_S "
                    f"{eng.FOUR_S} (corner max {cornf})")
        smaxf = _sample_chain_max(Dxf, tmf, sgf, bxf, 20)
        if min(4.0, smaxf) > capf / S + tol:
            return (f"S7 fixture {k}: shipped cap BELOW sampled max "
                    f"(UNSOUND): sampled {smaxf} > cap {capf / S}")
    # (f) COMPLETENESS OF THE CLASS COVER (audit round-3).
    #
    # Clause (e) above only says the fixtures it HAS still isolate the branch.
    # It says nothing about the fixtures it LACKS, and that gap is exactly what
    # rounds 2 and 3 exploited: the table was complete for the restrictions
    # anyone had thought of, and a restriction nobody had pinned went straight
    # through.  This closes the gap by construction rather than by vigilance —
    # every class reachable from BUILT must be accounted for, either by a
    # fixture that pins the branch's output on it, or by an explicit statement
    # that the class admits no isolating box at all (in which case a deletion
    # restricted to it is an EQUIVALENT mutant and there is nothing to pin).
    #
    # Both directions are checked, and both matter.  A class in neither list is
    # an unpinned hole.  A class in both lists is a contradiction — it cannot
    # simultaneously carry an isolating fixture and admit none.  A listed class
    # that BUILT no longer produces is stale bookkeeping, which is how a table
    # like this rots: the case list changes, the entries stay, and the count
    # keeps looking right while the cover silently stops matching the code.
    classes = set(_gen_fire_classes())
    bypair = {}
    for idx, case in enumerate(BUILT, 1):
        for p in case.pairs:
            if p.kind == "GEN":
                bypair[(idx, p.v, p.w)] = p
    pinned = set()
    for Dxf, tmf, sgf, _bxf in S7_FIRE_FIXTURES:
        pinned.add(_class_of(Dxf, tmf, sgf))
    dead = set()
    for ci, v, w, sgn in S7_NO_ISOLATING_CLASSES:
        pr = bypair.get((ci, v, w))
        if pr is None:
            return (f"S7 (f): declared non-isolating class names case {ci} "
                    f"pair {v}-{w}, which BUILT does not carry as a GEN pair")
        if len(sgn) != len(pr.terms):
            return (f"S7 (f): declared class case {ci} pair {v}-{w} has a "
                    f"{len(sgn)}-sign pattern for a {len(pr.terms)}-term chain")
        dead.add((pr.DC, pr.terms, tuple(sgn)))
    both = pinned & dead
    if both:
        return (f"S7 (f): {len(both)} class(es) are BOTH pinned by a fixture "
                f"and declared to admit no isolating box, e.g. "
                f"{sorted(both)[0]}")
    missing = classes - pinned - dead
    if missing:
        return (f"S7 (f): {len(missing)} reachable GEN class(es) are neither "
                f"pinned nor declared non-isolating — a fire-branch deletion "
                f"restricted to one of them would pass this battery. "
                f"e.g. {sorted(missing)[0]}")
    stale = (pinned | dead) - classes
    if stale:
        return (f"S7 (f): {len(stale)} declared class(es) are not reachable "
                f"from BUILT (stale table), e.g. {sorted(stale)[0]}")
    return None


CONTROL_LOG = []


def run_sweep_controls():
    import random
    rng = random.Random(20260812)
    t0 = time.time()
    CONTROL_LOG.clear()
    # B0: exact threshold margin
    if eng.iq3_sign(11 * eng.CAND_A - 10 * T_RAW, 11 * eng.CAND_B) <= 0:
        print("[B0] T_RAW NOT strictly below 1.1 x candidate — abort")
        return False
    print("[B0] T = %d verified exactly < 1.1 x candidate: PASS" % T_RAW)
    CONTROL_LOG.append(f"B0 exact threshold margin 10*T < 11*LB (T={T_RAW})")
    if not eng.run_controls(verbose=False):
        print("[inherited _ub_engine_v2 battery] CONTROL FAILURE")
        return False
    print("[inherited _ub_engine_v2 battery]: OK")
    CONTROL_LOG.append(
        "inherited _ub_engine_v2 battery: U1 enclosure-containment fuzz "
        "(arc/bilinear/pp_cap + consistency gate), U2 fuzz-power (a broken "
        "arc range MUST be caught), U3 dir_in_arc_neg unit vectors + float "
        "cross-check, D1 exact decimal renderer + float64-cancellation "
        "regression, T1 type gates, PB1 candidate-box soundness, "
        "PB2 must-refuse T=61000 < LB")
    steps = (
        ("S0 specs == case list of record", control_S0_speclist),
        ("S1 descriptor-vs-direct equivalence fuzz",
         lambda: control_S1_descriptor(rng)),
        ("S2 enclosure containment fuzz (all 10 cases)",
         lambda: control_S2_containment(rng)),
        ("S3 candidate-box soundness via sweep path (G0)", control_S3_PB1),
        ("S4 must-refuse T=61000 via sweep path (G0)", control_S4_PB2),
        ("S5 type gates on sweep path", control_S5_typegate),
        ("S6 pp_cap contract must-fail + dispatch audit",
         control_S6_ppcap_contract),
        ("S7 chain-cap battery (fire coverage, gates, vs pp_cap, fuzz+power)",
         lambda: control_S7_chain(rng)),
    )
    for name, fn in steps:
        err = fn()
        if err:
            print(f"[{name}] CONTROL FAILURE: {err}")
            return False
        print(f"[{name}]: OK")
        CONTROL_LOG.append(name)
    print(f"[sweep controls wall time] {time.time() - t0:.1f}s")
    CONTROL_LOG.append(f"(control battery wall {time.time() - t0:.1f}s)")
    return True


# ------------------------------------------------------------------- drivers
def float_probe(case_indices=None):
    print("FLOAT PROBE (proposes only; nothing here is certified)")
    for ci, b in enumerate(BUILT):
        if case_indices and ci not in case_indices:
            continue
        t0 = time.time()
        tot = 0
        worst = None
        ok = True
        note = ""
        for sg in charts(b.nang):
            r = bnb_chart(b, sg, float(T_RAW), 3000000, 900, exact=False)
            tot += r["n"]
            if not r["cert"]:
                ok = False
                note = r["note"]
                break
            if r["bound"] is not None and (worst is None or
                                           r["bound"] > worst):
                worst = r["bound"]
        el = time.time() - t0
        if ok:
            print(f"  case {ci + 1:2d} {b.name:22s} certified boxes={tot:9d}"
                  f"  top~={worst if worst is not None else 0:12.4f}"
                  f"  ({el:.1f}s)", flush=True)
        else:
            print(f"  case {ci + 1:2d} {b.name:22s} NOT certified after "
                  f"{tot} boxes: {note} ({el:.1f}s)", flush=True)


def _exact_task(args):
    ci, sigmas, budget, tmax, T = args
    b = BUILT[ci]
    t0 = time.time()
    try:
        r = bnb_chart(b, sigmas, T, budget, tmax, exact=True)
    except Exception as ex:        # fail-closed: crash = refusal, reported
        r = dict(cert=False, n=-1, bound=None, worst=None,
                 note=f"REFUSED: exception {type(ex).__name__}: {ex}",
                 t=time.time() - t0)
    return (ci, sigmas, r)


def _run_pass(pool, tasks, label):
    """Run chart tasks through the pool; aggregate per case."""
    agg = {}
    for t in tasks:
        if t[0] not in agg:
            agg[t[0]] = dict(boxes=0, t=0.0, bound=None, refused=[],
                             done=0, worst=None, T=t[4])
    for ci, sigmas, r in pool.imap_unordered(_exact_task, tasks,
                                             chunksize=1):
        a = agg[ci]
        a["done"] += 1
        a["boxes"] += max(r["n"], 0)
        a["t"] += r["t"]
        if r["cert"]:
            if r["bound"] is not None and (a["bound"] is None or
                                           r["bound"] > a["bound"]):
                a["bound"] = r["bound"]
        else:
            a["refused"].append((sigmas, r["note"]))
            w = r.get("worst")
            if w is not None and (a["worst"] is None or w > a["worst"]):
                a["worst"] = w
        nch = len(charts(BUILT[ci].nang))
        if a["done"] == nch:
            st = ("CERTIFIED" if not a["refused"] else
                  f"REFUSED({len(a['refused'])} charts)")
            bd = (f" bound={eng.q_dec(a['bound'], S, 4)}"
                  if a["bound"] is not None else "")
            print(f"  [{label}] case {ci + 1:2d} {BUILT[ci].name:22s} {st}"
                  f" T={a['T']} boxes={a['boxes']:9d} cpu={a['t']:8.1f}s{bd}",
                  flush=True)
    return agg


def run_sweep(workers=6, budget=4000000, tmax=2700):
    # AUDIT ROUND-1 FINDING F2: these defaults ARE the limits of the sweep of
    # record (4,000,000 boxes / 2,700 s per chart).  They previously defaulted
    # to 2,000,000 / 900, so the documented bare command did not reproduce the
    # frozen certificate: cases 5 and 6 fell back and the 10% gate failed.
    import multiprocessing as mp
    print("=" * 76)
    print(f"FULL n=6 CERTIFIED SWEEP — 10 cases, base T = {T_RAW} raw, "
          f"{workers} workers, budget {budget} boxes / {tmax}s per chart")
    print("=" * 76)
    if not run_sweep_controls():
        print("VERDICT: CONTROL FAILURE — no sweep number is reported.")
        return 1
    tasks = []
    for ci, b in enumerate(BUILT):
        for sg in charts(b.nang):
            tasks.append((ci, sg, budget, tmax, T_RAW))
    tasks.sort(key=lambda t: -BUILT[t[0]].nang)   # 4-angle charts first
    print(f"[sweep pass 1] {len(tasks)} chart tasks queued at T = {T_RAW}")
    t0 = time.time()
    with mp.Pool(workers) as pool:
        agg = _run_pass(pool, tasks, "pass1")
        # ---------------- one fallback round (looser per-case walls) -------
        fb_info = {}
        fb_tasks = []
        for ci in range(len(BUILT)):
            a = agg[ci]
            if a["refused"] and a["worst"] is not None:
                # AUDIT ROUND-1 FINDING F3 (float on the certification path).
                # `worst` is a FLOAT progress summary from a refused chart and
                # is used ONLY to PROPOSE a looser integer wall.  Certification
                # against T_fb is then exact, and the global exact gate below
                # decides the exit status, so no float can validate anything.
                # The guard exists so a non-finite or non-positive proposal
                # aborts loudly instead of silently producing a garbage wall.
                w = a["worst"]
                if not isinstance(w, float) or not isfinite(w) or w <= 0.0:
                    raise ArithmeticError(
                        f"case {ci + 1}: non-finite/non-positive fallback "
                        f"proposal worst={w!r} — refusing to build a wall")
                T_fb = int(w * 1.05) + 1
                if not isinstance(T_fb, int) or T_fb <= 0:
                    raise ArithmeticError(
                        f"case {ci + 1}: bad fallback wall T_fb={T_fb!r}")
                fb_info[ci] = dict(worst=w, boxes=a["boxes"],
                                   T_fb=T_fb, n_ref=len(a["refused"]))
                for sg in charts(BUILT[ci].nang):
                    fb_tasks.append((ci, sg, budget, tmax, T_fb))
        if fb_tasks:
            print(f"[sweep pass 2 — FALLBACK ROUND (one only)] "
                  f"{sorted(c + 1 for c in fb_info)} at per-case T = "
                  f"{ {c + 1: v['T_fb'] for c, v in fb_info.items()} }")
            agg2 = _run_pass(pool, fb_tasks, "pass2")
            for ci in fb_info:
                agg[ci] = agg2[ci]
    wall = time.time() - t0
    # ----------------------------------------------------------- aggregate
    all_ok = all(not agg[ci]["refused"] for ci in range(len(BUILT)))
    lines = []
    lines.append("C7 (Erdos #1045) — full n=6 certified UB sweep results")
    # The date is a LITERAL, not a clock read, and is bumped by hand whenever
    # the sweep of record is regenerated (v6: 2026-08-12 -> 2026-08-14).  A
    # clock read would make the results file unreproducible byte-for-byte and
    # so unpinnable by hash, which is worse; a stale literal is a false
    # statement about when the certificate was produced, which is also bad.
    # Bumping it by hand at each re-freeze is the only option that is neither.
    lines.append(f"Generated by _sweep_n6.py on 2026-08-14; base T = {T_RAW} "
                 f"raw; {workers} workers; wall {wall:.1f}s; chain_cap "
                 f"engine (exact chain-pair caps) active")
    lines.append("Coverage: the 10 Theorem-10 cases of _cases_n6.txt; each "
                 "case set = {configs: case edges exactly 2, all pairs <= 2}"
                 " (superset of 'diameter graph = case'); union covers every"
                 " maximizer, so Delta_max(6) <= max of the case bounds.")
    lines.append("")
    lines.append(" #  case                       T(raw)  boxes      cpu-s  "
                 "status      certified bound (raw)")
    lines.append("-" * 92)
    gmax = None
    for ci, b in enumerate(BUILT):
        a = agg[ci]
        st = "CERTIFIED" if not a["refused"] else "REFUSED"
        if ci in fb_info and not a["refused"]:
            st = "CERT-FB"
        bd = a["bound"]
        if bd is not None and (gmax is None or bd > gmax):
            gmax = bd
        bstr = eng.q_dec(bd, S, 6) if bd is not None else "-"
        lines.append(f"{ci + 1:2d}  {b.name:24s}  {a['T']:6d}  "
                     f"{a['boxes']:9d}  {a['t']:8.1f}  {st:10s}  {bstr}")
        if ci in fb_info:
            v = fb_info[ci]
            lines.append(f"      FALLBACK: pass 1 at T={T_RAW} refused "
                         f"({v['n_ref']} charts, {v['boxes']} boxes, worst "
                         f"live ub ~= {v['worst']:.1f}); fallback wall "
                         f"T = {v['T_fb']} (~5% above the stall point)")
        for sg, note in a["refused"]:
            lines.append(f"      refused chart {sg}: {note}")
    lines.append("-" * 92)
    # AUDIT ROUND-1 FINDING F3 (fail-closed): these two gate flags MUST reach
    # the exit status.  They start False so that any path which does not reach
    # the gate computation below (no cases certified, gmax is None, an early
    # return) can only ever produce a REFUSAL, never a success.
    ok_margin = False
    ok_clean = False
    if all_ok and gmax is not None:
        ub_clean = eng.ceil_div(gmax * 10 ** 4, S)
        # exact global-slack gate: is the global UB < 1.1 x candidate?
        ok_margin = eng.iq3_sign(11 * eng.CAND_A * S - 10 * gmax,
                                 11 * eng.CAND_B * S) > 0
        ok_clean = eng.iq3_sign(
            11 * eng.CAND_A * 10 ** 4 - 10 * ub_clean,
            11 * eng.CAND_B * 10 ** 4) > 0
        lines.append("")
        lines.append("ALL 10 CASES CERTIFIED"
                     + (" (with per-case fallback walls flagged above)."
                        if fb_info else "."))
        N6 = 6 ** 6
        lines.append("(All decimals below are rendered by the exactly-"
                     "verified integer renderer eng.q3_dec/q_dec — NEVER by "
                     "float64, which catastrophically cancels on A + B*sqrt3;"
                     " see the D1 control and the PROBLEM.md defect entry.)")
        lines.append(f"Global UB: Delta_max(6) <= {ub_clean}/10^4 = "
                     f"{eng.q_dec(ub_clean, 10 ** 4, 4)} raw"
                     f" (leaf max {eng.q_dec(gmax, S, 10)}, outward-rounded)")
        lines.append(f"Certified LB (Part A of record): Delta_max(6) >= "
                     f"2^33 (2-sqrt3)^9 = {eng.CAND_A} {eng.CAND_B:+d}*sqrt3"
                     f" = {eng.q3_dec(eng.CAND_A, eng.CAND_B, 1, 14)} raw")
        lines.append(f"FINAL BRACKET (raw): [2^33 (2-sqrt3)^9, "
                     f"{ub_clean}/10^4] = "
                     f"[{eng.q3_dec(eng.CAND_A, eng.CAND_B, 1, 10)}, "
                     f"{eng.q_dec(ub_clean, 10 ** 4, 10)}]")
        # ratio UB/LB exactly: (ub/10^4) * (A - B sqrt3) / (A^2 - 3B^2)
        conj = eng.CAND_A * eng.CAND_A - 3 * eng.CAND_B * eng.CAND_B
        lines.append(f"  ratio UB/LB = "
                     f"{eng.q3_dec(ub_clean * eng.CAND_A, -ub_clean * eng.CAND_B, 10 ** 4 * conj, 10)}"
                     f"  (A^2-3B^2 = 2^66 = {conj})")
        lines.append(f"Normalized Delta_bar = Delta/6^6: "
                     f"[(2*sqrt3-2)^18/3^6 = "
                     f"{eng.q3_dec(eng.CAND_A, eng.CAND_B, N6, 12)}, "
                     f"{eng.q_dec(ub_clean, 10 ** 4 * N6, 12)}]")
        lines.append(f"Exact 10%-slack gate 10*UB < 11*LB (global): "
                     f"{'PASS' if (ok_margin and ok_clean) else 'FAIL'}"
                     f"  (integer iq3_sign test, independent of any decimal)")
        pomm = (1 << 20) * N6
        triv = 4 ** 15   # C(6,2)=15 pairs, each |z_i-z_j|^2 <= 4 under diam 2
        lines.append("Prior-art comparison (n=6) — TWO reference bounds, "
                     "elementary one first:")
        lines.append(f"  (a) diameter-implied bound (no external source "
                     f"needed; it is the same per-pair cap |z_i-z_j|^2 <= 4 "
                     f"that this engine already applies): "
                     f"Delta <= 4^C(6,2) = 4^15 = 2^30 = {triv} raw "
                     f"(Delta_bar <= 2^30/6^6 = {eng.q_dec(triv, N6, 4)}); "
                     f"this bracket's UB is "
                     f"{eng.q_dec(triv * 10 ** 4, ub_clean, 3)}x smaller.")
        lines.append(f"  (b) Pommerenke-form bound 2^(4(n-1)) n^n at n=6: "
                     f"2^20*6^6 = {pomm} raw (Delta_bar <= 2^20); "
                     f"this bracket's UB is "
                     f"{eng.q_dec(pomm * 10 ** 4, ub_clean, 3)}x smaller.")
        lines.append(f"  NOTE (do not report (b) alone): "
                     f"2^20*6^6 / 2^30 = {eng.q_dec(pomm, triv, 4)}, i.e. the "
                     f"asymptotic form (b) is WEAKER than the elementary bound "
                     f"(a) at this n. Comparing n(n-1) with 4(n-1)+n*log2(n), "
                     f"(a) is stronger for n <= 7 and (b) only from n = 8 on. "
                     f"The honest headline margin at n=6 is therefore (a).")
        lines.append(f"  [AUTHOR CHECK] The explicit constant 4(n-1) in (b) is "
                     f"NOT attested in _cddht_fulltext.txt, which states only "
                     f"Delta <= 2^O(n) n^n (line 86) — on the SAME squared "
                     f"Delta = prod_{{i<j}} |z_i-z_j|^2 defined at lines 32-35, "
                     f"so the squaring convention here is verified correct. "
                     f"Source the constant to Pommerenke 1961 (Michigan Math. "
                     f"J. 8(2):97-115) before it appears in a manuscript, or "
                     f"state the comparison against (a), which needs no "
                     f"external source.")
    else:
        lines.append("")
        lines.append("SWEEP NOT COMPLETE — refusals above; no global UB is "
                     "claimed.  (Further fallback is an owner decision.)")
    lines.append("")
    lines.append("CONTROL BATTERY (all PASSED before any number above was "
                 "read; a failure aborts the run and reports nothing):")
    for c in CONTROL_LOG:
        lines.append(f"  - {c}")
    out = "\n".join(lines) + "\n"
    # ------------------------------------------------- fail-closed exit status
    # AUDIT ROUND-1 FINDING F3.  The exit status is a function of EVERY gate,
    # not a subset.  Previously this returned `0 if all_ok else 2`, so a run in
    # which all ten cases certified at loosened fallback walls exited 0 even
    # though the exact 10%-slack gate printed FAIL.  A checker that announces
    # failure and reports success is exactly the defect class this project
    # exists to prevent.
    gate_ok = bool(ok_margin and ok_clean)
    certified = bool(all_ok and gate_ok)
    # ARTIFACT INTEGRITY (found while building the F3 regression test): this
    # function rewrites its results file on EVERY invocation, and it used to do
    # so BEFORE the verdict was decided.  A run at loosened limits therefore
    # silently replaced the certificate's results of record with its own
    # FAILING numbers — and the documented way to exercise the F3 fix is
    # exactly such a run.  A refused run now writes to a separate file and the
    # results of record are left untouched.
    dest = RESULTS_TXT if certified else RESULTS_REFUSED_TXT
    with open(dest, "w", encoding="utf-8") as fh:
        fh.write(out)
    print(out)
    print(f"[results written] {dest}")
    if not certified:
        why = []
        if not all_ok:
            why.append("at least one case REFUSED")
        if not gate_ok:
            why.append("exact 10%-slack gate FAILED "
                       f"(ok_margin={ok_margin}, ok_clean={ok_clean})")
        print(f"VERDICT: REFUSED — {'; '.join(why)}. "
              f"No certified bracket is claimed by this run.")
        return 2
    print("VERDICT: CERTIFIED — all cases certified AND the exact "
          "10%-slack gate passed.")
    return 0


if __name__ == "__main__":
    args = sys.argv[1:]
    if "--controls-only" in args:
        ok = run_sweep_controls()
        print("SWEEP CONTROLS:", "ALL OK" if ok else "FAILURE")
        sys.exit(0 if ok else 1)
    if "--float" in args:
        idx = [int(a) - 1 for a in args if a.isdigit()]
        float_probe(idx or None)
        sys.exit(0)
    workers = 6
    budget = 4000000   # F2: limits of the sweep of record; see run_sweep()
    tmax = 2700
    for a in args:
        if a.startswith("--workers="):
            workers = int(a.split("=")[1])
        if a.startswith("--budget="):
            budget = int(a.split("=")[1])
        if a.startswith("--tmax="):
            tmax = int(a.split("=")[1])
    sys.exit(run_sweep(workers=workers, budget=budget, tmax=tmax))
