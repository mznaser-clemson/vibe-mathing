#!/usr/bin/env python3.11
"""_ub_engine_v2.py — C7 (Erdos #1045) upgraded certified UB engine, phase 1 (T0).

Certifies (fail-closed) upper bounds on Delta over the spike's case set
  S = { 6-point configs, diameter <= 2, diameter graph CONTAINS the labeled
        G0 = triangle {1,2,3} + pendant diameters 4-2, 5-3, 6-1 },
triangle pinned at z1=(sqrt3,1), z2=(0,0), z3=(sqrt3,-1) (WLOG up to isometry
including reflection, as in _spike_n6.py), pendants z_k = A_k + 2 v_k with
v_k = sigma_k * ((1-t^2)/(1+t^2), 2t/(1+t^2)), t in [-1,1]; the 8 sign charts
(sigma in {+-1}^3) cover the full angle torus (right/left closed half-circles).

UPGRADES over _spike_n6.py Part B (the spike's identified scaling levers):
 (a) EXACT arc ranges for linear forms w.v over a chart arc: endpoint values
     plus the interior critical value +-|w|, whose presence is decided by
     exact integer sign tests (see arc_range).  Pendant-vertex pairs have
     d^2 = |w|^2 + 4 + 4 w.v (|w| = 2 here), so their per-box d^2 range and
     hence their caps/pruning are EXACT.
 (b) EXACT bilinear ranges for v_i.v_j (corner values + arc-intersection
     tests for the interior extrema +-1), used in the pendant-pendant LOWER
     bound (pruning); and the completed form of the same idea: an EXACT
     pendant-pendant CAP via critical-point enumeration (pp_cap): every
     non-corner local max of d^2 over a box has value >= 4 = the cap ceiling,
     so cap = 4 if any critical point lies in the box, else max corner value.
 (c) Scaled-integer dyadic arithmetic (scale 2^48) with directed rounding
     replaces Fraction in the entire hot path; sqrt(3) enters only through
     verified integer bounds S3 <= sqrt(3)*2^48 < S3+1.  No floats anywhere
     in the certified path (floats only order the heap / choose split dims).

SOUNDNESS NOTES (the certification arguments; audit here first):
 * arc_range: phi(t) = w.v(t) = sigma*(w_x(1-t^2)+2 w_y t)/(1+t^2) has
   phi'(t) = -2 sigma g(t)/(1+t^2)^2 with g(t) = w_y t^2 + 2 w_x t - w_y.
   If w_y != 0 the two roots of g multiply to -1, so at most one root lies in
   the open interval (-1,1) (both roots on the boundary iff w_x = 0); if
   w_y = 0, g = 2 w_x t has the single root 0; w = 0 makes phi identically 0.
   Roots are simple (discriminant 4|w|^2 > 0), so: sign(g(l))*sign(g(h)) > 0
   => no critical point in (l,h) => phi monotone => endpoint values are the
   exact range; product < 0 => exactly one interior critical point, a local
   max iff phi is increasing at l (sign -sigma*g(l) > 0), with value +|w|
   (a local max value -|w| would be the global circle minimum: impossible),
   else a local min with value -|w|; product = 0 => the critical point is an
   endpoint (already evaluated exactly), no interior root (the other root has
   |t| >= 1 and open-interval membership is impossible for boxes in [-1,1]).
 * pp_cap: F = |A_i + 2v_i - A_j - 2v_j|^2 on a closed 2-D box attains its
   max at a corner, on an open edge, or in the open interior.  On an edge
   (t_i fixed at an endpoint, p = A_i + 2v_i): dF/dt_j = 0 iff v_j is
   parallel to p - A_j (v' is never 0 and is orthogonal to v), giving values
   (r +- 2)^2 with r = |p - A_j|; only the LOCAL MAX candidate (r+2)^2 >= 4
   can be the edge max beyond its corners.  In the interior, grad F = 0 with
   F > 0 forces v_i and v_j parallel to z_i - z_j, i.e. v_i = +-w/|w| and
   v_j = +-w/|w| (w = A_i - A_j, |w| = 2 here); all four combinations give
   F in {4, 36} >= 4.  (F = 0 interior criticals only matter for minima.)
   Hence max F = max(corner values) if no critical direction lies in the
   closed arcs, else >= 4; the cap min(4, max F) needs only BOOLEAN
   containment tests, no square-root values.  Closed-arc (over-)inclusion of
   boundary criticals only weakens the cap (sound).
 * dir_in_arc_neg decides u = -rel/|rel| in chart arc (sigma, [l,h]) exactly:
   chart membership sigma*u_x >= 0 plus l <= t_u <= h for
   t_u = sigma*u_y/(1+sigma*u_x) = -sigma*rel_y/(r - sigma*rel_x); after the
   half-plane test the denominator is >= r > 0, so each comparison becomes
   sign((C_A + C_B sqrt3) - m*sqrt(R2)) with integer data, decided by sign
   cases and one squaring (sign_lin_sqrt).  Scale-invariant in rel.
 * Pruning uses the three-term LOWER bound d^2 >= |w|^2 + 8 + 4 lo(w.v_i)
   - 4 hi(w.v_j) - 8 hi(v_i.v_j) (enclosure sums enclose; under-estimates
   are sound for pruning).  Discard only if lo > 4 strictly.
 * All roundings are outward (ceil for upper data, floor for lower data);
   product accumulation rounds up: P <- ceil(P*cap / 2^48).

Tier T0: internal must-fail controls only; no Codex.  Never uses CDDHT26
Conjecture 4.  Coverage claim is EXACTLY S above — one labeled case.
"""
import heapq
import itertools
import sys
import time
from math import isqrt, sqrt

SH = 48
S = 1 << SH
S3 = isqrt(3 << (2 * SH))          # floor(sqrt(3) * 2^48)
if not (S3 * S3 <= 3 * S * S < (S3 + 1) * (S3 + 1)):
    raise SystemExit("FATAL [V1]: sqrt(3) integer bounds failed self-check")
S3F = sqrt(3.0)

FOUR_S = 4 * S


class RefusalError(Exception):
    """Fail-closed refusal (depth/budget/time) — never a certificate."""


# ---------------------------------------------------------------- exact signs
def iq3_sign(A, B):
    """Exact sign of A + B*sqrt(3), A, B ints."""
    if B == 0:
        return (A > 0) - (A < 0)
    if A == 0:
        return (B > 0) - (B < 0)
    sa = 1 if A > 0 else -1
    sb = 1 if B > 0 else -1
    if sa == sb:
        return sa
    d = A * A - 3 * B * B
    if d == 0:
        raise ArithmeticError("A^2 = 3B^2 with nonzero ints: impossible")
    return sa if d > 0 else -sa


def ceil_div(a, b):
    return -((-a) // b)


def q3s_ub(A, B, M):
    """Smallest-ish integer >= (A + B*sqrt3) * S / M;  M > 0."""
    num = A * S + (B * (S3 + 1) if B >= 0 else B * S3)
    return ceil_div(num, M)


def q3s_lb(A, B, M):
    num = A * S + (B * S3 if B >= 0 else B * (S3 + 1))
    return num // M


def sign_lin_sqrt(CA, CB, m, R2):
    """Exact sign of (CA + CB*sqrt3) - m*sqrt(R2A + R2B*sqrt3); R2 > 0."""
    if m == 0:
        return iq3_sign(CA, CB)
    sC = iq3_sign(CA, CB)
    if m > 0 and sC <= 0:
        return -1
    if m < 0 and sC >= 0:
        return 1
    R2A, R2B = R2
    DA = CA * CA + 3 * CB * CB - m * m * R2A
    DB = 2 * CA * CB - m * m * R2B
    sD = iq3_sign(DA, DB)
    return sD if sC > 0 else -sD


# ------------------------------------------------- exact decimal RENDERING
# DEFECT OF RECORD (found by the orchestrator's independent check, 2026-08-12):
# rendering a Q[sqrt3] value by float64 as A + B*sqrt3 is CATASTROPHIC
# CANCELLATION.  For the LB constant A = 603236746657792,
# B = -348278898032640 the operands are ~6e14 while the result is ~6.1e4, so
# ~10 significant digits are destroyed and the float64 result lands on the
# ULP grid of 0.0625: it printed 61159.25000000 instead of the true
# 61159.218753990300565...  The exact gates were never affected (they use
# iq3_sign on integers), but every REPORTED decimal was wrong.  Same bug
# class as the C2 round-1 cushion finding.  Fix: render only through the
# integer-bounded routines below, each of which VERIFIES its own output
# with iq3_sign before returning (fail-closed).
def _fmt_scaled(n, d):
    """Integer n (= value * 10^d) as a decimal string with d places."""
    neg = n < 0
    m = -n if neg else n
    s = str(m).rjust(d + 1, "0")
    out = (s[:-d] + "." + s[-d:]) if d > 0 else s
    return ("-" + out) if neg else out


def q3_dec_bounds(A, B, M, d, guard=24):
    """Exact integer bounds (lo_d, hi_d) with
    lo_d <= (A + B*sqrt3)/M * 10^d <= hi_d,  M > 0.
    Both are VERIFIED exactly by iq3_sign before return (fail-closed)."""
    if type(A) is not int or type(B) is not int or type(M) is not int:
        raise TypeError("q3_dec_bounds takes integer A, B, M")
    if M <= 0:
        raise ValueError("q3_dec_bounds needs M > 0")
    if type(d) is not int or d < 0:
        raise TypeError("d must be a non-negative int")
    p = d + guard
    Pw = 10 ** p
    R = isqrt(3 * Pw * Pw)             # floor(sqrt3 * 10^p)
    if not (R * R <= 3 * Pw * Pw < (R + 1) * (R + 1)):
        raise ArithmeticError("sqrt(3) decimal bracketing self-check failed")
    if B >= 0:
        numlo, numhi = A * Pw + B * R, A * Pw + B * (R + 1)
    else:
        numlo, numhi = A * Pw + B * (R + 1), A * Pw + B * R
    div = 10 ** guard
    lo_d = (numlo // M) // div                       # floor
    hi_d = ceil_div(ceil_div(numhi, M), div)         # ceil
    # self-verification: lo_d/10^d <= (A + B sqrt3)/M <= hi_d/10^d, exactly
    D = 10 ** d
    if iq3_sign(A * D - lo_d * M, B * D) < 0:
        raise ArithmeticError("q3_dec lower bound failed exact verification")
    if iq3_sign(hi_d * M - A * D, -B * D) < 0:
        raise ArithmeticError("q3_dec upper bound failed exact verification")
    return lo_d, hi_d


def q3_dec(A, B, M=1, d=12, guard=24):
    """Exactly-verified decimal rendering of (A + B*sqrt3)/M at d places.
    Returns a single string when the d-place enclosure collapses, else the
    two-sided enclosure '[lo, hi]' — never a silently rounded float."""
    lo_d, hi_d = q3_dec_bounds(A, B, M, d, guard)
    if lo_d == hi_d:
        return _fmt_scaled(lo_d, d)
    if hi_d == lo_d + 1:               # value between adjacent d-place ticks
        return f"{_fmt_scaled(lo_d, d)}..{_fmt_scaled(hi_d, d)}"
    return f"[{_fmt_scaled(lo_d, d)}, {_fmt_scaled(hi_d, d)}]"


def q_dec(N, D, d=12, guard=24):
    """Exactly-verified decimal rendering of the rational N/D (D > 0)."""
    return q3_dec(N, 0, D, d, guard)


# ---------------------------------------------------------- geometry (int Q3)
# Coordinates as int-Q3 pairs (a, b) = a + b*sqrt3.
Z1 = ((0, 1), (1, 0))
Z2 = ((0, 0), (0, 0))
Z3 = ((0, 1), (-1, 0))
ANCH = (Z2, Z3, Z1)               # anchors of pendants 4, 5, 6 (idx 0, 1, 2)


def _wsub(p, q):
    return ((p[0][0] - q[0][0], p[0][1] - q[0][1]),
            (p[1][0] - q[1][0], p[1][1] - q[1][1]))


# pendant-vertex pairs: (pendant idx, w = anchor - vertex)
PV = (
    (0, _wsub(Z2, Z1)),
    (0, _wsub(Z2, Z3)),
    (1, _wsub(Z3, Z1)),
    (1, _wsub(Z3, Z2)),
    (2, _wsub(Z1, Z2)),
    (2, _wsub(Z1, Z3)),
)
# pendant-pendant pairs: (i, j, w = A_i - A_j)
PP = (
    (0, 1, _wsub(Z2, Z3)),
    (0, 2, _wsub(Z2, Z1)),
    (1, 2, _wsub(Z3, Z1)),
)


def w2_pair(w):
    (ax, bx), (ay, by) = w
    return (ax * ax + 3 * bx * bx + ay * ay + 3 * by * by,
            2 * ax * bx + 2 * ay * by)


# [V2] every w used by the G0 formulas must satisfy |w|^2 = 4 exactly
for _k, _w in PV:
    if w2_pair(_w) != (4, 0):
        raise SystemExit("FATAL [V2]: PV |w|^2 != 4")
for _i, _j, _w in PP:
    if w2_pair(_w) != (4, 0):
        raise SystemExit("FATAL [V2]: PP |w|^2 != 4")
W_ABS_S = 2 * S                   # exact |w| * S for all pairs here

# candidate value 2^33 (2 - sqrt3)^9 as int-Q3, verified against PROBLEM.md
def _cand():
    a, b = 1, 0
    for _ in range(9):
        a, b = 2 * a - 3 * b, 2 * b - a
    return ((1 << 33) * a, (1 << 33) * b)


CAND_A, CAND_B = _cand()
if (CAND_A, CAND_B) != (603236746657792, -348278898032640):
    raise SystemExit("FATAL [V3]: candidate constant mismatch vs PROBLEM.md")


# --------------------------------------------------------------- type gating
def typegate_box(b):
    if (type(b) is not tuple or len(b) != 3 or type(b[0]) is not int
            or type(b[1]) is not int or type(b[2]) is not int):
        raise TypeError(f"box must be (int lo, int hi, int k): {b!r}")
    lo, hi, k = b
    if not (0 <= k <= 64):
        raise TypeError(f"box depth k out of range: {k}")
    if not (-(1 << k) <= lo < hi <= (1 << k)):
        raise TypeError(f"box endpoints invalid: {b!r}")


def typegate_sig(s):
    if type(s) is not int or s not in (-1, 1):
        raise TypeError(f"sigma must be +-1 int: {s!r}")


# ------------------------------------------------------------ exact arc range
def _phi_endpoint(w, sigma, p, k):
    """w.v at t = p/2^k as (A, B, M): value (A + B*sqrt3)/M, M > 0."""
    (ax, bx), (ay, by) = w
    P2 = 1 << (2 * k)
    cnum = P2 - p * p
    snum = 2 * p * (1 << k)
    M = P2 + p * p
    return (sigma * (ax * cnum + ay * snum),
            sigma * (bx * cnum + by * snum), M)


def _g_sign(w, p, k):
    """Exact sign of g(t) = w_y t^2 + 2 w_x t - w_y at t = p/2^k."""
    (ax, bx), (ay, by) = w
    P2 = 1 << (2 * k)
    tw = 2 * p * (1 << k)
    return iq3_sign(ay * p * p + ax * tw - ay * P2,
                    by * p * p + bx * tw - by * P2)


def arc_range(w, wabs_ub_s, sigma, box):
    """EXACT range (scaled ints, outward-rounded) of w.v over the chart arc."""
    lo_n, hi_n, k = box
    A1, B1, M1 = _phi_endpoint(w, sigma, lo_n, k)
    A2, B2, M2 = _phi_endpoint(w, sigma, hi_n, k)
    lo = min(q3s_lb(A1, B1, M1), q3s_lb(A2, B2, M2))
    hi = max(q3s_ub(A1, B1, M1), q3s_ub(A2, B2, M2))
    sl = _g_sign(w, lo_n, k)
    sh = _g_sign(w, hi_n, k)
    if sl * sh < 0:
        if -sigma * sl > 0:
            hi = wabs_ub_s       # interior local max, value +|w|
        else:
            lo = -wabs_ub_s      # interior local min, value -|w|
    if hi > wabs_ub_s:
        hi = wabs_ub_s           # a-priori |phi| <= |w| (sound clip)
    if lo < -wabs_ub_s:
        lo = -wabs_ub_s
    if lo > hi:
        raise ArithmeticError("empty arc range (impossible if sound)")
    return lo, hi


# ------------------------------------------------------- exact bilinear range
def _corner_num_den(si, pi, ki, sj, pj, kj):
    P2i, P2j = 1 << (2 * ki), 1 << (2 * kj)
    ci, s_i, Mi = P2i - pi * pi, 2 * pi * (1 << ki), P2i + pi * pi
    cj, s_j, Mj = P2j - pj * pj, 2 * pj * (1 << kj), P2j + pj * pj
    return si * sj * (ci * cj + s_i * s_j), Mi * Mj


def arcs_intersect(s1, b1, s2, b2):
    """Closed direction-arcs intersect?  Same chart: t-interval overlap
    (t -> angle is injective monotone within a chart).  Opposite charts meet
    only at the poles (0,+-1), i.e. t = +-1 boundary membership."""
    l1, h1, k1 = b1
    l2, h2, k2 = b2
    if s1 == s2:
        return (l1 << k2) <= (h2 << k1) and (l2 << k1) <= (h1 << k2)
    (lp, hp, kp), (lm, hm, km) = (b1, b2) if s1 == 1 else (b2, b1)
    return ((hp == 1 << kp and lm == -(1 << km)) or
            (lp == -(1 << kp) and hm == 1 << km))


def bilinear_range(si, bi, sj, bj):
    """EXACT range (scaled, outward) of v_i.v_j over the 2-D box: corner
    values, extended to +1 iff the arcs intersect and to -1 iff arc_i meets
    the antipodal arc of arc_j (= chart with flipped sigma, same t-box)."""
    li, hi_n, ki = bi
    lj, hj_n, kj = bj
    lo = hi = None
    for pi in (li, hi_n):
        for pj in (lj, hj_n):
            num, den = _corner_num_den(si, pi, ki, sj, pj, kj)
            cl = (num * S) // den
            ch = ceil_div(num * S, den)
            lo = cl if lo is None or cl < lo else lo
            hi = ch if hi is None or ch > hi else hi
    if arcs_intersect(si, bi, sj, bj):
        hi = S
    if arcs_intersect(si, bi, -sj, bj):
        lo = -S
    lo = max(lo, -S)               # a-priori |v_i.v_j| <= 1 (sound clip)
    hi = min(hi, S)
    if lo > hi:
        raise ArithmeticError("empty bilinear range (impossible if sound)")
    return lo, hi


# --------------------------------------------- exact pendant-pendant cap (b')
def dir_in_arc_neg(RAx, RBx, RAy, RBy, sigma, box):
    """Is u = -rel/|rel| in the closed chart arc (sigma, box)?  rel given by
    integer Q3 numerators (any common positive scale cancels).  rel = 0
    returns True (degenerate: fire, sound for the cap)."""
    if RAx == 0 and RBx == 0 and RAy == 0 and RBy == 0:
        return True
    if iq3_sign(-sigma * RAx, -sigma * RBx) < 0:
        return False               # u_x has the wrong half-plane sign
    R2 = w2_pair(((RAx, RBx), (RAy, RBy)))
    lo, hi, k = box
    K = 1 << k
    CA = sigma * (lo * RAx - K * RAy)
    CB = sigma * (lo * RBx - K * RBy)
    if sign_lin_sqrt(CA, CB, lo, R2) < 0:
        return False               # t_u < lo/2^k
    CA = sigma * (hi * RAx - K * RAy)
    CB = sigma * (hi * RBx - K * RBy)
    if sign_lin_sqrt(CA, CB, hi, R2) > 0:
        return False               # t_u > hi/2^k
    return True


def _endpoint_rel_dx(Dx, sigma, p, k):
    """Integer Q3 numerators of rel = Dx + 2 v(t) at t = p/2^k, where Dx is
    the anchor difference A_i - A_j as an int-Q3 2-vector (common positive
    denominator M dropped — scale-invariant downstream)."""
    P2 = 1 << (2 * k)
    cnum = P2 - p * p
    snum = 2 * p * (1 << k)
    M = P2 + p * p
    RAx = Dx[0][0] * M + 2 * sigma * cnum
    RBx = Dx[0][1] * M
    RAy = Dx[1][0] * M + 2 * sigma * snum
    RBy = Dx[1][1] * M
    return RAx, RBx, RAy, RBy


def _neg2(Dx):
    return ((-Dx[0][0], -Dx[0][1]), (-Dx[1][0], -Dx[1][1]))


def pp_cap(Ai, Aj, si, bi, sj, bj):
    """Anchor-form wrapper around pp_cap_dx (kept for the control battery)."""
    return pp_cap_dx(_wsub(Ai, Aj), si, bi, sj, bj)


def pp_cap_dx(Dx, si, bi, sj, bj):
    """EXACT cap = min(4, max over box of |Dx + 2 v_i - 2 v_j|^2), scaled by
    S, where Dx = A_i - A_j is the (fixed) anchor difference.
    CONTRACT: |Dx| = 2 exactly (asserted).  The interior-critical fire logic
    relies on it: all four (+-w/|w|, +-w/|w|) combos then have values in
    {4, 36} >= 4.  Shared-anchor pairs (Dx = 0) must NOT come here — their
    d^2 = 8 - 8 v_i.v_j is handled exactly by bilinear_range; general |Dx|
    would need the combo VALUES (|w|^2, (|w|+-4)^2) folded into the max
    instead of a plain 4-fire.  See the soundness note in the docstring."""
    li, hi_n, ki = bi
    lj, hj_n, kj = bj
    if w2_pair(Dx) != (4, 0):
        raise ArithmeticError("pp_cap contract violated: |Dx|^2 != 4")
    mx = 0
    for pi in (li, hi_n):
        P2i = 1 << (2 * ki)
        cni, sni, Mi = P2i - pi * pi, 2 * pi * (1 << ki), P2i + pi * pi
        for pj in (lj, hj_n):
            P2j = 1 << (2 * kj)
            cnj, snj, Mj = P2j - pj * pj, 2 * pj * (1 << kj), P2j + pj * pj
            # z_i - z_j = Dx + 2 v_i - 2 v_j over common denominator Mi*Mj
            AX = Dx[0][0] * Mi * Mj + 2 * si * cni * Mj - 2 * sj * cnj * Mi
            BX = Dx[0][1] * Mi * Mj
            AY = Dx[1][0] * Mi * Mj + 2 * si * sni * Mj - 2 * sj * snj * Mi
            BY = Dx[1][1] * Mi * Mj
            P = AX * AX + 3 * BX * BX + AY * AY + 3 * BY * BY
            Q = 2 * AX * BX + 2 * AY * BY
            ub = q3s_ub(P, Q, (Mi * Mj) ** 2)
            if ub > mx:
                mx = ub
    if mx >= FOUR_S:
        return FOUR_S
    # edge criticals: endpoint of one arc vs away-direction in the other
    for p in (li, hi_n):
        if dir_in_arc_neg(*_endpoint_rel_dx(Dx, si, p, ki), sj, bj):
            return FOUR_S
    for p in (lj, hj_n):
        if dir_in_arc_neg(*_endpoint_rel_dx(_neg2(Dx), sj, p, kj), si, bi):
            return FOUR_S
    # interior criticals: v_i = +-w/|w| and v_j = +-w/|w|, any combination
    wp = _neg2(Dx)                 # -rel = A_i - A_j  =>  u = +w/|w|
    wm = Dx
    in_i = (dir_in_arc_neg(wp[0][0], wp[0][1], wp[1][0], wp[1][1], si, bi) or
            dir_in_arc_neg(wm[0][0], wm[0][1], wm[1][0], wm[1][1], si, bi))
    if in_i:
        in_j = (dir_in_arc_neg(wp[0][0], wp[0][1], wp[1][0], wp[1][1], sj, bj)
                or dir_in_arc_neg(wm[0][0], wm[0][1], wm[1][0], wm[1][1],
                                  sj, bj))
        if in_j:
            return FOUR_S
    return mx


# ------------------------------------------- exact CHAIN cap (phase 2, general)
def _chain_ends(terms, boxes):
    """Per-term endpoint data ((cn, sn, M) at lo and hi): v(t) at t = p/2^k
    is sigma*(cn, sn)/M."""
    out = []
    for a, e in terms:
        lo_n, hi_n, k = boxes[a]
        P2 = 1 << (2 * k)
        out.append(tuple((P2 - p * p, 2 * p * (1 << k), P2 + p * p)
                         for p in (lo_n, hi_n)))
    return out


def chain_corners_ub(Dx, terms, sigmas, boxes, ends=None):
    """Outward-rounded scaled-int upper bound on the max of
    F = |Dx + sum_f 2 e_f u_f|^2 over the CORNERS of the box (exact values,
    outward rounding only)."""
    if ends is None:
        ends = _chain_ends(terms, boxes)
    m = len(terms)
    mx = None
    for corner in itertools.product((0, 1), repeat=m):
        RAx, RBx = Dx[0]
        RAy, RBy = Dx[1]
        prodM = 1
        for f in range(m):
            a, e = terms[f]
            cn, sn, M = ends[f][corner[f]]
            es = 2 * e * sigmas[a]
            RAx = RAx * M + es * cn * prodM
            RBx = RBx * M
            RAy = RAy * M + es * sn * prodM
            RBy = RBy * M
            prodM *= M
        P = RAx * RAx + 3 * RBx * RBx + RAy * RAy + 3 * RBy * RBy
        Q = 2 * (RAx * RBx + RAy * RBy)
        ub = q3s_ub(P, Q, prodM * prodM)
        if mx is None or ub > mx:
            mx = ub
    return mx


def chain_fire(Dx, terms, sigmas, boxes, ends=None):
    """TRUE if some face of the box may carry a local max of F (necessary-
    condition containment tests; over-inclusion is SOUND because every such
    max has value >= 4 = the diameter cap ceiling — see chain_cap)."""
    if ends is None:
        ends = _chain_ends(terms, boxes)
    m = len(terms)
    for state in itertools.product((0, 1, 2), repeat=m):
        free = tuple(f for f in range(m) if state[f] == 2)
        if not free:
            continue                   # corners handled by value in chain_cap
        RAx, RBx = Dx[0]
        RAy, RBy = Dx[1]
        prodM = 1
        for f in range(m):
            if state[f] == 2:
                continue
            a, e = terms[f]
            cn, sn, M = ends[f][state[f]]
            es = 2 * e * sigmas[a]
            RAx = RAx * M + es * cn * prodM
            RBx = RBx * M
            RAy = RAy * M + es * sn * prodM
            RBy = RBy * M
            prodM *= M
        if RAx == 0 and RBx == 0 and RAy == 0 and RBy == 0:
            # fixedvec = 0: a face critical needs a COMMON direction c-hat
            # with e_f u_f = c-hat for all free f (value 4k^2 >= 4).  Test
            # pairwise intersection of the e-adjusted arcs — a superset of
            # common-point existence, so firing on it is sound.
            ok = True
            for x in range(len(free)):
                axx, exx = terms[free[x]]
                for y in range(x + 1, len(free)):
                    ayy, eyy = terms[free[y]]
                    if not arcs_intersect(exx * sigmas[axx], boxes[axx],
                                          eyy * sigmas[ayy], boxes[ayy]):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return True
            continue
        # aligned criticals: u_f = sgn * e_f * fhat for ALL free f, where
        # fhat = fixedvec/|fixedvec|.  sgn = -1 needs 2k - r > 2 (else it is
        # a min/saddle); for k = 1 that requires r < 0, impossible, so the
        # sgn = -1 test is skipped there (keeps k = 1 caps tight, rigorous).
        sgns = (1,) if len(free) == 1 else (1, -1)
        for sgn in sgns:
            ok = True
            for f in free:
                a, e = terms[f]
                s = -sgn * e
                if not dir_in_arc_neg(s * RAx, s * RBx, s * RAy, s * RBy,
                                      sigmas[a], boxes[a]):
                    ok = False
                    break
            if ok:
                return True
    return False


def chain_cap(Dx, terms, sigmas, boxes):
    """EXACT cap = min(4, max over the box of F) scaled by S, where
    F = |Dx + sum_f 2 e_f u_f|^2, terms = ((angle, e), ...), e in {+1,-1},
    each angle at most once, u_f in chart (sigmas[angle], boxes[angle]),
    ARBITRARY int-Q3 anchor difference Dx (NO |Dx| contract — this is the
    phase-2 generalization of pp_cap to chain/caterpillar pairs; pp_cap_dx
    with its |Dx| = 2 contract remains the engine of record for PP2 pairs).

    SOUNDNESS.  The max of F over the closed box lies in the relative
    interior of exactly one face (corners = 0-dim faces, exactly evaluated).
    On a face with k >= 1 free coordinates the max is critical in each free
    t_f; F restricted to u_f's circle is |b|^2 + 4 + 4 e_f b.u_f with
    b = c - 2 e_f u_f, a single cosine wave, so a per-coordinate local max
    forces the away alignment e_f u_f = b/|b| (or b = 0, F locally constant
    in t_f, covered by the containment test's rel = 0 => True).  Hence all
    free u_f satisfy e_f u_f = c/|c|; writing fixedvec = Dx + (fixed terms),
    c = fixedvec + 2k c/|c| gives c parallel to fixedvec:
      c-hat = +fhat: F = (r + 2k)^2 >= 4k^2 >= 4   (r = |fixedvec|)
      c-hat = -fhat: needs 2k - r > 2 (so k >= 2), F = (2k - r)^2 > 4
      fixedvec = 0:  F = 4k^2 >= 4 (common-direction existence tested)
    Every candidate value is >= 4, so cap = 4 as soon as any face admits the
    alignment (boolean tests only), else the exact corner max.  Over-firing
    only ever weakens the cap toward the always-valid diameter cap 4."""
    m = len(terms)
    if m < 1:
        raise ArithmeticError("chain_cap needs at least one term")
    seen = set()
    for a, e in terms:
        typegate_sig(sigmas[a])
        typegate_box(boxes[a])
        if type(e) is not int or e not in (-1, 1) or a in seen:
            raise TypeError(f"bad chain term ({a}, {e})")
        seen.add(a)
    ends = _chain_ends(terms, boxes)
    mx = chain_corners_ub(Dx, terms, sigmas, boxes, ends)
    if mx >= FOUR_S:
        return FOUR_S
    if chain_fire(Dx, terms, sigmas, boxes, ends):
        return FOUR_S
    if mx < 0:
        raise ArithmeticError("negative chain corner max (impossible)")
    return mx


# ------------------------------------------------------------------ box eval
def eval_box(sigmas, boxes):
    """Exact certified upper bound (scaled by S) for Delta on the feasible
    part of the box, or None if the whole box is infeasible."""
    for s in sigmas:
        typegate_sig(s)
    for b in boxes:
        typegate_box(b)
    caps = []
    for k, w in PV:
        lo, hi = arc_range(w, W_ABS_S, sigmas[k], boxes[k])
        d2lo = 8 * S + 4 * lo      # EXACT range: d^2 = 8 + 4 w.v
        if d2lo > FOUR_S:
            return None
        cap = min(FOUR_S, 8 * S + 4 * hi)
        if cap < 0:
            raise ArithmeticError("negative PV cap (impossible if sound)")
        caps.append(cap)
    for i, j, w in PP:
        lo_i, hi_i = arc_range(w, W_ABS_S, sigmas[i], boxes[i])
        lo_j, hi_j = arc_range(w, W_ABS_S, sigmas[j], boxes[j])
        blo, bhi = bilinear_range(sigmas[i], boxes[i], sigmas[j], boxes[j])
        d2lo = 12 * S + 4 * lo_i - 4 * hi_j - 8 * bhi   # three-term lower bd
        if d2lo > FOUR_S:
            return None
        cap = pp_cap(ANCH[i], ANCH[j], sigmas[i], boxes[i],
                     sigmas[j], boxes[j])
        if cap < 0:
            raise ArithmeticError("negative PP cap (impossible if sound)")
        caps.append(cap)
    P = 4096 * S
    for cap in caps:
        P = ceil_div(P * cap, S)
    return P


# ------------------------------------------------------------------- B&B
def _norm_box(lo, hi, k):
    while k > 0 and (lo & 1) == 0 and (hi & 1) == 0:
        lo >>= 1
        hi >>= 1
        k -= 1
    return (lo, hi, k)


def branch_and_bound(T_raw_int, budget, label, max_seconds=10 ** 9,
                     quiet=False):
    """Certify sup_S Delta <= T (int, raw units) by worst-first subdivision.
    Returns (certified, boxes_evaluated, bound_scaled_or_None, note)."""
    if type(T_raw_int) is not int:
        raise TypeError("threshold must be int (raw units)")
    TS = T_raw_int << SH
    t0 = time.time()
    heap = []
    counter = 0
    n_eval = 0
    retired_max = None
    for s4 in (1, -1):
        for s5 in (1, -1):
            for s6 in (1, -1):
                sig = (s4, s5, s6)
                tb = ((-1, 1, 0),) * 3
                ub = eval_box(sig, tb)
                n_eval += 1
                if ub is not None:
                    counter += 1
                    heapq.heappush(heap, (-(ub / S), counter, sig, tb, ub))
    while heap:
        nf, _c, sig, tb, ub = heapq.heappop(heap)
        if ub <= TS:
            if retired_max is None or ub > retired_max:
                retired_max = ub
            continue
        if n_eval >= budget:
            return (False, n_eval, None,
                    f"REFUSED: budget exhausted at {n_eval} boxes; "
                    f"worst live ub ~= {ub / S:.2f}")
        if time.time() - t0 > max_seconds:
            return (False, n_eval, None,
                    f"REFUSED: wall-time cap after {n_eval} boxes")
        widths = [(h - l) / (1 << k) for (l, h, k) in tb]
        dim = max(range(3), key=lambda d: widths[d])
        lo, hi, k = tb[dim]
        if k + 1 > 64:
            return (False, n_eval, None,
                    f"REFUSED: depth limit in dim {dim}")
        m = lo + hi
        for child in (_norm_box(2 * lo, m, k + 1), _norm_box(m, 2 * hi, k + 1)):
            ntb = tuple(child if d == dim else tb[d] for d in range(3))
            cub = eval_box(sig, ntb)
            n_eval += 1
            if cub is not None:
                counter += 1
                heapq.heappush(heap, (-(cub / S), counter, sig, ntb, cub))
        if not quiet and n_eval % 25000 < 2:
            print(f"    [{label}] {n_eval} boxes, {time.time() - t0:.0f}s, "
                  f"worst live ub ~= {-nf:.1f}")
    bound = retired_max if retired_max is not None else TS
    return True, n_eval, bound, f"queue empty in {time.time() - t0:.1f}s"


# ------------------------------------------------------------------- controls
def _wfloat(w):
    return (w[0][0] + w[0][1] * S3F, w[1][0] + w[1][1] * S3F)


def _vfloat(sig, t):
    den = 1.0 + t * t
    return (sig * (1 - t * t) / den, sig * 2 * t / den)


SYN_W = (((1, 0), (0, 0)), ((0, 1), (1, 0)), ((-2, 1), (3, -1)),
         ((0, 0), (5, 0)), ((2, -1), (-1, 2)))


def wabs_ub_scaled(w):
    """Verified integer >= |w| * S for arbitrary int-Q3 w."""
    A2, B2 = w2_pair(w)
    U = A2 * S * S + (B2 * (S3 + 1) * S if B2 >= 0 else B2 * S3 * S)
    r = isqrt(max(U, 0)) + 1
    if iq3_sign(r * r - A2 * S * S, -B2 * S * S) < 0:
        raise ArithmeticError("wabs_ub verification failed")
    return r


def _rand_box(rng):
    k = rng.randrange(0, 8)
    span = 1 << k
    lo = rng.randrange(-span, span)
    hi = rng.randrange(lo + 1, span + 1)
    return (lo, hi, k)


def control_U1_fuzz(rng, tol=1e-7):
    """Containment fuzz: float samples must lie inside every exact range."""
    # arcs
    for _ in range(400):
        w = rng.choice(list(SYN_W) + [wv for _k, wv in PV])
        sig = rng.choice((1, -1))
        box = _rand_box(rng)
        wub = W_ABS_S if w2_pair(w) == (4, 0) else wabs_ub_scaled(w)
        lo, hi = arc_range(w, wub, sig, box)
        wf = _wfloat(w)
        l, h, k = box
        lf, hf = l / (1 << k), h / (1 << k)
        for idx in range(129):
            t = lf + (hf - lf) * idx / 128
            vx, vy = _vfloat(sig, t)
            phi = wf[0] * vx + wf[1] * vy
            if not (lo / S - tol <= phi <= hi / S + tol):
                return f"arc containment violated (w={w}, box={box}, t={t})"
    # bilinear
    for _ in range(150):
        si, sj = rng.choice((1, -1)), rng.choice((1, -1))
        bi, bj = _rand_box(rng), _rand_box(rng)
        lo, hi = bilinear_range(si, bi, sj, bj)
        li, hi_n, ki = bi
        lj, hj_n, kj = bj
        for a in range(33):
            ti = (li + (hi_n - li) * a / 32) / (1 << ki)
            vi = _vfloat(si, ti)
            for b in range(33):
                tj = (lj + (hj_n - lj) * b / 32) / (1 << kj)
                vj = _vfloat(sj, tj)
                dot = vi[0] * vj[0] + vi[1] * vj[1]
                if not (lo / S - tol <= dot <= hi / S + tol):
                    return f"bilinear containment violated ({bi},{bj})"
    # pendant-pendant caps (incl. synthetic distance-2 anchor pairs, per the
    # pp_cap |w| = 2 contract) + consistency gate vs the three-term cap
    syn_pairs = (
        (((0, 0), (0, 0)), ((2, 0), (0, 0))),    # w = (-2, 0)
        (((0, 0), (0, 0)), ((0, 1), (1, 0))),    # w = (-s3, -1)
        (((-1, 0), (1, 0)), ((1, 0), (1, 0))),   # w = (-2, 0), shifted
        (((1, 0), (0, 0)), ((1, 0), (2, 0))),    # w = (0, -2), shifted
        (((0, 0), (0, 0)), ((1, 0), (0, 1))),    # w = (-1, -s3)
    )
    for p in syn_pairs:                          # self-check the contract
        if w2_pair(_wsub(*p)) != (4, 0):
            return f"synthetic anchor pair violates |w|^2 = 4: {p}"
    for _ in range(150):
        if rng.random() < 0.5:
            i, j, w = rng.choice(PP)
            Ai, Aj = ANCH[i], ANCH[j]
        else:
            Ai, Aj = rng.choice(syn_pairs)
            if rng.random() < 0.5:
                Ai, Aj = Aj, Ai
            w = _wsub(Ai, Aj)
        si, sj = rng.choice((1, -1)), rng.choice((1, -1))
        bi, bj = _rand_box(rng), _rand_box(rng)
        cap = pp_cap(Ai, Aj, si, bi, sj, bj)
        # consistency: exact cap <= three-term enclosure cap (both bound max)
        wub = W_ABS_S if w2_pair(w) == (4, 0) else wabs_ub_scaled(w)
        _, hi_i = arc_range(w, wub, si, bi)
        lo_j, _ = arc_range(w, wub, sj, bj)
        blo, _ = bilinear_range(si, bi, sj, bj)
        A2, B2 = w2_pair(w)
        w2ub = q3s_ub(A2, B2, 1)
        three = min(FOUR_S, w2ub + 8 * S + 4 * hi_i - 4 * lo_j - 8 * blo)
        if cap > three + 4:
            return f"pp_cap exceeds three-term cap ({Ai},{Aj},{bi},{bj})"
        Aif = (Ai[0][0] + Ai[0][1] * S3F, Ai[1][0] + Ai[1][1] * S3F)
        Ajf = (Aj[0][0] + Aj[0][1] * S3F, Aj[1][0] + Aj[1][1] * S3F)
        li, hi_n, ki = bi
        lj, hj_n, kj = bj
        for a in range(41):
            ti = (li + (hi_n - li) * a / 40) / (1 << ki)
            vi = _vfloat(si, ti)
            for b in range(41):
                tj = (lj + (hj_n - lj) * b / 40) / (1 << kj)
                vj = _vfloat(sj, tj)
                dx = Aif[0] + 2 * vi[0] - Ajf[0] - 2 * vj[0]
                dy = Aif[1] + 2 * vi[1] - Ajf[1] - 2 * vj[1]
                if min(4.0, dx * dx + dy * dy) > cap / S + tol:
                    return f"pp_cap containment violated ({Ai},{Aj})"
    return None


def _broken_arc_range(w, wabs_ub_s, sigma, box):
    """Deliberately WRONG arc range (endpoint values only, interior critical
    case removed) — simulates exactly the missed-case bug class."""
    lo_n, hi_n, k = box
    A1, B1, M1 = _phi_endpoint(w, sigma, lo_n, k)
    A2, B2, M2 = _phi_endpoint(w, sigma, hi_n, k)
    return (min(q3s_lb(A1, B1, M1), q3s_lb(A2, B2, M2)),
            max(q3s_ub(A1, B1, M1), q3s_ub(A2, B2, M2)))


def control_U2_power(tol=1e-7):
    """The fuzz harness must DETECT a missed interior-critical case on each
    directed instance (otherwise the fuzz has no power and proves nothing)."""
    cases = [
        (((2, 0), (0, 0)), 1, (-1, 1, 0)),    # w=(2,0), max at t=0 interior
        (((0, 1), (1, 0)), 1, (-1, 1, 0)),    # w=(sqrt3,1), max at tan(15deg)
        (((-2, 0), (0, 0)), -1, (-1, 1, 0)),  # sigma=-1 mirror case
    ]
    for w, sig, box in cases:
        wub = wabs_ub_scaled(w)
        lo, hi = _broken_arc_range(w, wub, sig, box)
        wf = _wfloat(w)
        l, h, k = box
        detected = False
        for idx in range(129):
            t = (l + (h - l) * idx / 128) / (1 << k)
            vx, vy = _vfloat(sig, t)
            phi = wf[0] * vx + wf[1] * vy
            if not (lo / S - tol <= phi <= hi / S + tol):
                detected = True
                break
        if not detected:
            return f"fuzz failed to catch broken arc range for w={w}"
    return None


def control_U3_dir_unit():
    """dir_in_arc_neg unit vectors: constructed exact containments."""
    # u = sigma*(3/5, 4/5) at t* = 1/2:  rel = -5u scaled by 7 (scale cancels)
    checks = []
    for sig in (1, -1):
        rel = (-21 * sig, 0, -28 * sig, 0)  # -(7u) with u = sig*(3/5,4/5)*5
        checks += [
            (rel, sig, (0, 1, 0), True),     # t* = 1/2 in [0, 1]
            (rel, sig, (1, 2, 2), True),     # boundary: [1/4, 1/2] closed
            (rel, sig, (-1, 0, 1), False),   # [-1/2, 0] misses t* = 1/2
            (rel, sig, (5, 8, 3), False),    # [5/8, 1] misses t* = 1/2
            (rel, -sig, (0, 1, 0), False),   # wrong chart half-plane
        ]
    for rel, sig, box, want in checks:
        got = dir_in_arc_neg(rel[0], rel[1], rel[2], rel[3], sig, box)
        if got != want:
            return f"dir_in_arc_neg wrong on rel={rel}, sig={sig}, box={box}"
    # irrational direction cross-check vs float on far-from-boundary cases
    for sig in (1, -1):
        for rel in ((-1, -1, -2, 1), (3, -2, 1, 1), (0, 1, 0, -1)):
            rf = (rel[0] + rel[1] * S3F, rel[2] + rel[3] * S3F)
            r = (rf[0] ** 2 + rf[1] ** 2) ** 0.5
            u = (-rf[0] / r, -rf[1] / r)
            if sig * u[0] < 0:
                want = False
                box = (-1, 1, 0)
            else:
                tu = sig * u[1] / (1 + sig * u[0])
                box = (-1, 1, 0)
                want = -1.0 <= tu <= 1.0
            got = dir_in_arc_neg(rel[0], rel[1], rel[2], rel[3], sig, box)
            if got != want:
                return f"dir_in_arc_neg float cross-check failed rel={rel}"
    return None


def control_D1_render():
    """Exact-decimal renderer battery (guards the float64-cancellation defect
    of record).  (a) known values; (b) POWER: an off-by-one-ULP tampered
    bound must be REJECTED by the internal exact verification, and the
    float64 rendering of the LB must be provably WRONG (the defect is real
    and would be caught today); (c) type/domain gates."""
    # (a) known values.  Irrationals render as a two-sided enclosure (the
    # renderer never invents a last digit); rationals collapse exactly.
    if q3_dec_bounds(0, 1, 1, 10) != (17320508075, 17320508076):
        return f"sqrt3 bounds wrong: {q3_dec_bounds(0, 1, 1, 10)}"
    if q3_dec(0, 1, 1, 10) != "1.7320508075..1.7320508076":
        return f"sqrt3 rendering wrong: {q3_dec(0, 1, 1, 10)}"
    if q_dec(672749947, 10 ** 4, 4) != "67274.9947":
        return f"rational rendering wrong: {q_dec(672749947, 10 ** 4, 4)}"
    if q3_dec(4, 0, 2, 3) != "2.000":
        return f"integer-valued rendering wrong: {q3_dec(4, 0, 2, 3)}"
    # (b1) power: tampering the verified bounds must be detected exactly
    lo_d, hi_d = q3_dec_bounds(CAND_A, CAND_B, 1, 8)
    D = 10 ** 8
    if iq3_sign(CAND_A * D - (lo_d + 1), CAND_B * D) >= 0:
        return "renderer lower bound is not tight (tamper undetectable)"
    if iq3_sign((hi_d - 1) - CAND_A * D, -CAND_B * D) >= 0:
        return "renderer upper bound is not tight (tamper undetectable)"
    # (b2) the defect itself: float64 A + B*sqrt3 must DISAGREE with the
    # exact value — if this ever passes, the regression guard is vacuous
    fl = CAND_A + CAND_B * S3F
    fl_scaled = int(fl * 100)          # 2 decimals
    if lo_d // 10 ** 6 <= fl_scaled <= hi_d // 10 ** 6:
        return ("float64 LB rendering agrees to 2 dp — the cancellation "
                "regression control has become vacuous, re-derive it")
    # (c) gates
    for bad in ((1, 0, 0, 4), (1, 0, -3, 4)):
        try:
            q3_dec(*bad)
            return f"non-positive denominator NOT rejected: {bad}"
        except ValueError:
            pass
    try:
        q3_dec(1.0, 0, 1, 4)
        return "float A NOT rejected by the renderer"
    except TypeError:
        pass
    try:
        q3_dec(1, 0, 1, -2)
        return "negative decimal count NOT rejected"
    except TypeError:
        pass
    return None


def control_T1_typegate():
    try:
        eval_box((1, -1, -1), ((0.5, 1, 1), (-1, 1, 0), (-1, 1, 0)))
        return "float box endpoint NOT rejected"
    except TypeError:
        pass
    try:
        eval_box((1.0, -1, -1), ((-1, 1, 0),) * 3)
        return "float sigma NOT rejected"
    except TypeError:
        pass
    return None


def control_PB1():
    """Enclosure soundness at the candidate: box around (0, 120, -120) deg
    must be feasible and its bound must be >= the exact candidate value."""
    sig = (1, -1, -1)
    boxes = ((-1, 1, 7), (-74, -73, 7), (73, 74, 7))
    P = eval_box(sig, boxes)
    if P is None:
        return "candidate box declared infeasible", None
    if iq3_sign(P - CAND_A * S, -CAND_B * S) < 0:
        return "candidate box bound BELOW exact candidate value", None
    return None, P


def control_PB2():
    """Must-refuse: threshold below the certified LB can never certify."""
    T_BAD = 61000
    if iq3_sign(CAND_A - T_BAD, CAND_B) <= 0:
        return "bad threshold not actually below candidate"
    cert, nb, _b, note = branch_and_bound(T_BAD, 4000, "PB2", quiet=True)
    if cert:
        return "UNSOUND: certified a threshold below the candidate LB"
    return None


def run_controls(verbose=True):
    import random
    rng = random.Random(20260812)
    t0 = time.time()
    steps = (
        ("U1 enclosure-containment fuzz (arc/bilinear/pp_cap + consistency)",
         lambda: control_U1_fuzz(rng)),
        ("U2 fuzz-power (broken arc range must be caught)", control_U2_power),
        ("U3 dir_in_arc_neg unit vectors + float cross-check",
         control_U3_dir_unit),
        ("D1 exact decimal renderer (+ float64-cancellation regression)",
         control_D1_render),
        ("T1 type gates reject floats", control_T1_typegate),
    )
    for name, fn in steps:
        err = fn()
        if err:
            print(f"[{name}] CONTROL FAILURE: {err}")
            return False
        if verbose:
            print(f"[{name}]: OK")
    err, P = control_PB1()
    if err:
        print(f"[PB1 candidate-box soundness] CONTROL FAILURE: {err}")
        return False
    if verbose:
        print(f"[PB1 candidate-box soundness]: OK (ub = {q_dec(P, S, 1)} >= "
              f"cand = {q3_dec(CAND_A, CAND_B, 1, 8)})")
    err = control_PB2()
    if err:
        print(f"[PB2 must-refuse] CONTROL FAILURE: {err}")
        return False
    if verbose:
        print(f"[PB2 must-refuse (T=61000 < LB)]: OK (refused)")
        print(f"[controls wall time] {time.time() - t0:.1f}s")
    return True


# ------------------------------------------------------------------ benchmark
def benchmark(threshold=67275, budget=500000, max_seconds=570):
    print("=" * 72)
    print("BENCHMARK — v2 exact engine, case G0, threshold "
          f"T = {threshold} raw")
    print("=" * 72)
    # B0: threshold must be within 10% of the candidate (exact check)
    if iq3_sign(11 * CAND_A - 10 * threshold, 11 * CAND_B) <= 0:
        print("[B0] threshold NOT strictly below 1.1 * candidate — abort")
        return 2
    print("[B0] T verified exactly < 1.1 * candidate: PASS")
    if not run_controls():
        print("VERDICT: CONTROL FAILURE — no benchmark number is reported.")
        return 1
    t0 = time.time()
    cert, nb, bound, note = branch_and_bound(threshold, budget, "B1",
                                             max_seconds=max_seconds)
    el = time.time() - t0
    if not cert:
        print(f"[B1] NOT certified: {note} ({el:.1f}s)")
        return 2
    clean_num = ceil_div(bound * 10 ** 4, S)
    print(f"[B1] CERTIFIED: sup over S of Delta <= {q_dec(bound, S, 10)} "
          f"(scaled-int leaf max, outward-rounded)")
    print(f"     clean rational bound: Delta <= {clean_num}/10^4 = "
          f"{q_dec(clean_num, 10 ** 4, 4)} raw")
    print(f"     normalized: Delta_bar over S <= "
          f"{q_dec(clean_num, 10 ** 4 * 6 ** 6, 8)}")
    print(f"     boxes evaluated: {nb}; wall {el:.1f}s; {note}")
    conj = CAND_A * CAND_A - 3 * CAND_B * CAND_B
    print(f"     gap vs candidate LB: x"
          f"{q3_dec(bound * CAND_A, -bound * CAND_B, S * conj, 6)}")
    print(f"     SPIKE COMPARISON: v1 = 483930 boxes / 1043 s  ->  "
          f"v2 = {nb} boxes / {el:.1f} s")
    print(f"     box reduction x{483930 / nb:.2f}, wall-time speedup "
          f"x{1043 / el:.1f}")
    return 0


if __name__ == "__main__":
    args = sys.argv[1:]
    if "--controls-only" in args:
        ok = run_controls()
        print("CONTROLS:", "ALL OK" if ok else "FAILURE")
        sys.exit(0 if ok else 1)
    thr = 67275
    bud = 500000
    for a in args:
        if a.startswith("--threshold="):
            thr = int(a.split("=")[1])
        if a.startswith("--budget="):
            bud = int(a.split("=")[1])
    sys.exit(benchmark(thr, bud))
