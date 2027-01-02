#!/usr/bin/env python3
"""C2 ENGINE — fail-closed exact-rational certifier for the Smyth-form floor

Certifies, with EXACT rational arithmetic only (floats propose / pre-reject,
never certify):

    x  >=  c + sum_j lam_j * log|Q_j(x)|     for all x in (0, oo),

for a finite list of nonzero integer polynomials Q_j in Z[x] with rational
multipliers lam_j >= 0 and rational c.  (At real positive roots of any Q_j
with lam_j > 0 the RHS is -oo, so the inequality holds there vacuously; the
certificate covers root neighborhoods explicitly via excision zones.)

A certified inequality gives c <= lambda_SSS via the limiting-measure route
(OSS Corollary 1.2; see PROBLEM.md).  Per-alpha claim caveat (pinned, Smyth
1984 / Smith p.2 / Flammang p.3): tr(alpha) >= c for every totally positive
algebraic integer alpha that is NOT a root of any Q_j used, where tr(alpha)
:= (sum of the conjugates)/deg(alpha) is the degree-normalized (absolute)
trace of the formulation of record; the exceptional set is exactly the roots
of the witness polynomials.

Classical facts used (the only analytic inputs; all from the PASSED spike):
  (L1) log t <= t - 1 for all t > 0
  (L2) log is increasing on (0, oo)
  (L3) log y = 2*atanh((y-1)/(y+1)); atanh(z) = sum_{i>=0} z^(2i+1)/(2i+1)
       for |z| < 1, with tail 0 <= R_N <= z^(2N+1) / ((2N+1)(1-z^2)) for z>=0
  (L4) log 2 = 2*atanh(1/3)
  (L5) |Q(x)| <= (sum_i |c_i|) * B^deg(Q) for 0 < x <= B, B >= 1
       [each |c_i| x^i <= |c_i| B^i <= |c_i| B^deg since B >= 1]

Safe directions: f(x) := x - c - sum lam_j log|Q_j(x)|.  Every log term
enters f NEGATIVELY, so the certifier only ever needs UPPER bounds on
log|Q_j| — every enclosure rounds outward in the direction that WEAKENS the
claim.  Floats appear only in (a) the pre-scan REJECTION heuristic and
(b) the transcription tripwire; both can only refuse, never accept.

Exact number representations:
  * dyadic rationals n/2^k (all cell/zone endpoints);
  * fixed-point integers v ~ v/2^SCALE with outward rounding (interval
    Horner) — every rounding step only WIDENS the enclosure, so the final
    [LO, HI]/2^SCALE provably contains the true range of Q on the cell;
  * polynomial ranges over a cell are evaluated in CENTERED (Taylor-block)
    form: the cell midpoint is snapped to the dyadic grid m = m_int/2^KB
    and Q is Taylor-shifted to m by an EXACT integer synthetic-division
    shift (denominators 2^(KB*deg) <= 2^156 < 2^SCALE, so the shifted
    coefficients are exact fixed-point integers); the range is then an
    outward-rounded interval Horner in t = x - m with |t| small, which
    kills the dependency-problem width amplification (~x^deg) that naive
    Horner in x suffers at x > 1.  Soundness never depends on tightness:
    both the shift (exact) and the t-Horner (outward) only ever widen;
  * log upper bounds as integers u ~ u/2^GRID via exact mantissa/exponent
    decomposition: for M = m * 2^e with m in [1,2), log M = e*log2 + log m;
    e*log2 is bounded above by e*L2HI (e>=0) or e*L2LO (e<0) on the grid,
    and log m by an exact atanh-series enclosure of a CEIL-rounded mantissa
    (rounding the mantissa UP can only increase the bound: log monotone, L2).

Verification cover of (0, oo):
  (0, eps], eps = 2^-a  : x >= 0 dropped; -lam_x log x >= lam_x*a*L2LO (L2);
                          for j != x: log|Q_j| <= Uhi(log M_j), M_j = certified
                          sup of |Q_j| over [0, eps] (interval Horner).
                          Requires poly x present with lam_x > 0 (gate).
  excision zones        : one certified interval around EVERY real positive
                          root of every Q_j (coverage proven: exact Sturm
                          count == number of witnessed sign-change isolation
                          intervals, pairwise disjoint per poly => each
                          contains exactly one root and none is missed; every
                          isolation interval must lie inside a zone).  On a
                          zone [zl, zr]: f >= zl - c - sum_j lam_j*Uhi(log M_j)
                          with M_j = certified sup of |Q_j| over the zone
                          (valid ACROSS sign changes: |Q| <= max(|LO|,|HI|)).
  middle cells          : [eps, X0] minus zones, adaptive bisection; per cell
                          [a, b]: f >= a - c - sum_j lam_j*Uhi(log M_j).
                          HARD SIGN GATE per cell per poly: sign(Q_j(a)) *
                          sign(Q_j(b)) > 0 exactly (a missed root fails
                          LOUDLY instead of being absorbed by the sup bound).
  [X0, oo), X0 = 2^m>=1 : |Q_j(x)| <= S_j x^(d_j) for x >= 1 (L5 with B=x);
                          log x <= x/X0 + Uhi(log X0) - 1 (L1, spike lemma);
                          f >= x(1 - D/X0) - c - sum lam_j Uhi(log S_j)
                              - D(Uhi(log X0) - 1),  D = sum lam_j d_j;
                          increasing in x when X0 > D (gate), so it suffices
                          that X0 - c - sum lam_j Uhi(log S_j) - D*Uhi(log X0)
                          >= 0.

Controls (all must pass before the witness is even attempted):
  CTRL-A  fixed-point interval Horner cross-check vs an independent exact
          Fraction interval Horner (containment, deterministic cases);
  CTRL-B  spike regression: A = {x, x-1} with the spike's exact rational
          data re-certified end-to-end by THIS general engine
          (c = 2060705161/1398390000 = 1.4736269288...);
  CTRL-C  must-fail battery: negative lam, float datum, Q not in Z[x],
          c above the float minimum (pre-scan reject AND exact-path budget
          exhaustion), cell straddling a root (sign gate), missing isolation
          interval (count gate), missing zone (containment gate).
Post-load tripwire: float reproduction of the witness data must sit within
5e-4 of the recorded 1.7927934 grid minimum (refuse-on-mismatch only).

Witness: _floor_witness.txt (same folder).  Strict integer/fraction tokens;
any float-looking token is a GateError; every line must carry EXACTLY its
prescribed tokens (trailing tokens are a GateError), and every malformed
line raises GateError (fail-closed).  CONTRACT SCOPE (pinned, of record):
the fail-closed guarantee is over the ON-DISK WITNESS INTERFACE.  For ANY
byte content of the witness file, the pipeline (load_witness ->
ctx_from_data -> certify_case; CLI and module-import path alike) either
completes verification or refuses via a SANCTIONED exception, never any
other type: GateError (malformed or inadmissible input, including the
catch-all conversion of any unexpected error — zero denominators,
over-limit digit strings, non-ASCII bytes, I/O errors, and anything not
enumerated) or CertificationError (well-formed data that fails
certification).  The CLI additionally runs the in-run control battery,
which refuses via SystemExit ("CONTROL FAILURE ...") when a cross-check
breaks on the loaded data; process-control exceptions (KeyboardInterrupt,
SystemExit) always pass through untouched.  Every such path REFUSES loudly
(a raised exception on the module path; exit != 0 with no PASS line on the
CLI) — no witness file can produce a false ACCEPT.  The module-level API
is hardened with the same catch-all net (its GateError message
construction is itself exception-safe: an unprintable original exception
falls back to a static message), but against ADVERSARIAL IN-PROCESS PYTHON
OBJECTS handed directly to the API the hardening is best-effort by design:
such objects are OUTSIDE the certificate's trust boundary, which is the
witness FILE pinned by SHA-256 — an object that defeats the hardening can
only cause an abort of the caller, never an acceptance of the pinned
claim.  Format:

    c <p/q>
    eps_exp <a>            # eps = 2^-a
    x0_exp <m>             # X0 = 2^m
    npolys <n>
    poly <j> lam <p/q> coeffs <c_d ... c_0>      # high -> low, Z[x]
    isol <j> <r> <n_lo> <k_lo> <n_hi> <k_hi> ...  # r isolation intervals,
                                                  # dyadic n/2^k endpoints
    nzones <z>
    zone <n_lo> <k_lo> <n_hi> <k_hi>
    end

Run:  python _certify_floor.py            (controls + witness; exit 0 +
                                           "ALL GATES PASS (fail-closed)")
      python _certify_floor.py --controls-only

Tier T0: no Codex during build (..\\AUDIT_POLICY.md).  This checker is
read-only logic: it writes no files.
"""

from fractions import Fraction
import math
import os
import re
import sys
import time

F = Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
WITNESS_PATH = os.path.join(HERE, "_floor_witness.txt")

SCALE = 192     # fixed-point scale for interval Horner (soundness does not
                # depend on its size — outward rounding only affects tightness)
GRID = 64       # log upper bounds live on the 2^-GRID integer grid
KMAX = 120      # max fractional bits of any dyadic endpoint (< SCALE)
KB = 6          # Taylor-block grid: shift centers m = m_int/2^KB
ATANH_N = 10    # series terms for encl_log (tail lemma L3 covers the rest)


class GateError(Exception):
    pass


class CertificationError(Exception):
    pass


# ---------------------------------------------------------------------------
# Exact log enclosures (L3, L4) — machinery from the PASSED spike
# ---------------------------------------------------------------------------

_LOG2 = None
_ENCL_CACHE = {}
_OUT_D = 1 << 80


def _round_out(lo, hi):
    lo2 = F(math.floor(lo * _OUT_D), _OUT_D)
    hi2 = F(-math.floor(-hi * _OUT_D), _OUT_D)
    assert lo2 <= lo <= hi <= hi2
    return lo2, hi2


def _atanh_encl(z, N):
    """Exact rational enclosure of atanh(z), |z| < 1, via (L3)."""
    neg = z < 0
    az = -z if neg else z
    if az >= 1:
        raise ValueError("atanh arg out of range")
    S = F(0)
    p = az
    z2 = az * az
    for i in range(N):
        S += p / (2 * i + 1)
        p *= z2
    T = p / ((2 * N + 1) * (1 - z2))   # tail bound, (L3)
    if neg:
        return -(S + T), -S
    return S, S + T


def _log2_encl():
    global _LOG2
    if _LOG2 is None:
        lo, hi = _atanh_encl(F(1, 3), 30)   # (L4)
        _LOG2 = _round_out(2 * lo, 2 * hi)
    return _LOG2


def encl_log(q):
    """Exact rational (lo, hi) with lo <= log q <= hi, rational q > 0."""
    q = F(q)
    if q <= 0:
        raise ValueError("log argument must be > 0")
    got = _ENCL_CACHE.get(q)
    if got is not None:
        return got
    l2lo, l2hi = _log2_encl()
    k = 0
    y = q
    while y >= F(3, 2):
        y /= 2
        k += 1
    while y < F(3, 4):
        y *= 2
        k -= 1
    # y in [3/4, 3/2)  =>  z = (y-1)/(y+1) in (-1/7, 1/5]
    alo, ahi = _atanh_encl((y - 1) / (y + 1), ATANH_N)
    alo, ahi = 2 * alo, 2 * ahi
    if k >= 0:
        lo, hi = k * l2lo + alo, k * l2hi + ahi
    else:
        lo, hi = k * l2hi + alo, k * l2lo + ahi
    out = _round_out(lo, hi)
    _ENCL_CACHE[q] = out
    return out


def log_upper(q):
    return encl_log(q)[1]


def _grid_up(fr):
    """Smallest integer u with fr <= u/2^GRID (exact ceil on the grid)."""
    return -((-fr.numerator << GRID) // fr.denominator)


def _grid_dn(fr):
    return (fr.numerator << GRID) // fr.denominator


_L2G = None


def _log2_grid():
    """(lo, hi) ints: lo/2^GRID <= log2 <= hi/2^GRID."""
    global _L2G
    if _L2G is None:
        lo, hi = _log2_encl()
        _L2G = (_grid_dn(lo), _grid_up(hi))
    return _L2G


_MANT_CACHE = {}


def _mant_log_up(mint, bits):
    """Integer u: log(mint/2^bits) <= u/2^GRID, for mint in [2^bits, 2^(bits+1)]."""
    key = (mint, bits)
    got = _MANT_CACHE.get(key)
    if got is None:
        got = _grid_up(log_upper(F(mint, 1 << bits)))
        _MANT_CACHE[key] = got
    return got


def log_up_scaled(n, bits):
    """Integer u with log(n / 2^SCALE) <= u/2^GRID, for integer n > 0.

    Decompose n/2^SCALE = m * 2^e with m = n/2^(bl-1) in [1, 2),
    e = bl - 1 - SCALE, bl = bitlength(n).  Then
        log(n/2^SCALE) = e*log2 + log m <= e_up + log(mint/2^bits)
    where mint = ceil(m * 2^bits)  (mantissa rounded UP: log monotone, L2)
    and e_up = e*L2HI (e >= 0) or e*L2LO (e < 0)  (safe since
    L2LO/2^GRID <= log2 <= L2HI/2^GRID and the sign of e).
    """
    if n <= 0:
        raise CertificationError("log_up_scaled needs positive argument")
    bl = n.bit_length()
    e = bl - 1 - SCALE
    shift = bl - 1 - bits
    if shift > 0:
        mint = -((-n) >> shift)          # ceil(n / 2^shift)
    else:
        mint = n << (-shift)
    l2lo, l2hi = _log2_grid()
    eterm = e * l2hi if e >= 0 else e * l2lo
    return eterm + _mant_log_up(mint, bits)


# ---------------------------------------------------------------------------
# Exact polynomial machinery (dyadic fixed point, outward rounding)
# ---------------------------------------------------------------------------

def sign_at(coeffs, n, k):
    """Exact sign of Q(n/2^k), coeffs high->low ints, n,k ints, k >= 0.

    Horner with the denominator cleared: acc_i = acc_{i-1}*n + c_i*2^(k*i);
    the final acc equals Q(n/2^k) * 2^(k*deg) whose sign is the sign of Q.
    """
    acc = coeffs[0]
    pw = 1
    for c in coeffs[1:]:
        pw <<= k
        acc = acc * n + c * pw
    return (acc > 0) - (acc < 0)


def ipoly_range(coeffs, A, B):
    """Sound enclosure of Q over [A/2^SCALE, B/2^SCALE], coeffs high->low.

    Interval Horner in fixed point: every product is divided by 2^SCALE with
    floor (lower end) / ceil (upper end), i.e. OUTWARD rounding — the result
    [LO/2^SCALE, HI/2^SCALE] therefore CONTAINS the true range of Q on the
    interval regardless of precision.  (CTRL-A cross-checks containment
    against an independent exact-Fraction interval Horner.)
    """
    LO = HI = coeffs[0] << SCALE
    for c in coeffs[1:]:
        p1 = LO * A
        p2 = LO * B
        p3 = HI * A
        p4 = HI * B
        pmin = min(p1, p2, p3, p4)
        pmax = max(p1, p2, p3, p4)
        cS = c << SCALE
        LO = (pmin >> SCALE) + cS            # floor
        HI = -((-pmax) >> SCALE) + cS        # ceil
    return LO, HI


def _irange_scaled(B, tA, tB):
    """Interval Horner with PRE-SCALED integer coefficients B (each ~ b/2^SCALE)
    over the t-interval [tA/2^SCALE, tB/2^SCALE]; outward rounding as in
    ipoly_range, hence a sound enclosure."""
    LO = HI = B[0]
    for c in B[1:]:
        p1 = LO * tA
        p2 = LO * tB
        p3 = HI * tA
        p4 = HI * tB
        pmin = min(p1, p2, p3, p4)
        pmax = max(p1, p2, p3, p4)
        LO = (pmin >> SCALE) + c
        HI = -((-pmax) >> SCALE) + c
    return LO, HI


def taylor_shift_scaled(coeffs, m_int):
    """EXACT fixed-point coefficients of Q(m + t) in t, m = m_int/2^KB >= 0.

    Let d = deg Q.  C(u) := Q(u/2^KB) * 2^(KB*d) has integer coefficients
    A[s] = coeffs[s] << (KB*s) (high->low, s indexes u^(d-s)).  The classic
    repeated-synthetic-division shift turns A into the coefficients of
    C(u + p), p = m_int (verified by CTRL-A against exact point values).
    Then Q(m + t) = C(t*2^KB + p) / 2^(KB*d) has t^(d-s) coefficient
    A[s] / 2^(KB*s), which is EXACT in fixed point provided KB*d <= SCALE
    (gated): B[s] = A[s] << (SCALE - KB*s).  No rounding anywhere."""
    d = len(coeffs) - 1
    if KB * d > SCALE:
        raise CertificationError("poly degree %d too large for KB*deg <= "
                                 "SCALE" % d)
    A = [coeffs[s] << (KB * s) for s in range(d + 1)]
    p = m_int
    if p:
        for i in range(d):
            for s in range(1, d + 1 - i):
                A[s] += p * A[s - 1]
    return [A[s] << (SCALE - KB * s) for s in range(d + 1)]


def range_block(coeffs, cache, key, na, ka, nb, kb):
    """Sound enclosure of Q over [na/2^ka, nb/2^kb] via the Taylor-block
    centered form: shift point m = m_int/2^KB snapped below the cell
    midpoint (any m is SOUND; nearness only buys tightness)."""
    mid2 = _dy_frac(na, ka) + _dy_frac(nb, kb)          # = 2 * midpoint
    m_int = (mid2.numerator << (KB - 1)) // mid2.denominator
    if m_int < 0:
        m_int = 0
    ck = (key, m_int)
    B = cache.get(ck)
    if B is None:
        B = taylor_shift_scaled(coeffs, m_int)
        cache[ck] = B
    tA = (na << (SCALE - ka)) - (m_int << (SCALE - KB))
    tB = (nb << (SCALE - kb)) - (m_int << (SCALE - KB))
    return _irange_scaled(B, tA, tB)


# ---------------------------------------------------------------------------
# Exact root counting (generalized Sturm chain, integer primitive parts)
# ---------------------------------------------------------------------------

def _polymod(p, q):
    """Remainder of p mod q over Fractions; p, q lists high->low, q nonzero."""
    r = list(p)
    dq = len(q) - 1
    while len(r) - 1 >= dq and any(c != 0 for c in r):
        if r[0] == 0:
            r.pop(0)
            continue
        f = r[0] / q[0]
        for i in range(dq + 1):
            r[i] -= f * q[i]
        r.pop(0)
    while len(r) > 1 and r[0] == 0:
        r.pop(0)
    return r


def _primitive(fr_coeffs):
    """Scale a Fraction poly by a POSITIVE rational into primitive Z[x].

    Positive scaling preserves signs everywhere, so sign-variation counting
    over the chain is unaffected (generalized Sturm sequence)."""
    den = 1
    for c in fr_coeffs:
        den = den * c.denominator // math.gcd(den, c.denominator)
    ints = [int(c * den) for c in fr_coeffs]
    g = 0
    for c in ints:
        g = math.gcd(g, abs(c))
    if g > 1:
        ints = [c // g for c in ints]
    return ints


def sturm_count_pos(coeffs):
    """EXACT number of distinct real roots of Q in (0, oo).  coeffs high->low.

    Standard Sturm theorem on (0, oo): count = V(0) - V(inf), where V(0) uses
    the chain's constant terms and V(inf) the leading-coefficient signs
    (zero entries skipped, the standard convention).  Factors x^k (roots at
    0, outside the open domain) are stripped first so that Q(0) != 0."""
    c = list(coeffs)
    while len(c) > 1 and c[-1] == 0:
        c.pop()                          # strip roots at x = 0
    while len(c) > 1 and c[0] == 0:
        c.pop(0)
    if len(c) <= 1:
        return 0
    d = len(c) - 1
    p0 = c
    p1 = [(d - i) * c[i] for i in range(d)]      # derivative, high->low
    chain = [p0, p1]
    a = [F(x) for x in p0]
    b = [F(x) for x in p1]
    while len(b) > 1:
        r = _polymod(a, b)
        if all(x == 0 for x in r):
            break
        r = [-x for x in r]
        ri = _primitive(r)
        chain.append(ri)
        a = [F(x) for x in chain[-2]]
        b = [F(x) for x in ri]
    def variations(signs):
        v = 0
        prev = 0
        for s in signs:
            if s == 0:
                continue
            if prev != 0 and s * prev < 0:
                v += 1
            prev = s
        return v
    s0 = [(p[-1] > 0) - (p[-1] < 0) for p in chain]
    sinf = [(p[0] > 0) - (p[0] < 0) for p in chain]
    return variations(s0) - variations(sinf)


# ---------------------------------------------------------------------------
# Gates: data validation (fail-closed)
# ---------------------------------------------------------------------------

def _gate_rational(x, name):
    if isinstance(x, bool) or not isinstance(x, (int, F)):
        raise GateError("%s must be int/Fraction (exact), got %s"
                        % (name, type(x).__name__))
    return F(x)


def _gate_poly(coeffs):
    if not isinstance(coeffs, tuple) or len(coeffs) == 0:
        raise GateError("polynomial must be a nonempty coefficient tuple")
    for c in coeffs:
        if isinstance(c, bool) or not isinstance(c, int):
            raise GateError("polynomial coefficient %r not an int "
                            "(Q must be in Z[x])" % (c,))
    if all(c == 0 for c in coeffs):
        raise GateError("zero polynomial not allowed")
    if coeffs[0] == 0:
        raise GateError("leading coefficient must be nonzero")
    return coeffs


def _gate_dyadic(pair, name):
    n, k = pair
    for v in (n, k):
        if isinstance(v, bool) or not isinstance(v, int):
            raise GateError("%s: dyadic parts must be ints" % name)
    if k < 0 or k > KMAX:
        raise GateError("%s: dyadic exponent out of range [0, %d]" % (name, KMAX))
    return n, k


def _dy_frac(n, k):
    return F(n, 1 << k)


def _dy_norm(n, k):
    """Normalize dyadic n/2^k (strip factors of 2) for cache keys."""
    while k > 0 and n % 2 == 0:
        n //= 2
        k -= 1
    return n, k


# ---------------------------------------------------------------------------
# Certification context
# ---------------------------------------------------------------------------

class Ctx(object):
    """Validated, precomputed data for one certification case."""

    def __init__(self, c, polys, lams, eps_exp, x0_exp, isol, zones):
        self.c = _gate_rational(c, "c")
        if not isinstance(polys, (list, tuple)) or len(polys) == 0:
            raise GateError("poly list must be nonempty")
        if len(lams) != len(polys):
            raise GateError("poly count != multiplier count")
        self.polys = [_gate_poly(p) for p in polys]
        self.lams = []
        for lam in lams:
            lam = _gate_rational(lam, "lam")
            if lam < 0:
                raise GateError("lam must be >= 0, got %s" % lam)
            self.lams.append(lam)
        for v, nm in ((eps_exp, "eps_exp"), (x0_exp, "x0_exp")):
            if isinstance(v, bool) or not isinstance(v, int):
                raise GateError("%s must be int" % nm)
        if eps_exp < 1:
            raise GateError("eps_exp must be >= 1")
        if x0_exp < 0:
            raise GateError("x0_exp must be >= 0 (X0 >= 1 needed for L5)")
        self.eps_exp = eps_exp
        self.x0_exp = x0_exp
        # poly x must be present with positive multiplier (0+ tail lemma)
        self.ix = None
        for j, p in enumerate(self.polys):
            if p == (1, 0):
                self.ix = j
        if self.ix is None or self.lams[self.ix] <= 0:
            raise GateError("poly x with lam > 0 required (x -> 0+ tail)")
        if len(isol) != len(self.polys):
            raise GateError("isolation list count != poly count")
        self.isol = []
        for j, iv in enumerate(isol):
            cur = []
            for (lo, hi) in iv:
                lo = _gate_dyadic(lo, "isol poly %d" % j)
                hi = _gate_dyadic(hi, "isol poly %d" % j)
                cur.append((lo, hi))
            self.isol.append(cur)
        self.zones = []
        for z, (lo, hi) in enumerate(zones):
            lo = _gate_dyadic(lo, "zone %d" % z)
            hi = _gate_dyadic(hi, "zone %d" % z)
            self.zones.append((lo, hi))
        # exact common denominator for the multipliers
        den = 1
        for lam in self.lams:
            den = den * lam.denominator // math.gcd(den, lam.denominator)
        self.lamden = den
        self.lamnum = [int(lam * den) for lam in self.lams]
        # per-poly mantissa precision: larger multipliers get more bits
        self.bits = []
        for lam in self.lams:
            lf = float(lam) if lam > 0 else 1e-9
            b = 12 + int(max(0.0, math.log(max(lf, 1e-9) / 1e-4, 2)))
            self.bits.append(max(12, min(24, b)))
        # tail data: S_j = sum |coeffs| (L5), degrees, D = sum lam*deg
        self.S = [sum(abs(cc) for cc in p) for p in self.polys]
        self.degs = [len(p) - 1 for p in self.polys]
        self.D = sum(lam * d for lam, d in zip(self.lams, self.degs))
        # worst-case per-poly log bound over (0, X0] for early exit:
        # |Q_j(x)| <= S_j * X0^deg  (L5 with B = X0 >= 1).  log_up_scaled is
        # within delta(bits) = log(1+2^-bits) + rounding of the true log and
        # not exactly monotone in its argument, so pad by
        # 2^(GRID-bits) + 4 grid units:  for any M <= Mmax,
        #   u(M) <= log M + delta <= log Mmax + delta <= u(Mmax) + delta,
        # and delta*2^GRID <= 2^(GRID-bits) + 4.
        self.umax = []
        for j in range(len(self.polys)):
            mmax = self.S[j] << (self.x0_exp * self.degs[j])
            u = log_up_scaled(mmax << SCALE, self.bits[j])
            self.umax.append(u + (1 << (GRID - self.bits[j])) + 4)
        # evaluation order: descending worst-case contribution, so the
        # early-exit suffix bound sheds the cheap tail quickly
        self.order = sorted(range(len(self.polys)),
                            key=lambda j: -self.lamnum[j] * self.umax[j])
        self.suffix = [0] * (len(self.polys) + 1)
        for t in range(len(self.polys) - 1, -1, -1):
            j = self.order[t]
            self.suffix[t] = self.suffix[t + 1] + self.lamnum[j] * self.umax[j]
        self._signcache = {}
        self._shiftcache = {}
        self.cells = 0
        self.max_depth = 0

    def range_at(self, j, na, ka, nb, kb):
        return range_block(self.polys[j], self._shiftcache, j, na, ka, nb, kb)

    # -- exact endpoint signs, all polys at once, cached ---------------------
    def signs_at(self, n, k):
        key = _dy_norm(n, k)
        got = self._signcache.get(key)
        if got is None:
            got = tuple(sign_at(p, key[0], key[1]) for p in self.polys)
            self._signcache[key] = got
        return got


# ---------------------------------------------------------------------------
# Certification pieces
# ---------------------------------------------------------------------------

def _thresh_int(ctx, T):
    """floor(T * lamden * 2^GRID) as int; sum(lamnum*u) <= this  =>  exact
    sum lam_j*u_j/2^GRID <= T."""
    v = T * ctx.lamden
    return (v.numerator << GRID) // v.denominator


def cell_ok(ctx, na, ka, nb, kb, sign_gate=True):
    """Try to certify f >= 0 on the cell [na/2^ka, nb/2^kb] (exact).

    Returns True iff certified.  Raises GateError if the HARD sign gate
    trips (some Q_j changes sign across the cell => a root escaped the
    excision coverage — that would be a broken witness, not a tight cell).
    """
    a_frac = _dy_frac(na, ka)
    T = a_frac - ctx.c
    if sign_gate:
        sa = ctx.signs_at(na, ka)
        sb = ctx.signs_at(nb, kb)
        for j in range(len(ctx.polys)):
            if sa[j] == 0 or sb[j] == 0 or sa[j] != sb[j]:
                raise GateError(
                    "SIGN GATE: poly %d changes sign (or vanishes) on cell "
                    "[%s, %s] — root not covered by excision zones"
                    % (j, float(a_frac), float(_dy_frac(nb, kb))))
    Tint = _thresh_int(ctx, T)
    I = 0
    polys = ctx.polys
    lamnum = ctx.lamnum
    bits = ctx.bits
    order = ctx.order
    suffix = ctx.suffix
    for t in range(len(polys)):
        if I + suffix[t] <= Tint:
            return True                     # early exit: suffix bound covers
        j = order[t]
        LO, HI = ctx.range_at(j, na, ka, nb, kb)
        M = max(-LO, HI, LO, -HI)
        if M <= 0:
            return False                    # enclosure degenerate: bisect
        I += lamnum[j] * log_up_scaled(M, bits[j])
    # exact final comparison: I/(lamden*2^GRID) <= T
    lhs = F(I, ctx.lamden << GRID)
    return lhs <= T


def certify_region(ctx, na, ka, nb, kb, budget, deadline=None):
    """Adaptive bisection: prove f >= 0 on [a, b] exactly, or raise."""
    if not (_dy_frac(na, ka) < _dy_frac(nb, kb)):
        return 0
    stack = [(na, ka, nb, kb, 0)]
    cells0 = ctx.cells
    while stack:
        pna, pka, pnb, pkb, d = stack.pop()
        ctx.cells += 1
        if d > ctx.max_depth:
            ctx.max_depth = d
        if ctx.cells > budget:
            raise CertificationError(
                "cell budget exhausted at [%s, %s] (cells=%d) — cannot certify"
                % (float(_dy_frac(pna, pka)), float(_dy_frac(pnb, pkb)),
                   ctx.cells))
        if deadline is not None and time.time() > deadline:
            raise CertificationError(
                "time cap hit at [%s, %s] (cells=%d) — checkpoint, not certified"
                % (float(_dy_frac(pna, pka)), float(_dy_frac(pnb, pkb)),
                   ctx.cells))
        if cell_ok(ctx, pna, pka, pnb, pkb):
            continue
        kc = max(pka, pkb)
        if kc + 1 > KMAX:
            raise CertificationError(
                "dyadic depth cap at [%s, %s] — cannot certify"
                % (float(_dy_frac(pna, pka)), float(_dy_frac(pnb, pkb))))
        mn = (pna << (kc - pka)) + (pnb << (kc - pkb))
        mk = kc + 1                          # midpoint = mn / 2^mk
        mn2, mk2 = _dy_norm(mn, mk)
        stack.append((pna, pka, mn2, mk2, d + 1))
        stack.append((mn2, mk2, pnb, pkb, d + 1))
    return ctx.cells - cells0


def zone_ok(ctx, zlo, zhi):
    """Certify f >= 0 on the closed zone [zl, zr] (sup bounds only; VALID
    across the sign changes of the excised root: |Q| <= max(|LO|,|HI|))."""
    (nl, kl), (nh, kh) = zlo, zhi
    T = _dy_frac(nl, kl) - ctx.c
    I = 0
    for j in range(len(ctx.polys)):
        LO, HI = ctx.range_at(j, nl, kl, nh, kh)
        M = max(-LO, HI, LO, -HI)
        if M <= 0:
            return False
        I += ctx.lamnum[j] * log_up_scaled(M, ctx.bits[j])
    return F(I, ctx.lamden << GRID) <= T


def eps_tail_ok(ctx):
    """f >= 0 on (0, eps], eps = 2^-a: x >= 0 dropped;
    -lam_x log x >= lam_x*a*L2LO (L2);  other terms sup-bounded on [0, eps]
    (valid across any roots there — sup bound needs no sign info)."""
    a = ctx.eps_exp
    l2lo_g, _ = _log2_grid()
    I = 0
    for j in range(len(ctx.polys)):
        if j == ctx.ix:
            continue
        LO, HI = ctx.range_at(j, 0, 0, 1, a)     # cell [0, 2^-a]
        M = max(-LO, HI, LO, -HI)
        if M <= 0:
            return False
        I += ctx.lamnum[j] * log_up_scaled(M, ctx.bits[j])
    gain = ctx.lams[ctx.ix] * a * F(l2lo_g, 1 << GRID)
    return F(I, ctx.lamden << GRID) <= gain - ctx.c


def x0_tail_ok(ctx):
    """f >= 0 on [X0, oo), X0 = 2^m >= 1 (see module docstring for the
    L5 + L1 derivation; requires X0 > D = sum lam_j deg_j)."""
    m = ctx.x0_exp
    X0 = F(1 << m)
    if not X0 > ctx.D:
        return False
    _, l2hi_g = _log2_grid()
    logX0_up = F(m * l2hi_g, 1 << GRID)
    s = F(0)
    for j in range(len(ctx.polys)):
        if ctx.lams[j] == 0:
            continue
        s += ctx.lams[j] * F(log_up_scaled(ctx.S[j] << SCALE, ctx.bits[j]),
                             1 << GRID)
    return X0 - ctx.c - s - ctx.D * logX0_up >= 0


def prescan(ctx, npts=2_000_001):
    """Float pre-scan — REJECTION ONLY (rejecting is the safe direction)."""
    try:
        import numpy as np
    except ImportError:
        raise GateError("numpy required for the pre-scan gate (fail closed)")
    cf = float(ctx.c)
    X0 = float(1 << ctx.x0_exp)
    xs = np.concatenate([
        np.linspace(1e-9, X0 + 1.0, npts),
        np.geomspace(1e-9, 0.1, 20001),
    ])
    total = xs.copy()
    for lam, p in zip(ctx.lams, ctx.polys):
        v = np.abs(np.polyval(list(p), xs))
        with np.errstate(divide="ignore"):
            total -= float(lam) * np.log(v)
    fin = np.isfinite(total)
    if fin.any():
        i = int(np.argmin(np.where(fin, total, np.inf)))
        if total[i] < cf - 1e-9:
            raise CertificationError(
                "pre-scan counterexample: f(%.9f) ~ %.9f < c = %.9f"
                % (float(xs[i]), float(total[i]), cf))
        return float(total[i]), float(xs[i])
    raise CertificationError("pre-scan produced no finite values")


# ---------------------------------------------------------------------------
# Full case certification (gates -> coverage -> tails -> zones -> cells)
# ---------------------------------------------------------------------------

def certify_case(ctx, do_prescan=True, budget=1_500_000, time_cap=1800,
                 progress=False):
    """Fail-closed entry point: run every gate and certify f >= 0 on
    (0, oo) behind the catch-all net (any unsanctioned exception becomes
    GateError).  Raises on ANY failure; returns a report dict only on full
    success."""
    return _fail_closed_call("verification", _certify_case_inner, ctx,
                             do_prescan, budget, time_cap, progress)


def _certify_case_inner(ctx, do_prescan=True, budget=1_500_000,
                        time_cap=1800, progress=False):
    """Run every gate and certify f >= 0 on (0, oo).  Raises on ANY failure;
    returns a report dict only on full success."""
    report = {}

    # --- root coverage gates ------------------------------------------------
    nroots_total = 0
    for j, p in enumerate(ctx.polys):
        n_exact = sturm_count_pos(p)
        ivs = ctx.isol[j]
        if len(ivs) != n_exact:
            raise GateError(
                "COVERAGE GATE: poly %d has exactly %d positive real roots "
                "(Sturm) but witness supplies %d isolation intervals"
                % (j, n_exact, len(ivs)))
        prev_hi = None
        for (lo, hi) in sorted(ivs, key=lambda t: _dy_frac(*t[0])):
            flo, fhi = _dy_frac(*lo), _dy_frac(*hi)
            if not (0 < flo < fhi):
                raise GateError("isolation interval of poly %d not in (0,oo) "
                                "or empty" % j)
            slo = sign_at(p, lo[0], lo[1])
            shi = sign_at(p, hi[0], hi[1])
            if slo == 0 or shi == 0 or slo * shi > 0:
                raise GateError(
                    "isolation interval [%s, %s] of poly %d lacks a strict "
                    "sign change" % (float(flo), float(fhi), j))
            if prev_hi is not None and not (prev_hi <= flo):
                raise GateError("isolation intervals of poly %d overlap" % j)
            prev_hi = fhi
        nroots_total += n_exact
        # n_exact disjoint intervals, each with >= 1 root (sign change),
        # total root count == n_exact  =>  each contains exactly one root
        # and NO root of Q_j lies outside the union of its intervals.
    report["roots"] = nroots_total

    # --- zone gates ---------------------------------------------------------
    zs = sorted(ctx.zones, key=lambda z: _dy_frac(*z[0]))
    prev_hi = None
    for (zl, zr) in zs:
        fl, fr = _dy_frac(*zl), _dy_frac(*zr)
        if not (0 < fl < fr):
            raise GateError("zone [%s, %s] not in (0,oo) or empty"
                            % (float(fl), float(fr)))
        if prev_hi is not None and not (prev_hi <= fl):
            raise GateError("zones overlap at %s" % float(fl))
        prev_hi = fr
    zlims = [( _dy_frac(*zl), _dy_frac(*zr)) for (zl, zr) in zs]
    for j in range(len(ctx.polys)):
        for (lo, hi) in ctx.isol[j]:
            flo, fhi = _dy_frac(*lo), _dy_frac(*hi)
            if not any(fl <= flo and fhi <= fr for (fl, fr) in zlims):
                raise GateError(
                    "CONTAINMENT GATE: isolation interval [%s, %s] of poly "
                    "%d lies in no excision zone" % (float(flo), float(fhi), j))

    # --- float pre-scan (rejection only) ------------------------------------
    if do_prescan:
        fmin, fx = prescan(ctx)
        report["prescan_min"] = fmin
        report["prescan_argmin"] = fx

    # --- tails --------------------------------------------------------------
    if not eps_tail_ok(ctx):
        raise CertificationError("eps tail fails at eps = 2^-%d" % ctx.eps_exp)
    if not x0_tail_ok(ctx):
        raise CertificationError("X0 tail fails at X0 = 2^%d" % ctx.x0_exp)
    report["eps"] = F(1, 1 << ctx.eps_exp)
    report["X0"] = F(1 << ctx.x0_exp)

    # --- excision zones -----------------------------------------------------
    deadline = time.time() + time_cap if time_cap else None
    for i, (zl, zr) in enumerate(zs):
        if not zone_ok(ctx, zl, zr):
            raise CertificationError(
                "zone %d [%s, %s] fails to certify"
                % (i, float(_dy_frac(*zl)), float(_dy_frac(*zr))))
        if deadline is not None and time.time() > deadline:
            raise CertificationError("time cap during zone certification "
                                     "(%d/%d zones done)" % (i + 1, len(zs)))
    report["zones"] = len(zs)

    # --- middle cells: [eps, X0] minus zones --------------------------------
    eps_d = (1, ctx.eps_exp)
    X0_d = (1 << ctx.x0_exp, 0)
    cur = eps_d
    fcur = _dy_frac(*cur)
    fX0 = _dy_frac(*X0_d)
    regions = []
    for (zl, zr) in zs:
        fl, fr = _dy_frac(*zl), _dy_frac(*zr)
        if fr <= fcur or fl >= fX0:
            continue
        if fl > fcur:
            regions.append((cur, zl))
        if fr > fcur:
            cur, fcur = zr, fr
    if fcur < fX0:
        regions.append((cur, X0_d))
    report["regions"] = len(regions)
    for (a, b) in regions:
        certify_region(ctx, a[0], a[1], b[0], b[1], budget, deadline)
        if progress and ctx.cells % 100000 < 5:
            print("    ... %d cells" % ctx.cells)
    report["cells"] = ctx.cells
    report["max_depth"] = ctx.max_depth
    report["c"] = ctx.c
    return report


# ---------------------------------------------------------------------------
# Witness parsing (strict; floats are a GateError)
# ---------------------------------------------------------------------------

_INT_RE = re.compile(r"^-?\d+$")
_FRAC_RE = re.compile(r"^-?\d+(/\d+)?$")


def _tok_int(t, what):
    if not _INT_RE.match(t):
        raise GateError("bad integer token %r in %s (floats rejected)" % (t, what))
    return int(t)


def _tok_frac(t, what):
    if not _FRAC_RE.match(t):
        raise GateError("bad rational token %r in %s (floats rejected)" % (t, what))
    if "/" in t:
        p, q = t.split("/")
        return F(int(p), int(q))
    return F(int(t))


def _need(parts, n, what):
    """Exact-arity gate: a witness line must carry EXACTLY its prescribed
    tokens.  Trailing tokens and missing tokens are both a GateError, so no
    malformed line can reach an uncaught IndexError (fail-closed)."""
    if len(parts) != n:
        raise GateError("witness line %r: expected %d tokens, got %d"
                        % (what, n, len(parts)))


def _fail_closed_call(what, fn, *args):
    """Catch-all outer net for the fail-closed contract (scope pinned in
    the module docstring): the sanctioned gate exceptions (GateError,
    CertificationError) and the process-control exceptions
    (KeyboardInterrupt, SystemExit) pass through untouched; ANY other
    exception — stray BaseException subclasses included — is re-raised as
    GateError chained to the original, so no malformed input can escape as
    an uncaught exception on either the CLI or the module-import path.
    The GateError message is built DEFENSIVELY: if the original exception
    is unprintable (hostile __str__/__repr__, or even a hostile metaclass
    __name__ lookup), message construction falls back to a static string
    (the outermost fallback is a bare constant assignment, which cannot
    raise) instead of letting a secondary exception escape — short of
    machine-level resource exhaustion, the only exception this handler can
    raise is GateError."""
    try:
        return fn(*args)
    except (GateError, CertificationError):
        raise
    except (KeyboardInterrupt, SystemExit):
        raise
    except BaseException as e:
        msg = "fail-closed: unprintable original exception"
        try:
            msg = "%s failed fail-closed (%s: %s)" % (
                what, type(e).__name__, str(e)[:200])
        except BaseException:
            try:
                msg = ("%s failed fail-closed: unprintable original "
                       "exception (%s)" % (what, type(e).__name__))
            except BaseException:
                pass
        raise GateError(msg) from e


def load_witness(path):
    """Fail-closed entry point: parse the witness file at `path` behind the
    catch-all net (any unsanctioned exception becomes GateError)."""
    return _fail_closed_call("witness load", _load_witness_inner, path)


def _load_witness_inner(path):
    if not os.path.exists(path):
        raise GateError("witness file missing: %s" % path)
    c = eps_exp = x0_exp = npolys = None
    polys = {}
    lams = {}
    isol = {}
    zones = []
    nzones = None
    saw_end = False
    with open(path, "r", encoding="ascii") as fh:
        for raw in fh:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            if saw_end:
                raise GateError("content after 'end' in witness")
            parts = line.split()
            tag = parts[0]
            if tag == "c":
                _need(parts, 2, "c")
                c = _tok_frac(parts[1], "c")
            elif tag == "eps_exp":
                _need(parts, 2, "eps_exp")
                eps_exp = _tok_int(parts[1], "eps_exp")
            elif tag == "x0_exp":
                _need(parts, 2, "x0_exp")
                x0_exp = _tok_int(parts[1], "x0_exp")
            elif tag == "npolys":
                _need(parts, 2, "npolys")
                npolys = _tok_int(parts[1], "npolys")
            elif tag == "poly":
                # fixed positional grammar: poly <j> lam <frac> coeffs <ints>
                # (>= 1 coefficient); anything else is a GateError.
                if len(parts) < 6 or parts[2] != "lam" or parts[4] != "coeffs":
                    raise GateError("malformed poly line: %r" % line[:80])
                j = _tok_int(parts[1], "poly index")
                lam = _tok_frac(parts[3], "lam")
                coeffs = tuple(_tok_int(t, "coeffs") for t in parts[5:])
                if j in polys:
                    raise GateError("duplicate poly index %d" % j)
                polys[j] = coeffs
                lams[j] = lam
            elif tag == "isol":
                if len(parts) < 3:
                    raise GateError("malformed isol line: %r" % line[:80])
                j = _tok_int(parts[1], "isol index")
                r = _tok_int(parts[2], "isol count")
                vals = [_tok_int(t, "isol data") for t in parts[3:]]
                if len(vals) != 4 * r:
                    raise GateError("isol line of poly %d: expected %d ints"
                                    % (j, 4 * r))
                if j in isol:
                    raise GateError("duplicate isol index %d" % j)
                isol[j] = [((vals[4 * i], vals[4 * i + 1]),
                            (vals[4 * i + 2], vals[4 * i + 3]))
                           for i in range(r)]
            elif tag == "nzones":
                _need(parts, 2, "nzones")
                nzones = _tok_int(parts[1], "nzones")
            elif tag == "zone":
                vals = [_tok_int(t, "zone data") for t in parts[1:]]
                if len(vals) != 4:
                    raise GateError("zone line needs 4 ints")
                zones.append(((vals[0], vals[1]), (vals[2], vals[3])))
            elif tag == "end":
                _need(parts, 1, "end")
                saw_end = True
            else:
                raise GateError("unknown witness tag %r" % tag)
    if not saw_end:
        raise GateError("witness lacks 'end' sentinel")
    for v, nm in ((c, "c"), (eps_exp, "eps_exp"), (x0_exp, "x0_exp"),
                  (npolys, "npolys"), (nzones, "nzones")):
        if v is None:
            raise GateError("witness missing field %s" % nm)
    if sorted(polys) != list(range(npolys)):
        raise GateError("poly indices must be exactly 0..%d" % (npolys - 1))
    if sorted(isol) != list(range(npolys)):
        raise GateError("isol lines must cover exactly 0..%d" % (npolys - 1))
    if len(zones) != nzones:
        raise GateError("nzones=%d but %d zone lines" % (nzones, len(zones)))
    return {
        "c": c, "eps_exp": eps_exp, "x0_exp": x0_exp,
        "polys": [polys[j] for j in range(npolys)],
        "lams": [lams[j] for j in range(npolys)],
        "isol": [isol[j] for j in range(npolys)],
        "zones": zones,
    }


def ctx_from_data(d):
    """Fail-closed entry point: run the witness gates (Ctx) behind the
    catch-all net (any unsanctioned exception becomes GateError)."""
    return _fail_closed_call("witness gates (Ctx)", _ctx_from_data_inner, d)


def _ctx_from_data_inner(d):
    return Ctx(d["c"], d["polys"], d["lams"], d["eps_exp"], d["x0_exp"],
               d["isol"], d["zones"])


# ---------------------------------------------------------------------------
# Controls
# ---------------------------------------------------------------------------

def _expect_raise(label, exc_type, fn):
    try:
        fn()
    except exc_type as e:
        print("  [must-fail %s] PASS — %s: %s"
              % (label, exc_type.__name__, str(e)[:90]))
        return
    raise SystemExit("CONTROL FAILURE: %s did not raise %s"
                     % (label, exc_type.__name__))


def _frac_interval_horner(coeffs, a, b):
    """Independent exact-Fraction interval Horner (reference for CTRL-A)."""
    lo = hi = F(coeffs[0])
    for c in coeffs[1:]:
        cands = (lo * a, lo * b, hi * a, hi * b)
        lo, hi = min(cands) + c, max(cands) + c
    return lo, hi


def control_A():
    """Fixed-point interval Horner must CONTAIN the exact-Fraction result."""
    rng_state = 12345
    def nxt():
        nonlocal rng_state
        rng_state = (1103515245 * rng_state + 12345) % (1 << 31)
        return rng_state
    for trial in range(60):
        deg = 1 + nxt() % 8
        coeffs = tuple((nxt() % 2001) - 1000 for _ in range(deg + 1))
        if all(c == 0 for c in coeffs) or coeffs[0] == 0:
            continue
        ka = nxt() % 20
        na = nxt() % (1 << (ka + 4)) + 1
        w = nxt() % (1 << 10) + 1
        nb, kb = _dy_norm(na * 2 + w, ka + 1)
        na, ka = _dy_norm(na, ka)
        A = na << (SCALE - ka)
        B = nb << (SCALE - kb)
        LO, HI = ipoly_range(coeffs, A, B)
        flo, fhi = _frac_interval_horner(coeffs, _dy_frac(na, ka),
                                         _dy_frac(nb, kb))
        if not (F(LO, 1 << SCALE) <= flo and fhi <= F(HI, 1 << SCALE)):
            raise SystemExit("CONTROL FAILURE: fixed-point Horner does not "
                             "contain exact result (trial %d)" % trial)
        # Taylor-block range must contain exact point values across the cell
        cache = {}
        BLO, BHI = range_block(coeffs, cache, 0, na, ka, nb, kb)
        fa, fb = _dy_frac(na, ka), _dy_frac(nb, kb)
        for s in range(5):
            x = fa + (fb - fa) * F(s, 4)
            val = F(0)
            for c in coeffs:
                val = val * x + c
            if not (F(BLO, 1 << SCALE) <= val <= F(BHI, 1 << SCALE)):
                raise SystemExit("CONTROL FAILURE: Taylor-block range does "
                                 "not contain exact Q(x) (trial %d)" % trial)
    print("  [CTRL-A] PASS — fixed-point interval Horner contains exact "
          "Fraction enclosure; Taylor-block ranges contain exact point "
          "values (60 cases x 5 points)")


def _spike_case_data(c=None):
    """A = {x, x-1} with the spike's exact certified rationals."""
    if c is None:
        c = F(2060705161, 1398390000)
    return {
        "c": c, "eps_exp": 3, "x0_exp": 3,
        "polys": [(1, 0), (1, -1)],
        "lams": [F(1906, 2679), F(8884, 9975)],
        "isol": [[], [((63, 6), (65, 6))]],
        "zones": [((63, 6), (65, 6))],
    }


def control_B():
    d = _spike_case_data()
    ctx = ctx_from_data(d)
    rep = certify_case(ctx, do_prescan=True, budget=100_000, time_cap=300)
    assert rep["c"] == F(2060705161, 1398390000)
    print("  [CTRL-B] PASS — spike regression: A={x, x-1} re-certified by the "
          "general engine, c = %s = %.12f (cells=%d, zones=%d)"
          % (rep["c"], float(rep["c"]), rep["cells"], rep["zones"]))


def control_C(full_data=None):
    # negative multiplier
    d = _spike_case_data()
    d["lams"] = [d["lams"][0], -d["lams"][1]]
    _expect_raise("neg-lam", GateError, lambda: ctx_from_data(d))
    # float datum
    d = _spike_case_data()
    d["lams"] = [0.7115, d["lams"][1]]
    _expect_raise("float-datum", GateError, lambda: ctx_from_data(d))
    # Q not in Z[x]
    d = _spike_case_data()
    d["polys"] = [(1, 0), (F(1, 2), -1)]
    _expect_raise("Q-not-Zx", GateError, lambda: ctx_from_data(d))
    # c above the float minimum: pre-scan rejection
    d = _spike_case_data(c=F(2060705161, 1398390000) + F(2, 1000))
    _expect_raise("c-high-prescan", CertificationError,
                  lambda: certify_case(ctx_from_data(d), do_prescan=True))
    # c above the float minimum: exact-path budget exhaustion
    d = _spike_case_data(c=F(2060705161, 1398390000) + F(2, 1000))
    _expect_raise("c-high-exact", CertificationError,
                  lambda: certify_case(ctx_from_data(d), do_prescan=False,
                                       budget=600))
    # cell straddling a root => hard sign gate
    d = _spike_case_data()
    ctx = ctx_from_data(d)
    _expect_raise("straddle-sign-gate", GateError,
                  lambda: cell_ok(ctx, 1, 1, 3, 1))   # [1/2, 3/2] across x=1
    # missing isolation interval => coverage (count) gate
    d = _spike_case_data()
    d["isol"] = [[], []]
    _expect_raise("missing-isolation", GateError,
                  lambda: certify_case(ctx_from_data(d), do_prescan=False))
    # isolation present but zone removed => containment gate
    d = _spike_case_data()
    d["zones"] = []
    _expect_raise("missing-zone", GateError,
                  lambda: certify_case(ctx_from_data(d), do_prescan=False))
    # full-set variants (if the witness is available): prescan reject +
    # exact-path exhaustion with a small budget for c above the float min
    if full_data is not None:
        dd = dict(full_data)
        dd["c"] = full_data["c"] + F(1, 1000)
        _expect_raise("c-high-prescan-97", CertificationError,
                      lambda: certify_case(ctx_from_data(dd), do_prescan=True))
        dd = dict(full_data)
        dd["c"] = full_data["c"] + F(1, 1000)
        _expect_raise("c-high-exact-97", CertificationError,
                      lambda: certify_case(ctx_from_data(dd),
                                           do_prescan=False, budget=400,
                                           time_cap=600))


def run_controls(full_data=None):
    print("controls:")
    control_A()
    control_B()
    control_C(full_data)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main(argv):
    controls_only = "--controls-only" in argv
    print("=" * 72)
    print("C2 ENGINE — exact-rational certifier, Flammang 97-polynomial floor")
    print("=" * 72)

    full_data = None
    if not controls_only:
        full_data = load_witness(WITNESS_PATH)

    run_controls(full_data)
    if controls_only:
        print("CONTROLS PASS (fail-closed) — no witness certified")
        return 0

    # transcription tripwire (float, refuse-only): the witness data must
    # reproduce the recorded float-grid minimum ~1.7927934 of the Flammang
    # set.  Honest tightness of record (independent 60-digit sweep over the
    # 1023 covered regions, 2026-08-11): min f = 1.7928040621506780 at
    # x ~ 0.1026809, i.e. cushion kappa ~ 1.0406e-4 over c = 17927/10000.
    # The float64 grid value sits up to ~2e-5 BELOW that true minimum
    # (cancellation noise near the excised roots); it is a transcription
    # fingerprint only and can only refuse, never accept.
    ctx = ctx_from_data(full_data)
    fmin, fx = _fail_closed_call("float tripwire", prescan, ctx)
    print("float tripwire: grid min f ~ %.7f at x ~ %.6f "
          "(recorded reproduction: 1.7927934; certification never uses this)"
          % (fmin, fx))
    if abs(fmin - 1.7927934) > 5e-4:
        raise GateError("tripwire: witness data does not reproduce the "
                        "recorded float minimum (transcription suspect)")

    t0 = time.time()
    rep = certify_case(ctx, do_prescan=True, budget=3_000_000,
                       time_cap=1800, progress=True)
    dt = time.time() - t0
    print()
    print("CERTIFIED (exact, fail-closed):")
    print("  x >= c + sum_j lam_j log|Q_j(x)|  on (0, oo), 97 polynomials")
    print("  c = %s = %.12f" % (rep["c"], float(rep["c"])))
    print("  cover: eps=%s  X0=%s  zones=%d (all %d positive real roots "
          "excised)  regions=%d  cells=%d  max_depth=%d   [%.1f s]"
          % (rep["eps"], rep["X0"], rep["zones"], rep["roots"],
             rep["regions"], rep["cells"], rep["max_depth"], dt))
    print()
    print("claim caveat (pinned; see PROBLEM.md / _engine_inputs.md):")
    print("  tr(alpha) >= c for every totally positive algebraic integer")
    print("  alpha that is NOT a root of any witness polynomial, where")
    print("  tr(alpha) := (sum of conjugates)/deg(alpha) is the normalized")
    print("  (absolute) trace of the formulation of record; the exceptional")
    print("  set is exactly the roots of the 97 Q_j.")
    print()
    print("ALL GATES PASS (fail-closed)")
    return 0


if __name__ == "__main__":
    sys.setrecursionlimit(100_000)
    sys.set_int_max_str_digits(1_000_000)
    sys.exit(main(sys.argv[1:]))
