"""Independent S4.6 check. Run with the supplied Python using -I -B."""

import argparse
from bisect import bisect_left, bisect_right
import heapq
from itertools import count
import json
from pathlib import Path
from time import perf_counter

from flint import arb, ctx, fmpq as Q


TIMES = tuple(map(Q, "1488287 1549869 1610880 1671599 1731751 1800875 1870914 1940429 1981592".split()))
TIMES = tuple(t / 10**6 for t in TIMES)
CUTOFF = Q(48, 25)
DENOMINATOR_BOUND = Q("98773331651491/100000000000000")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pairwise(values):
    return zip(values, values[1:])


def lerp(a, b, u):
    return a + (b - a) * u


def read_data(mutate=False):
    document = json.loads((Path(__file__).parent / 'record/data/035-pair.txt').read_text())
    nodes, tau, mass, weights = (tuple(map(Q, document[k])) for k in ('t', 'tau', 'v', 'W'))
    derivatives, fluxes = (tuple(tuple(map(Q, row)) for row in document[k]) for k in ('P', 'U'))
    if mutate:
        changed = (derivatives[0][0] * Q(10001, 10000),) + derivatives[0][1:]
        derivatives = (changed,) + derivatives[1:]
    require(len(nodes) == len(tau) == len(weights) == len(derivatives) == len(fluxes) == 3,
            'Incorrect number of time nodes')
    require(len(mass) == 55 and mass[0] == 0 and mass[-1] == 1
            and all(a < b for a, b in pairwise(mass)), 'Invalid mass knots')
    require(all(a < b for a, b in pairwise(nodes)) and all(a > 0 for a in tau + weights),
            'Invalid nodes, tau or weights')
    require(all(len(row) == len(mass) for row in derivatives + fluxes), 'Invalid array dimensions')
    require(all(row[0] == row[1] == 0 for row in fluxes), 'U must be zero on the first mass interval')
    require(mass[36] == Q('96406968088707/100000000000000'), 'Inconsistent c*')
    auxiliary = tuple(t + Q(2, 125) for t in nodes)
    s0, s1, s2 = auxiliary
    panels = tuple(lerp(s0, s1, Q(j, 4)) for j in range(5)) + tuple(
        lerp(s1, s2, u) for u in (Q(29, 100), Q(58, 100), Q(855, 1000), Q(1)))

    def phi(s):
        if s <= s1:
            u = (s - s0) / (s1 - s0)
            return 1 - u, u, Q(0)
        u = (s - s1) / (s2 - s1)
        return Q(0), 1 - u, u

    eps = (Q(688, 100000), Q(322, 10000))

    def m_row(s):
        p = phi(s)
        chi1 = p[1] if s <= panels[6] else Q(42, 100) * max(Q(0), panels[7] - s) / (panels[7] - panels[6])
        chi = (p[0], chi1)
        return tuple(sum(p[j] * tau[j] * fluxes[j][i] for j in range(3)) +
                     sum(chi[j] * eps[j] * fluxes[j][min(i, 36)] for j in range(2))
                     for i in range(len(mass)))

    m = tuple(map(m_row, panels))
    h = []
    for k, (a, b) in enumerate(pairwise(TIMES)):
        dt = b - a
        slope = dt / (panels[k + 1] - panels[k])
        require(slope > 0, 'Nonpositive time slope')
        dm = tuple((x - y) / dt for x, y in zip(m[k + 1], m[k]))
        h.append(tuple(tuple(sum(p[j] * derivatives[j][i] for j in range(3)) / slope - dm[i]
                             for i in range(len(mass))) for p in map(phi, panels[k:k + 2])))
    ends = (tuple(-z for z in m[0]), m[-1])
    return mass, h, ends, fluxes, weights


def check_conditions(data):
    mass, h, ends, fluxes, weights = data
    all_rows = [row for panel in h for row in panel] + list(ends)
    for index, row in enumerate(all_rows):
        require(row[0] == row[1] and row[0] >= 0, f'(C3) fails for derivative array {index}')
        require(all(a >= b for a, b in pairwise(row)), f'(C1) fails for derivative array {index}')
    last = Q(9999, 10000)
    for j, (u, weight) in enumerate(zip(fluxes, weights)):
        x = tuple(z / (2 * weight) for z in u)
        require(all(z*z <= Q(4999, 10000)*v for z, v in zip(x, mass)), 'S4.2 square bound fails')
        pairs = [(v, z) for v, z in zip(mass, x) if v <= last]
        if pairs[-1][0] < last:
            i = len(pairs) - 1
            pairs.append((last, lerp(x[i], x[i + 1], (last - mass[i]) / (mass[i + 1] - mass[i]))))
        for v, z in pairs:
            if j < 2:
                require(z >= 0 and (z <= x[36] if v <= mass[36] else z >= x[36]), '(C2) cap or sign fails')
            else:
                require(-Q(1, 10000) <= z <= 0, '(C2) range fails')


def spline(mass, row):
    primitives = [Q(0)]
    slopes = []
    for (left, right), (a, b) in zip(pairwise(mass), pairwise(row)):
        width = right - left
        primitives.append(primitives[-1] + (a + b) * width / 2)
        slopes.append((b - a) / width)
    return tuple(zip(primitives, row, slopes))


def numerical(data, time_pieces):
    import numpy as np
    from scipy.special import ndtr, roots_legendre

    mass, panels, ends, _, _ = data
    knots = np.array([float(q) for q in mass])
    radius = (3 / (4 * np.pi))**(1 / 3)
    sqrt_two_pi = np.sqrt(2 * np.pi)
    tn, tw = roots_legendre(16)
    rn, rw = roots_legendre(24)

    def ball(r, t):
        ew = np.exp(t)
        a, b = (radius - r) * ew, (radius + r) * ew
        return ndtr(a) - ndtr(-b) - (np.exp(-a*a/2) - np.exp(-b*b/2)) / (r * ew * sqrt_two_pi)

    def radial(t, t0, t1, tables):
        u = radius * np.exp(t)
        peak = 2*ndtr(u) - 1 - 2*u*np.exp(-u*u/2)/sqrt_two_pi
        inside = knots[(knots > 0) & (knots < peak)]
        lo, hi = np.zeros_like(inside), np.full_like(inside, 1.92)
        for _ in range(46):
            mid = (lo + hi) / 2
            high_mass = ball(mid, t) > inside
            lo = np.where(high_mass, mid, lo)
            hi = np.where(high_mass, hi, mid)
        splits = np.r_[0, ((lo + hi) / 2)[::-1], 1.92, 4.0]
        left, right = splits[:-1, None], splits[1:, None]
        r = (left + right) / 2 + (right - left)/2 * rn
        v = ball(r, t)
        index = np.searchsorted(knots, v, side='right') - 1
        delta = v - knots[index]
        coefficients = tables[0] if t0 == t1 else lerp(*tables, (t - t0)/(t1 - t0))
        c0, c1, c2 = coefficients[index].transpose(2, 0, 1)
        integrated = np.sum((right - left)/2 * rw * 4*np.pi*r*r*(c0 + delta*(c1 + delta*c2/2)), axis=1)
        return np.array([integrated[:-1].sum(), integrated[-2], integrated[-1]])

    arrays = [[np.array([[float(c) for c in row] for row in spline(mass, side)]) for side in p] for p in panels]
    times = [float(t) for t in TIMES]
    results = []
    for k, (t0, t1) in enumerate(pairwise(times)):
        samples = np.linspace(t0, t1, time_pieces + 1)
        val = sum(weight * (b - a)/2 * radial((a + b)/2 + node*(b - a)/2, t0, t1, arrays[k])
                  for a, b in pairwise(samples) for node, weight in zip(tn, tw))
        results.append(val)
        print(f'Numerical panel {k}: {val}', flush=True)
    for t, end in zip((times[0], times[-1]), ends):
        table = np.array([[float(c) for c in row] for row in spline(mass, end)])
        val = radial(t, t, t, [table])
        results.append(val)
        print(f'Numerical end at {t}: {val}', flush=True)
    cut, inside, beyond = sum(results)
    full = cut + beyond
    print(f'Numerical V={full:.15f}; truncated={cut:.15f}; below first knot inside cutoff={inside:.15g}; beyond cutoff={beyond:.15g}')
    print(f'Numerical V / D_upper = {full/float(DENOMINATOR_BOUND):.15f}')


def symmetric(bound):
    return arb(0, bound.abs_upper())


def enclose(center, half_width):
    return center + symmetric(half_width)


def square(x):
    return x*x


def cube(x):
    return x*x*x


def fourth(x):
    return square(square(x))


def time_moments():
    """L2 norms of the time derivatives of the Gaussian divided by its density."""
    moments = [1]
    for k in range(8):
        moments.append(moments[-1] * (3 + 2*k))
    polynomial = [1]
    norms = []
    for n in range(1, 5):
        following = [0] * (n + 1)
        for k, coefficient in enumerate(polynomial):
            following[k] += (3 + 2*k)*coefficient
            following[k + 1] -= coefficient
        polynomial = following
        norms.append(arb(sum(a*b*moments[i+j] for i, a in enumerate(polynomial)
                             for j, b in enumerate(polynomial))).sqrt())
    return norms


class GaussianBall:
    def __init__(self):
        self.area = 4 * arb.pi()
        self.radius = (3 / self.area).root(3)
        self.normalization = (2 * arb.pi()).sqrt()
        self.sqrt_two = arb(2).sqrt()
        self.time_norm = time_moments()
        self.sqrt_six = arb(6).sqrt()
        self.sqrt_ten = arb(10).sqrt()
        self.sqrt_twentyfour = arb(24).sqrt()

    def value(self, r, t):
        ew = t.exp()
        a, b = (self.radius-r)*ew, (self.radius+r)*ew
        pa, pb = (-a*a/2).exp(), (-b*b/2).exp()
        return ((-a/self.sqrt_two).erfc() - (b/self.sqrt_two).erfc())/2 - (pa-pb)/(ew*r*self.normalization)

    def density(self, a):
        return (-a*a/2).exp() / self.normalization

    def gradient(self, r, t):
        e = t.exp()
        a, b = (self.radius-r)*e, (self.radius+r)*e
        pa, pb = self.density(a), self.density(b)
        rr = 1/(e*r*r)
        c = self.radius*e/r
        d = c*self.radius
        z = self.radius*e
        s = 1/(e*r)
        return pa*(rr-c)-pb*(rr+c), pa*(s+d-z)-pb*(s+d+z)

    def derivatives(self, r, t, core):
        """Bounds for radial and time derivatives, and the mixed second derivative."""
        e = t.exp()
        if core:
            e = e.upper()
            e2 = e*e
            return ((symmetric(e), symmetric(self.sqrt_two*e2), symmetric(self.sqrt_six*e2*e),
                     symmetric(self.sqrt_twentyfour*e2*e2)),
                    tuple(symmetric(z) for z in self.time_norm), symmetric(self.sqrt_ten*e))
        inv = 1/r
        w = 1/e
        sr, st = [], []
        mixed = arb(0)
        for sign in (-1, 1):
            a = (self.radius + sign*r)*e
            pa = self.density(a)
            a2 = a*a
            s = w*inv
            c = sign*self.radius*e
            x, y = s*inv, c*inv
            A0, A1 = x+y, -(2*x+y)*inv
            inv2 = square(inv)
            e2 = square(e)
            A2, A3 = (6*x+2*y)*inv2, -(24*x+6*y)*inv2*inv
            pr1, pr2, pr3 = -a*sign*e, (a2-1)*e2, (3-a2)*a*sign*e2*e
            sr.append((pa*A0, pa*(A1+pr1*A0), pa*(A2+2*pr1*A1+pr2*A0),
                       pa*(A3+3*pr1*A2+3*pr2*A1+pr3*A0)))
            d = square(self.radius)*e*inv+c
            B0, B1 = s+d, d-s
            pt1, pt2, pt3 = -a2, a2*(a2-2), -a2*(a2*(a2-6)+4)
            st.append((pa*B0, pa*(B1+pt1*B0), pa*(B0+2*pt1*B1+pt2*B0),
                       pa*(B1+3*pt1*B0+3*pt2*B1+pt3*B0)))
            mixed -= sign*pa*(y-x-a2*A0)
        return (tuple(a-b for a, b in zip(*sr)), tuple(a-b for a, b in zip(*st)), mixed)

    def tail(self, first_mass):
        r, t = arb(CUTOFF), arb(TIMES[0])
        require(r > self.radius, 'The cutoff must be outside the unit-volume ball')
        require(square(r-self.radius) > 3*(-2*t).exp(), 'Time monotonicity in the tail is undecided')
        value = self.value(r, t)
        require(value < arb(first_mass), 'Tail mass comparison fails or is undecided')
        return value


def hinge_integral(z, x, y):
    """Mean of (z+x*u+y*v)_+^2 for independent uniform u,v on [-1,1]."""
    zero = arb(0)
    if x == 0:
        x, y = y, x
    if x == 0:
        return square(z.max(zero))
    if y == 0:
        return (cube((z+x).max(zero)) - cube((z-x).max(zero)))/(6*x)
    return (fourth((z+x+y).max(zero)) - fourth((z+x-y).max(zero))
            - fourth((z-x+y).max(zero)) + fourth((z-x-y).max(zero)))/(48*x*y)


class CertifiedPiece:
    def __init__(self, ball, mass, rows, t0, t1):
        self.ball, self.mass = ball, mass
        self.knots = tuple(map(arb, mass))
        self.t0, self.t1 = t0, t1
        self.base = spline(mass, rows[0])
        self.change = (spline(mass, tuple((b-a)/(t1-t0) for a, b in zip(*rows))) if t1 != t0
                       else ((Q(0), Q(0), Q(0)),) * len(self.base))
        self.jump = tuple(self.base[i][2] - self.base[i-1][2] for i in range(1, len(self.base)))
        self.jump_change = tuple(self.change[i][2] - self.change[i-1][2] for i in range(1, len(self.change)))
        self.gauss = 1/arb(3).sqrt()
        self.base = tuple(tuple(map(arb, row)) for row in self.base)
        self.change = tuple(tuple(map(arb, row)) for row in self.change)
        self.jump = tuple(map(arb, self.jump))
        self.jump_change = tuple(map(arb, self.jump_change))

    def cell(self, r0, r1, t0, t1):
        hr, ht = (r1-r0)/2, (t1-t0)/2
        r, t = arb((r0+r1)/2), arb((t0+t1)/2)
        x, y = arb(hr), arb(ht)
        rb, tb = enclose(r, x), enclose(t, y)
        tc = t - arb(self.t0)
        tc_box = enclose(tc, y)
        mid = self.ball.value(r, t)
        vr0, vt0 = self.ball.gradient(r, t)
        vr, vt, vrt = self.ball.derivatives(rb, tb, r0 < Q(9, 64))
        # Using the dyadic midpoints in the affine model avoids division by uncertain slopes.
        z = mid.mid()
        r_aff = (vr0*x).mid()
        t_aff = (vt0*y).mid()
        remainder = (mid-z).abs_upper() + (vr0*x-r_aff).abs_upper() + (vt0*y-t_aff).abs_upper()
        remainder += (vr[1].abs_upper()*x*x + vt[1].abs_upper()*y*y)/2 + vrt.abs_upper()*x*y
        box = enclose(z, r_aff.abs_upper()+t_aff.abs_upper()+remainder)
        lo = max(0, bisect_right(self.mass, box.lower().fmpq()) - 1)
        hi = min(len(self.mass)-2, bisect_left(self.mass, box.upper().fmpq()) - 1)
        require(lo <= hi, 'Mass enclosure misses [0,1]')
        # The base branch is continued as a quadratic throughout the cell.
        base, change = self.base[lo], self.change[lo]
        base_at_mid = tuple(a+tc*b for a, b in zip(base, change))

        def value(rr, tt, offset):
            v = self.ball.value(rr, tt) - self.knots[lo]
            a, b, c = (p + offset*d for p, d in zip(base_at_mid, change))
            return rr*rr*(a+v*(b+v*c/2))

        r_nodes = (r-x*self.gauss, r+x*self.gauss)
        if ht:
            offset = y*self.gauss
            estimate = sum(value(rr, t+dt, dt) for rr in r_nodes for dt in (-offset, offset))/4
        else:
            estimate = sum(value(rr, t, arb(0)) for rr in r_nodes)/2

        v_box = box - self.knots[lo]
        curv = base[2] + tc_box*change[2]
        grad = base[1] + tc_box*change[1] + v_box*curv
        r2 = square(rb)
        vr1, vr2, vr3, vr4 = vr
        r4 = (r2*(grad*vr4 + curv*(4*vr1*vr3+3*square(vr2)))
              + 8*rb*(grad*vr3 + 3*curv*vr1*vr2)
              + 12*(grad*vr2 + curv*square(vr1)))
        # Mean Gauss remainder is bounded by halfwidth^4 * sup|f^(4)| / 270.
        error = r4.abs_upper()*fourth(x)/270
        if ht:
            vt1, vt2, vt3, vt4 = vt
            grad_t = change[1] + v_box*change[2]
            t4 = r2*(grad*vt4 + curv*(4*vt1*vt3+3*square(vt2))
                     + 4*(grad_t*vt3 + 3*change[2]*vt1*vt2))
            error += t4.abs_upper()*fourth(y)/270

        for k in range(lo, hi):
            q = self.knots[k + 1]
            jump = self.jump[k] + tc*self.jump_change[k]
            variation = symmetric(y*self.jump_change[k])
            c_mid = r*r*jump/2
            c_range = r2*(jump+variation)/2
            c_diff = (symmetric(2*r*x)+enclose(x*x/2, x*x/2))*jump/2 + r2*variation/2
            shift = z-q
            upper_hinge = (shift + r_aff.abs_upper() + t_aff.abs_upper()).upper().max(arb(0))
            estimate += c_mid*hinge_integral(shift, r_aff, t_aff)
            error += (c_range.abs_upper()*remainder*(2*upper_hinge+remainder)
                      + c_diff.abs_upper()*square(upper_hinge))
        measure = 2*x if not ht else 4*x*y
        require(estimate.is_finite() and error.is_finite(), 'Nonfinite quadrature enclosure')
        return measure*estimate, (measure*error).upper().fmpq()

    def integrate(self, budget):
        serial = count()
        pending = []
        total_error = Q(0)

        def add(cell):
            nonlocal total_error
            value, error = self.cell(*cell)
            heapq.heappush(pending, (-error, next(serial), cell, value))
            total_error += error

        for i in range(24):
            add((CUTOFF*i/24, CUTOFF*(i+1)/24, self.t0, self.t1))
        # Scaling the budget by 4 pi lets the work estimates use the integral without that factor.
        raw_budget = (arb(budget)/self.ball.area).lower().fmpq()
        while total_error > raw_budget:
            negative_error, _, cell, _ = heapq.heappop(pending)
            total_error += negative_error
            a, b, c, d = cell
            if b-a > Q(2, 5)*(d-c):
                middle = (a+b)/2
                add((a, middle, c, d))
                add((middle, b, c, d))
            else:
                middle = (c+d)/2
                add((a, b, c, middle))
                add((a, b, middle, d))
        accumulated = sum(row[3] for row in pending)
        return self.ball.area*enclose(accumulated, arb(total_error)), len(pending), next(serial)


def outward_decimal(value, digits, upward=False):
    rounded = int((value.upper().fmpq()*10**digits).ceil() if upward
                  else (value.lower().fmpq()*10**digits).floor())
    whole, decimals = divmod(abs(rounded), 10**digits)
    sign = '-' if rounded < 0 else ''
    return f'{sign}{whole}.{decimals:0{digits}d}'


def tail_integral_upper(ball, panels):
    """Upper bound on the omitted part, using a half-space and Mills' ratio."""
    radius = arb(CUTOFF)
    d = radius - ball.radius
    integral = arb(0)
    subdivisions = 16
    for (a, b), rows in zip(pairwise(TIMES), panels):
        for i in range(subdivisions):
            t = a + (b-a)*Q(i, subdivisions)
            w = (-arb(t)).exp()
            scale = w*w/d
            radial_upper = ball.area*ball.density(d/w)*(w/d)*scale*(radius*radius + 2*radius*scale + 2*scale*scale)
            slope = lerp(rows[0][0], rows[1][0], Q(2*i+1, 2*subdivisions))
            integral += radial_upper*arb(slope*(b-a)/subdivisions)
    return integral.upper()


def certified(data, indices, budget, target):
    ctx.prec = 112
    check_conditions(data)
    ball = GaussianBall()
    mass, panels, ends, _, _ = data
    print('Exact conditions (C1), (C2), (C3) and S4.2 passed', flush=True)
    print(f'Certified maximum tail mass: {ball.tail(mass[1])!s}; first knot: {mass[1]}', flush=True)
    total = arb(0)
    for index in indices:
        start = perf_counter()
        if index < 8:
            piece = CertifiedPiece(ball, mass, panels[index], *TIMES[index:index+2])
        else:
            t = TIMES[0 if index == 8 else 8]
            piece = CertifiedPiece(ball, mass, (ends[index-8],), t, t)
        result, leaves, evaluations = piece.integrate(budget)
        total += result
        print(f'Certified piece {index}: {result!s}; lower {outward_decimal(result, 15)}; '
              f'{leaves} leaves, {evaluations} evaluations; {perf_counter()-start:.3f} s', flush=True)
    print(f'Certified truncated subtotal: {total!s}', flush=True)
    if indices == list(range(10)):
        print(f'Certified lower bound on V: {outward_decimal(total, 15)}', flush=True)
        tail_upper = tail_integral_upper(ball, panels)
        upper = total.upper() + tail_upper
        print(f'Certified upper bound on the omitted tail: {outward_decimal(tail_upper, 15, upward=True)}', flush=True)
        print(f'Certified upper bound on V: {outward_decimal(upper, 15, upward=True)}', flush=True)
        primary = Q('51011210567/10000000000')
        for label, threshold in [('specified threshold', primary),
                                 ('5.164472 * D_upper', Q(5164472, 10**6)*DENOMINATOR_BOUND),
                                 ('5.164473 * D_upper', Q(5164473, 10**6)*DENOMINATOR_BOUND)]:
            comparison = 'VERIFIED' if total > arb(threshold) else 'FAIL TO VERIFY'
            print(f'{label}: {comparison}', flush=True)
        if target is not None:
            threshold = arb(target*DENOMINATOR_BOUND)
            if total > threshold:
                print(f'Requested target {target}: VERIFIED', flush=True)
            else:
                if upper < threshold:
                    print(f'Requested target {target}: full V is below its threshold with D_upper', flush=True)
                print(f'Requested target {target}: FAIL TO VERIFY', flush=True)
                return False
        else:
            return total > arb(primary)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--numerical', type=int, metavar='TIME_PIECES')
    parser.add_argument('--mutate', action='store_true')
    parser.add_argument('--pieces', type=int, nargs='+', default=list(range(10)), choices=range(10))
    parser.add_argument('--budget', type=Q, default=Q(24, 10**9), help='absolute enclosure tolerance per piece')
    parser.add_argument('--target', type=Q, help='required coefficient as a rational, e.g. 5164472/1000000')
    args = parser.parse_args()
    start = perf_counter()
    data = read_data(args.mutate)
    indices = sorted(set(args.pieces))
    if args.target is not None:
        require(args.numerical is None and indices == list(range(10)), 'A target requires a full certified run')
    passed = True
    if args.numerical is not None:
        numerical(data, args.numerical)
    else:
        require(args.budget > 0, 'Budget must be positive')
        try:
            passed = certified(data, indices, args.budget, args.target)
        except ValueError as error:
            passed = False
            print(f'FAIL TO VERIFY: {error}', flush=True)
    print(f'Elapsed {perf_counter() - start:.3f} s')
    return 0 if passed else 1


if __name__ == '__main__':
    raise SystemExit(main())
