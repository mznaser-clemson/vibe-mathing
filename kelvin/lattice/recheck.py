"""Independent exact recheck from sections 1–3 and two literal data lists."""

import argparse
import ast
from array import array
from base64 import b64decode
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import sys
from time import perf_counter
from zlib import decompressobj


SCALE = 10**10
DEADLINE = 595
DATA = Path(__file__).resolve().parent / 'certificate.py'
SUPERBASE = tuple((x, y, x * y) for x, y in product((1, -1), repeat=2))
AXES = tuple(tuple(int(i == j) for i in range(3)) for j in range(3))
EDGES = tuple(combinations(range(4), 2))
CHARACTERS = (tuple(range(4)),) + EDGES
SUPPORTS = tuple((i,) for i in range(4)) + tuple((0, i) for i in range(1, 4))
SLOTS = tuple(combinations(range(3), 2))
ORTHANTS = tuple((AXES[0], (0, y, 0), (0, 0, z)) for y, z in product((1, -1), repeat=2))


class Rejected(ValueError):
    pass


def require(test, explanation):
    if not test:
        raise Rejected(explanation)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(k, row):
    return tuple(k * x for x in row)


def dot(row, ray):
    x, y, z = row
    r, s, t = ray
    return x * r + y * s + z * t


def outer(row):
    x, y, z = row
    return x*x, y*y, z*z, y*z, z*x, x*y


def det(entries):
    a, b, c, d, e, f = entries
    return a*b*c + 2*d*e*f - a*d*d - b*e*e - c*f*f


def edge_ray(edge):
    i, j = edge
    return tuple((x - y) // 2 for x, y in zip(SUPERBASE[i], SUPERBASE[j]))


def read_data():
    assignments = ast.parse(DATA.read_text(encoding='utf-8')).body
    require(len(assignments) == 2, 'Expected two literal assignments')
    result = {}
    for statement in assignments:
        require(isinstance(statement, ast.Assign) and len(statement.targets) == 1
                and isinstance(statement.targets[0], ast.Name), 'Expected a literal assignment')
        result[statement.targets[0].id] = ast.literal_eval(statement.value)
    require(result.keys() == {'items', 'trees'}, 'Unexpected literal names')
    require(all(isinstance(value, list) for value in result.values()), 'Expected two lists')
    return result['items'], result['trees']


def test_geometry():
    walks = SUPERBASE + tuple(scale(2, row) for row in AXES)
    odd = tuple(tuple(r for r, support in enumerate(SUPPORTS)
                      if len(set(character).intersection(support)) % 2)
                for character in CHARACTERS)
    lines = tuple((walks[w], classes) for classes in odd for w in classes)
    frames = [(AXES[i:] + AXES[:i], odd[0]) for i in range(3)]
    for edge, classes in zip(EDGES, odd[1:]):
        k, l = sorted(set(range(4)).difference(edge))
        frames.append(((edge_ray(edge), scale(Q(1, 2), SUPERBASE[k]),
                        scale(Q(1, 2), SUPERBASE[l])), classes))
    return walks, lines, frames


def bernstein_check(coefficients):
    """Use integer multiples of Bernstein coefficients on each interval."""
    from math import lcm

    denominator = lcm(*(x.denominator for x in coefficients))
    pending = [(tuple(int(denominator * x) for x in coefficients), 0)]
    deepest = 0
    while pending:
        (a, b, c, d), depth = pending.pop()
        deepest = max(deepest, depth)
        require(min(a, d) >= 0, 'Negative endpoint of plane polynomial (1)')
        if min(b, c) >= 0:
            continue
        require(depth < 128, 'Unresolved Bernstein subdivision')
        ab, bc, cd = a+b, b+c, c+d
        abc, bcd = ab+bc, bc+cd
        center = abc+bcd
        pending.extend((((8*a, 4*ab, 2*abc, center), depth+1),
                        ((center, 2*bcd, 4*cd, 8*d), depth+1)))
    return deepest


def plane_conditions(g, t, a, lam):
    require(0 < g < 1 and abs(t) < 1 and abs(a) < 1 and lam > 0,
            'Invalid plane parameters')
    d, big_d = lam**2 / (1-a*a), 1 / (1-t*t)
    c, v = lam / (1+abs(a)), g / (1+abs(t))
    require(d >= big_d and c > v, 'Plane preconditions fail')
    e = 2*g*d*big_d / (d+big_d)
    i, j = 2*c-1-g, 2*v-g
    return bernstein_check((3*i*d, j*d+i*e+i*d-c*c,
                            i*e+j*d+j*e-2*c*v, 3*(j*e-v*v)))


def norm_forms(s, family, x, y):
    if family == 0:
        return scale(2/(1-s), x), scale(2/(1+s), y)
    u = scale(1/(1-s), add(x, y))
    v = scale(1/(1+s), add(x, scale(-1, y)))
    return add(u, v), add(u, scale(-1, v))


def plane_rows(zxy, g, t, family, a, lam, weight, stats):
    z, x, y = zxy
    raw = [scale(lam, row) for row in norm_forms(a, family, x, y)]
    raw.extend(add(z, scale(sign*g, row))
               for row in norm_forms(t, family, x, y) for sign in (1, -1))
    raw.append(scale(1+g, z))
    factor = weight / (1+g)
    weighted = [scale(factor, row) for row in raw]
    stats['half_integer_ties'] += sum(value.denominator == 2
                                      for row in weighted for value in row)
    return tuple(tuple(round(value) for value in row) for row in weighted)


def cone_check(matrix, line_rows, plane_groups, stats, deadline):
    a, b, c, d, e, f = matrix
    matrix_rows = ((a, f, e), (f, b, d), (e, d, c))
    allowance = (len(plane_groups)+1) // 2
    memo = {}

    def ray_data(ray):
        if ray not in memo:
            norm = sum(map(abs, ray))
            charge = allowance*norm + sum(abs(dot(row, ray)) for row in line_rows)
            charge += sum(max(abs(dot(row, ray)) for row in group) for group in plane_groups)
            image = tuple(dot(row, ray) for row in matrix_rows)
            require(charge*charge <= SCALE*dot(image, ray), f'Wall diagonal at ray {ray}')
            memo[ray] = charge, image, norm
        return memo[ray]

    pending = [(rays, 0) for rays in ORTHANTS]
    while pending:
        if perf_counter() >= deadline:
            raise Rejected('Computation timed out in cone check')
        rays, depth = pending.pop()
        stats['cones'] += 1
        stats['cone_depth'] = max(stats['cone_depth'], depth)
        values = tuple(ray_data(ray) for ray in rays)
        worst = None
        longest = -1
        common_norm = max(value[2] for value in values)
        for i, j in SLOTS:
            left, image, left_norm = values[i]
            right, _, right_norm = values[j]
            if left*right <= SCALE*dot(image, rays[j]):
                continue
            distance = sum((x*(common_norm//left_norm) - y*(common_norm//right_norm))**2
                           for x, y in zip(rays[i], rays[j]))
            if distance > longest:
                longest = distance
                worst = i, j, left_norm, right_norm
        if worst is not None:
            i, j, left_norm, right_norm = worst
            require(depth < 128, f'Unresolved cone pair {rays[i]}, {rays[j]}')
            norm = max(left_norm, right_norm)
            require(norm % min(left_norm, right_norm) == 0, 'Nonintegral ray equalization')
            middle = add(scale(norm//left_norm, rays[i]), scale(norm//right_norm, rays[j]))
            pending.append((rays[:i] + (middle,) + rays[i+1:], depth+1))
            pending.append((rays[:j] + (middle,) + rays[j+1:], depth+1))


def integral_list(value, length):
    return (isinstance(value, (tuple, list)) and len(value) == length
            and all(type(entry) is int for entry in value))


def wall_item(item, geometry, checked_planes, stats, deadline):
    walks, lines, frames = geometry
    if type(item) is int:
        require(0 <= item < len(walks), 'Invalid bare line index')
        stats['bare'] += 1
        return scale(SCALE, outer(walks[item])), SCALE

    require(isinstance(item, (tuple, list)) and len(item) == 3, 'Invalid composite entry')
    weights, planes, matrix = item
    require(integral_list(weights, len(lines)) and min(weights) >= 0, 'Invalid line weights')
    require(integral_list(matrix, 6), 'Invalid matrix storage')
    a, b, _, _, _, f = matrix
    require(a > 0 and a*b-f*f > 0 and det(matrix) > 0, 'Composite matrix not positive definite')
    require(isinstance(planes, (tuple, list)), 'Invalid plane list')
    line_rows = [[] for _ in walks]
    plane_groups = [[] for _ in walks]
    total = sum(weights)
    for (walk, classes), weight in zip(lines, weights):
        if weight:
            for r in classes:
                line_rows[r].append(scale(weight, walk))
    for plane in planes:
        require(integral_list(plane, 7), 'Invalid plane tuple')
        frame, hundred_complement, hundred_t, family, hundred_a, million_lam, weight = plane
        require(0 <= frame < len(frames) and family in (0, 1) and weight >= 0,
                'Invalid frame, family or plane weight')
        g, t = 1-Q(hundred_complement, 100), Q(hundred_t, 100)
        a, lam = Q(hundred_a, 100), Q(million_lam, 10**6)
        parameters = (g, t, a, lam)
        if parameters not in checked_planes:
            checked_planes[parameters] = plane_conditions(*parameters)
        if not weight:
            stats['zero_plane_weights'] += 1
            continue
        total += weight
        zxy, classes = frames[frame]
        rows = plane_rows(zxy, g, t, family, a, lam, weight, stats)
        for r in classes:
            plane_groups[r].append(rows)
    require(total > 0, 'Nonpositive total weight')
    for r, (rows, groups) in enumerate(zip(line_rows, plane_groups)):
        try:
            cone_check(matrix, rows, groups, stats, deadline)
        except Rejected as error:
            raise Rejected(f'class {r}: {error}') from error
    return tuple(matrix), total


def verify_walls(items, deadline, change=False):
    start = perf_counter()
    geometry = test_geometry()
    checked_planes = {}
    stats = Counter()
    answer = []
    changed = False
    for index, item in enumerate(items):
        if change and type(item) is not int and not changed:
            weights, planes, matrix = item
            weights = list(weights)
            print(f'Control certificate {index}, line weight 0: {weights[0]} -> {weights[0]+SCALE**2}',
                  flush=True)
            weights[0] += SCALE**2
            item = (weights, planes, matrix)
            changed = True
        try:
            answer.append(wall_item(item, geometry, checked_planes, stats, deadline))
        except Rejected as error:
            raise Rejected(f'wall certificate {index}: {error}') from error
    require(not change or changed, 'Control found no composite entry')
    print(f'{len(answer)} wall certificates pass ({perf_counter()-start:.3f}s); '
          f'bare={stats["bare"]}, plane parameters={len(checked_planes)}, '
          f'Bernstein depth={max(checked_planes.values(), default=0)}, '
          f'cone visits={stats["cones"]}, cone depth={stats["cone_depth"]}, '
          f'half-integer ties={stats["half_integer_ties"]}, '
          f'zero-weight planes={stats["zero_plane_weights"]}', flush=True)
    return answer


def root_orders():
    relabelings = tuple(permutations(range(4)))
    representatives = []
    covered = set()
    for order in permutations(EDGES):
        if order in covered:
            continue
        orbit = {tuple(tuple(sorted((labels[i], labels[j]))) for i, j in order)
                 for labels in relabelings}
        require(len(orbit) == 24 and not covered.intersection(orbit), 'Unexpected order orbit')
        representatives.append(order)
        covered.update(orbit)
    require(len(covered) == 720 and len(representatives) == 30, 'Wrong orbit enumeration')
    return representatives


def vertex(entries, power):
    return entries, power, det(entries)


def root_vertices(order):
    accum = (0,)*6
    vertices = []
    for rank, edge in enumerate(order, 1):
        accum = add(accum, outer(edge_ray(edge)))
        require(60 % rank == 0, 'Nonintegral root vertex')
        vertices.append(vertex(scale(60//rank, accum), 0))
    return tuple(vertices)


def midpoint(left, right):
    a, pa, _ = left
    b, pb, _ = right
    power = max(pa, pb)
    da, db = power-pa, power-pb
    entries = tuple((x << da) + (y << db) for x, y in zip(a, b))
    return vertex(entries, power+1)


def decode(encoded):
    raw = b64decode(encoded, validate=True)
    inflater = decompressobj()
    binary = inflater.decompress(raw) + inflater.flush()
    require(inflater.eof and not inflater.unused_data and not inflater.unconsumed_tail,
            'Incomplete or trailing zlib data')
    require(len(binary) % 2 == 0, 'Truncated signed 16-bit code')
    codes = array('h')
    require(codes.itemsize == 2, 'Platform signed short is not 16 bits')
    codes.frombytes(binary)
    if sys.byteorder != 'little':
        codes.byteswap()
    return codes


def leaf_test(vertices, coefficients, left_factor):
    u, v, w, x, y, z, right_factor = coefficients
    for slot, ((a, b, c, d, e, f), _, determinant) in enumerate(vertices):
        trace = u*a + v*b + w*c + x*d + y*e + z*f
        if trace < 0 or determinant < 0 or left_factor*trace**3 > right_factor*determinant:
            return slot, trace, determinant
    return None


def verify_tree(codes, root, index, coefficients, left_factor, deadline, change=False):
    if change:
        require(index == 0 and len(codes) > 21 and codes[21] == 7,
                'Unexpected tree control fixture')
        print('Control root 0, code 21: 7 -> 0', flush=True)
        codes[21] = 0
    stack = [(root, 0)]
    leaves = deepest = 0
    for position, code in enumerate(codes):
        require(stack, f'root {index}: trailing code at position {position}')
        simplex, depth = stack.pop()
        if position % 4096 == 0:
            require(perf_counter() < deadline, f'Timeout at root {index}, code {position}')
        if code < 0:
            i, j = divmod(-code, 6)
            require(0 <= i < j < 6, f'root {index}: invalid split {code} at {position}')
            middle = midpoint(simplex[i], simplex[j])
            stack.append((simplex[:j] + (middle,) + simplex[j+1:], depth+1))
            stack.append((simplex[:i] + (middle,) + simplex[i+1:], depth+1))
            continue

        require(code < len(coefficients), f'root {index}: invalid item {code} at {position}')
        failure = leaf_test(simplex, coefficients[code], left_factor)
        if failure:
            slot, trace, determinant = failure
            raise Rejected(f'root {index}, code {position}, leaf {leaves}, depth {depth}, '
                           f'item {code}, slot {slot}: (8) fails (trace={trace}, det={determinant})')
        leaves += 1
        deepest = max(deepest, depth)

    require(not stack, f'root {index}: premature end with {len(stack)} pending nodes')
    require(leaves and len(codes) == 2*leaves-1, f'root {index}: wrong full binary tree size')
    return leaves, deepest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--walls', action='store_true', help='verify only wall certificates')
    parser.add_argument('--roots', nargs='+', type=int, help='zero-based root indices (default: all)')
    parser.add_argument('--target', type=int, default=5289, help='numerator over 1000')
    parser.add_argument('--control', choices=('certificate', 'tree'))
    options = parser.parse_args()
    start = perf_counter()
    deadline = start + DEADLINE
    require(options.target > 0, 'Target must be positive')
    items, trees = read_data()
    checked_items = verify_walls(items, deadline, change=options.control == 'certificate')
    if options.walls or options.control == 'certificate':
        return
    orders = root_orders()
    require(len(orders) == len(trees), 'Expected one tree per representative')
    selected = options.roots if options.roots is not None else range(len(orders))
    require(len(set(selected)) == len(selected), 'Duplicate root index')
    require(options.control != 'tree' or 0 in selected, 'Tree control requires root 0')
    left_factor = options.target**6 * SCALE**3
    coefficients = [(a, b, c, 2*d, 2*e, 2*f, 12**3*16*1000**6*weight**6)
                    for (a, b, c, d, e, f), weight in checked_items]
    total = maximum = 0
    for index in selected:
        require(0 <= index < len(orders), f'Invalid root index {index}')
        begin = perf_counter()
        leaves, depth = verify_tree(decode(trees[index]), root_vertices(orders[index]), index,
                                    coefficients, left_factor, deadline,
                                    change=options.control == 'tree' and index == 0)
        total += leaves
        maximum = max(maximum, depth)
        order = ' '.join(f'{i}{j}' for i, j in orders[index])
        print(f'root {index:02d} [{order}]: {leaves} leaves, {6*leaves} checks, '
              f'depth {depth}, {perf_counter()-begin:.3f}s', flush=True)
    print(f'{len(selected)} roots, {total} leaves, {6*total} vertex checks, '
          f'max depth {maximum}; elapsed {perf_counter()-start:.3f}s', flush=True)
    print(f'Verified exact leaf inequalities at {options.target} / 1000', flush=True)


if __name__ == '__main__':
    try:
        main()
    except Rejected as error:
        print(f'REJECTED: {error}', file=sys.stderr, flush=True)
        sys.exit(1)
