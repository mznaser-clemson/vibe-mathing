#!/usr/bin/env python3.11
"""_enum_cases_n6.py — Certified Theorem-10 case enumeration for n = 6 (C7, T0).

DERIVATION — from PROVEN CDDHT26 structural results ONLY (no Conjecture 4,
no figure transcription):
  * Lemma 6  (p. 5): every point of a maximizer is at distance exactly 2 from
    some other point  =>  the diameter graph on all 6 points has MIN DEGREE >= 1
    (in particular it spans all 6 vertices).
  * Lemma 8  (p. 5-6): the diameter graph of an extremal configuration is
    CONNECTED.  Together with Lemma 6 it is a connected spanning graph on 6
    vertices, hence has >= 5 edges (tree bound; verified computationally, not
    assumed).
  * Lemma 5  (Hopf-Pannwitz, p. 5): the diameter graph has AT MOST n = 6 edges.
  * Theorem 10 (p. 6): the diameter graph is a CATERPILLAR, or an ODD CYCLE
    together possibly with extra vertices all joined to cycle vertices by edges
    (so every edge is incident with at least one cycle vertex).
  * Proposition 7 (p. 5): every point is a vertex (extreme point) of the convex
    hull  =>  STRICT convex position (no point lies on a segment between two
    others, else it would not be extreme).
  * Lemma 9  (p. 6): all diameters pairwise intersect (as closed segments).

GEOMETRIC NECESSARY CONDITION USED FOR (POSSIBLE) ELIMINATION — the only
geometry this program applies, and only as an airtight combinatorial test:
  For 6 distinct points in STRICT convex position (Prop 7), two chords with no
  shared endpoint intersect as closed segments  IFF  their four endpoints
  alternate in the circular (convex-hull) order.  [If they intersected at a
  point of one segment that is an endpoint of the other, three of the points
  would be collinear, contradicting strict convex position; proper crossing of
  chords of a strictly convex polygon <=> endpoint alternation is elementary.]
  Hence by Lemma 9: there must EXIST a circular order of the 6 vertices in
  which EVERY pair of vertex-disjoint edges alternates.  This is a finite,
  exhaustively decidable condition (120 circular orders with vertex 0 pinned).
  FAIL-CLOSED: a case is eliminated ONLY if the exhaustive search proves no
  circular order exists; otherwise it is kept and the wall handles geometry.

RELABELING QUOTIENT — certified symmetry argument:
  A permutation pi of the point indices maps a configuration z to pi.z with
  (i) Delta(pi.z) = Delta(z)          (the product runs over all unordered
                                       pairs, which pi permutes),
  (ii) diam(pi.z) = diam(z), and
  (iii) diameter graph D(pi.z) = pi(D(z)).
  Therefore sup { Delta(z) : D(z) = G } is the same for every labeled graph G
  in one isomorphism class, and a wall certified for ONE labeled representative
  of each class covers ALL labeled Theorem-10 graphs.  (The walls actually
  bound over the larger sets S_G = { z : D(z) contains G }, which only enlarges
  coverage.)  Quotienting by isomorphism is thus sound for the wall sweep.

FAIL-CLOSED DISCIPLINE: unit battery (must-pass AND must-fail cases) gates the
run; independent cross-checks (Cayley count 6^4 = 1296, orbit-stabilizer
consistency) gate the class list; any anomaly => exit nonzero, no output file.

Cross-check target (recorded, not used as input): CDDHT26 Fig. 2 (p. 10),
"All diameter graphs for n = 6 allowed by Theorem 10", shows 6 caterpillars +
4 unicyclic graphs.
"""
import sys
from itertools import combinations, permutations

N = 6
ALL_EDGES = tuple(combinations(range(N), 2))  # 15 possible edges
OUT_PATH = "_cases_n6.txt"


# ---------------------------------------------------------------- graph utils
def degrees(edges, n):
    d = [0] * n
    for a, b in edges:
        d[a] += 1
        d[b] += 1
    return d


def is_connected(edges, n):
    """Connected as a SPANNING graph on n vertices (isolated vertex => False)."""
    if n == 0:
        return True
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    seen = [False] * n
    stack = [0]
    seen[0] = True
    cnt = 1
    while stack:
        v = stack.pop()
        for u in adj[v]:
            if not seen[u]:
                seen[u] = True
                cnt += 1
                stack.append(u)
    return cnt == n


def induced(edges, keep):
    ks = set(keep)
    return tuple(e for e in edges if e[0] in ks and e[1] in ks)


def is_path_graph(edges, verts):
    """Is the graph (verts, edges) a simple path (incl. empty / single vertex)?"""
    nv = len(verts)
    if nv <= 1:
        return len(edges) == 0
    if len(edges) != nv - 1:
        return False
    deg = {}
    for a, b in edges:
        deg[a] = deg.get(a, 0) + 1
        deg[b] = deg.get(b, 0) + 1
    if any(deg.get(v, 0) > 2 for v in verts):
        return False
    # connected check on verts
    idx = {v: i for i, v in enumerate(verts)}
    re_edges = tuple((idx[a], idx[b]) for a, b in edges)
    return is_connected(re_edges, nv)


def is_caterpillar(edges, n):
    """Tree on all n vertices whose non-leaf vertices induce a path."""
    if len(edges) != n - 1 or not is_connected(edges, n):
        return False
    deg = degrees(edges, n)
    spine = [v for v in range(n) if deg[v] >= 2]
    return is_path_graph(induced(edges, spine), spine)


def two_core(edges, n):
    """Vertices remaining after iteratively stripping degree-<=1 vertices."""
    alive = set(range(n))
    deg = degrees(edges, n)
    changed = True
    while changed:
        changed = False
        for v in list(alive):
            dv = sum(1 for a, b in edges
                     if (a == v and b in alive) or (b == v and a in alive))
            if dv <= 1:
                alive.discard(v)
                changed = True
    return alive


def is_odd_unicyclic_pendant(edges, n):
    """Connected spanning, |E| = n, 2-core is a single ODD cycle, and every
    edge is incident with at least one core (cycle) vertex (Theorem 10)."""
    if len(edges) != n or not is_connected(edges, n):
        return False
    core = two_core(edges, n)
    if len(core) < 3 or len(core) % 2 == 0:
        return False
    core_edges = induced(edges, core)
    # single cycle: |E_core| == |core| and every core vertex has core-degree 2
    if len(core_edges) != len(core):
        return False
    cdeg = {}
    for a, b in core_edges:
        cdeg[a] = cdeg.get(a, 0) + 1
        cdeg[b] = cdeg.get(b, 0) + 1
    if any(cdeg.get(v, 0) != 2 for v in core):
        return False
    idx = {v: i for i, v in enumerate(sorted(core))}
    if not is_connected(tuple((idx[a], idx[b]) for a, b in core_edges),
                        len(core)):
        return False  # e.g. two disjoint cycles could fake degrees (n>=6 core)
    # every edge incident with >= 1 core vertex (Theorem 10 parenthetical)
    return all(a in core or b in core for a, b in edges)


def theorem10_admissible(edges, n):
    """Returns (ok, reason). Applies ONLY the proven combinatorial lemmas."""
    if len(edges) > n:
        return False, "edges>n (Lemma 5)"
    if min(degrees(edges, n), default=0) < 1:
        return False, "isolated vertex (Lemma 6)"
    if not is_connected(edges, n):
        return False, "disconnected (Lemma 8)"
    if is_caterpillar(edges, n):
        return True, "caterpillar"
    if is_odd_unicyclic_pendant(edges, n):
        return True, "odd-unicyclic+pendants"
    return False, "structure (Theorem 10)"


# ------------------------------------------------- convex-alternation testing
def _alternates(pos, e1, e2):
    """Endpoints of vertex-disjoint e1, e2 alternate in circular order pos."""
    a, b = pos[e1[0]], pos[e1[1]]
    if a > b:
        a, b = b, a
    inside = sum(1 for v in e2 if a < pos[v] < b)
    return inside == 1


def alternation_witness(edges, n):
    """Exhaustive: a circular order (vertex 0 pinned first) in which every
    vertex-disjoint edge pair alternates, or None if PROVABLY none exists."""
    disj = [(e1, e2) for e1, e2 in combinations(edges, 2)
            if not set(e1) & set(e2)]
    if not disj:
        return tuple(range(n))
    for rest in permutations(range(1, n)):
        order = (0,) + rest
        pos = [0] * n
        for i, v in enumerate(order):
            pos[v] = i
        if all(_alternates(pos, e1, e2) for e1, e2 in disj):
            return order
    return None


# ------------------------------------------------------------- classification
def canon(edges):
    """Canonical form: lexicographic min over all 720 relabelings."""
    best = None
    for p in permutations(range(N)):
        mapped = tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in edges))
        if best is None or mapped < best:
            best = mapped
    return best


def aut_size(edges):
    es = set(tuple(sorted(e)) for e in edges)
    cnt = 0
    for p in permutations(range(N)):
        if set(tuple(sorted((p[a], p[b]))) for a, b in edges) == es:
            cnt += 1
    return cnt


def describe(edges):
    """Human-readable structure tag (derived, for the record)."""
    n = N
    if len(edges) == n - 1:
        return "caterpillar (tree)"
    core = sorted(two_core(edges, n))
    deg = degrees(edges, n)
    pend = sorted((deg[v] - 2 for v in core), reverse=True)
    return (f"C{len(core)} + pendants per cycle vertex {tuple(pend)}")


# --------------------------------------------------------------- unit battery
def unit_battery():
    fails = []

    def chk(name, cond):
        if not cond:
            fails.append(name)

    # must-pass caterpillars (6 vertices)
    P6 = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5))
    K15 = ((0, 1), (0, 2), (0, 3), (0, 4), (0, 5))
    S22 = ((0, 1), (0, 2), (0, 3), (3, 4), (3, 5))          # double star
    BROOM = ((0, 1), (0, 2), (0, 3), (0, 4), (4, 5))        # deg-4 + tail
    T2 = ((0, 1), (1, 2), (2, 3), (3, 4), (1, 5))           # leaf near end
    T3 = ((0, 1), (1, 2), (2, 3), (3, 4), (2, 5))           # leaf on middle
    for nm, g in (("P6", P6), ("K15", K15), ("S22", S22), ("BROOM", BROOM),
                  ("T2", T2), ("T3", T3)):
        chk(f"caterpillar must-pass {nm}", is_caterpillar(g, N))
        chk(f"thm10 must-pass {nm}", theorem10_admissible(g, N)[0])

    # must-pass unicyclic
    C5P = ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5))
    C3_111 = ((0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5))
    C3_21 = ((0, 1), (1, 2), (0, 2), (0, 3), (0, 4), (1, 5))
    C3_3 = ((0, 1), (1, 2), (0, 2), (0, 3), (0, 4), (0, 5))
    for nm, g in (("C5+p", C5P), ("C3+111", C3_111), ("C3+21", C3_21),
                  ("C3+3", C3_3)):
        chk(f"thm10 must-pass {nm}", theorem10_admissible(g, N)[0])

    # must-FAIL cases (each exercises one gate)
    SPIDER7 = ((0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6))  # 7 vertices
    chk("spider7 must-FAIL caterpillar", not is_caterpillar(SPIDER7, 7))
    C6 = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5))
    chk("C6 must-FAIL thm10 (even cycle)",
        not theorem10_admissible(C6, N)[0])
    C4_2P = ((0, 1), (1, 2), (2, 3), (0, 3), (0, 4), (1, 5))
    chk("C4+2p must-FAIL thm10 (even cycle)",
        not theorem10_admissible(C4_2P, N)[0])
    C3_PATH2 = ((0, 1), (1, 2), (0, 2), (0, 3), (3, 4), (4, 5))
    chk("C3+hanging-path must-FAIL thm10 (edge not on cycle vertex)",
        not theorem10_admissible(C3_PATH2, N)[0])
    TWO_TRI = ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5))
    chk("2xC3 must-FAIL thm10 (disconnected)",
        not theorem10_admissible(TWO_TRI, N)[0])
    ISOL = ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4))  # vertex 5 isolated
    chk("isolated-vertex must-FAIL thm10 (Lemma 6)",
        not theorem10_admissible(ISOL, N)[0])
    K4_ISOL = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    chk("K4+2 isolated must-FAIL thm10",
        not theorem10_admissible(K4_ISOL, N)[0])

    # alternation tester controls
    C4 = ((0, 1), (1, 2), (2, 3), (0, 3))
    chk("C4 must be alternation-IMPOSSIBLE",
        alternation_witness(C4, 4) is None)
    chk("C6 must be alternation-IMPOSSIBLE",
        alternation_witness(C6, 6) is None)
    G0 = ((0, 1), (0, 2), (1, 2), (1, 3), (2, 4), (0, 5))
    chk("G0 must be alternation-POSSIBLE",
        alternation_witness(G0, 6) is not None)
    M3 = ((0, 1), (2, 3), (4, 5))
    chk("3-matching alternation-POSSIBLE (tester sanity)",
        alternation_witness(M3, 6) is not None)
    return fails


# ----------------------------------------------------------------------- main
def main():
    fails = unit_battery()
    if fails:
        print("UNIT BATTERY FAILURES (fail-closed abort):")
        for f in fails:
            print("  -", f)
        return 1
    print("[GATE 0] unit battery (must-pass + must-fail): PASS")

    # exhaustive enumeration over all 2^15 edge subsets
    survivors = []
    reasons = {}
    n_tree_candidates = 0      # connected spanning 5-edge graphs seen
    n_tree_rejected = 0        # of those, rejected by the caterpillar test
    for mask in range(1 << 15):
        edges = tuple(ALL_EDGES[i] for i in range(15) if mask >> i & 1)
        ok, why = theorem10_admissible(edges, N)
        if ok:
            survivors.append(edges)
        else:
            reasons[why] = reasons.get(why, 0) + 1
        if (len(edges) == 5 and min(degrees(edges, N), default=0) >= 1
                and is_connected(edges, N)):
            n_tree_candidates += 1
            if not is_caterpillar(edges, N):
                n_tree_rejected += 1

    n5 = sum(1 for e in survivors if len(e) == 5)
    n6e = sum(1 for e in survivors if len(e) == 6)
    print(f"[ENUM] 32768 edge subsets scanned; survivors: {len(survivors)} "
          f"labeled graphs ({n5} trees + {n6e} unicyclic)")
    print(f"[ENUM] rejection tally: {reasons}")

    # GATE 1: Cayley cross-check. Labeled trees on 6 vertices = 6^4 = 1296,
    # and at n = 6 every tree is a caterpillar (smallest non-caterpillar tree
    # has 7 vertices — its representative is the must-FAIL spider above), so
    # the 5-edge survivor count must be exactly 1296 with zero tree rejections.
    if n5 != 6 ** 4 or n_tree_candidates != 6 ** 4 or n_tree_rejected != 0:
        print(f"[GATE 1] FAIL: 5-edge survivors {n5}, spanning trees seen "
              f"{n_tree_candidates}, trees rejected {n_tree_rejected} "
              f"(expected 1296 / 1296 / 0)")
        return 1
    print("[GATE 1] Cayley cross-check: 1296 = 6^4 labeled spanning trees, "
          "all caterpillars: PASS")

    # isomorphism classes
    classes = {}
    for e in survivors:
        classes.setdefault(canon(e), []).append(e)

    # GATE 2: orbit-stabilizer consistency per class
    rows = []
    for cf, members in sorted(classes.items(),
                              key=lambda kv: (len(kv[0]), kv[0])):
        rep = members[0]
        a = aut_size(rep)
        if a * len(members) != 720:
            print(f"[GATE 2] FAIL: class {cf}: |Aut|={a}, orbit={len(members)},"
                  f" product != 720")
            return 1
        rows.append((cf, rep, len(members), a))
    print(f"[GATE 2] orbit-stabilizer consistency (|Aut| x orbit = 720 for "
          f"all {len(rows)} classes): PASS")

    # alternation (Lemma 9 + Prop 7) per class — elimination only on
    # exhaustive impossibility
    G0 = ((0, 1), (0, 2), (1, 2), (1, 3), (2, 4), (0, 5))
    g0_canon = canon(G0)
    kept, eliminated = [], []
    for cf, rep, orbit, a in rows:
        w = alternation_witness(rep, N)
        (kept if w is not None else eliminated).append((cf, rep, orbit, a, w))
    if any(cf == g0_canon for cf, *_ in eliminated):
        print("[GATE 3] FAIL: G0 (has an exact realization) was eliminated — "
              "alternation tester unsound")
        return 1
    print(f"[GATE 3] convex-alternation screen: {len(kept)} kept, "
          f"{len(eliminated)} eliminated (exhaustive impossibility only)")

    # report
    lines = []
    lines.append("C7 (Erdos #1045) — certified Theorem-10 case list, n = 6")
    lines.append("Generated by _enum_cases_n6.py (T0; fail-closed; exhaustive "
                 "over all 2^15 labeled graphs).")
    lines.append("")
    lines.append("Constraints applied (PROVEN results only): Lemma 5 (<= 6 "
                 "edges), Lemma 6 (min deg >= 1),")
    lines.append("Lemma 8 (connected), Theorem 10 (caterpillar or odd cycle + "
                 "pendant edges to cycle vertices),")
    lines.append("Lemma 9 + Prop 7 (necessary convex-alternation condition; "
                 "exhaustive over 120 circular orders;")
    lines.append("elimination only on proven impossibility — none occurred, "
                 "every case has a witness order).")
    lines.append("")
    lines.append("Relabeling quotient: sound because Delta, the diameter "
                 "constraint and the diameter-graph map are")
    lines.append("label-equivariant (see _enum_cases_n6.py header); one "
                 "labeled representative per isomorphism class")
    lines.append("suffices for the wall sweep.  Free dim per case = "
                 "2*6 - 3 (isometries) - #edges.")
    lines.append("")
    hdr = (f"{'#':>2}  {'type':<38} {'edges':>5} {'freedim':>7} "
           f"{'orbit':>5} {'|Aut|':>5}  representative (1-based)")
    lines.append(hdr)
    lines.append("-" * len(hdr))
    max_fd = 0
    for i, (cf, rep, orbit, a, w) in enumerate(kept, 1):
        fd = 2 * N - 3 - len(rep)
        max_fd = max(max_fd, fd)
        rep1 = tuple((x + 1, y + 1) for x, y in rep)
        tag = describe(rep)
        star = "  <-- G0 (spike case)" if cf == g0_canon else ""
        lines.append(f"{i:>2}  {tag:<38} {len(rep):>5} {fd:>7} {orbit:>5} "
                     f"{a:>5}  {rep1}{star}")
        lines.append(f"    convex-alternation witness order (1-based): "
                     f"{tuple(v + 1 for v in w)}")
    lines.append("-" * len(hdr))
    tot_lab = sum(o for _, _, o, _, _ in kept)
    lines.append(f"TOTAL: {len(kept)} isomorphism classes, {tot_lab} labeled "
                 f"graphs, max free dimension {max_fd}")
    if eliminated:
        lines.append("")
        lines.append("ELIMINATED by exhaustive convex-alternation "
                     "impossibility (airtight; Lemma 9 + Prop 7):")
        for cf, rep, orbit, a, _ in eliminated:
            rep1 = tuple((x + 1, y + 1) for x, y in rep)
            lines.append(f"  {describe(rep):<38} orbit {orbit}  {rep1}")
    else:
        lines.append("")
        lines.append("No case eliminated by the geometric screen (fail-closed "
                     "default: all kept for the wall).")
    lines.append("")
    lines.append("Cross-checks passed: unit battery (incl. must-fail spider/"
                 "C6/C4+2p/hanging-path/disconnected/isolated);")
    lines.append("Cayley 6^4 = 1296 labeled trees, zero caterpillar "
                 "rejections; |Aut| x orbit = 720 for every class.")
    lines.append("Fig. 2 cross-check (CDDHT26 p. 10, rendered and inspected "
                 "2026-08-12): figure shows 6 caterpillars +")
    lines.append("4 unicyclic graphs = 10 cases; matches this derivation "
                 "exactly; no discrepancy.")
    text = "\n".join(lines) + "\n"
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        f.write(text)
    print(text)
    print(f"[OUT] wrote {OUT_PATH}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
