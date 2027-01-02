"""Descartes census over the frozen C2 witness.

Sources the manuscript's claim that Descartes' rule does not saturate here.
Reads _floor_witness.txt (frozen) and recomputes, exactly, over Flammang's 97
polynomials:

    total roots (sum of degrees)          -> 1301
    positive real roots (Sturm, strict)   ->  1022   [matches PROBLEM.md]
    polynomials where the sign-change
      count STRICTLY exceeds the true
      positive-root count                 ->    64   [manuscript]
    non-squarefree polynomials            ->     0   [manuscript]

Also asserts Descartes' rule itself on every polynomial (v >= p and v - p even)
as a self-check on the sign-change counter.

Note on the record: PROBLEM.md's dead-end entry (ii) says "~66 polys have
complex pairs". That is an approximate figure for an ADJACENT quantity (having
a complex-conjugate pair), not for the bound being loose. The two coincide at
64 here because a real polynomial whose roots are all real saturates the rule.
The manuscript prints the directly relevant quantity, computed below.

Run:  python _descartes_census.py     (from c2_trace/)
"""
import os
import sys

from sympy import Integer, Poly, Symbol, oo, sign

WITNESS = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "_floor_witness.txt")


def load(path):
    """Parse the 'poly <i> lam <r> coeffs <c0> <c1> ...' lines, exact ints."""
    polys = []
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            if line.startswith("poly "):
                tail = line.split("coeffs")[1]
                polys.append([Integer(t) for t in tail.split()])
    if not polys:
        raise SystemExit("no 'poly' lines found in %s" % path)
    return polys


def sign_changes(coeffs):
    nz = [c for c in coeffs if c != 0]
    return sum(1 for a, b in zip(nz, nz[1:]) if sign(a) != sign(b))


def main():
    x = Symbol("x")
    polys = load(WITNESS)

    total_roots = 0
    positive_real = 0
    strictly_loose = 0
    non_squarefree = 0
    total_sign_changes = 0
    tight = 0

    for coeffs in polys:
        p = Poly(coeffs, x)
        total_roots += p.degree()

        # strict positive real roots, with multiplicity; drop a root at 0
        npos = p.count_roots(Integer(0), oo)
        if p.eval(0) == 0:
            npos -= p.count_roots(Integer(0), Integer(0))
        positive_real += npos

        v = sign_changes(coeffs)
        total_sign_changes += v
        # Descartes must hold; a failure here means the counter is wrong.
        if v < npos or (v - npos) % 2 != 0:
            raise AssertionError(
                "Descartes violated: sign changes %d, positive roots %d, "
                "coeffs %s" % (v, npos, coeffs))
        if v > npos:
            strictly_loose += 1
        else:
            tight += 1

        if p.gcd(p.diff(x)).degree() > 0:
            non_squarefree += 1

    print("polynomials                     %d" % len(polys))
    print("total roots (sum of degrees)    %d" % total_roots)
    print("total sign changes              %d" % total_sign_changes)
    print("positive real roots             %d" % positive_real)
    print("Descartes bound tight           %d of %d" % (tight, len(polys)))
    print("Descartes bound strictly loose  %d of %d" % (strictly_loose,
                                                        len(polys)))
    print("non-squarefree                  %d" % non_squarefree)

    expected = {"polys": 97, "total": 1301, "signch": 1300, "pos": 1022,
                "tight": 33, "loose": 64, "nonsqf": 0}
    got = {"polys": len(polys), "total": total_roots,
           "signch": total_sign_changes, "pos": positive_real,
           "tight": tight, "loose": strictly_loose,
           "nonsqf": non_squarefree}
    if got != expected:
        print("\nMISMATCH against the frozen figures:")
        for k in expected:
            if got[k] != expected[k]:
                print("  %-8s expected %s, got %s" % (k, expected[k], got[k]))
        return 1
    print("\nALL FIGURES MATCH the frozen record and the manuscript.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
