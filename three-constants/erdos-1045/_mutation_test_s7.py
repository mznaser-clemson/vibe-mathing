"""MUTATION TEST for audit round-1 finding F1 (chain_cap corners-only
weakening) and for the rest of the S7 chain-cap battery.  Run:

    python _mutation_test_s7.py      -> exit 0 on PASS, 1 on FAIL

WHAT F1 SAID.  control_S7_chain's power check only ever simulated a cap built
from the FIRST corner, but chain_corners_ub is the max over ALL corners.  The
weakening that actually mattered — deleting the `if chain_fire(...): return
FOUR_S` branch of _ub_engine_v2.chain_cap and falling back to the corner max —
passed the ENTIRE control battery.

WHAT THIS SCRIPT DOES.  It rebuilds that weakening and its siblings, one per
load-bearing object in the chain-cap path, and asserts that the battery REPORTS
AN ERROR under each while still passing unmutated.  Both halves are required: a
control that rejected everything would be worthless.  The printed table names
WHICH control clause catches WHICH mutant, so the battery's coverage is a
demonstrated property rather than a claim:

    mutant                   target                    catching clause
    corners_only             chain_cap                 (e) fire-only fixtures
    corners_only_m3          chain_cap, m = 3 only     (e) per-class fixtures
    corners_only_m4          chain_cap, m = 4 only     (e) per-class fixtures
    corners_only_m3_nonmono  chain_cap, m=3 nonmono    (e) per-class fixtures
    corners_only_m3_mono     chain_cap, m=3 monotone   (e) per-class fixtures
    corners_only_sigpat      chain_cap, sigma all +1   (e) per-class fixtures
    corners_only_desc        chain_cap, one pair only  (e) per-class fixtures
    first_corner_only        chain_corners_ub          (a) no-fire soundness
    fire_always_false        chain_fire                (a) directed fire cover
    fire_always_true         chain_fire                (a) all-outside no-fire

WHY THE TABLE GREW TWICE, AND WHY IT IS NOW BOUNDED (rounds 2 and 3).  Round 2
exhibited an ARITY-restricted deletion — the branch removed for m == 4 alone —
which the then-battery missed because clause (e) pinned m = 3 only.  Round 3
exhibited an ORDER-restricted one — m == 3 with a nonmonotone angle descriptor
— which the repaired battery missed for the same structural reason one level
down.  Each was answered by adding a fixture, and each time the next round
simply picked a predicate the new table still did not span.  That loop does not
terminate on its own: the restriction is chosen after the fixtures are
published, and arity, term order, descriptor identity, sign pattern and box
region are all available to it.

What ends it is that four of those five coordinates are FINITE.  The term
structure of a chain_cap call is fixed by the built cases, not by the box, so
(descriptor, sign pattern) is a static set enumerable straight out of `BUILT`.
Clause (e) now carries one isolating fixture per class in that set, and clause
(f) FAILS if any reachable class is neither pinned nor explicitly recorded as
admitting no isolating box — so the cover cannot silently fall behind the case
list the way the hand-picked table did.  The rows above are therefore samples
of a checked cover rather than the cover itself.

The fifth coordinate, the box, is NOT finite, and no fixture table closes it.
That one is closed at a different level: the runtime oracle in eval_box_exact
re-checks the invariant on every chain_cap call of every certified run, so a
deletion restricted to any box a real run reaches aborts that run, and one
restricted to boxes no run reaches cannot move a certified bound.

Note the asymmetry that F1 was pointing at: `fire_always_false` is caught
instantly by clause (a) because (a) calls chain_fire DIRECTLY, whereas
`corners_only` leaves chain_fire correct and only makes chain_cap ignore it —
which is exactly why (a) missed it and why the pinned fixtures in (e) exist.

WHY THE FIX IS A MUTATION CONTROL AND NOT A DETECTION COUNT.  chain_fire is an
over-inclusive necessary-condition test, so its firings are conservative on the
reachable population: a dense float sweep of 80 fire instances put the sampled
max exactly AT the corner max every time (worst ratio 1.000000000), and 200k
wide-arc draws produced no instance where the corner-only bound fails to
dominate.  For m = 1 that is structural — a chart arc spans less than half the
circle, so if the away direction is interior then some endpoint lies within 90
degrees of it and the corner max already reaches 4, which the `mx >= FOUR_S`
line catches before the fire branch runs.  A power check counting observed
unsoundness would therefore starve forever; asserting the branch's OUTPUT on
pinned fire-only fixtures tests the same weakening without depending on a
witness the reachable population does not contain.

SOUNDNESS NOTE.  chain_fire over-firing can only return FOUR_S where a tighter
cap existed, i.e. it can only LOOSEN the bound.  It cannot invalidate a
certified upper bound, and the run of record cleared its exact 10% slack gate
with that conservatism already in place.  Note the direction of the MUTANT is
the opposite one: deleting the branch replaces FOUR_S with the smaller corner
max, which TIGHTENS the cap and is therefore a candidate soundness break, not a
conservative weakening.  That is why its output has to be pinned.

THE m = 2 ARITY.  GEN pairs on the certified path occur at m = 2, 3 and 4, and
clause (e) pins m = 3 and m = 4 only.  m = 2 is unpinned because a clause (e)
fixture must ISOLATE the branch (chain_fire TRUE with corner max STRICTLY below
FOUR_S) and no isolating m = 2 box is known.  Note what that does and does not
give: "no isolating box" is the negation of a CONJUNCTION, so it does not say
every m = 2 chain reaches FOUR_S — it says every one of them satisfies at least
one of two disjuncts.  Either the corner max already reaches FOUR_S, in which
case chain_cap returns before the fire branch is consulted, or chain_fire is
FALSE, in which case the branch is a no-op.  Either way the branch cannot
change the return value, so an m = 2-restricted deletion returns exactly what
the shipped code returns — an EQUIVALENT mutant, not an uncaught one, with no
branch output to pin.  The sharp form of the premise is a CONDITIONAL zero: of
the draws whose corner max fell below FOUR_S, none fired.  probe_m2_isolating()
prints the size of that sub-population so the zero is visibly not vacuous, and
prints the overall firing count so the branch is visibly not dead — that second
number is a whole-sample total and is quoted for nothing more than that.  The
premise is empirical, so the probe re-derives it on every run and FAILS this
script if an isolating box ever appears, which is the trigger for adding a
fifth fixture.
"""
import random
import sys

import _ub_engine_v2 as eng
import _sweep_n6 as sw

REAL_CAP = eng.chain_cap
REAL_FIRE = eng.chain_fire
REAL_CORNERS = eng.chain_corners_ub


def corners_only_chain_cap(Dx, terms, sigmas, boxes):
    """chain_cap with the `if chain_fire(...): return FOUR_S` branch REMOVED.
    Gates, corner max and the FOUR_S clamp are the shipped logic verbatim."""
    m = len(terms)
    if m < 1:
        raise ArithmeticError("chain_cap needs at least one term")
    seen = set()
    for a, e in terms:
        eng.typegate_sig(sigmas[a])
        eng.typegate_box(boxes[a])
        if type(e) is not int or e not in (-1, 1) or a in seen:
            raise TypeError(f"bad chain term ({a}, {e})")
        seen.add(a)
    ends = eng._chain_ends(terms, boxes)
    mx = eng.chain_corners_ub(Dx, terms, sigmas, boxes, ends)
    if mx >= eng.FOUR_S:
        return eng.FOUR_S
    # <-- the chain_fire branch is DELETED here: this is the weakening
    if mx < 0:
        raise ArithmeticError("negative chain corner max (impossible)")
    return mx


def _corners_only_at(arity):
    """chain_cap with the fire branch deleted ONLY for chains of length
    `arity`, the shipped routine at every other length.  This is the shape of
    the round-2 exhibit: an m == 4-restricted deletion left the entire battery
    passing while clause (e) pinned m = 3 alone.  A restricted deletion is
    invisible to any fixture at a different arity, which is why clause (e)
    needs one isolating fixture per reachable arity rather than one overall."""
    def cap(Dx, terms, sigmas, boxes):
        if len(terms) == arity:
            return corners_only_chain_cap(Dx, terms, sigmas, boxes)
        return REAL_CAP(Dx, terms, sigmas, boxes)
    return cap


def _corners_only_when(pred):
    """chain_cap with the fire branch deleted exactly where `pred` holds.

    The general form of the round-2 and round-3 exhibits.  Round 2's predicate
    was `len(terms) == 4`; round 3's was `len(terms) == 3 and the angle order
    is nonmonotone`.  Both were chosen AFTER the fixture table was published,
    which is the whole difficulty: any predicate the table does not span gets a
    free pass, so answering one predicate at a time cannot terminate.  Taking
    the predicate as a PARAMETER is what lets the restriction lattice be walked
    exhaustively instead of one incident at a time."""
    def cap(Dx, terms, sigmas, boxes):
        if pred(Dx, terms, sigmas, boxes):
            return corners_only_chain_cap(Dx, terms, sigmas, boxes)
        return REAL_CAP(Dx, terms, sigmas, boxes)
    return cap


def _monotone(terms):
    angles = tuple(a for a, _e in terms)
    return angles == tuple(sorted(angles))


def first_corner_only_corners_ub(Dx, terms, sigmas, boxes, ends=None):
    """chain_corners_ub weakened to the FIRST corner instead of the max over
    all 2^m corners — the break the original power check simulated.

    Built by collapsing every box to its LOW endpoint and handing that to the
    SHIPPED routine, so the mutant travels the same exact-integer path at the
    same 2^48 scale and differs from the real function in exactly one respect:
    the max ranges over the single corner (0,...,0).  Recomputing the value
    directly in float real units (as control_S7_chain's own power check does,
    correctly, because it compares in real units) would return ~10^0 where the
    scaled routine returns ~10^15 — such a mutant is caught, but as a units
    error rather than as the weakening it advertises, which would make the
    coverage table below false.
    """
    collapsed = list(boxes)
    for a, _e in terms:
        lo, _hi, k = boxes[a]
        collapsed[a] = (lo, lo, k)
    collapsed = tuple(collapsed)
    return REAL_CORNERS(Dx, terms, sigmas, collapsed,
                        eng._chain_ends(terms, collapsed))


def fire_always_false(Dx, terms, sigmas, boxes, ends=None):
    return False


def fire_always_true(Dx, terms, sigmas, boxes, ends=None):
    return True


MUTANTS = (
    ("corners_only", "chain_cap", "(e) pinned fire-only fixtures",
     {"chain_cap": corners_only_chain_cap}),
    ("corners_only_m3", "chain_cap, m = 3", "(e) per-class fixtures",
     {"chain_cap": _corners_only_at(3)}),
    ("corners_only_m4", "chain_cap, m = 4", "(e) per-class fixtures",
     {"chain_cap": _corners_only_at(4)}),
    # AUDIT ROUND-3 EXHIBIT, verbatim: the branch deleted only where the chain
    # has three terms AND their angle order is nonmonotone.  Four real
    # certified-path GEN pairs are nonmonotone (case 4 pair 4-5, case 5 pairs
    # 4-5 and 4-6, case 6 pair 2-6), and the round-3 clause (e) pinned none of
    # them, so this passed the whole battery while tightening a live cap from
    # FOUR_S down to 997336941701425 on a reachable node.
    ("corners_only_m3_nonmono", "chain_cap, m = 3 nonmonotone",
     "(e) per-class fixtures",
     {"chain_cap": _corners_only_when(
         lambda D, t, s, b: len(t) == 3 and not _monotone(t))}),
    # The COMPLEMENT of the round-3 exhibit, included because assuming it was
    # equivalent is precisely the error that would repeat the round.  Monotone
    # order looked like the safe side — the three fixtures round 3 shipped were
    # all monotone — but case 6 pair 1-5 is monotone AND admits an isolating
    # subdivision-tree node, so this deletion is non-equivalent too and has to
    # be caught on its own evidence, not by symmetry with the row above.
    ("corners_only_m3_mono", "chain_cap, m = 3 monotone",
     "(e) per-class fixtures",
     {"chain_cap": _corners_only_when(
         lambda D, t, s, b: len(t) == 3 and _monotone(t))}),
    # SIGN-PATTERN restriction — the next structural axis after arity and
    # ordering, and the one a fourth hand-picked fixture would have left open.
    # Each fixture pins ONE sign pattern out of 2^m, so a deletion keyed to a
    # pattern no fixture carries is invisible for the same reason round 3's was.
    ("corners_only_sigpat", "chain_cap, sigma == all +1",
     "(e) per-class fixtures",
     {"chain_cap": _corners_only_when(
         lambda D, t, s, b: all(s[a] == 1 for a, _e in t))}),
    # DESCRIPTOR-IDENTITY restriction, the finest structural grain: the branch
    # deleted for exactly one certified-path pair — case 5 `path5+leaf` 4-5,
    # the descriptor the round-3 reproducer used.
    ("corners_only_desc", "chain_cap, case 5 pair 4-5 only",
     "(e) per-class fixtures",
     {"chain_cap": _corners_only_when(
         lambda D, t, s, b: (D == ((2, 0), (0, 0)) and
                             t == ((2, 1), (3, 1), (0, -1))))}),
    ("first_corner_only", "chain_corners_ub", "(a) no-fire soundness",
     {"chain_corners_ub": first_corner_only_corners_ub}),
    ("fire_always_false", "chain_fire", "(a) directed fire coverage",
     {"chain_fire": fire_always_false}),
    ("fire_always_true", "chain_fire", "(a) all-outside no-fire coverage",
     {"chain_fire": fire_always_true}),
)


M2_DRAWS = 50000
M2_SEED = 1045


def _m2_descriptors():
    """Every real m = 2 GEN descriptor on the certified path, derived from the
    built cases so it cannot go stale if the case list changes."""
    return [(i, p.DC, p.terms)
            for i, case in enumerate(sw.BUILT, 1)
            for p in case.pairs
            if p.kind == "GEN" and len(p.terms) == 2]


def probe_m2_isolating(draws=M2_DRAWS, seed=M2_SEED):
    """Search the real m = 2 GEN descriptors for a box that ISOLATES the fire
    branch — chain_fire TRUE with corner max STRICTLY below FOUR_S.

    Returns (finding, n_below, n_fire): `finding` is None if the sample
    contains no isolating box, else a description of the one found; `n_below`
    counts draws whose corner max fell STRICTLY below FOUR_S, fired or not;
    `n_fire` counts draws where chain_fire was TRUE, below FOUR_S or not.

    Both counts are reported because a bare "zero isolating boxes" is
    consistent with two very different situations, and only one of them is the
    one claimed.  An isolating box needs BOTH conjuncts, so:

      n_below == 0 would mean the FIRST conjunct never held, and the zero would
      be a fact about the sampler rather than about chain_fire.

      n_fire == 0 would mean chain_fire is simply dead at this arity, and the
      zero would again say nothing about the branch on the boxes that matter.

    Neither degenerate case obtains, and printing both is what lets a reader
    see that rather than take it on trust.  Note what the pair does NOT say:
    n_fire is a count over the WHOLE sample, so a high value is not evidence
    that chain_fire fires on the below-FOUR_S subpopulation specifically — it
    only rules out the branch being dead outright.  The sharp statement is the
    conditional one: of the n_below draws, the number that fired is exactly the
    number of isolating boxes, which is what `finding` reports.  A future
    engine change that pushed every draw up to the cap, or that killed
    chain_fire at m = 2, would show up in these counts instead of silently
    hollowing out a still-"passing" guard.

    Fixed seed and fixed draw count, so with the engine unchanged this is
    deterministic and always returns no finding: it is a REGRESSION guard, not
    new search.  If chain_fire, chain_corners_ub or the built case list ever
    change so that an isolating m = 2 box becomes reachable, this fails and
    clause (e) needs a fifth fixture.  The wider one-off search recorded in
    _FREEZE_n6.txt (300000 draws per descriptor) is the evidence; this is the
    standing guard.
    """
    descs = _m2_descriptors()
    if not descs:
        return ("no m = 2 GEN descriptors found (built case list changed?)",
                0, 0)
    rng = random.Random(seed)
    n_below = 0
    n_fire = 0
    for ci, Dx, terms in descs:
        nb = max(a for a, _e in terms) + 1
        for it in range(1, draws + 1):
            sigmas = tuple(rng.choice((1, -1)) for _ in range(nb))
            boxes = tuple(eng._rand_box(rng) for _ in range(nb))
            # Both predicates are evaluated on EVERY draw, not short-circuited
            # on the cheap one, because each count is only meaningful over the
            # whole sample.  The cost is one extra chain_fire per draw.
            below = eng.chain_corners_ub(Dx, terms, sigmas, boxes) < eng.FOUR_S
            fired = bool(eng.chain_fire(Dx, terms, sigmas, boxes))
            n_below += int(below)
            n_fire += int(fired)
            if below and fired:
                return ((f"ISOLATING m = 2 BOX FOUND (case {ci}, iteration "
                         f"{it}): Dx={Dx} terms={terms} sigmas={sigmas} "
                         f"boxes={boxes} — clause (e) needs a fifth "
                         f"fixture"), n_below, n_fire)
    return (None, n_below, n_fire)


def _run(patch):
    """Run the battery with `patch` (name -> replacement) applied to the
    engine module, always restoring the shipped functions afterwards."""
    for name, fn in patch.items():
        setattr(eng, name, fn)
    try:
        return sw.control_S7_chain(random.Random(20260812))
    finally:
        eng.chain_cap = REAL_CAP
        eng.chain_fire = REAL_FIRE
        eng.chain_corners_ub = REAL_CORNERS


# The round-3 auditor's OWN witness: case 5 `path5+leaf`, the node its
# reproducer reached after three complete split rounds and verified to be live,
# with all 13 ancestors non-pruned and above the exact threshold.  Using their
# box rather than one of ours is deliberate — it is the exact input that
# defeated the round-3 battery, so it is the sharpest available test of whether
# the repair actually closes that hole or merely moves it.
ORACLE_WITNESS = (5, (1, 1, -1, 1),
                  ((0, 1, 2), (-1, 0, 2), (-1, 0, 2), (-1, 0, 2)))


def check_runtime_oracle():
    """The runtime oracle in eval_box_exact: silent on shipped code, aborting
    under a restricted fire-branch deletion.  Returns None on success.

    BOTH halves are asserted, because either alone is worthless in the usual
    way: an oracle that never fires proves nothing about the code it guards,
    and an oracle that fires on correct input would abort the certified run
    outright.  The middle case is the one that matters and the one checked
    here — quiet on the shipped path, loud on the mutant, on the same box.

    This is what the pinned fixtures cannot do.  Clause (e) tests chain_cap
    directly on hand-chosen inputs, so it can only ever cover restrictions
    someone anticipated.  The oracle sits on the certified path itself and
    re-derives the branch's contract from the shipped helpers on every call, so
    it covers restrictions nobody anticipated, including restrictions on the
    box — the one coordinate that is not finite and that no fixture table can
    enumerate."""
    ci, sig, bx = ORACLE_WITNESS
    case = sw.BUILT[ci - 1]
    try:
        val = sw.eval_box_exact(case, sig, bx)
    except Exception as exc:                      # noqa: BLE001
        return f"oracle fired on SHIPPED code (false alarm): {exc}"
    if val is None:
        return ("witness box is discarded before the GEN pair is reached, so "
                "the oracle is never consulted and this check is vacuous")
    eng.chain_cap = _corners_only_when(
        lambda D, t, s, b: len(t) == 3 and not _monotone(t))
    try:
        sw.eval_box_exact(case, sig, bx)
        return ("the round-3 restricted deletion SURVIVED the runtime oracle "
                "on the auditor's own witness")
    except ArithmeticError as exc:
        if "ORACLE VIOLATION" not in str(exc):
            return f"run aborted, but not by the oracle: {exc}"
    finally:
        eng.chain_cap = REAL_CAP
    return None


def main():
    print("=== S7 mutation test (audit round-1 finding F1) ===\n")
    base = _run({})
    print(f"unmutated battery : {'ERROR -> ' + base if base else 'OK'}")
    if base is not None:
        print("\nRESULT: FAIL — the battery does not pass unmutated; every "
              "mutant result below is meaningless.")
        return 1

    print()
    print(f"{'mutant':<26}{'target':<30}{'caught':<8}reported by")
    print("-" * 100)
    all_caught = True
    for name, target, expected, patch in MUTANTS:
        err = _run(patch)
        caught = err is not None
        all_caught = all_caught and caught
        detail = (err.split(":")[0][:36] if err else
                  "SURVIVED — battery still passed")
        print(f"{name:<26}{target:<30}{'YES' if caught else 'NO':<8}{detail}")
        print(f"{'':<64}expected: {expected}")
    print("-" * 100)
    print()
    ndesc = len(_m2_descriptors())
    print(f"m = 2 isolating-box probe: {M2_DRAWS} draws x {ndesc} real GEN "
          f"descriptors, seed {M2_SEED}")
    m2, n_below, n_fire = probe_m2_isolating()
    if m2:
        # The probe returns as soon as it finds one, so the counts are partial
        # here and are not worth quoting: the finding is the whole message.
        print("  " + m2)
    else:
        ndraw = M2_DRAWS * ndesc
        print(f"  {n_below} of {ndraw} draws had corner max STRICTLY below "
              f"FOUR_S, and 0 of\n  those {n_below} fired — that conditional "
              f"zero is the claim, and it is not\n  vacuous because the "
              f"sub-population it ranges over is non-empty")
        print(f"  chain_fire is not dead at this arity either: it was TRUE on "
              f"{n_fire} of the\n  same {ndraw} draws.  That total is over the "
              f"WHOLE sample, so it is not\n  evidence about the below-FOUR_S "
              f"draws specifically — it only rules out the\n  branch being "
              f"dead outright, which is all it is quoted for")
        print("  no isolating box — on every draw either the corner max "
              "already reached\n  FOUR_S, so chain_cap returned before the "
              "fire branch was consulted, or\n  chain_fire was FALSE, so the "
              "branch was a no-op; either way it cannot change\n  the return "
              "value, and an m = 2-restricted deletion is an EQUIVALENT "
              "mutant")
        print("  NOTE this probe is a fast DRIFT check, not the claim of "
              "record.  The claim\n  of record for every non-isolating class "
              "is the exhaustive subdivision-tree\n  enumeration behind "
              "S7_NO_ISOLATING_CLASSES — 18,841,717 combinations, of\n  which "
              "1,756,116 landed strictly below FOUR_S and none fired.  A "
              "SAMPLED\n  negative would carry little weight here on its own: "
              "isolating nodes occur at\n  roughly 1 per 400,000 draws, so "
              "silence at this sample size is expected\n  whether or not one "
              "exists.  What this probe adds is that it re-runs on every\n"
              "  invocation and FAILS if one ever appears.")
    print()
    orc = check_runtime_oracle()
    print("runtime oracle (eval_box_exact, round-3 auditor's own witness):")
    if orc is None:
        print("  silent on the shipped path, ABORTS the certified run under a "
              "descriptor-\n  restricted fire-branch deletion — the box that "
              "defeated the round-3\n  battery now stops the run it occurs in")
    else:
        print("  " + orc)
    print()
    if all_caught and m2 is None and orc is None:
        print(f"RESULT: PASS — the battery passes unmutated, all "
              f"{len(MUTANTS)} mutants named above are caught, the probed "
              f"sample contains no isolating m = 2 box, and the runtime "
              f"oracle fires on the round-3 witness.")
        return 0
    if not all_caught:
        print("RESULT: FAIL — at least one mutant survived the battery.")
    elif m2 is not None:
        print("RESULT: FAIL — an isolating m = 2 box exists; clause (e) needs "
              "a fixture for its class.")
    else:
        print("RESULT: FAIL — the runtime oracle did not behave as required.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
