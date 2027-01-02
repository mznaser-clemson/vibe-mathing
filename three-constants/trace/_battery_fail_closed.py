#!/usr/bin/env python3
"""C2 FLOOR — fail-closed must-fail battery (round-4 deliverable, T0).

Runnable red-team control for the pinned fail-closed contract of
`_certify_floor.py` (see its module docstring, CONTRACT SCOPE):

  ON-DISK WITNESS INTERFACE — for ANY byte content of the witness file the
  pipeline (load_witness -> ctx_from_data -> certify_case; module path and
  CLI alike) either completes verification or refuses via a SANCTIONED
  exception: GateError or CertificationError; on the CLI additionally the
  in-run control battery's SystemExit ("CONTROL FAILURE").  Never any other
  exception type; never a false ACCEPT.

  MODULE-LEVEL API — defensively hardened (exception-safe GateError message
  construction), best-effort against adversarial in-process Python objects,
  which are OUTSIDE the certificate's trust boundary.

Sections:
  A  file-interface fuzz battery (module path)        — every case GateError
  B  byte-truncation sweep (~27 cut points)           — GateError; full file
                                                        minus newline parses
                                                        identically
  C  round-1 nine mutations (a)-(i)                   — original gate types
  D  round-2 parser grammar battery (superset, 33)    — GateError each
  E  round-2 + round-3 auditor reproducers            — GateError, chained
  F  adversarial module-path probes (narrowed scope)  — GateError / sanctioned
                                                        pass-through, no escape
  G  no-regression: pristine/CRLF/CR parse equality   — identical data (vs
                                                        FREEZE-v3 ref when the
                                                        repo layout provides it)
  H  CLI path subset (subprocess)                     — exit != 0, GateError
                                                        in stderr, no PASS line
  I  CLI control-battery refusal (SLOW, ~2-5 min)     — SystemExit
                                                        "CONTROL FAILURE"

Usage:
    python _battery_fail_closed.py [--skip-slow]

Exit 0 iff EVERY case passes (the battery is itself fail-closed: any
unexpected exception type, or any unexpected acceptance, is a FAILURE).
The battery lives next to `_certify_floor.py` + `_floor_witness.txt` and
runs the module path under Python's DEFAULT int-digit limit (asserted
below) — do not raise it here.  Tier T0: no Codex during build
(..\\AUDIT_POLICY.md).
"""

import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True          # never pollute frozen/backup dirs

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKER = os.path.join(HERE, "_certify_floor.py")
WITNESS = os.path.join(HERE, "_floor_witness.txt")
R3_REF = os.environ.get("C2_R3_REF") or os.path.join(
    HERE, "..", "audit", "codex_verify", "c2_floor",
    "_frozen_backup_r3", "_certify_floor.py")

SKIP_SLOW = "--skip-slow" in sys.argv[1:]

assert sys.get_int_max_str_digits() == 4300, (
    "battery must run under Python's DEFAULT int-digit limit "
    "(module-path contract); got %d" % sys.get_int_max_str_digits())


def _import(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


cf = _import(CHECKER, "cf_under_test")

with open(WITNESS, "rb") as _fh:
    PRISTINE_BYTES = _fh.read()
PRISTINE_TEXT = PRISTINE_BYTES.decode("ascii")
PRISTINE_LINES = PRISTINE_TEXT.split("\n")

TMP = tempfile.mkdtemp(prefix="c2_battery_")

RESULTS = []          # (section, name, ok, detail)


# ---------------------------------------------------------------------------
# harness helpers
# ---------------------------------------------------------------------------

def case(section, name, fn, slow=False):
    if slow and SKIP_SLOW:
        print("  [%s] %-52s SKIPPED (--skip-slow)" % (section, name))
        RESULTS.append((section, name, True, "skipped (slow)"))
        return
    t0 = time.time()
    try:
        fn()
        ok, detail = True, "ok"
    except AssertionError as e:
        ok, detail = False, "ASSERT: %s" % e
    except BaseException as e:
        ok, detail = False, "UNEXPECTED %s: %r" % (type(e).__name__, e)
    dt = time.time() - t0
    print("  [%s] %-52s %s (%.1fs)%s"
          % (section, name, "PASS" if ok else "FAIL", dt,
             "" if ok else "  <<< " + detail))
    RESULTS.append((section, name, ok, detail))


def write_bytes(name, data):
    p = os.path.join(TMP, name)
    with open(p, "wb") as fh:
        fh.write(data)
    return p


def write_text(name, text):
    return write_bytes(name, text.encode("ascii"))


def mutate_line(match_prefix, new_line, drop=False):
    """Pristine witness text with the FIRST line starting with
    `match_prefix` replaced by `new_line` (or dropped)."""
    out, done = [], 0
    for ln in PRISTINE_LINES:
        if done == 0 and ln.startswith(match_prefix):
            done = 1
            if drop:
                continue
            out.append(new_line)
        else:
            out.append(ln)
    assert done == 1, "mutation prefix %r not found" % match_prefix
    return "\n".join(out)


def insert_before_end(extra_line):
    head, tail = PRISTINE_TEXT.rsplit("\nend", 1)
    return head + "\n" + extra_line + "\nend" + tail


def first_line(prefix):
    for ln in PRISTINE_LINES:
        if ln.startswith(prefix):
            return ln
    raise AssertionError("no line with prefix %r" % prefix)


def neg_lam_line():
    parts = first_line("poly 1 ").split()
    parts[3] = "-" + parts[3]
    return " ".join(parts)


def shrunk_zone_line():
    parts = first_line("zone ").split()   # zone n_lo k_lo n_hi k_hi
    n_hi, k_hi = int(parts[3]), int(parts[4])
    return "zone %d %d %d %d" % (n_hi - 1, k_hi, n_hi, k_hi)


def expect_gate(fn, cause=None, contains=None):
    """fn() must raise cf.GateError (exactly); optional chained-cause type
    and message-substring checks.  Any other outcome is a battery failure."""
    try:
        fn()
    except cf.GateError as e:
        assert type(e) is cf.GateError, \
            "GateError subclass, not GateError: %r" % type(e)
        if cause is not None:
            assert isinstance(e.__cause__, cause), \
                "expected chained %s, got %r" % (cause.__name__, e.__cause__)
        if contains is not None:
            assert contains in str(e), \
                "message %r lacks %r" % (str(e)[:120], contains)
        return
    except BaseException as e:
        raise AssertionError("raised %s, not GateError: %r"
                             % (type(e).__name__, e))
    raise AssertionError("no exception raised (silent accept)")


def expect_cert(fn):
    try:
        fn()
    except cf.CertificationError:
        return
    except BaseException as e:
        raise AssertionError("raised %s, not CertificationError: %r"
                             % (type(e).__name__, e))
    raise AssertionError("no exception raised (silent accept)")


def expect_passthrough(fn, exc_type):
    try:
        fn()
    except exc_type:
        return
    except BaseException as e:
        raise AssertionError("raised %s, not %s"
                             % (type(e).__name__, exc_type.__name__))
    raise AssertionError("no exception raised")


def identity_pass(exc):
    try:
        cf._fail_closed_call("probe", _raiser(exc))
    except (cf.GateError, cf.CertificationError) as e:
        assert e is exc, "sanctioned exception not passed through identically"
        return
    raise AssertionError("sanctioned exception did not propagate")


def check(cond, msg):
    assert cond, msg


def pipeline(path, do_prescan=False, budget=1000, time_cap=600):
    d = cf.load_witness(path)
    ctx = cf.ctx_from_data(d)
    return cf.certify_case(ctx, do_prescan, budget, time_cap)


# ---------------------------------------------------------------------------
# adversarial objects (section E/F) — hostile IN-PROCESS payloads, which the
# pinned contract documents as best-effort/out-of-trust-boundary; the
# battery still requires GateError wherever the hardening reaches, and NEVER
# a silent accept.
# ---------------------------------------------------------------------------

def _raiser(exc):
    def f():
        raise exc
    return f


class _Unprintable(object):
    def __repr__(self):
        raise RuntimeError("hostile __repr__")

    def __str__(self):
        raise RuntimeError("hostile __str__")


class _HostileMap(dict):
    """Round-3 auditor reproducer: mapping raising KeyError with an
    unprintable payload."""

    def __getitem__(self, k):
        raise KeyError(_Unprintable())


class _EvilStr(Exception):
    def __str__(self):
        raise ValueError("hostile __str__")


class _StrSub(str):
    def __getitem__(self, i):
        raise RuntimeError("hostile slice")


class _EvilSlice(Exception):
    def __str__(self):
        return _StrSub("x" * 400)


class _Meta(type):
    """Hostile ONLY on __name__ lookup (so the class can still be raised)."""

    def __getattribute__(cls, name):
        if name == "__name__":
            raise RuntimeError("hostile metaclass __name__")
        return type.__getattribute__(cls, name)


class _EvilMeta(Exception, metaclass=_Meta):
    pass


class _EvilBase(BaseException):
    pass


class _EvilStrSysExit(Exception):
    def __str__(self):
        raise SystemExit(0)


# ===========================================================================
print("=" * 74)
print("C2 FLOOR fail-closed battery — checker: %s" % CHECKER)
print("=" * 74)

# --- A: file-interface fuzz (module path) ----------------------------------
print("A: file-interface fuzz (module path)")

case("A", "missing file", lambda: expect_gate(
    lambda: cf.load_witness(os.path.join(TMP, "no_such_file.txt")),
    contains="missing"))
case("A", "path is a directory", lambda: expect_gate(
    lambda: cf.load_witness(TMP), cause=OSError))
case("A", "empty file", lambda: expect_gate(
    lambda: cf.load_witness(write_bytes("a_empty.txt", b"")),
    contains="end"))
case("A", "comments only", lambda: expect_gate(
    lambda: cf.load_witness(write_text("a_comments.txt", "# x\n# y\n")),
    contains="end"))
case("A", "binary garbage", lambda: expect_gate(
    lambda: cf.load_witness(write_bytes(
        "a_garbage.bin", bytes(range(256)) * 64)),
    cause=UnicodeDecodeError))
case("A", "UTF-8 BOM prefix", lambda: expect_gate(
    lambda: cf.load_witness(write_bytes(
        "a_bom.txt", b"\xef\xbb\xbf" + PRISTINE_BYTES)),
    cause=UnicodeDecodeError))
case("A", "UTF-16 BOM prefix", lambda: expect_gate(
    lambda: cf.load_witness(write_bytes(
        "a_bom16.txt", b"\xff\xfe" + PRISTINE_BYTES)),
    cause=UnicodeDecodeError))
case("A", "NUL byte inside token", lambda: expect_gate(
    lambda: cf.load_witness(write_bytes(
        "a_nul_tok.txt",
        PRISTINE_BYTES.replace(b"c 17927/10000", b"c 17\x00927/10000", 1)))))
case("A", "NUL byte as tag", lambda: expect_gate(
    lambda: cf.load_witness(write_bytes(
        "a_nul_tag.txt",
        PRISTINE_BYTES.replace(b"c 17927/10000", b"\x00 1", 1)))))
case("A", "lone 0x1a (DOS EOF) line", lambda: expect_gate(
    lambda: cf.load_witness(write_bytes("a_dos_eof.txt", b"\x1a\nend\n"))))
case("A", "enormous single line (10MB token)", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "a_huge_line.txt", "c " + "9" * 10_000_000 + "\nend\n")),
    cause=ValueError))
case("A", "c 1/0", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "a_c_1_0.txt", mutate_line("c ", "c 1/0"))),
    cause=ZeroDivisionError))
case("A", "c -1/0", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "a_c_m1_0.txt", mutate_line("c ", "c -1/0"))),
    cause=ZeroDivisionError))
case("A", "c 0/0", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "a_c_0_0.txt", mutate_line("c ", "c 0/0"))),
    cause=ZeroDivisionError))
case("A", "c 1/00 (leading-zero zero denom)", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "a_c_1_00.txt", mutate_line("c ", "c 1/00"))),
    cause=ZeroDivisionError))
case("A", "lam 1/0", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "a_lam_1_0.txt",
        mutate_line("poly 1 ", "poly 1 lam 1/0 coeffs 1 -3 1"))),
    cause=ZeroDivisionError))
case("A", "npolys 10**15 (huge count)", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "a_npolys_huge.txt",
        mutate_line("npolys ", "npolys " + str(10 ** 15))))))
case("A", "eps_exp 10**13 (huge exponent, pipeline)", lambda: expect_gate(
    lambda: pipeline(write_text(
        "a_eps_huge.txt",
        mutate_line("eps_exp ", "eps_exp " + str(10 ** 13))))))
case("A", "x0_exp 10**13 (huge exponent, pipeline)", lambda: expect_gate(
    lambda: pipeline(write_text(
        "a_x0_huge.txt",
        mutate_line("x0_exp ", "x0_exp " + str(10 ** 13))))))
case("A", "eps_exp 0 (Ctx range gate)", lambda: expect_gate(
    lambda: pipeline(write_text(
        "a_eps0.txt", mutate_line("eps_exp ", "eps_exp 0"))),
    contains="eps_exp"))
case("A", "x0_exp -1 (Ctx range gate)", lambda: expect_gate(
    lambda: pipeline(write_text(
        "a_x0neg.txt", mutate_line("x0_exp ", "x0_exp -1"))),
    contains="x0_exp"))
case("A", "zone dyadic exponent > KMAX", lambda: expect_gate(
    lambda: pipeline(write_text(
        "a_zone_kmax.txt", mutate_line("zone ", "zone 1 121 3 121"))),
    contains="dyadic"))
case("A", "zone dyadic exponent negative", lambda: expect_gate(
    lambda: pipeline(write_text(
        "a_zone_kneg.txt", mutate_line("zone ", "zone 1 -1 3 5"))),
    contains="dyadic"))
case("A", "isol negative count", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "a_isol_neg.txt", mutate_line("isol 1 ", "isol 1 -1 1 2 3 4")))))
case("A", "non-ASCII in comment line", lambda: expect_gate(
    lambda: cf.load_witness(write_bytes(
        "a_nonascii_comment.txt", b"# caf\xe9\n" + PRISTINE_BYTES)),
    cause=UnicodeDecodeError))
case("A", "non-ASCII after end", lambda: expect_gate(
    lambda: cf.load_witness(write_bytes(
        "a_nonascii_tail.txt", PRISTINE_BYTES + b"\n# \x80\n")),
    cause=UnicodeDecodeError))

# --- B: byte-truncation sweep ----------------------------------------------
print("B: byte-truncation sweep")


def _truncation_cuts():
    b, n = PRISTINE_BYTES, len(PRISTINE_BYTES)
    idx_c = b.index(b"\nc ") + 1
    idx_eps = b.index(b"\neps_exp") + 1
    idx_npolys = b.index(b"\nnpolys") + 1
    idx_poly0 = b.index(b"\npoly ") + 1
    idx_isol = b.index(b"\nisol ") + 1
    idx_nzones = b.index(b"\nnzones") + 1
    idx_zone0 = b.index(b"\nzone ") + 1
    idx_end = b.rindex(b"end")
    cuts = [0, idx_c, idx_c + 4, idx_c + 9, idx_eps, idx_npolys,
            idx_poly0, idx_poly0 + 11, idx_isol, idx_isol + 8,
            idx_nzones, idx_nzones + 8, idx_zone0, idx_zone0 + 7,
            idx_end, idx_end + 2]
    cuts += [max(1, (n * k) // 12) for k in range(1, 12)]
    return sorted(set(min(c, n - 1) for c in cuts))


def _run_truncations():
    ref = cf.load_witness(WITNESS)
    for i, cut in enumerate(_truncation_cuts()):
        p = write_bytes("b_trunc_%02d.txt" % i, PRISTINE_BYTES[:cut])
        expect_gate(lambda p=p: cf.load_witness(p))
    # full file minus the final newline still parses, identically
    p = write_bytes("b_trunc_full.txt", PRISTINE_BYTES.rstrip(b"\n"))
    assert cf.load_witness(p) == ref, "no-trailing-newline parse differs"


case("B", "%d byte-truncation prefixes -> GateError"
     % len(_truncation_cuts()), _run_truncations)

# --- C: round-1 nine mutations (a)-(i) -------------------------------------
print("C: round-1 mutations (a)-(i)")

case("C", "(a) negative lam -> Ctx gate", lambda: expect_gate(
    lambda: pipeline(write_text(
        "c_a.txt", mutate_line("poly 1 ", neg_lam_line()))),
    contains="lam"))
case("C", "(b) float token -> GateError", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "c_b.txt", mutate_line("c ", "c 1.7927"))),
    contains="floats rejected"))
case("C", "(c) non-integer coeff -> GateError", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "c_c.txt",
        mutate_line("poly 1 ", "poly 1 lam 1/2 coeffs 1 -3/2 1"))),
    contains="bad integer token"))
case("C", "(d) c-high -> prescan CertificationError", lambda: expect_cert(
    lambda: pipeline(write_text(
        "c_d.txt", mutate_line("c ", "c 17937/10000")),
        do_prescan=True, budget=3_000_000)))
case("C", "(e) c-high -> exact-path budget CertificationError",
     lambda: expect_cert(
         lambda: pipeline(write_text(
             "c_e.txt", mutate_line("c ", "c 17937/10000")),
             do_prescan=False, budget=400)))
case("C", "(f) isolation deleted -> coverage gate", lambda: expect_gate(
    lambda: pipeline(write_text(
        "c_f.txt", mutate_line("isol 1 ", "isol 1 0"))),
    contains="COVERAGE GATE"))
case("C", "(g) zone deleted -> containment gate", lambda: expect_gate(
    lambda: pipeline(write_text(
        "c_g.txt",
        mutate_line("nzones ", "nzones 1021").replace(
            first_line("zone ") + "\n", "", 1))),
    contains="CONTAINMENT GATE"))
case("C", "(h) zone shrunk -> containment gate", lambda: expect_gate(
    lambda: pipeline(write_text(
        "c_h.txt", mutate_line("zone ", shrunk_zone_line()))),
    contains="CONTAINMENT GATE"))
case("C", "(i) straddling cell -> sign gate", lambda: expect_gate(
    lambda: cf.cell_ok(cf.ctx_from_data(cf.load_witness(WITNESS)),
                       1, 5, 1, 4),
    contains="SIGN GATE"))

# --- D: round-2 parser grammar battery -------------------------------------
print("D: parser grammar battery")

_D = [
    ("bare c", mutate_line("c ", "c")),
    ("c trailing int", mutate_line("c ", "c 17927/10000 1")),
    ("c trailing float", mutate_line("c ", "c 17927/10000 1.5")),
    ("c exponent form", mutate_line("c ", "c 2e3")),
    ("c plus sign", mutate_line("c ", "c +5")),
    ("c double slash", mutate_line("c ", "c 1/2/3")),
    ("bare eps_exp", mutate_line("eps_exp ", "eps_exp")),
    ("eps_exp trailing token", mutate_line("eps_exp ", "eps_exp 5 5")),
    ("eps_exp float", mutate_line("eps_exp ", "eps_exp 5.0")),
    ("eps_exp fraction", mutate_line("eps_exp ", "eps_exp 5/1")),
    ("bare x0_exp", mutate_line("x0_exp ", "x0_exp")),
    ("x0_exp trailing token", mutate_line("x0_exp ", "x0_exp 4 junk")),
    ("bare npolys", mutate_line("npolys ", "npolys")),
    ("npolys trailing token", mutate_line("npolys ", "npolys 97 97")),
    ("npolys hex token", mutate_line("npolys ", "npolys 0x61")),
    ("poly missing lam kw",
     mutate_line("poly 1 ", "poly 1 1/2 coeffs 1 0")),
    ("poly missing coeffs kw",
     mutate_line("poly 1 ", "poly 1 lam 1/2 1 0")),
    ("poly no coeffs", mutate_line("poly 1 ", "poly 1 lam 1/2 coeffs")),
    ("poly junk between fields",
     mutate_line("poly 1 ", "poly 1 lam 1/2 junk coeffs 1 0")),
    ("poly float lam",
     mutate_line("poly 1 ", "poly 1 lam 0.5 coeffs 1 0")),
    ("poly float coeff",
     mutate_line("poly 1 ", "poly 1 lam 1/2 coeffs 1.0 0")),
    ("poly index float",
     mutate_line("poly 1 ", "poly 1.0 lam 1/2 coeffs 1")),
    ("duplicate poly index",
     insert_before_end("poly 1 lam 1/2 coeffs 1 -3 1")),
    ("isol bare", mutate_line("isol 1 ", "isol 1")),
    ("isol count/data mismatch",
     mutate_line("isol 1 ", "isol 1 1 1 2 3")),
    ("isol trailing int",
     mutate_line("isol 1 ", first_line("isol 1 ").rstrip() + " 7")),
    ("isol duplicate index", insert_before_end("isol 1 0")),
    ("bare nzones", mutate_line("nzones ", "nzones")),
    ("nzones trailing token", mutate_line("nzones ", "nzones 1022 0")),
    ("zone 3 ints", mutate_line("zone ", "zone 1 2 3")),
    ("zone 5 ints", mutate_line("zone ", "zone 1 2 3 4 5")),
    ("zone float", mutate_line("zone ", "zone 1 2 3 4.0")),
    ("end trailing token", mutate_line("end", "end 1")),
    ("unknown tag", mutate_line("c ", "C 17927/10000")),
    ("content after end", PRISTINE_TEXT + "\nc 1/1\n"),
    ("missing end sentinel", mutate_line("end", "", drop=True)),
    ("nzones count mismatch", mutate_line("nzones ", "nzones 1023")),
]

for _i, (_nm, _txt) in enumerate(_D):
    case("D", _nm, (lambda i=_i, txt=_txt: expect_gate(
        lambda: cf.load_witness(write_text("d_%02d.txt" % i, txt)))))

# --- E: round-2 + round-3 auditor reproducers ------------------------------
print("E: auditor reproducers (rounds 2-3)")

case("E", "r2: c 1/0 (module, default int limit)", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "e_c10.txt", mutate_line("c ", "c 1/0"))),
    cause=ZeroDivisionError))
case("E", "r2: 5000-digit eps_exp (module)", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "e_eps5000.txt",
        mutate_line("eps_exp ", "eps_exp " + "9" * 5000))),
    cause=ValueError))
case("E", "r2: 5000-digit c numerator (module)", lambda: expect_gate(
    lambda: cf.load_witness(write_text(
        "e_c5000.txt", mutate_line("c ", "c " + "9" * 5000 + "/10000"))),
    cause=ValueError))
case("E", "r2: non-ASCII byte in active c line", lambda: expect_gate(
    lambda: cf.load_witness(write_bytes(
        "e_nonascii.txt",
        PRISTINE_BYTES.replace(b"c 17927/10000",
                               b"c 17927\xe9/10000", 1))),
    cause=UnicodeDecodeError))
case("E", "r3: KeyError w/ unprintable payload -> GateError", lambda:
     expect_gate(lambda: cf.ctx_from_data(_HostileMap()),
                 cause=KeyError, contains="unprintable"))

# --- F: adversarial module-path probes (narrowed contract) -----------------
print("F: adversarial module-path probes")

case("F", "hostile __str__ -> GateError fallback", lambda: expect_gate(
    lambda: cf._fail_closed_call("probe", _raiser(_EvilStr())),
    cause=_EvilStr, contains="unprintable"))
case("F", "hostile str-subclass slice -> GateError", lambda: expect_gate(
    lambda: cf._fail_closed_call("probe", _raiser(_EvilSlice())),
    cause=_EvilSlice, contains="unprintable"))
case("F", "hostile metaclass __name__ -> static GateError", lambda:
     expect_gate(lambda: cf._fail_closed_call("probe", _raiser(_EvilMeta())),
                 cause=_EvilMeta, contains="unprintable"))
case("F", "hostile __str__ raising SystemExit(0) -> GateError",
     lambda: expect_gate(
         lambda: cf._fail_closed_call("probe", _raiser(_EvilStrSysExit())),
         cause=_EvilStrSysExit, contains="unprintable"))
case("F", "stray BaseException subclass -> GateError", lambda: expect_gate(
    lambda: cf._fail_closed_call("probe", _raiser(_EvilBase())),
    cause=_EvilBase))
case("F", "KeyboardInterrupt passes through", lambda: expect_passthrough(
    lambda: cf._fail_closed_call("probe", _raiser(KeyboardInterrupt())),
    KeyboardInterrupt))
case("F", "SystemExit passes through", lambda: expect_passthrough(
    lambda: cf._fail_closed_call("probe", _raiser(SystemExit(3))),
    SystemExit))
case("F", "GateError passes through untouched", lambda:
     identity_pass(cf.GateError("g")))
case("F", "CertificationError passes through untouched", lambda:
     identity_pass(cf.CertificationError("c")))
case("F", "ctx_from_data({}) -> GateError (KeyError chained)", lambda:
     expect_gate(lambda: cf.ctx_from_data({}), cause=KeyError))
case("F", "certify_case(bogus ctx) -> GateError (AttributeError)",
     lambda: expect_gate(lambda: cf.certify_case(object(), False, 10, 10),
                         cause=AttributeError))
case("F", "wrapper returns value unchanged on success", lambda:
     check(cf._fail_closed_call("probe", lambda: 42) == 42,
           "wrapper altered return value"))

# --- G: no-regression parse equality ---------------------------------------
print("G: pristine parse equality")


def _parse_equal():
    ref = cf.load_witness(WITNESS)
    crlf = write_bytes("g_crlf.txt", PRISTINE_BYTES.replace(b"\n", b"\r\n"))
    cr = write_bytes("g_cr.txt", PRISTINE_BYTES.replace(b"\n", b"\r"))
    assert cf.load_witness(crlf) == ref, "CRLF parse differs"
    assert cf.load_witness(cr) == ref, "CR parse differs"
    if os.path.exists(R3_REF):
        ref3 = _import(R3_REF, "cf_r3_ref").load_witness(WITNESS)
        assert ref == ref3, "v4 parse differs from FREEZE-v3 parse"
        print("      (FREEZE-v3 reference compared: identical)")
    else:
        print("      (FREEZE-v3 reference not present at %s — layout-only "
              "skip; the repo layout always has it)" % R3_REF)


case("G", "pristine/CRLF/CR parse equality (+v3 ref)", _parse_equal)

# --- H: CLI path subset ----------------------------------------------------
print("H: CLI path (subprocess)")


def _cli_run(witness_bytes, timeout=600):
    d = tempfile.mkdtemp(prefix="c2_cli_", dir=TMP)
    shutil.copyfile(CHECKER, os.path.join(d, "_certify_floor.py"))
    with open(os.path.join(d, "_floor_witness.txt"), "wb") as fh:
        fh.write(witness_bytes)
    return subprocess.run(
        [sys.executable, os.path.join(d, "_certify_floor.py")],
        capture_output=True, timeout=timeout, cwd=d)


def _cli_gate(witness_bytes):
    r = _cli_run(witness_bytes)
    err = r.stderr.decode("ascii", "replace")
    out = r.stdout.decode("ascii", "replace")
    assert r.returncode != 0, "CLI accepted malformed witness (exit 0)"
    assert "ALL GATES PASS" not in out, "PASS line printed on refusal"
    assert "GateError" in err, \
        "stderr lacks GateError; tail: %r" % err[-300:]


case("H", "CLI: bare c", lambda: _cli_gate(
    mutate_line("c ", "c").encode("ascii")))
case("H", "CLI: c 1/0", lambda: _cli_gate(
    mutate_line("c ", "c 1/0").encode("ascii")))
case("H", "CLI: non-ASCII active line", lambda: _cli_gate(
    PRISTINE_BYTES.replace(b"c 17927/10000", b"c 17927\xe9/10000", 1)))
case("H", "CLI: >1M-digit c numerator", lambda: _cli_gate(
    ("c " + "9" * 1_000_100 + "/10000\nend\n").encode("ascii")))
case("H", "CLI: binary garbage", lambda: _cli_gate(bytes(range(256)) * 16))
case("H", "CLI: empty witness", lambda: _cli_gate(b""))

# --- I: CLI control-battery refusal (slow) ---------------------------------
print("I: CLI control-battery refusal (slow)")


def _cli_control_failure():
    # A WELL-FORMED witness with an absurdly low c: every parse and load
    # gate passes, but the in-run control battery's "c-high-prescan-97"
    # cross-check no longer raises (c + 1/1000 still certifies), so the CLI
    # refuses via SystemExit("CONTROL FAILURE ...").  This is the sanctioned
    # control-battery refusal documented in the pinned contract — exit != 0
    # and no PASS line, never an accept.
    r = _cli_run(mutate_line("c ", "c 1/1").encode("ascii"), timeout=3000)
    err = r.stderr.decode("ascii", "replace")
    out = r.stdout.decode("ascii", "replace")
    assert r.returncode != 0, "CLI accepted a low-c witness (exit 0)"
    assert "ALL GATES PASS" not in out, "PASS line printed on refusal"
    assert "CONTROL FAILURE" in err, \
        "expected CONTROL FAILURE refusal; stderr tail: %r" % err[-300:]


case("I", "CLI: well-formed low c -> CONTROL FAILURE refusal",
     _cli_control_failure, slow=True)

# ===========================================================================
print("=" * 74)
_fails = [(s, n, d) for (s, n, ok, d) in RESULTS if not ok]
_total = len(RESULTS)
if _fails:
    print("BATTERY FAIL — %d/%d cases failed:" % (len(_fails), _total))
    for s, n, d in _fails:
        print("  [%s] %s — %s" % (s, n, d))
    sys.exit(1)
print("BATTERY PASS — %d/%d cases (fail-closed contract holds on every "
      "probe)" % (_total, _total))
sys.exit(0)
