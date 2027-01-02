#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""_build_lb.py — certified global LB engine for I*_n (C6, Erdős #1131).

BUILDER: floats steer exploration ORDER and preconditioner proposals only;
every certified quantity is exact rational (imported from _lib_exact, which is
exact-only). Emits a replayable certificate witness_lb_n{n}.txt.gz that
_certify_lb.py re-verifies fail-closed, step by step, with no reliance on any
number computed here.

Method per box (all certified enclosures outward, dyadic-compressed). Every
stage is SCREENED first by a float mirror (_build_fmirror) — the screen
decides which exact computation to attempt; wrong screens only cost time:
  1. value floors: SPD trace floor max(2tr(Y)-sup tr(YKY), tr(Y)^2/sup)
     ('V G'), kernel-only Christoffel+pair floor ('V F' via floor_kernel),
     full per-term max(N_lo/D_hi, 1/Kmax) with adjacent-pair 2x2 Gram
     upgrades ('V F').
  2. monotone collapse: sign-definite interval gradient component => min over
     box attained on that face (sound on separated boxes: every point of a
     separated box is strictly ordered; I smooth there).
  3. centered second-order Taylor floor (interval Hessian + Gershgorin).
  4. Krawczyk on the free-variable stationarity system: 'empty' kills the box
     (no stationary point; sound when free vars strictly inside (-1,1),
     separated); 'inside' contracts to a tiny box whose direct interval
     value is the leaf floor.
  5. P-leaf: box thin in every coordinate -> direct interval value floor.
Global LB = min(PRUNE, min over leaf floors), PRUNE = UB_exact - tau.
WLOG x_1 + x_n <= 0 by reflection invariance (control-verified).

SHARDED MODE (process-parallel, certificate unchanged):
  python _build_lb.py --master N W   run phase A in-process until the heap
                                     holds >= ~24*W boxes, then split it
                                     round-robin over W worker processes;
                                     merge partial certificates into the
                                     standard witness (certifier untouched:
                                     it replays the merged tree from the
                                     root and cannot tell how it was built).
  python _build_lb.py --worker N job out base step   internal.
Node-id discipline: phase A allocates 0,1,2,...; worker w allocates
BIGBASE+w, BIGBASE+w+W, ... — disjoint ranges, so merged lines never
collide.  A worker failure aborts the master (missing subtree would be
caught fail-closed by the certifier anyway).
"""
import gzip
import heapq
import itertools
import os
import subprocess
import sys
import time
from _lib_exact import F

import _lib_exact as X
import _build_fmirror as M

BASE = os.path.dirname(os.path.abspath(__file__))
EPS_SCR = 1e-9          # screen slack (wrong screens cost time, never soundness)

MAX_BOXES = int(os.environ.get("C6_MAX_BOXES", "400000"))
TIME_CAP = float(os.environ.get("C6_TIME_CAP", "7200"))
TAU_NUM = F(os.environ.get("C6_TAU_NUM", "8/100000"))   # tau = TAU_NUM / n
THIN = F(1, 1 << 44)
BIGBASE = 10 ** 9       # worker node-id base (phase A stays far below)


def read_ub(n):
    path = os.path.join(BASE, "witness_ub_n%d.txt" % n)
    nodes = None
    val = None
    with open(path, "r", encoding="ascii") as f:
        for line in f:
            t = line.split()
            if not t or t[0].startswith("#"):
                continue
            if t[0] == "nodes":
                nodes = tuple(X.parse_fr(s) for s in t[1:])
            elif t[0] == "I":
                val = X.parse_fr(t[1])
    if nodes is None or val is None:
        raise RuntimeError("bad UB witness for n=%d" % n)
    if not X.certify_value_claim(nodes, val):
        raise RuntimeError("UB witness does not certify at n=%d" % n)
    return nodes, val


def float_hess_inv(st, box, free):
    """Float preconditioner proposal C ~ H^{-1} at box center (floats OK:
    any C is sound; quality only affects contraction). Returns exact dyadic
    Fraction matrix."""
    n = st.n
    c = tuple(X._floor_dy((iv[0] + iv[1]) / 2, 64) for iv in box)
    cbox = tuple((v, v) for v in c)
    core = X.BoxCore(st, cbox)
    H = X.hess_enclosure(st, core)
    d = len(free)
    A = [[float(H[free[i]][free[j]][0]) for j in range(d)] for i in range(d)]
    # Gauss-Jordan float inverse with partial pivoting
    M = [row[:] + [1.0 if i == j else 0.0 for j in range(d)]
         for i, row in enumerate(A)]
    for col in range(d):
        piv = max(range(col, d), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(d):
            if r != col:
                f0 = M[r][col]
                if f0:
                    M[r] = [a - f0 * b for a, b in zip(M[r], M[col])]
    return [[X.limden(M[i][d + j], 1 << 24) for j in range(d)]
            for i in range(d)]


class Engine(object):
    """One branch-and-bound engine pass over an initial heap of boxes.

    Mutates .lines / .leaf_floors / .heap in place.  status:
      'done'   heap emptied, every box resolved
      'budget' box/time budget hit, remaining heap flushed to honest U leaves
      'split'  stop_heap reached (master phase A): heap intact for sharding
    """

    def __init__(self, n, st, fst, ub, prune, nid, label="", tight=False):
        self.n = n
        self.st = st
        self.fst = fst
        self.ub = ub
        self.prune = prune
        self.prune_f = float(prune)
        self.nid = nid
        self.label = label
        self.tight = tight              # fmt2 centered-form pair floors
        self.lines = {}
        self.leaf_floors = []
        self.heap = []
        self.tie = itertools.count()
        self.boxes = 0
        self.best_center = None

    def push(self, fl, i, box, iflag, dep):
        heapq.heappush(self.heap, (fl, next(self.tie), i, box, iflag, dep))

    def _diag_dump(self):
        n, fst = self.n, self.fst
        agg = {}
        for e in self.heap:
            fb = tuple((float(v[0]), float(v[1])) for v in e[3])
            sep = all(fb[i][1] < fb[i + 1][0] for i in range(n - 1))
            wm = max(v[1] - v[0] for v in fb)
            kb = (sep, round(wm, 2))
            agg[kb] = agg.get(kb, 0) + 1
        print("DIAG frontier aggregate (sep, wmax)->count:")
        for kb in sorted(agg, key=lambda z: -agg[z])[:15]:
            print("   %s  %d" % (kb, agg[kb]))
        for e in heapq.nsmallest(25, self.heap):
            fb = tuple((float(v[0]), float(v[1])) for v in e[3])
            sep = all(fb[i][1] < fb[i + 1][0] for i in range(n - 1))
            fc2 = M.FCore(fst, fb)
            s_t = M.ffloor_terms(fst, fc2, self.tight)
            s_k = M.ffloor_kernel(fst, fb, self.tight)
            s_g = M.ftrace(fst, fb)
            s_ty = None
            if sep:
                ty = M.ftaylor(fst, fc2)
                if ty is not None:
                    s_ty = ty[0]
            print("DIAG fl=%.4f dep=%d sep=%d t=%s k=%s g=%s ty=%s"
                  % (e[0], e[5], sep, s_t, s_k, s_g, s_ty))
            print("     box=%s" % (["%.3f..%.3f" % v for v in fb],))
        sys.stdout.flush()

    def _flush(self, bid, box):
        st = self.st
        fl2 = X.floor_kernel(st, box, tight=self.tight)
        tr2 = X.trace_floor(st, box)
        if tr2 is not None and (fl2 is None or tr2 > fl2):
            fl2 = tr2
        if fl2 is None:
            self.lines[bid] = "U D"
        else:
            self.lines[bid] = "U %s" % X.fr_str(fl2)
            self.leaf_floors.append((bid, fl2))

    def run(self, max_boxes, time_cap, stop_heap=None):
        n, st, fst = self.n, self.st, self.fst
        prune, prune_f = self.prune, self.prune_f
        lines, leaf_floors, heap = self.lines, self.leaf_floors, self.heap
        nid = self.nid
        t0 = time.time()
        last = t0
        status = "done"
        processed0 = self.boxes
        while heap:
            _, _, bid, box, iflag, dep = heapq.heappop(heap)
            self.boxes += 1
            if (self.boxes - processed0) % 64 == 0:
                now = time.time()
                if now - last > 15:
                    worst = min([x[0] for x in heap] + [1e9])
                    print("  %sboxes=%d heap=%d worstfloor=%.9f t=%.0fs"
                          % (self.label, self.boxes, len(heap), worst,
                             now - t0))
                    sys.stdout.flush()
                    last = now
                if (stop_heap is not None and len(heap) >= stop_heap):
                    # master phase A cut: current box goes back intact
                    heapq.heappush(
                        heap, (-1e9, next(self.tie), bid, box, iflag, dep))
                    return "split"
                if (self.boxes - processed0 >= max_boxes
                        or now - t0 > time_cap):
                    status = "budget"
                    if os.environ.get("C6_DIAG"):
                        self._diag_dump()
                    self._flush(bid, box)
                    while heap:
                        _, _, b2, box2, _, _ = heapq.heappop(heap)
                        self._flush(b2, box2)
                    break
            # -------------- float screens (never certified) --------------
            fbox = tuple((float(iv[0]), float(iv[1])) for iv in box)
            fc = M.FCore(fst, fbox)
            scr_terms = M.ffloor_terms(fst, fc, self.tight)
            scr_kern = M.ffloor_kernel(fst, fbox, self.tight)
            scr_trace = M.ftrace(fst, fbox)
            core = None                 # lazy exact core
            fl = None                   # best exact floor found (Fraction)
            # degenerate screen -> exact decision
            if scr_terms is None:
                core = X.BoxCore(st, box)
                efl, _ = X.floor_terms(st, core, tight=self.tight)
                if efl is None:
                    lines[bid] = "V D"
                    continue
                fl = efl
                if fl >= prune:
                    lines[bid] = "V F %s" % X.fr_str(fl)
                    continue
            # trace screen -> exact V G leaf
            if scr_trace is not None and scr_trace >= prune_f - EPS_SCR:
                etr = X.trace_floor(st, box)
                if etr is not None and etr >= prune:
                    lines[bid] = "V G %s" % X.fr_str(etr)
                    continue
            # kernel-only screen -> exact V F leaf without BoxCore
            if scr_kern is not None and scr_kern >= prune_f - EPS_SCR:
                ek = X.floor_kernel(st, box, early=prune, tight=self.tight)
                if ek is not None and ek >= prune:
                    lines[bid] = "V F %s" % X.fr_str(ek)
                    continue
            # full terms screen -> exact V F leaf
            if (scr_terms is not None and scr_terms >= prune_f - EPS_SCR
                    and fl is None):
                if core is None:
                    core = X.BoxCore(st, box)
                efl, _ = X.floor_terms(st, core, early=prune,
                                       tight=self.tight)
                if efl is None:
                    lines[bid] = "V D"
                    continue
                fl = efl
                if fl >= prune:
                    lines[bid] = "V F %s" % X.fr_str(fl)
                    continue
            widths = [iv[1] - iv[0] for iv in box]
            wmax = max(widths)
            wmax_f = float(wmax)
            if X.separated(box) and wmax <= THIN:
                v = X.box_I_lo(st, box)
                lines[bid] = "P %s" % X.fr_str(v[0])
                leaf_floors.append((bid, v[0]))
                continue
            prio = max((s for s in (scr_terms, scr_kern, scr_trace,
                                    float(fl) if fl is not None else None)
                        if s is not None), default=-1e9)
            fg = None
            if fc.sep:
                fg = M.fgrad(fst, fc)
            # collapse: float proposes coordinate+side, exact confirms.
            # WLOG-safety: no H-collapse of x_1, no L-collapse of x_n
            # (could evict the tracked half-space minimizer; see PROBLEM.md).
            if fg is not None:
                g = None
                did = False
                for m in range(n):
                    if widths[m] == 0:
                        continue
                    side = None
                    if fg[m][0] > 1e-12 and m != n - 1:
                        side = "L"
                    elif fg[m][1] < -1e-12 and m != 0:
                        side = "H"
                    if side is None:
                        continue
                    if g is None:
                        if core is None:
                            core = X.BoxCore(st, box)
                        try:
                            g = X.grad_enclosure(st, core)
                        except X.CertFail:
                            break
                    ok = (g[m][0] >= 0) if side == "L" else (g[m][1] <= 0)
                    if not ok:
                        continue
                    val = box[m][0] if side == "L" else box[m][1]
                    child = X.contract_box(
                        box[:m] + ((val, val),) + box[m + 1:], True)
                    if child is None:
                        continue
                    cid = next(nid)
                    lines[bid] = "C %d %s %d" % (m, side, cid)
                    self.push(prio, cid, child, False, dep + 1)
                    did = True
                    break
                if did:
                    continue
            # taylor: float screens both the floor and the center-value note
            if fc.sep and wmax_f < 0.25:
                ft = M.ftaylor(fst, fc)
                if ft is not None:
                    tflo, tchi = ft
                    if tchi < (self.best_center[0] if self.best_center
                               else float(self.ub)):
                        self.best_center = (
                            tchi, tuple((iv[0] + iv[1]) / 2 for iv in box))
                    if tflo > prio:
                        prio = tflo
                    if tflo >= prune_f - EPS_SCR:
                        if core is None:
                            core = X.BoxCore(st, box)
                        try:
                            tf, Ic, c = X.taylor_floor(st, core)
                            if tf >= prune:
                                lines[bid] = "V T %s" % X.fr_str(tf)
                                continue
                            if fl is None or tf > fl:
                                fl = tf
                                if float(tf) > prio:
                                    prio = float(tf)
                        except X.CertFail:
                            pass
            free = [m for m in range(n) if widths[m] > 0]
            kraw_ok = (fc.sep and free and wmax_f < 0.12
                       and (0 not in free or box[0][0] > F(-1))
                       and (n - 1 not in free or box[n - 1][1] < F(1)))
            if kraw_ok:
                Cf = M.fhessinv_center(fst, fbox, free)
                fverdict = (M.fkraw(fst, fc, free, Cf)
                            if Cf is not None else "none")
                if fverdict in ("empty", "inside") and X.separated(box):
                    C = [[X.limden(Cf[i][j], 1 << 24)
                          for j in range(len(free))]
                         for i in range(len(free))]
                    if core is None:
                        core = X.BoxCore(st, box)
                    try:
                        Ky, verdict = X.krawczyk(st, core, free, C)
                    except X.CertFail:
                        verdict = "none"
                    if verdict == "empty":
                        lines[bid] = "KE %d %s" % (
                            len(free), " ".join(X.fr_str(C[i][j])
                                                for i in range(len(free))
                                                for j in range(len(free))))
                        continue
                    if verdict == "inside":
                        # contract iterations with the same C
                        cur = list(box)
                        for it in range(60):
                            for i, f0 in enumerate(free):
                                lo = max(cur[f0][0], Ky[i][0])
                                hi = min(cur[f0][1], Ky[i][1])
                                cur[f0] = (lo, hi)
                            if max(cur[f0][1] - cur[f0][0]
                                   for f0 in free) < F(1, 1 << 100):
                                break
                            core2 = X.BoxCore(st, tuple(cur))
                            try:
                                Ky, v2 = X.krawczyk(st, core2, free, C)
                            except X.CertFail:
                                break
                            if v2 == "empty":
                                break
                        v = X.box_I_lo(st, tuple(cur))
                        lines[bid] = "KI %d %s F %s" % (
                            len(free), " ".join(X.fr_str(C[i][j])
                                                for i in range(len(free))
                                                for j in range(len(free))),
                            X.fr_str(v[0]))
                        leaf_floors.append((bid, v[0]))
                        continue
            # split widest (float-gradient-weighted when available).
            # (Dead end tried 2026-08-12: separation-driven splitting at the
            # overlap midpoint of the most-overlapping adjacent pair — 16x
            # MORE boxes at n=4 (297k+ vs 18316). Forcing separation early
            # creates barely-separated wide boxes in the coalescence regime
            # where all floors are weak. Width-driven splitting dissolves
            # overlap naturally once widths drop below node spacing.)
            scores = []
            for mm in range(n):
                w = float(widths[mm])
                if w == 0:
                    scores.append(-1.0)
                    continue
                gw = 1.0
                if fg is not None:
                    gw += max(abs(fg[mm][0]), abs(fg[mm][1]))
                scores.append(w * gw)
            m = max(range(n), key=lambda i: scores[i])
            lo, hi = box[m]
            mid = X._floor_dy((lo + hi) / 2, 64)
            if not (lo < mid < hi):
                mid = (lo + hi) / 2
            kids = []
            for part in ((lo, mid), (mid, hi)):
                child = X.contract_box(box[:m] + (part,) + box[m + 1:], True)
                if child is None:
                    kids.append("x")
                else:
                    cid = next(nid)
                    kids.append(str(cid))
                    self.push(prio, cid, child, iflag, dep + 1)
            lines[bid] = "S %d %s %s %s" % (m, X.fr_str(mid),
                                            kids[0], kids[1])
        return status


def _tight_mode(n):
    """fmt2 (centered-form pair floors) on by default from n=6 up; the
    n<=5 certificates of record are frozen fmt1 builds.  Env override
    C6_TIGHT=0/1 for experiments."""
    v = os.environ.get("C6_TIGHT")
    if v is not None:
        return bool(int(v))
    return n >= 6


def _setup(n):
    st = X.Static(n)
    fst = M.FStat(st)
    ub_nodes, ub = read_ub(n)
    tau = TAU_NUM / n
    prune = ub - tau
    print("n=%d UB=%s tau=%.3g prune=%s" % (n, X.dec_str(ub, 12, "ceil"),
                                            float(tau),
                                            X.dec_str(prune, 12, "floor")))
    return st, fst, ub, tau, prune


def _write_outputs(n, ub, tau, lines, leaf_floors, status, boxes, elapsed,
                   best_center, tight=False):
    prune = ub - tau
    lb = prune
    for _, flr in leaf_floors:
        if flr is not None and flr < lb:
            lb = flr
    path = os.path.join(BASE, "witness_lb_n%d.txt.gz" % n)
    with gzip.open(path, "wt", encoding="ascii") as f:
        f.write("C6LB %s n=%d wlog=1\n" % ("fmt2" if tight else "fmt1", n))
        f.write("ub %s\n" % X.fr_str(ub))
        f.write("tau %s\n" % X.fr_str(tau))
        f.write("lb %s\n" % X.fr_str(lb))
        for i in sorted(lines):
            f.write("%d %s\n" % (i, lines[i]))
        f.write("end\n")
    with open(os.path.join(BASE, "lb_summary_n%d.txt" % n), "w",
              encoding="ascii") as f:
        f.write("n %d\nstatus %s\nboxes %d\nseconds %.1f\n"
                % (n, status, boxes, elapsed))
        f.write("ub %s\nlb %s\n" % (X.fr_str(ub), X.fr_str(lb)))
        f.write("ub_dec %s\nlb_dec %s\n" % (X.dec_str(ub, 12, "ceil"),
                                            X.dec_str(lb, 12, "floor")))
        gap = ub - lb
        f.write("gap %.6g\n" % float(gap))
        dlo, dhi = n * (2 - ub), n * (2 - lb)
        f.write("c_n [%s, %s] width %.6g\n"
                % (X.dec_str(dlo, 12, "floor"), X.dec_str(dhi, 12, "ceil"),
                   float(dhi - dlo)))
    print("n=%d %s: boxes=%d t=%.1fs LB=%s gap=%.3g c_n width=%.3g"
          % (n, status, boxes, elapsed, X.dec_str(lb, 12, "floor"),
             float(ub - lb), float(n * (ub - lb))))
    if best_center is not None and best_center[0] < float(ub):
        print("  note: interior center beat UB in float: %.15f (re-run "
              "_build_ub if material)" % best_center[0])


def run(n):
    t0 = time.time()
    st, fst, ub, tau, prune = _setup(n)
    tight = _tight_mode(n)
    full = tuple((F(-1), F(1)) for _ in range(n))
    root = X.contract_box(full, True)
    nid = itertools.count()
    eng = Engine(n, st, fst, ub, prune, nid, tight=tight)
    rid = next(nid)                       # 0
    eng.push(-1e9, rid, root, False, 0)
    status = eng.run(MAX_BOXES, TIME_CAP)
    _write_outputs(n, ub, tau, eng.lines, eng.leaf_floors, status,
                   eng.boxes, time.time() - t0, eng.best_center, tight)
    return 0


# ---------------------------------------------------------------------------
# sharded mode
# ---------------------------------------------------------------------------

def master(n, W):
    t0 = time.time()
    st, fst, ub, tau, prune = _setup(n)
    tight = _tight_mode(n)
    full = tuple((F(-1), F(1)) for _ in range(n))
    root = X.contract_box(full, True)
    nid = itertools.count()
    eng = Engine(n, st, fst, ub, prune, nid, label="A ", tight=tight)
    rid = next(nid)
    eng.push(-1e9, rid, root, False, 0)
    stop_heap = int(os.environ.get("C6_SHARD_HEAP", "0")) or max(64, 24 * W)
    status = eng.run(MAX_BOXES, TIME_CAP, stop_heap=stop_heap)
    if status != "split":
        # problem resolved (or budgeted) before sharding was worthwhile
        _write_outputs(n, ub, tau, eng.lines, eng.leaf_floors, status,
                       eng.boxes, time.time() - t0, eng.best_center, tight)
        return 0
    entries = sorted(eng.heap)            # by priority: spread hard boxes
    print("master: phase A processed %d boxes, sharding %d heap boxes "
          "over %d workers" % (eng.boxes, len(entries), W))
    sys.stdout.flush()
    jobs = [[] for _ in range(W)]
    for i, e in enumerate(entries):
        jobs[i % W].append(e)
    procs = []
    for w in range(W):
        if not jobs[w]:
            continue
        job = os.path.join(BASE, "_shard_n%d_w%d.job" % (n, w))
        out = os.path.join(BASE, "_shard_n%d_w%d.out" % (n, w))
        log = os.path.join(BASE, "_shard_n%d_w%d.log" % (n, w))
        with open(job, "w", encoding="ascii") as f:
            for (prio, _, bid, box, iflag, dep) in jobs[w]:
                f.write("R %d %d %d %.17g %s\n"
                        % (bid, dep, 1 if iflag else 0, prio,
                           " ".join(X.fr_str(v) for iv in box for v in iv)))
        lf = open(log, "w")
        p = subprocess.Popen(
            [sys.executable, os.path.abspath(__file__), "--worker",
             str(n), job, out, str(BIGBASE + w), str(W)],
            stdout=lf, stderr=subprocess.STDOUT, cwd=BASE)
        procs.append((w, p, lf, out))
    lines = dict(eng.lines)
    leaf_floors = list(eng.leaf_floors)
    boxes = eng.boxes
    status = "done"
    failed = []
    for w, p, lf, out in procs:
        rc = p.wait()
        lf.close()
        if rc != 0:
            failed.append(w)
            continue
        with open(out, "r", encoding="ascii") as f:
            for line in f:
                t = line.split(None, 2)
                if t[0] == "status":
                    if t[1] != "done":
                        status = "budget"
                elif t[0] == "boxes":
                    boxes += int(t[1])
                elif t[0] == "F":
                    leaf_floors.append((int(t[1]), X.parse_fr(t[2].strip())))
                elif t[0] == "L":
                    i2, rest = t[1], t[2].rstrip("\n")
                    lines[int(i2)] = rest
        print("master: worker %d merged (t=%.0fs)" % (w, time.time() - t0))
        sys.stdout.flush()
    if failed:
        raise RuntimeError("workers failed: %s — certificate NOT written"
                           % failed)
    _write_outputs(n, ub, tau, lines, leaf_floors, status, boxes,
                   time.time() - t0, eng.best_center, tight)
    for w in range(W):
        for suff in (".job", ".out"):
            pth = os.path.join(BASE, "_shard_n%d_w%d%s" % (n, w, suff))
            if os.path.exists(pth):
                os.remove(pth)
    return 0


def worker(n, jobfile, outfile, base, step):
    st = X.Static(n)
    fst = M.FStat(st)
    _, ub = read_ub(n)
    tau = TAU_NUM / n
    prune = ub - tau
    nid = itertools.count(base, step)
    eng = Engine(n, st, fst, ub, prune, nid, label="w%d " % (base - BIGBASE),
                 tight=_tight_mode(n))
    with open(jobfile, "r", encoding="ascii") as f:
        for line in f:
            t = line.split()
            if not t or t[0] != "R":
                continue
            bid, dep, iflag = int(t[1]), int(t[2]), t[3] == "1"
            prio = float(t[4])
            vals = [X.parse_fr(s) for s in t[5:]]
            box = tuple((vals[2 * i], vals[2 * i + 1]) for i in range(n))
            eng.push(prio, bid, box, iflag, dep)
    status = eng.run(MAX_BOXES, TIME_CAP)
    with open(outfile, "w", encoding="ascii") as f:
        f.write("status %s\n" % status)
        f.write("boxes %d\n" % eng.boxes)
        for bid, flr in eng.leaf_floors:
            f.write("F %d %s\n" % (bid, X.fr_str(flr)))
        for i in sorted(eng.lines):
            f.write("L %d %s\n" % (i, eng.lines[i]))
    print("worker done: status=%s boxes=%d" % (status, eng.boxes))
    return 0


def main():
    args = sys.argv[1:]
    if args and args[0] == "--master":
        return master(int(args[1]), int(args[2]))
    if args and args[0] == "--worker":
        return worker(int(args[1]), args[2], args[3], int(args[4]),
                      int(args[5]))
    ns = [int(a) for a in args] or [4]
    for n in ns:
        run(n)
    return 0


if __name__ == "__main__":
    sys.exit(main())
