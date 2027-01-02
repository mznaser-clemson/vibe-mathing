"""Agreement of the Lean package with the Python checkers on the same numbers.

1. decoding  every number of the twelve files: Lean's reader of data/slabs/*.json against
             Python's reader of the original slabs/*.npz (exact fractions)
2. boxes     per file: number of start boxes, of boxes and of control matrices in the hints;
             boxes of the strip at the mediator; smallest control value of a11 on the strip
             (Lean's exact value against the value of ivcheck.Cert.wall_test)
3. far       the 144 entries of the matrix of the unbounded region (Lean against ivcheck.pointF)
4. nets      all control matrices of sample boxes (Lean, nodes k/16, against exactcheck.X.net,
             nodes k/n): exact equality of every entry

usage (from the folder of lakefile.toml, after `lake build payne_dump`):
    python -B tools/agree.py CERTIFICATE_FOLDER [control]
CERTIFICATE_FOLDER holds ivcheck.py, exactcheck.py and slabs/*.npz.
With the word `control`, one number on the Python side of each comparison is changed by 2^-30
(or one count by 1); every comparison then has to report DIFFER, and the exit code is 1.
"""
import sys, os, json, hashlib, subprocess, time
sys.dont_write_bytecode = True
from fractions import Fraction as Fr

cert = os.path.abspath(sys.argv[1])
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, cert); sys.path.insert(0, here)
import numpy as np
from gmpy2 import mpq
import ivcheck, exactcheck as ec
import export_boxes as eb

exe = os.path.join(".lake", "build", "bin", "payne_dump")
if os.name == "nt": exe += ".exe"
def lean(*a):
    return subprocess.run([exe, *a], capture_output=True, text=True, check=True, timeout=300,
                          env=dict(os.environ, LEAN_NUM_THREADS="8")).stdout.replace("\r\n", "\n")
def fs(x):
    x = Fr(x); return "%d/%d" % (x.numerator, x.denominator)
def ms(x):
    return "%d/%d" % (x.numerator, x.denominator)
sha = lambda t: hashlib.sha256(t.encode()).hexdigest()[:16]
control = "control" in sys.argv[2:]
ok = True; res = []
def report(name, same, detail):
    global ok
    ok &= bool(same); res.append(bool(same)); print("%-9s %s  %s" % (name, "AGREE" if same else "DIFFER", detail), flush=True)

names = sorted(f[:-4] for f in os.listdir(os.path.join(cert, "slabs")) if f.endswith(".npz"))
assert len(names) == 12
t0 = time.time()

# 1. decoding
out = []; count = 0
for k, n in enumerate(names):
    f = np.load(os.path.join(cert, "slabs", n + ".npz"), allow_pickle=False)
    g = {x: np.array(f[x], float) for x in f.files if x != "fmt"}
    out.append("file %d" % k)
    for key, lab in (("dm", "dm"), ("dp", "dp"), ("KA2", "KA2"), ("B0", "B0")):
        out.append("%s %s" % (lab, fs(float(g[key])))); count += 1
    for key in ("PH", "b1", "b2", "rho", "far"):
        for x in g[key]: out.append("%s %s" % (key, fs(float(x)))); count += 1
    C = g["C"]; out.append("C %d %d %d" % C.shape)
    for a in C:
        for r in a: out.append(" ".join(fs(float(x)) for x in r)); count += len(r)
if control:
    i = next(j for j in range(1000, len(out)) if out[j][0] in "-0123456789")   # a row of coefficients
    w = out[i].split(" "); w[0] = fs(Fr(w[0]) + Fr(1, 2**30)); out[i] = " ".join(w)
py = "\n".join(out) + "\n"; ln = lean("decoded")
report("decoding", py == ln, "%d numbers in 12 files; text sha256 %s (Python) %s (Lean)" % (count, sha(py), sha(ln)))

# 2. boxes
ls = lean("stats").strip().split("\n"); same = len(ls) == 12; rows = []
for k, n in enumerate(names):
    h = json.load(open(os.path.join("data", "boxes", n + ".json")))
    def walk(t): return 1 if "m" in t else walk(t["l"]) + walk(t["r"])
    c = ivcheck.Cert(os.path.join(cert, "slabs", n + ".npz"))
    wc, wt, wlow, wn = eb.wall(c)
    okw, nw, low, _ = c.wall_test()
    w = ls[k].split(); d = dict(zip(w[2::2], w[3::2]))
    boxes = sum(walk(t) for t in h["cells"]) + (1 if control and k == 3 else 0)
    mats = 0
    def count(t, a1, b1, a2, b2):
        global mats
        if "m" in t:
            lo = lambda a, b: 0 if a <= 0 <= b else min(a*a, b*b)
            rlo, rhi = lo(a1, b1)+lo(a2, b2), max(a1*a1, b1*b1)+max(a2*a2, b2*b2); K = Fr(c.KA2)
            mats += (0 if rlo > K else 220) + (0 if rhi < K else 84); return
        if t["d"] == 1: m = (a1+b1)/2; count(t["l"], a1, m, a2, b2); count(t["r"], m, b1, a2, b2)
        else: m = (a2+b2)/2; count(t["l"], a1, b1, a2, m); count(t["r"], a1, b1, m, b2)
    for t, st in zip(h["cells"], c.starts()): count(t, *[Fr(float(v)) for v in st[:4]])
    r = (int(d["start"]) == len(h["cells"]) == len(c.starts()) and int(d["boxes"]) == boxes and int(d["matrices"]) == mats
         and int(d["wall_boxes"]) == sum(walk(t) for t in wt) and wn == nw
         and d["wall_a11"] == fs(wlow) and okw and float(Fr(wlow)) == low[0])
    same &= r; rows.append("  file %2d  start %3s  boxes %3s  matrices %6s  strip boxes %2s  a11 >= %.3e" % (k+1, d["start"], d["boxes"], d["matrices"], d["wall_boxes"], float(Fr(wlow))))
report("boxes", same, "12 files; smallest control value of a11 equal as exact fractions")
print("\n".join(rows), flush=True)

# 3. far
c = ivcheck.Cert(os.path.join(cert, "slabs", names[0] + ".npz"))
cst = [Fr(float(x)) for x in c.const]; o = [Fr(0)]*19
F = ivcheck.pointF(Fr(0), Fr(0), cst, o, o, False, 1/Fr(c.KA2), c.Qx, Fr(c.B0))
if control: F[6][6] += Fr(1, 2**30)
py = "".join("%d %d %s\n" % (p, q, fs(F[p][q])) for p in range(12) for q in range(12))
report("far", py == lean("far"), "144 entries")

# 4. nets
tot = 0; same = True; detail = []
for k in (0, 5, 11):
    n = names[k]; h = json.load(open(os.path.join("data", "boxes", n + ".json")))
    x = ec.X(os.path.join(cert, "slabs", n + ".npz"), {}); st = x.c.starts()
    lo = lambda a, b: mpq(0) if a <= 0 <= b else min(a*a, b*b)
    want = {"inside": None, "outside": None}
    for idx, t in enumerate(h["cells"]):
        if "m" not in t: continue
        a1, b1, a2, b2 = [mpq(float(v)) for v in st[idx][:4]]
        rlo, rhi = lo(a1, b1)+lo(a2, b2), max(a1*a1, b1*b1)+max(a2*a2, b2*b2)
        if want["inside"] is None and not rlo > x.K: want["inside"] = idx
        if want["outside"] is None and not rhi < x.K and rlo > x.K: want["outside"] = idx
    for idx in sorted(set(v for v in want.values() if v is not None)):
        a1, b1, a2, b2 = [mpq(float(v)) for v in st[idx][:4]]; i1, i2 = int(st[idx][4]), int(st[idx][5])
        rlo, rhi = lo(a1, b1)+lo(a2, b2), max(a1*a1, b1*b1)+max(a2*a2, b2*b2); strip = b1 <= -x.dm
        out = ["box %s %s %s %s cell %d %d" % (ms(a1), ms(b1), ms(a2), ms(b2), i1, i2)]
        for inside in (True, False):
            if (inside and rlo > x.K) or (not inside and rhi < x.K): continue
            u0 = max(rlo, x.K); u1 = max(rhi, u0*(1+mpq(1, 2**20))); n1, n2 = (10, 9) if inside else (6, 5)
            for e in (0, 1):
                N = x.net(inside, a1, b1, a2, b2, i1, i2, (None if strip else x.dm) if e == 0 else x.dp, u0, u1)
                out.append("net %d %d %d" % (n1, n2, e))
                if control and k == 5 and e == 1: N[17][3][3] += mpq(1, 2**30)
                for M in N: out.append(" ".join(ms(mpq(M[p][q])) for p in range(12) for q in range(p, 12))); tot += 78
        py = "\n".join(out) + "\n"; ln = lean("nets", str(k), str(idx))
        same &= py == ln; detail.append("file %d box %d: %d nets" % (k+1, idx, py.count("net ")))
report("nets", same, "%d entries of control matrices; %s" % (tot, "; ".join(detail)))
if control: print("CONTROL: %s" % ("all four comparisons report DIFFER, as they must" if not any(res) else "FAILED, a changed number was not noticed"))
else: print("RESULT: %s  (%.0f s)" % ("ALL AGREE" if ok else "DISAGREEMENT", time.time()-t0))
sys.exit(0 if ok else 1)
