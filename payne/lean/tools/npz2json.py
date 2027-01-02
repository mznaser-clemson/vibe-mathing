"""Exact transcription of the data files of Theorem 5 from .npz to JSON text.

Every stored number is a double.  Each of them is an integer multiple of 2^-30 (tested here), and the
JSON file stores the integer n for the number n / 2^30.  The arrays k0, k1, k2, fmt and slack of the
.npz file are not copied: the knot vectors are rebuilt from b1 and b2, and the proof does not use
fmt and slack.

usage: python -B npz2json.py SLABS_FOLDER OUT_FOLDER
"""
import sys, os, json, glob
sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction as Fr

SCALE = 30

def exact(x):
    """the integer n with x = n / 2^SCALE; fails if x is not such a number"""
    x = float(x)
    if x != x or x in (float("inf"), float("-inf")): raise SystemExit("not finite")
    n = Fr(x) * 2**SCALE
    if n.denominator != 1: raise SystemExit("not a multiple of 2^-%d: %r" % (SCALE, x))
    return int(n)

def conv(a):
    a = np.asarray(a, float)
    if a.ndim == 0: return exact(a)
    return [conv(b) for b in a]

def convert(fn):
    f = np.load(fn, allow_pickle=False)
    d = {"scale": SCALE}
    for k in ("dm", "dp", "KA2", "PH", "B0", "b1", "b2", "C", "rho", "far"): d[k] = conv(f[k])
    return d

if __name__ == "__main__":
    src, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    for fn in sorted(glob.glob(os.path.join(src, "s_*.npz"))):
        d = convert(fn)
        name = os.path.basename(fn)[:-4] + ".json"
        with open(os.path.join(out, name), "w", encoding="ascii", newline="\n") as g:
            g.write(json.dumps(d, separators=(",", ":")) + "\n")
        print(name, "C", np.shape(d["C"]), "bytes", os.path.getsize(os.path.join(out, name)))
