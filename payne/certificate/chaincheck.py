"""Verifier.  Which d are covered: hashes the slab files again, keeps those that BOTH logs (iv_log.jsonl, exact_log.jsonl) call CERTIFIED with the same sha256 and the
same end points, and forms the exact union of the closed intervals [dm,dp].  Consecutive slabs must share a point (dm_next <= dp).
usage: python chaincheck.py FOLDER_OR_FILES.. [from=0] [to=3]"""
import sys, os, json, glob, hashlib
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
import numpy as np
here = os.path.dirname(os.path.abspath(__file__))
def read(log):
    d = {}
    for l in open(os.path.join(here, log), encoding="utf-8"):
        r = json.loads(l)
        if len(r.get("sha256", "")) == 64 and r["CERTIFIED"] is True: d[r["sha256"]] = r
    return d
def main(a):
    o = dict(x.split("=", 1) for x in a if "=" in x and not os.path.exists(x)); fs = []
    for x in a:
        if os.path.isdir(x): fs += sorted(glob.glob(os.path.join(x, "*.npz")))
        elif os.path.isfile(x): fs.append(x)
    iv, ex = read("iv_log.jsonl"), read("exact_log.jsonl"); L = []; rest = []
    for f in fs:
        h = hashlib.sha256(open(f, "rb").read()).hexdigest(); z = np.load(f, allow_pickle=False); dm, dp = float(z["dm"]), float(z["dp"])
        if h in iv and h in ex and all((r["dm"], r["dp"]) == (dm, dp) for r in (iv[h], ex[h])): L.append((Fr(dm), Fr(dp), os.path.basename(f), h))
        else: rest.append((os.path.basename(f), "interval" if h in iv else "-", "exact" if h in ex else "-"))
    L.sort(); U = []
    for m, p, f, h in L:
        if U and m <= U[-1][1]: U[-1][1] = max(U[-1][1], p); U[-1][2].append(f)
        else: U.append([m, p, [f]])
    for m, p, f in U: print("covered [%s, %s] = [%r, %r] by %s" % (m, p, float(m), float(p), ", ".join(f)))
    print("not certified by both:", rest)
    lo, hi = Fr(o.get("from", "0")), Fr(o.get("to", "3")); good = any(m <= lo and hi <= p for m, p, f in U); print("CHAIN [%s, %s] CERTIFIED: %s" % (lo, hi, good)); return good
if __name__ == "__main__": main(sys.argv[1:])
