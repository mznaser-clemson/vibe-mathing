"""Runs the complete certificate from this folder and stops at the first failure (exit code 1).
1. sha256 of every program and data file against README.md, so a changed or malformed file cannot pass.
2. Every checker without -O (the programs use assert), each with its success line and exit code.
usage: python -B run_all.py [quick]     quick: verify_b.py on slab 0 only"""
import glob, hashlib, os, re, subprocess, sys, time
H = os.path.dirname(os.path.abspath(__file__)); os.chdir(H)
want = dict(re.findall(r"^\* `([^`]+)` `([0-9a-f]{64})`", open("README.md", encoding="utf-8").read(), re.M))
slabs = sorted(glob.glob("slabs/s_*.npz"))
def stop(m): print("FAILED:", m); sys.exit(1)
if len(slabs) != 12: stop("12 slab files expected")
for n, h in want.items():
    if hashlib.sha256(open(n, "rb").read()).hexdigest() != h: stop("hash of " + n)
for n in slabs + glob.glob("*.npz") + glob.glob("*.py") + glob.glob("endcheck_fresh/*.py"):
    if n.replace("\\", "/") not in want and os.path.basename(n) != "run_all.py": stop("no hash for " + n)
print("hashes of", len(want), "files agree")
env = {k: v for k, v in os.environ.items() if k not in ("PYTHONOPTIMIZE", "PYTHONPATH")}
END = "END_eps0.8.npz"; OK = '"CERTIFIED": true'
jobs = [(["ivcheck.py", "run"] + slabs, OK, 12), (["exactcheck.py"] + slabs, OK, 12), (["verify_b.py", "chain"], "CHAIN PROVED: 12 hashes", 1)]
jobs += [(["verify_b.py", "slab", str(k)], "PROVED s_", 1) for k in range(1 if "quick" in sys.argv else 12)]
jobs += [(["endcheck.py", END], OK, 1), (["endcheck2.py", END], OK, 1), (["endcheck_blind.py", END], "ALL CONDITIONS (C1)-(C6) CERTIFIED", 1),
         (["endcheck_fresh/endcheck.py"], "ALL CONDITIONS PROVED", 1), (["endcheck_fresh/symbolic.py"], "ALL SYMBOLIC CHECKS PROVED", 1), (["endtest.py", "poles"], "entries with a remaining pole: 0", 3)]
for a, s, n in jobs:
    t = time.time(); p = subprocess.run([sys.executable, "-B"] + a, capture_output=True, text=True, encoding="utf-8", errors="replace", env=env)
    c = 0 if "NOT PROVED" in p.stdout else p.stdout.count(s)      # "NOT PROVED s_" contains "PROVED s_"
    print("%-4s %-34s %d of %d  %.0f s" % ("ok" if p.returncode == 0 and c == n else "BAD", " ".join(a[:3])[:34], c, n, time.time() - t), flush=True)
    if p.returncode or c != n: stop((p.stdout + p.stderr)[-600:])
print("ALL CHECKS PASSED")
