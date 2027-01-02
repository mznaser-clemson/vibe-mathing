"""Runs one of the two further programs for the matrix condition of Theorem 5 on the 12 data files.

The programs are kept as their writers left them (gpt-6.2-sol/work and gpt-6.3-astra/work).  They expect a run folder
that holds work/, certificate-069/slabs/ and a text file proof.md with the sha256 values of the data files.  This
driver builds that folder under the system temporary directory, runs the program there on the chosen data files and
prints the number of boxes and of control matrices.  It writes nothing into the repository folder.

usage: python -B run_further.py sol|astra [indices 0..11, default all] [timeout=SECONDS, default 1800 per data file]
"""
import glob, hashlib, os, re, shutil, subprocess, sys, tempfile, time
sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__)); cert = os.path.dirname(here)
WHO = {"sol": "gpt-6.2-sol", "astra": "gpt-6.3-astra"}
EXPECT = {"sol": (3658, 803696), "astra": (2906, 637032)}      # boxes, control matrices for all 12 data files
def stop(m): print("FAILED:", m); sys.exit(1)
def sha(p): return hashlib.sha256(open(p, "rb").read()).hexdigest()

def main(a):
    opt = dict(x.split("=", 1) for x in a if "=" in x); a = [x for x in a if "=" not in x]
    if not a or a[0] not in WHO: stop("first argument: sol or astra")
    who = a[0]; idx = [int(x) for x in a[1:]] or list(range(12)); limit = float(opt.get("timeout", 1800))
    slabs = sorted(glob.glob(os.path.join(cert, "slabs", "*.npz"))); end = os.path.join(cert, "END_eps0.8.npz")
    if len(slabs) != 12 or not os.path.exists(end): stop("the 13 data files were not found beside this folder")
    if any(not 0 <= i < 12 for i in idx): stop("indices run from 0 to 11")
    run = tempfile.mkdtemp(prefix="payne_further_")
    try:
        shutil.copytree(os.path.join(here, WHO[who], "work"), os.path.join(run, "work"))
        os.makedirs(os.path.join(run, "certificate-069", "slabs"))
        for p in slabs: shutil.copy(p, os.path.join(run, "certificate-069", "slabs"))
        shutil.copy(end, os.path.join(run, "certificate-069"))
        with open(os.path.join(run, "proof.md"), "w", encoding="utf-8") as f:       # the table that both programs look up
            for p in slabs + [end]: f.write("| `%s` | `%s` |\n" % (os.path.basename(p), sha(p)))
        if who == "sol": shutil.copy(os.path.join(here, WHO[who], "one.py"), run)
        env = dict(os.environ, PYTHONIOENCODING="utf-8"); tot = [0, 0]
        for i in idx:
            cmd = [sys.executable, "-B", "one.py", str(i)] if who == "sol" else [sys.executable, "-B", "work/slabs.py", str(i)]
            t = time.time()
            try: p = subprocess.run(cmd, cwd=run, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=limit)
            except subprocess.TimeoutExpired: stop("data file %d: no result within %g s" % (i, limit))
            out = p.stdout
            if who == "sol":
                m = re.search(r"rigorous slab matrix (\d+) (\d+) area", out); ok = p.returncode == 0 and m and "exit clean" in out
            else:
                m = re.search(r"^%d \[(\d+), (\d+)," % i, out, re.M); ok = p.returncode == 0 and m and "far OK" in out
            if not ok: print(out[-1500:]); print(p.stderr[-1500:]); stop("data file %d (%s): the program did not finish its proof" % (i, os.path.basename(slabs[i])))
            b, n = int(m.group(1)), int(m.group(2)); tot[0] += b; tot[1] += n
            print("%s  %-22s PROVED  boxes %5d  control matrices %7d  %5.0f s" % (who, os.path.basename(slabs[i]), b, n, time.time() - t), flush=True)
        print("total: boxes %d, control matrices %d" % tuple(tot))
        if sorted(idx) == list(range(12)):
            if tuple(tot) != EXPECT[who]: stop("totals differ from the stored values %s" % (EXPECT[who],))
            print("ALL 12 DATA FILES PROVED, totals as stored")
    finally:
        shutil.rmtree(run, ignore_errors=True)

if __name__ == "__main__": main(sys.argv[1:])
