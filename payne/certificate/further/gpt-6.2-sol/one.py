"""Driver only: runs the unchanged rigorous.py of this folder on one data file (argument = index 0..11)."""
import sys, time
sys.path.insert(0, "work")
from pathlib import Path
import rigorous as R
p = sorted(Path("certificate-069/slabs").glob("*.npz"))[int(sys.argv[1])]
t = time.time(); s = R.Slab(p); s.exact_structure(); R.far_slab(s); R.slab_exact(s)
print("DONE", p.name, "exit clean, seconds", round(time.time() - t))
