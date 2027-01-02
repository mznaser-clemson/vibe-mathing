"""Writes Slabs/D00.lean ... D11.lean (data), Slabs/S00.lean ... S11.lean (theorems), Slabs/Data.lean
and Slabs/Main.lean from the files in data/slabs.

The twelve files of a kind have the same text; only the names, the interval and the byte size
differ.  Each theorem file imports the one before it, so that Lake checks them one at a time.
usage (from the folder of lakefile.toml): python -B tools/gen_slabs.py
"""
import os, sys, json
from fractions import Fraction as Fr
sys.dont_write_bytecode = True

names = sorted(f[:-5] for f in os.listdir("data/slabs") if f.endswith(".json"))
assert len(names) == 12

def lean_q(x):
    return str(x.numerator) if x.denominator == 1 else "⟨%d, %d⟩" % (x.numerator, x.denominator)

def txt(x):
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)

rows = []
for k, n in enumerate(names):
    d = json.load(open("data/slabs/%s.json" % n))
    dm, dp = Fr(d["dm"], 2**30), Fr(d["dp"], 2**30)
    size = os.path.getsize("data/slabs/%s.json" % n)
    rows.append((k, n, dm, dp, size))
    data = f'''/-
Data, file {k+1} of 12: {txt(dm)} ≤ d sqrt(Lambda_2) ≤ {txt(dp)}.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/{n}.json`. -/
def text{k:02d} : String := include_str "../data/slabs/{n}.json"

/-- The coefficients for `{txt(dm)} ≤ d sqrt(Lambda_2) ≤ {txt(dp)}`. -/
def slab{k:02d} : Slab := Slab.ofJson text{k:02d}

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints{k:02d} : Hints := Hints.ofJson (include_str "../data/boxes/{n}.json")

end Payne.Data
'''
    open("Slabs/D%02d.lean" % k, "w", encoding="utf-8", newline="\n").write(data)
    imp = "import Payne.Sound\nimport Slabs.D%02d" % k if k == 0 else "import Slabs.S%02d\nimport Slabs.D%02d" % (k-1, k)
    src = f'''/-
Theorem for file {k+1} of 12: {txt(dm)} ≤ d sqrt(Lambda_2) ≤ {txt(dp)}.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
{imp}

namespace Payne.Data

/-- The test passes and the text has {size} bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab{k:02d}_tested :
    (slab{k:02d}.check hints{k:02d} && decide (text{k:02d}.utf8ByteSize = {size})) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab{k:02d}_certified : slab{k:02d}.Certified 38 ∧ text{k:02d}.utf8ByteSize = {size} := by
  have h := slab{k:02d}_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
'''
    open("Slabs/S%02d.lean" % k, "w", encoding="utf-8", newline="\n").write(src)
open("Slabs/Data.lean", "w", encoding="utf-8", newline="\n").write("/-\nThe twelve data files.  Written by tools/gen_slabs.py.\n-/\n" + "".join("import Slabs.D%02d\n" % k for k in range(12)))

far = json.load(open("data/boxes/%s.json" % names[0]))["far"]
for n in names:
    assert json.load(open("data/boxes/%s.json" % n))["far"] == far
ivs = ", ".join("(%s, %s)" % (lean_q(r[2]), lean_q(r[3])) for r in rows)
sizes = ", ".join(str(r[4]) for r in rows)
cases = " | ".join(["rfl"]*12)
exacts = "\n".join("  · exact slab%02d_certified.1" % k for k in range(12))
main = f'''/-
The statement for the twelve files together.

Written by tools/gen_slabs.py.
-/
import Slabs.S11

namespace Payne.Data

/-- The twelve files of coefficients, in the order of Table 2 of the paper. -/
def slabs : List Slab :=
  [{", ".join("slab%02d" % k for k in range(12))}]

/-- Their texts. -/
def texts : List String :=
  [{", ".join("text%02d" % k for k in range(12))}]

/-- The multipliers `m` (`mu_l = m_l / 2^20`) for the matrix of the unbounded region. -/
def farMult : Array Int := #[{", ".join(str(x) for x in far)}]

/-- The matrix of the unbounded region passes the test (`native_decide`). -/
theorem far_tested : farB 16 farMult = true := by native_decide

/-- The intervals, their joining and the byte sizes, evaluated on the embedded texts
(`native_decide`). -/
theorem data_tested :
    (decide (slabs.map (fun s => (s.dm, s.dp)) = [{ivs}]) &&
     decide (Joined slabs 0 ⟨25, 8⟩) &&
     decide (texts.map String.utf8ByteSize = [{sizes}])) = true := by
  native_decide

/-- **The finite statements of Section 4.3 of the paper, for the data of Theorem 5.**

The twelve files cover the intervals of `d sqrt(Lambda_2)` listed here, which join to
`[0, 25/8]`.  Every file satisfies `Slab.Certified 38`: the conditions that hold exactly, the
covering of `[-d_+, X] x [0, X]` by boxes on which all control matrices with their multipliers
are at least `2^-38 I`, and the mediator conditions on the strip.  The matrix of the unbounded
region is at least `2^-38 I`, and the mediator conditions hold outside the rectangle.  The
numbers `kappa = 73/4` and `X = 37/8` are fixed in `Payne/Defs.lean`. -/
theorem finite_statements_of_theorem5 :
    slabs.map (fun s => (s.dm, s.dp)) = [{ivs}] ∧
    Joined slabs 0 ⟨25, 8⟩ ∧
    (∀ s, s ∈ slabs → s.Certified 38) ∧
    FarOK 38 ∧ WallOutside ∧
    texts.map String.utf8ByteSize = [{sizes}] := by
  have h := data_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, ?_, farB_sound _ far_tested, by decide, h.2⟩
  intro s hs
  simp only [slabs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with {cases}
{exacts}

end Payne.Data
'''
open("Slabs/Main.lean", "w", encoding="utf-8", newline="\n").write(main)
print("written", len(rows), "slab files and Main.lean")
for r in rows: print(r[0], r[1], txt(r[2]), txt(r[3]), r[4])
