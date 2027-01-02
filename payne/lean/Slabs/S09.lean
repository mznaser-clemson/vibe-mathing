/-
Theorem for file 10 of 12: 47/16 ≤ d sqrt(Lambda_2) ≤ 3.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Slabs.S08
import Slabs.D09

namespace Payne.Data

/-- The test passes and the text has 57606 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab09_tested :
    (slab09.check hints09 && decide (text09.utf8ByteSize = 57606)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab09_certified : slab09.Certified 38 ∧ text09.utf8ByteSize = 57606 := by
  have h := slab09_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
