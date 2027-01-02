/-
Theorem for file 11 of 12: 3 ≤ d sqrt(Lambda_2) ≤ 49/16.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Slabs.S09
import Slabs.D10

namespace Payne.Data

/-- The test passes and the text has 57677 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab10_tested :
    (slab10.check hints10 && decide (text10.utf8ByteSize = 57677)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab10_certified : slab10.Certified 38 ∧ text10.utf8ByteSize = 57677 := by
  have h := slab10_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
