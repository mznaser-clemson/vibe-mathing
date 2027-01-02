/-
Theorem for file 9 of 12: 45/16 ≤ d sqrt(Lambda_2) ≤ 47/16.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Slabs.S07
import Slabs.D08

namespace Payne.Data

/-- The test passes and the text has 57355 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab08_tested :
    (slab08.check hints08 && decide (text08.utf8ByteSize = 57355)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab08_certified : slab08.Certified 38 ∧ text08.utf8ByteSize = 57355 := by
  have h := slab08_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
