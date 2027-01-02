/-
Theorem for file 7 of 12: 19/8 ≤ d sqrt(Lambda_2) ≤ 21/8.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Slabs.S05
import Slabs.D06

namespace Payne.Data

/-- The test passes and the text has 47871 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab06_tested :
    (slab06.check hints06 && decide (text06.utf8ByteSize = 47871)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab06_certified : slab06.Certified 38 ∧ text06.utf8ByteSize = 47871 := by
  have h := slab06_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
