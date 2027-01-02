/-
Theorem for file 6 of 12: 17/8 ≤ d sqrt(Lambda_2) ≤ 19/8.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Slabs.S04
import Slabs.D05

namespace Payne.Data

/-- The test passes and the text has 47878 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab05_tested :
    (slab05.check hints05 && decide (text05.utf8ByteSize = 47878)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab05_certified : slab05.Certified 38 ∧ text05.utf8ByteSize = 47878 := by
  have h := slab05_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
