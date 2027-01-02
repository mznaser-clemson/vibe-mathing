/-
Theorem for file 4 of 12: 3/2 ≤ d sqrt(Lambda_2) ≤ 15/8.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Slabs.S02
import Slabs.D03

namespace Payne.Data

/-- The test passes and the text has 44508 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab03_tested :
    (slab03.check hints03 && decide (text03.utf8ByteSize = 44508)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab03_certified : slab03.Certified 38 ∧ text03.utf8ByteSize = 44508 := by
  have h := slab03_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
