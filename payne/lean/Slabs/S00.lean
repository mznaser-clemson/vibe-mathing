/-
Theorem for file 1 of 12: 0 ≤ d sqrt(Lambda_2) ≤ 1/2.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Payne.Sound
import Slabs.D00

namespace Payne.Data

/-- The test passes and the text has 37652 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab00_tested :
    (slab00.check hints00 && decide (text00.utf8ByteSize = 37652)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab00_certified : slab00.Certified 38 ∧ text00.utf8ByteSize = 37652 := by
  have h := slab00_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
