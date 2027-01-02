/-
Theorem for file 2 of 12: 1/2 ≤ d sqrt(Lambda_2) ≤ 1.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Slabs.S00
import Slabs.D01

namespace Payne.Data

/-- The test passes and the text has 41048 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab01_tested :
    (slab01.check hints01 && decide (text01.utf8ByteSize = 41048)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab01_certified : slab01.Certified 38 ∧ text01.utf8ByteSize = 41048 := by
  have h := slab01_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
