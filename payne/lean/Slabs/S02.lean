/-
Theorem for file 3 of 12: 1 ≤ d sqrt(Lambda_2) ≤ 3/2.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Slabs.S01
import Slabs.D02

namespace Payne.Data

/-- The test passes and the text has 44495 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab02_tested :
    (slab02.check hints02 && decide (text02.utf8ByteSize = 44495)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab02_certified : slab02.Certified 38 ∧ text02.utf8ByteSize = 44495 := by
  have h := slab02_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
