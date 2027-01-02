/-
Theorem for file 8 of 12: 21/8 ≤ d sqrt(Lambda_2) ≤ 45/16.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Slabs.S06
import Slabs.D07

namespace Payne.Data

/-- The test passes and the text has 60800 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab07_tested :
    (slab07.check hints07 && decide (text07.utf8ByteSize = 60800)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab07_certified : slab07.Certified 38 ∧ text07.utf8ByteSize = 60800 := by
  have h := slab07_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
