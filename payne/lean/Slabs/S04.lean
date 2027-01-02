/-
Theorem for file 5 of 12: 15/8 ≤ d sqrt(Lambda_2) ≤ 17/8.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Slabs.S03
import Slabs.D04

namespace Payne.Data

/-- The test passes and the text has 44666 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab04_tested :
    (slab04.check hints04 && decide (text04.utf8ByteSize = 44666)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab04_certified : slab04.Certified 38 ∧ text04.utf8ByteSize = 44666 := by
  have h := slab04_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
