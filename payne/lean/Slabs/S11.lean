/-
Theorem for file 12 of 12: 49/16 ≤ d sqrt(Lambda_2) ≤ 25/8.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the byte size differ.  Each imports the one before it, so that they are checked
one at a time.
-/
import Slabs.S10
import Slabs.D11

namespace Payne.Data

/-- The test passes and the text has 61565 bytes.  Evaluated by compiled code
(`native_decide`). -/
theorem slab11_tested :
    (slab11.check hints11 && decide (text11.utf8ByteSize = 61565)) = true := by
  native_decide

/-- The finite statements of Section 4.3 hold for this file with the margin `2^-38`. -/
theorem slab11_certified : slab11.Certified 38 ∧ text11.utf8ByteSize = 61565 := by
  have h := slab11_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Slab.check_sound _ _ h.1, h.2⟩

end Payne.Data
