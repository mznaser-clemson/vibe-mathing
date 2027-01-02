/-
Statements that Lean has to refuse.  This file must NOT compile: each `native_decide`
below evaluates a false statement and reports an error.  The log of the failed build is
`verification/refused.txt`.
-/
import Slabs.Main

namespace Payne.Data

/-- A sharper margin (`2^-2 - 12 * 2^-40` in place of `2^-38`) for the first file. -/
theorem refused_margin : slab00.checkWith (2 ^ 38) hints00 = true := by native_decide

/-- A longer range: the intervals join to `[0, 51/16]`. -/
theorem refused_range : Joined slabs 0 ⟨51, 16⟩ := by native_decide

/-- The matrix of the unbounded region with the sharper margin. -/
theorem refused_far : farB (2 ^ 38) farMult = true := by native_decide

end Payne.Data
