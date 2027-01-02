/-
Data, file 8 of 12: 21/8 ≤ d sqrt(Lambda_2) ≤ 45/16.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_2.6250_2.8125.json`. -/
def text07 : String := include_str "../data/slabs/s_2.6250_2.8125.json"

/-- The coefficients for `21/8 ≤ d sqrt(Lambda_2) ≤ 45/16`. -/
def slab07 : Slab := Slab.ofJson text07

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints07 : Hints := Hints.ofJson (include_str "../data/boxes/s_2.6250_2.8125.json")

end Payne.Data
