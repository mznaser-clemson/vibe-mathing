/-
Data, file 11 of 12: 3 ≤ d sqrt(Lambda_2) ≤ 49/16.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_3.0000_3.0625.json`. -/
def text10 : String := include_str "../data/slabs/s_3.0000_3.0625.json"

/-- The coefficients for `3 ≤ d sqrt(Lambda_2) ≤ 49/16`. -/
def slab10 : Slab := Slab.ofJson text10

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints10 : Hints := Hints.ofJson (include_str "../data/boxes/s_3.0000_3.0625.json")

end Payne.Data
