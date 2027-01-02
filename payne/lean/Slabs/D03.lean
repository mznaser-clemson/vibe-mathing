/-
Data, file 4 of 12: 3/2 ≤ d sqrt(Lambda_2) ≤ 15/8.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_1.5000_1.8750.json`. -/
def text03 : String := include_str "../data/slabs/s_1.5000_1.8750.json"

/-- The coefficients for `3/2 ≤ d sqrt(Lambda_2) ≤ 15/8`. -/
def slab03 : Slab := Slab.ofJson text03

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints03 : Hints := Hints.ofJson (include_str "../data/boxes/s_1.5000_1.8750.json")

end Payne.Data
