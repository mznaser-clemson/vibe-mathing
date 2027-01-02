/-
Data, file 10 of 12: 47/16 ≤ d sqrt(Lambda_2) ≤ 3.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_2.9375_3.0000.json`. -/
def text09 : String := include_str "../data/slabs/s_2.9375_3.0000.json"

/-- The coefficients for `47/16 ≤ d sqrt(Lambda_2) ≤ 3`. -/
def slab09 : Slab := Slab.ofJson text09

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints09 : Hints := Hints.ofJson (include_str "../data/boxes/s_2.9375_3.0000.json")

end Payne.Data
