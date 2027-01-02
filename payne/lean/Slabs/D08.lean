/-
Data, file 9 of 12: 45/16 ≤ d sqrt(Lambda_2) ≤ 47/16.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_2.8125_2.9375.json`. -/
def text08 : String := include_str "../data/slabs/s_2.8125_2.9375.json"

/-- The coefficients for `45/16 ≤ d sqrt(Lambda_2) ≤ 47/16`. -/
def slab08 : Slab := Slab.ofJson text08

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints08 : Hints := Hints.ofJson (include_str "../data/boxes/s_2.8125_2.9375.json")

end Payne.Data
