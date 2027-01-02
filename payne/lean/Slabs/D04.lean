/-
Data, file 5 of 12: 15/8 ≤ d sqrt(Lambda_2) ≤ 17/8.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_1.8750_2.1250.json`. -/
def text04 : String := include_str "../data/slabs/s_1.8750_2.1250.json"

/-- The coefficients for `15/8 ≤ d sqrt(Lambda_2) ≤ 17/8`. -/
def slab04 : Slab := Slab.ofJson text04

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints04 : Hints := Hints.ofJson (include_str "../data/boxes/s_1.8750_2.1250.json")

end Payne.Data
