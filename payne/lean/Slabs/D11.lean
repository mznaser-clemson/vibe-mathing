/-
Data, file 12 of 12: 49/16 ≤ d sqrt(Lambda_2) ≤ 25/8.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_3.0625_3.1250.json`. -/
def text11 : String := include_str "../data/slabs/s_3.0625_3.1250.json"

/-- The coefficients for `49/16 ≤ d sqrt(Lambda_2) ≤ 25/8`. -/
def slab11 : Slab := Slab.ofJson text11

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints11 : Hints := Hints.ofJson (include_str "../data/boxes/s_3.0625_3.1250.json")

end Payne.Data
