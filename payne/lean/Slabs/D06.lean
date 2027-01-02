/-
Data, file 7 of 12: 19/8 ≤ d sqrt(Lambda_2) ≤ 21/8.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_2.3750_2.6250.json`. -/
def text06 : String := include_str "../data/slabs/s_2.3750_2.6250.json"

/-- The coefficients for `19/8 ≤ d sqrt(Lambda_2) ≤ 21/8`. -/
def slab06 : Slab := Slab.ofJson text06

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints06 : Hints := Hints.ofJson (include_str "../data/boxes/s_2.3750_2.6250.json")

end Payne.Data
