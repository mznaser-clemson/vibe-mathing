/-
Data, file 2 of 12: 1/2 ≤ d sqrt(Lambda_2) ≤ 1.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_0.5000_1.0000.json`. -/
def text01 : String := include_str "../data/slabs/s_0.5000_1.0000.json"

/-- The coefficients for `1/2 ≤ d sqrt(Lambda_2) ≤ 1`. -/
def slab01 : Slab := Slab.ofJson text01

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints01 : Hints := Hints.ofJson (include_str "../data/boxes/s_0.5000_1.0000.json")

end Payne.Data
