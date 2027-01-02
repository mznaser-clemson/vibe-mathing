/-
Data, file 1 of 12: 0 ≤ d sqrt(Lambda_2) ≤ 1/2.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_0.0000_0.5000.json`. -/
def text00 : String := include_str "../data/slabs/s_0.0000_0.5000.json"

/-- The coefficients for `0 ≤ d sqrt(Lambda_2) ≤ 1/2`. -/
def slab00 : Slab := Slab.ofJson text00

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints00 : Hints := Hints.ofJson (include_str "../data/boxes/s_0.0000_0.5000.json")

end Payne.Data
