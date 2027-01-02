/-
Data, file 3 of 12: 1 ≤ d sqrt(Lambda_2) ≤ 3/2.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_1.0000_1.5000.json`. -/
def text02 : String := include_str "../data/slabs/s_1.0000_1.5000.json"

/-- The coefficients for `1 ≤ d sqrt(Lambda_2) ≤ 3/2`. -/
def slab02 : Slab := Slab.ofJson text02

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints02 : Hints := Hints.ofJson (include_str "../data/boxes/s_1.0000_1.5000.json")

end Payne.Data
