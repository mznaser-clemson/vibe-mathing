/-
Data, file 6 of 12: 17/8 ≤ d sqrt(Lambda_2) ≤ 19/8.

Written by tools/gen_slabs.py.  The twelve files of this kind have the same text; only the
names and the interval differ.
-/
import Payne.Json

namespace Payne.Data

/-- The text of `data/slabs/s_2.1250_2.3750.json`. -/
def text05 : String := include_str "../data/slabs/s_2.1250_2.3750.json"

/-- The coefficients for `17/8 ≤ d sqrt(Lambda_2) ≤ 19/8`. -/
def slab05 : Slab := Slab.ofJson text05

/-- The hints for this file: the boxes and the multipliers.  Not trusted. -/
def hints05 : Hints := Hints.ofJson (include_str "../data/boxes/s_2.1250_2.3750.json")

end Payne.Data
