/-
Reading a mesh file.

The file is a JSON object with the keys `unit`, `centres`, `vertices` and `triangles`.
`unit` and the vertex coordinates are decimal strings (they exceed 64 bits); all other
numbers are JSON integers. A triangle is `[[p0, p1, p2], o, q]` and a reference is
`[k, [a, b, c]]`.
-/
import Lean.Data.Json
import Kelvin.Mesh.Defs

open Lean (Json)

namespace Kelvin

/-- An integer written as a JSON integer or as a decimal string. Used for `unit` and for
the vertex coordinates. -/
def bigOfJson (j : Json) : Except String Int :=
  match j with
  | .str s =>
    match s.toInt? with
    | some n => pure n
    | none => throw s!"not an integer: {s}"
  | _ => j.getInt?

/-- A vertex: three integers, each a JSON integer or a decimal string. -/
def vertexOfJson (j : Json) : Except String Vec := do
  let a ← j.getArr?
  unless a.size = 3 do throw "a vertex needs three entries"
  return ⟨← bigOfJson a[0]!, ← bigOfJson a[1]!, ← bigOfJson a[2]!⟩

/-- A centre or a lattice shift: three JSON integers. -/
def vecOfJson (j : Json) : Except String Vec := do
  let a ← j.getArr?
  unless a.size = 3 do throw "a vector needs three entries"
  return ⟨← a[0]!.getInt?, ← a[1]!.getInt?, ← a[2]!.getInt?⟩

def refOfJson (j : Json) : Except String Ref := do
  let a ← j.getArr?
  unless a.size = 2 do throw "a reference needs an index and a shift"
  return ⟨← a[0]!.getNat?, ← vecOfJson a[1]!⟩

def triOfJson (j : Json) : Except String Tri := do
  let a ← j.getArr?
  unless a.size = 3 do throw "a triangle needs its corners and two cells"
  let t ← a[0]!.getArr?
  unless t.size = 3 do throw "a triangle needs three corners"
  return ⟨← refOfJson t[0]!, ← refOfJson t[1]!, ← refOfJson t[2]!,
    ← refOfJson a[1]!, ← refOfJson a[2]!⟩

/-- Read a mesh from the text of a mesh file. -/
def Mesh.parse (text : String) : Except String Mesh := do
  let j ← Json.parse text
  let u ← bigOfJson (← j.getObjVal? "unit")
  let cs ← (← (← j.getObjVal? "centres").getArr?).mapM vecOfJson
  let vs ← (← (← j.getObjVal? "vertices").getArr?).mapM vertexOfJson
  let ts ← (← (← j.getObjVal? "triangles").getArr?).mapM triOfJson
  return ⟨u.toNat, cs, vs, ts.toList⟩

/-- The mesh of a file text. A text that cannot be read gives the empty mesh, which fails
the first statement of `Mesh.Certified`. -/
def Mesh.ofText (text : String) : Mesh :=
  match Mesh.parse text with
  | .ok M => M
  | .error _ => ⟨0, #[], #[], []⟩

end Kelvin
