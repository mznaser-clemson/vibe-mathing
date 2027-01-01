/-
Controls: eight corrupted copies of the deposited mesh, each of which the test rejects.
They are the corruptions of the Python program `mesh/controls.py`, applied at the same
wall piece (the one at one third of the list) and the same vertex (its first corner).
A ninth copy, with one vertex repeated one period away, fails the test for distinct
vertices.

The unchanged mesh passes (`wp_tested`) and a bound one unit lower in the last digit
fails (`wp_bound_sharp`); both are in `Kelvin/Mesh/WeairePhelan.lean`.
-/
import Kelvin.Mesh.WeairePhelan

namespace Kelvin

/-- Index of the wall piece that the controls change. -/
def ctlIndex : Nat := wp.triangles.length / 3

/-- The wall piece that the controls change. -/
def ctlTri : Tri := wp.triangles.getD ctlIndex default

/-- The vertex that the controls move. -/
def ctlVertex : Nat := ctlTri.p0.k

/-- The mesh with the control wall piece replaced. -/
def wpWith (f : Tri → Tri) : Mesh :=
  { wp with triangles := (wp.triangles.toArray.modify ctlIndex f).toList }

/-- A vertex moved by two stored steps in `x` and one in `y`. -/
def wpMovedStep : Mesh :=
  { wp with vertices := wp.vertices.modify ctlVertex (fun v => ⟨v.x + 2, v.y + 1, v.z⟩) }

/-- A vertex moved by half a length unit. -/
def wpMovedHalf : Mesh :=
  { wp with vertices :=
      wp.vertices.modify ctlVertex (fun v => ⟨v.x + ((wp.unit / 2 : Nat) : Int), v.y, v.z⟩) }

/-- One wall piece removed. -/
def wpRemoved : Mesh :=
  { wp with triangles := wp.triangles.take ctlIndex ++ wp.triangles.drop (ctlIndex + 1) }

/-- One wall piece listed twice. -/
def wpDuplicated : Mesh :=
  { wp with triangles := wp.triangles ++ [ctlTri] }

/-- The second cell of a wall piece changed. -/
def wpLabel : Mesh :=
  wpWith (fun t => { t with q := ⟨(t.q.k + 1) % 8, t.q.s⟩ })

/-- The two cells of a wall piece exchanged. -/
def wpSwapped : Mesh :=
  wpWith (fun t => { t with o := t.q, q := t.o })

/-- A corner of a wall piece moved by one period. -/
def wpShifted : Mesh :=
  wpWith (fun t => { t with p0 := ⟨t.p0.k, ⟨t.p0.s.x + 1, t.p0.s.y, t.p0.s.z⟩⟩ })

/-- The length unit changed. -/
def wpUnit : Mesh :=
  { wp with unit := wp.unit + 2 }

/-- The first vertex moved by one period in `x`. -/
def ctlTwin : Vec :=
  let v := wp.vertices.getD 0 ⟨0, 0, 0⟩
  ⟨v.x + 2 * (wp.unit : Int), v.y, v.z⟩

/-- The vertex list extended by a copy of the first vertex, one period away in `x`. -/
def wpTwin : Mesh :=
  { wp with vertices := wp.vertices.push ctlTwin }

/-- `true` when the test fails on `M` with freshly computed area bounds. -/
def rejects (M : Mesh) : Bool := !M.check M.roots

/-- The test rejects every corrupted mesh, and the test for distinct vertices rejects the
mesh with a repeated vertex. -/
theorem wp_controls :
    (rejects wpMovedStep && rejects wpMovedHalf && rejects wpRemoved &&
     rejects wpDuplicated && rejects wpLabel && rejects wpSwapped &&
     rejects wpShifted && rejects wpUnit && !wpTwin.distinctCheck) = true := by
  native_decide

end Kelvin
