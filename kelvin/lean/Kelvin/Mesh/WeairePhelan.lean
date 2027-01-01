/-
The mesh certificate of the upper bound (Theorem 2), checked on the deposited file
`mesh/wp-mesh-5.json` (282,624 wall pieces).

`wp_tested` evaluates the tests with `native_decide`: compiled Lean code runs them and the
result is accepted through the axiom `Lean.ofReduceBool`. Lean's JSON reader is opaque to
the kernel, so the content of `wp` is known through compiled code as well. All other steps
are checked by the Lean kernel.
-/
import Kelvin.Mesh.Check
import Kelvin.Mesh.Json

namespace Kelvin

/-- The text of the deposited mesh file (SHA-256
`9277a787311612569162ae0a6fd54a7fa8cd800d8462fadcea45c35394cfb9a2`). -/
def wpText : String := include_str ".." / ".." / ".." / "mesh" / "wp-mesh-5.json"

/-- The refined Weaire–Phelan mesh of the deposit. -/
def wp : Mesh := Mesh.ofText wpText

/-- One area bound per wall piece. -/
def wpRoots : List Nat := wp.roots

/-- Both tests pass on the deposited mesh, the file and the mesh have the stated sizes, and
the area bounds have the stated sum. -/
theorem wp_tested :
    (wp.check wpRoots &&
     wp.distinctCheck &&
     decide (wpText.utf8ByteSize = 31870809) &&
     decide (wp.vertices.size = 139848) &&
     decide (wp.triangles.length = 282624) &&
     decide (wpRoots.sum = 42306731176495501570930128)) = true := by
  native_decide

/-- The deposited mesh satisfies the integer statements of the certificate. -/
theorem wp_certified : wp.Certified wpRoots := by
  have h := wp_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact Mesh.check_sound h.1.1.1.1.1

/-- No two vertices of the deposited mesh are equal or differ by a period. The edge
statements of `wp_certified` are therefore statements about segments in space. -/
theorem wp_vertices_distinct : wp.VerticesDistinct := by
  have h := wp_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact Mesh.distinctCheck_sound h.1.1.1.1.2

/-- The file has 31,870,809 bytes; the mesh has 139,848 vertices and 282,624 wall pieces. -/
theorem wp_size :
    wpText.utf8ByteSize = 31870809 ∧ wp.vertices.size = 139848 ∧
    wp.triangles.length = 282624 := by
  have h := wp_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- The sum of the area bounds. The Python program `mesh/wp-check.py` computes the same
integer (`area` in `check`). -/
theorem wp_sum : wpRoots.sum = 42306731176495501570930128 := by
  have h := wp_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- The bound of Theorem 2: `(sum of the area bounds) / (8 * scale) ≤ 5.288341397062`. -/
theorem wp_bound : wpRoots.sum * 10 ^ 12 ≤ 5288341397062 * (8 * scale) := by
  rw [wp_sum]
  decide

/-- The last digit cannot be lowered: the same sum exceeds `5.288341397061`. -/
theorem wp_bound_sharp : ¬ wpRoots.sum * 10 ^ 12 ≤ 5288341397061 * (8 * scale) := by
  rw [wp_sum]
  decide

/-- The statement used in the paper: the four statements of Section 4 hold for the
deposited mesh, with edges compared as segments in space. -/
theorem weaire_phelan_mesh :
    wp.Certified wpRoots ∧ wp.VerticesDistinct ∧
    wpRoots.sum * 10 ^ 12 ≤ 5288341397062 * (8 * scale) :=
  ⟨wp_certified, wp_vertices_distinct, wp_bound⟩

end Kelvin
