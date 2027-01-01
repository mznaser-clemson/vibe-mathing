/-
Fast tests for `Mesh.Certified` and `Mesh.VerticesDistinct`, and the proofs that a passed
test implies the statement.

The only step that needs an argument is the edge condition. The test sorts a numerical
code of the edges; `edgesOK_sound` shows that this implies the two edge statements.
All other parts of the test are the statements of `Mesh.Certified` evaluated directly.
-/
import Kelvin.Mesh.Defs

namespace Kelvin

/-! ### A one-to-one code for edges -/

/-- Bounds under which `Ref.code` is one to one. -/
def Ref.small (p : Ref) : Bool :=
  decide (p.k < 1048576 ∧ -8 ≤ p.s.x ∧ p.s.x < 8 ∧ -8 ≤ p.s.y ∧ p.s.y < 8 ∧
    -8 ≤ p.s.z ∧ p.s.z < 8)

/-- A number below `2^32` that determines a small reference. -/
def Ref.code (p : Ref) : Nat :=
  p.k * 4096 + (p.s.x + 8).toNat * 256 + (p.s.y + 8).toNat * 16 + (p.s.z + 8).toNat

def Edge.small (e : Edge) : Bool := e.fst.small && e.snd.small

/-- A number that determines a small edge. -/
def Edge.key (e : Edge) : Nat := e.fst.code * 4294967296 + e.snd.code

theorem Ref.code_lt {p : Ref} (h : p.small = true) : p.code < 4294967296 := by
  obtain ⟨k, ⟨x, y, z⟩⟩ := p
  simp only [Ref.small, decide_eq_true_eq] at h
  simp only [Ref.code]
  omega

theorem Ref.code_inj {p p' : Ref} (h : p.small = true) (h' : p'.small = true)
    (hc : p.code = p'.code) : p = p' := by
  obtain ⟨k, ⟨x, y, z⟩⟩ := p
  obtain ⟨k', ⟨x', y', z'⟩⟩ := p'
  simp only [Ref.small, decide_eq_true_eq] at h h'
  simp only [Ref.code] at hc
  have hk : k = k' := by omega
  have hx : x = x' := by omega
  have hy : y = y' := by omega
  have hz : z = z' := by omega
  subst hk hx hy hz
  rfl

theorem Edge.key_inj {e e' : Edge} (h : e.small = true) (h' : e'.small = true)
    (hk : e.key = e'.key) : e = e' := by
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  simp only [Edge.small, Bool.and_eq_true] at h h'
  simp only [Edge.key] at hk
  have ha := Ref.code_lt h.1
  have hb := Ref.code_lt h.2
  have ha' := Ref.code_lt h'.1
  have hb' := Ref.code_lt h'.2
  have h1 : a.code = a'.code := by omega
  have h2 : b.code = b'.code := by omega
  rw [Ref.code_inj h.1 h'.1 h1, Ref.code_inj h.2 h'.2 h2]

theorem Edge.small_rev {e : Edge} (h : e.small = true) : e.rev.small = true := by
  simp only [Edge.small, Edge.rev, Bool.and_eq_true] at h ⊢
  exact ⟨h.2, h.1⟩

/-! ### Strictly increasing lists have no repeated entry -/

/-- `true` when `p` is below the first entry and the list increases strictly. -/
def strictSortedFrom : Nat → List Nat → Bool
  | _, [] => true
  | p, x :: t => if p < x then strictSortedFrom x t else false

/-- `true` when the list increases strictly. -/
def strictSorted : List Nat → Bool
  | [] => true
  | x :: t => strictSortedFrom x t

theorem strictSortedFrom_sound :
    ∀ (l : List Nat) (p : Nat), strictSortedFrom p l = true → (∀ x ∈ l, p < x) ∧ l.Nodup
  | [], _, _ => ⟨fun _ hx => (nomatch hx), List.nodup_nil⟩
  | x :: t, p, h => by
    unfold strictSortedFrom at h
    split at h
    · rename_i hpx
      have ih := strictSortedFrom_sound t x h
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hpx
        · exact Nat.lt_trans hpx (ih.1 y hy)
      · exact List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl x (ih.1 x hx), ih.2⟩
    · exact absurd h (by simp)

theorem strictSorted_nodup : ∀ {l : List Nat}, strictSorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: t, h => by
    have ih := strictSortedFrom_sound t x h
    exact List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl x (ih.1 x hx), ih.2⟩

theorem nodup_of_nodup_map {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr
      ⟨fun ha => h.1 (List.mem_map.mpr ⟨a, ha, rfl⟩), nodup_of_nodup_map f l h.2⟩

/-! ### The edge test -/

/-- The test for the directed edges of one cell: the codes, once sorted, increase strictly,
and the codes of the reversed edges sort to the same list. -/
def edgesOK (E : List Edge) : Bool :=
  E.all Edge.small &&
  strictSorted ((E.map Edge.key).mergeSort Nat.ble) &&
  (((E.map Edge.rev).map Edge.key).mergeSort Nat.ble == (E.map Edge.key).mergeSort Nat.ble)

theorem edgesOK_sound {E : List Edge} (h : edgesOK E = true) :
    E.Nodup ∧ ∀ e ∈ E, e.rev ∈ E := by
  simp only [edgesOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hsmall, hsorted⟩, heq⟩ := h
  have heq' := eq_of_beq heq
  constructor
  · have h1 : ((E.map Edge.key).mergeSort Nat.ble).Nodup := strictSorted_nodup hsorted
    have h2 : (E.map Edge.key).Nodup := (List.mergeSort_perm _ _).nodup_iff.mp h1
    exact nodup_of_nodup_map Edge.key E h2
  · intro e he
    have h1 : e.rev.key ∈ (E.map Edge.rev).map Edge.key :=
      List.mem_map.mpr ⟨e.rev, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
    have h2 : e.rev.key ∈ ((E.map Edge.rev).map Edge.key).mergeSort Nat.ble :=
      (List.mergeSort_perm _ _).mem_iff.mpr h1
    rw [heq'] at h2
    have h3 : e.rev.key ∈ E.map Edge.key := (List.mergeSort_perm _ _).mem_iff.mp h2
    obtain ⟨e', he', hk⟩ := List.mem_map.mp h3
    have h4 : e' = e.rev := Edge.key_inj (hsmall e' he') (Edge.small_rev (hsmall e he)) hk
    exact h4 ▸ he'

/-! ### Vertices that differ by a period -/

/-- Lexicographic order of integer vectors. -/
def Vec.lexLt (a b : Vec) : Bool :=
  decide (a.x < b.x ∨ (a.x = b.x ∧ (a.y < b.y ∨ (a.y = b.y ∧ a.z < b.z))))

theorem Vec.lexLt_trans {a b c : Vec} (h1 : a.lexLt b = true) (h2 : b.lexLt c = true) :
    a.lexLt c = true := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  simp only [Vec.lexLt, decide_eq_true_eq] at h1 h2 ⊢
  omega

theorem Vec.lexLt_irrefl (a : Vec) : ¬ a.lexLt a = true := by
  obtain ⟨a1, a2, a3⟩ := a
  simp only [Vec.lexLt, decide_eq_true_eq]
  omega

/-- `true` when `p` is below the first entry and the list increases strictly. -/
def vecSortedFrom : Vec → List Vec → Bool
  | _, [] => true
  | p, x :: t => if p.lexLt x then vecSortedFrom x t else false

/-- `true` when the list increases strictly in the lexicographic order. -/
def vecSorted : List Vec → Bool
  | [] => true
  | x :: t => vecSortedFrom x t

theorem vecSortedFrom_sound :
    ∀ (l : List Vec) (p : Vec), vecSortedFrom p l = true →
      (∀ x ∈ l, p.lexLt x = true) ∧ l.Nodup
  | [], _, _ => ⟨fun _ hx => (nomatch hx), List.nodup_nil⟩
  | x :: t, p, h => by
    unfold vecSortedFrom at h
    split at h
    · rename_i hpx
      have ih := vecSortedFrom_sound t x h
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hpx
        · exact Vec.lexLt_trans hpx (ih.1 y hy)
      · exact List.nodup_cons.mpr ⟨fun hx => Vec.lexLt_irrefl x (ih.1 x hx), ih.2⟩
    · exact absurd h (by simp)

theorem vecSorted_nodup : ∀ {l : List Vec}, vecSorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: t, h => by
    have ih := vecSortedFrom_sound t x h
    exact List.nodup_cons.mpr ⟨fun hx => Vec.lexLt_irrefl x (ih.1 x hx), ih.2⟩

/-- The test for `Mesh.VerticesDistinct`: the reduced vertices, once sorted, increase
strictly. -/
def Mesh.distinctCheck (M : Mesh) : Bool :=
  vecSorted (M.reducedVertices.mergeSort (fun a b => !b.lexLt a))

theorem Mesh.distinctCheck_sound {M : Mesh} (h : M.distinctCheck = true) :
    M.VerticesDistinct :=
  (List.mergeSort_perm _ _).nodup_iff.mp (vecSorted_nodup h)

/-! ### Area bounds -/

/-- Newton steps for the integer square root. -/
def isqrtGo (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    let y := (x + n / x) / 2
    if y < x then isqrtGo n fuel y else x

/-- Integer square root by Newton's method. No property of this function is assumed:
`Mesh.Certified` tests every number derived from it. -/
def isqrt (n : Nat) : Nat :=
  if n < 2 then n else isqrtGo n (2 * n.log2 + 8) (2 ^ (n.log2 / 2 + 1))

/-- One number per wall piece: the integer square root of
`crossSq * scale^2 / U^4`, plus one. -/
def Mesh.roots (M : Mesh) : List Nat :=
  M.triangles.map (fun t => isqrt (M.crossSq t * scale ^ 2 / M.unit ^ 4) + 1)

/-! ### The test -/

/-- The test for cell `c`, given the list `cs` of all cones. -/
def cellOK (M : Mesh) (cs : List Cone) (c : Nat) : Bool :=
  edgesOK ((cs.filter (fun κ => κ.cell == c)).flatMap Cone.edges) &&
  decide (((cs.filter (fun κ => κ.cell == c)).map M.det).sum = 6 * (M.unit : Int) ^ 3)

/-- The test for `Mesh.Certified M r`. -/
def Mesh.check (M : Mesh) (r : List Nat) : Bool :=
  decide (0 < M.unit ∧ M.unit % 2 = 0) &&
  decide (M.centres.size = 8) &&
  M.triangles.all (fun t => decide
    (t.p0.k < M.vertices.size ∧ t.p1.k < M.vertices.size ∧ t.p2.k < M.vertices.size ∧
     t.o.k < 8 ∧ t.q.k < 8 ∧ t.o ≠ t.q)) &&
  M.cones.all (fun κ => decide (0 < M.det κ)) &&
  (List.range 8).all (cellOK M M.cones) &&
  decide (r.length = M.triangles.length) &&
  (M.triangles.zip r).all
    (fun p => decide (M.crossSq p.1 * scale ^ 2 < p.2 ^ 2 * M.unit ^ 4))

/-- A passed test implies the statements of the certificate. -/
theorem Mesh.check_sound {M : Mesh} {r : List Nat} (h : M.check r = true) :
    M.Certified r := by
  simp only [Mesh.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have cell : ∀ c, c < 8 →
      edgesOK (M.cellEdges c) = true ∧
      ((M.cellCones c).map M.det).sum = 6 * (M.unit : Int) ^ 3 := by
    intro c hc
    have hc' := h5 c hc
    simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hc'
    exact hc'
  exact
    { unit_even := h1
      eight_cells := h2
      refs := h3
      positive := h4
      edge_once := fun c hc => (edgesOK_sound (cell c hc).1).1
      edge_reverse := fun c hc => (edgesOK_sound (cell c hc).1).2
      volume := fun c hc => (cell c hc).2
      roots_length := h6
      roots := h7 }

end Kelvin
