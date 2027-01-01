/-
Definitions for the mesh certificate of the upper bound (Theorem 2 of the paper).

A mesh describes a periodic division of space into eight cells. The period lattice is
`2 Z^3`. All data are integers: one length unit is `U` (the field `unit`), vertices are
stored in units of `1/U`, and centres in half units. A reference `⟨k, s⟩` means item `k`
of a list, moved by the lattice vector `2 s`.

Everything a reader has to trust about the statements `Mesh.Certified` and
`Mesh.VerticesDistinct` is in this file. The theorems on the deposited file also depend on
the reader of `Kelvin/Mesh/Json.lean`. No library beyond core Lean is used.
-/

namespace Kelvin

/-- A point or a vector with integer coordinates. -/
structure Vec where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Inhabited

/-- Item `k` of a list, moved by the lattice vector `2 s`. -/
structure Ref where
  k : Nat
  s : Vec
deriving DecidableEq, Inhabited

/-- The reference `p` as seen from the copy `c` of a cell: the shift of `c` is subtracted. -/
def Ref.rel (p c : Ref) : Ref :=
  ⟨p.k, ⟨p.s.x - c.s.x, p.s.y - c.s.y, p.s.z - c.s.z⟩⟩

/-- A wall piece: the triangle with corners `p0 p1 p2`, between the cells `o` and `q`. -/
structure Tri where
  p0 : Ref
  p1 : Ref
  p2 : Ref
  o : Ref
  q : Ref
deriving Inhabited

/-- The certificate data. -/
structure Mesh where
  /-- `U`: the number of stored steps in one length unit. -/
  unit : Nat
  /-- Centres of the eight cells, in half units. -/
  centres : Array Vec
  /-- Vertices, in units of `1/U`. -/
  vertices : Array Vec
  /-- Wall pieces. -/
  triangles : List Tri

/-- The cone from the centre of cell `cell` over a triangle with corners `a b c`.
The corners are references relative to the cell. -/
structure Cone where
  cell : Nat
  a : Ref
  b : Ref
  c : Ref

/-- A wall piece gives one cone in each of its two cells: in `o` with the listed order of
corners, in `q` with the reversed order. -/
def Tri.cones (t : Tri) : List Cone :=
  [⟨t.o.k, t.p0.rel t.o, t.p1.rel t.o, t.p2.rel t.o⟩,
   ⟨t.q.k, t.p2.rel t.q, t.p1.rel t.q, t.p0.rel t.q⟩]

/-- All cones of the mesh. -/
def Mesh.cones (M : Mesh) : List Cone :=
  M.triangles.flatMap Tri.cones

/-- The cones of cell `c`. -/
def Mesh.cellCones (M : Mesh) (c : Nat) : List Cone :=
  M.cones.filter (fun κ => κ.cell == c)

/-- Position of the corner `p` of a cone of cell `c`, measured from the centre of the cell,
in units of `1/U`. One period is `2U` and a centre coordinate `m` stands for `m * (U/2)`. -/
def Mesh.pos (M : Mesh) (c : Nat) (p : Ref) : Vec :=
  let v := M.vertices.getD p.k ⟨0, 0, 0⟩
  let m := M.centres.getD c ⟨0, 0, 0⟩
  let P : Int := 2 * (M.unit : Int)
  let h : Int := ((M.unit / 2 : Nat) : Int)
  ⟨v.x + P * p.s.x - h * m.x, v.y + P * p.s.y - h * m.y, v.z + P * p.s.z - h * m.z⟩

/-- Determinant of three vectors. -/
def det3 (a b d : Vec) : Int :=
  a.x * (b.y * d.z - b.z * d.y) + a.y * (b.z * d.x - b.x * d.z) + a.z * (b.x * d.y - b.y * d.x)

/-- Six times the signed volume of a cone, in units of `1/U^3`. -/
def Mesh.det (M : Mesh) (κ : Cone) : Int :=
  det3 (M.pos κ.cell κ.a) (M.pos κ.cell κ.b) (M.pos κ.cell κ.c)

/-- A directed edge of a cone, relative to its cell. -/
structure Edge where
  fst : Ref
  snd : Ref
deriving DecidableEq

/-- The same edge in the opposite direction. -/
def Edge.rev (e : Edge) : Edge := ⟨e.snd, e.fst⟩

/-- The three directed edges of the base triangle of a cone. -/
def Cone.edges (κ : Cone) : List Edge :=
  [⟨κ.a, κ.b⟩, ⟨κ.b, κ.c⟩, ⟨κ.c, κ.a⟩]

/-- All directed edges of the cones of cell `c`, one entry per cone side. -/
def Mesh.cellEdges (M : Mesh) (c : Nat) : List Edge :=
  (M.cellCones c).flatMap Cone.edges

/-- Position of a corner of a wall piece, in units of `1/U`. -/
def Mesh.corner (M : Mesh) (p : Ref) : Vec :=
  let v := M.vertices.getD p.k ⟨0, 0, 0⟩
  let P : Int := 2 * (M.unit : Int)
  ⟨v.x + P * p.s.x, v.y + P * p.s.y, v.z + P * p.s.z⟩

/-- Squared length of the cross product of two sides of a wall piece. This is the square
of twice the area of the triangle, in units of `1/U^4`. -/
def Mesh.crossSq (M : Mesh) (t : Tri) : Nat :=
  let a := M.corner t.p0
  let b := M.corner t.p1
  let d := M.corner t.p2
  let ux := b.x - a.x
  let uy := b.y - a.y
  let uz := b.z - a.z
  let vx := d.x - a.x
  let vy := d.y - a.y
  let vz := d.z - a.z
  let nx := uy * vz - uz * vy
  let ny := uz * vx - ux * vz
  let nz := ux * vy - uy * vx
  (nx * nx + ny * ny + nz * nz).toNat

/-- The fixed scale of the area bounds: a bound `r` stands for the length `r / scale`. -/
def scale : Nat := 10 ^ 24

/--
The integer statements of the mesh certificate. `r` lists one number per wall piece.

* `positive`: every cone has positive volume, in `o` with the listed order of corners and in
  `q` with the reversed order.
* `edge_once`, `edge_reverse`: in each cell each directed edge occurs once and its reverse
  occurs, so the side faces of the cones cancel in opposite pairs.
* `volume`: the cones of each cell have total volume exactly one (`6 U^3` in the stored units).
* `roots`: `r_i / scale` is larger than twice the area of wall piece `i`.

These are statements one to three of Section 4 of the paper and the rounding part of
statement four. The numerical bound of statement four is a statement about the sum of `r`
and is proved for the deposited mesh in `Kelvin/Mesh/WeairePhelan.lean`.

The edge statements compare references `⟨k, s⟩`. They compare segments in space when no two
vertices differ by a period, which is the separate statement `Mesh.VerticesDistinct`.

The written proof in Section 4 derives from these statements that the cells divide space,
that each cell has volume one, and that the average perimeter is below
`(sum of r) / (8 * scale)`. That step is not formalized here.
-/
structure Mesh.Certified (M : Mesh) (r : List Nat) : Prop where
  unit_even : 0 < M.unit ∧ M.unit % 2 = 0
  eight_cells : M.centres.size = 8
  refs : ∀ t ∈ M.triangles,
    t.p0.k < M.vertices.size ∧ t.p1.k < M.vertices.size ∧ t.p2.k < M.vertices.size ∧
    t.o.k < 8 ∧ t.q.k < 8 ∧ t.o ≠ t.q
  positive : ∀ κ ∈ M.cones, 0 < M.det κ
  edge_once : ∀ c, c < 8 → (M.cellEdges c).Nodup
  edge_reverse : ∀ c, c < 8 → ∀ e ∈ M.cellEdges c, e.rev ∈ M.cellEdges c
  volume : ∀ c, c < 8 → ((M.cellCones c).map M.det).sum = 6 * (M.unit : Int) ^ 3
  roots_length : r.length = M.triangles.length
  roots : ∀ p ∈ M.triangles.zip r, M.crossSq p.1 * scale ^ 2 < p.2 ^ 2 * M.unit ^ 4

/-- The vertices reduced modulo the period `2U`, coordinate by coordinate. -/
def Mesh.reducedVertices (M : Mesh) : List Vec :=
  M.vertices.toList.map (fun v =>
    ⟨v.x % (2 * (M.unit : Int)), v.y % (2 * (M.unit : Int)), v.z % (2 * (M.unit : Int))⟩)

/-- No two vertices of the list are equal or differ by a period. Then a reference `⟨k, s⟩`
determines the point `x_k + 2 s` and is determined by it, so that the edge statements of
`Mesh.Certified`, which compare references, compare segments in space. -/
def Mesh.VerticesDistinct (M : Mesh) : Prop :=
  M.reducedVertices.Nodup

end Kelvin
