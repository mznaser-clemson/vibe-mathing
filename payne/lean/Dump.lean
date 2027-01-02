/-
Program `payne_dump`: prints what Lean decodes and computes, for comparison with the Python
programs (`tools/agree.py`).  It proves nothing.  It imports the data and no theorem.

  payne_dump decoded     every number of the twelve files as Lean reads it
  payne_dump stats       per file: start boxes, boxes, control matrices, boxes of the strip,
                         smallest control value of a11 on the strip
  payne_dump far         the matrix of the unbounded region
  payne_dump nets K IDX  the control matrices of start box IDX of file K (if it is not halved)
  payne_dump check K     runs the test of file K (0 to 11) as a program and prints the verdict
-/
import Slabs.Data

open Payne Payne.Data

def qs (x : Q) : String := s!"{x.num}/{x.den}"

def files : List (Slab × Hints) :=
  [(slab00, hints00), (slab01, hints01), (slab02, hints02), (slab03, hints03),
   (slab04, hints04), (slab05, hints05), (slab06, hints06), (slab07, hints07),
   (slab08, hints08), (slab09, hints09), (slab10, hints10), (slab11, hints11)]

def decoded : IO Unit := do
  let mut k := 0
  for (s, _) in files do
    IO.println s!"file {k}"
    IO.println s!"dm {qs s.dm}"
    IO.println s!"dp {qs s.dp}"
    IO.println s!"KA2 {qs s.ka}"
    IO.println s!"B0 {qs s.b0}"
    for x in s.ph do IO.println s!"PH {qs x}"
    for x in s.b1 do IO.println s!"b1 {qs x}"
    for x in s.b2 do IO.println s!"b2 {qs x}"
    for x in s.rho do IO.println s!"rho {qs x}"
    for x in s.far do IO.println s!"far {qs x}"
    IO.println s!"C {s.C.size} {(s.C.getD 0 #[]).size} {((s.C.getD 0 #[]).getD 0 #[]).size}"
    for a in s.C do
      for r in a do
        IO.println (" ".intercalate (r.toList.map qs))
    k := k + 1

def leaves {α : Type} : Box → Tree α → List (Box × α)
  | B, .leaf a => [(B, a)]
  | B, .split d l r => leaves (B.halves d).1 l ++ leaves (B.halves d).2 r

def startBox (c1 c2 : Array Q) (idx : Nat) : Box :=
  ⟨c1.getD (idx / (c2.size - 1)) 0, c1.getD (idx / (c2.size - 1) + 1) 0,
   c2.getD (idx % (c2.size - 1)) 0, c2.getD (idx % (c2.size - 1) + 1) 0⟩

def allLeaves {α : Type} [Inhabited α] (c1 c2 : Array Q) (trees : Array (Tree α)) : List (Box × α) :=
  (List.range ((c1.size - 1) * (c2.size - 1))).flatMap fun idx =>
    leaves (startBox c1 c2 idx) (trees.getD idx default)

def matricesOf (B : Box) : Nat :=
  (if Q.lt kappa B.rlo then 0 else 220) + (if Q.lt B.rhi kappa then 0 else 84)

def wallMin (s : Slab) (h : Hints) : Q × Nat := Id.run do
  let c := s.ctx
  let ls := allLeaves h.wallcuts s.b2 h.wall
  let mut best : Option Q := none
  for (B, _) in ls do
    let E := c.wallNodes B (findCell c.k1 B.a1 B.b1) (findCell c.k2 B.a2 B.b2) (findCell c.k0 B.a2 B.b2)
    let N := mkWallNet E Slab.inv3
    for t in [0:16] do
      let v := Q.mk' ((N.g.getD t #[]).getD 0 0) N.den.toNat
      best := match best with
        | none => some v
        | some b => some (if Q.lt v b then v else b)
  return (best.getD 0, ls.length)

def stats : IO Unit := do
  let mut k := 0
  for (s, h) in files do
    let ls := allLeaves h.cuts s.b2 h.cells
    let m := ls.foldl (fun a x => a + matricesOf x.1) 0
    let w := wallMin s h
    IO.println s!"file {k} start {(h.cuts.size - 1) * (s.b2.size - 1)} boxes {ls.length} matrices {m} wall_boxes {w.2} wall_a11 {qs w.1}"
    k := k + 1

def far : IO Unit := do
  for p in [0:12] do
    for q in [0:12] do
      IO.println s!"{p} {q} {qs (farF.getD (12*p+q) 0)}"

def nets (k idx : Nat) : IO Unit := do
  let (s, h) := files.getD k (Slab.empty, default)
  let c := s.ctx
  let B := startBox h.cuts s.b2 idx
  match h.cells.getD idx default with
  | .split _ _ _ => IO.println "halved"
  | .leaf _ =>
    let i1 := findCell c.k1 B.a1 B.b1
    let i2 := findCell c.k2 B.a2 B.b2
    IO.println s!"box {qs B.a1} {qs B.b1} {qs B.a2} {qs B.b2} cell {i1} {i2}"
    for reg in [Region.inside, Region.outside] do
      let need := match reg with
        | .inside => !(Q.lt kappa B.rlo)
        | .outside => !(Q.lt B.rhi kappa)
      if need then
        for upper in [false, true] do
          let E := c.nodes B i1 i2 reg upper
          let N := mkNet E reg.deg1 reg.deg2 (Slab.invs reg).1 (Slab.invs reg).2
          IO.println s!"net {reg.deg1} {reg.deg2} {if upper then 1 else 0}"
          for t in [0:(reg.deg1+1)*(reg.deg2+1)] do
            IO.println (" ".intercalate ((List.range 78).map fun e =>
              qs (Q.mk' ((N.g.getD t #[]).getD e 0) N.den.toNat)))

def check (k : Nat) : IO Unit := do
  let (s, h) := files.getD k (Slab.empty, default)
  let t0 ← IO.monoMsNow
  let r := s.check h
  IO.println s!"file {k}: check = {r}"
  let t1 ← IO.monoMsNow
  IO.eprintln s!"({(t1 - t0) / 1000} s)"

def main (args : List String) : IO Unit :=
  match args with
  | ["check", k] => check k.toNat!
  | ["decoded"] => decoded
  | ["stats"] => stats
  | ["far"] => far
  | ["nets", k, idx] => nets k.toNat! idx.toNat!
  | _ => IO.println "usage: payne_dump decoded | stats | far | nets K IDX | check K"
