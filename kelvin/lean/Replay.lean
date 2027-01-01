/-
Replay of the mesh test on any mesh file.

  lake env lean --run Replay.lean FILE [TARGET]

The verdict is the value of `Mesh.check`, the function whose soundness is proved in
`Kelvin/Mesh/Check.lean`. `firstFailure` only names the statement that failed.
TARGET is a decimal number; with it the run also requires S < TARGET.
-/
import Kelvin.Mesh.Check
import Kelvin.Mesh.Json

open Kelvin

/-- The name of the first failed statement, or `none`. -/
def firstFailure (M : Mesh) (r : List Nat) : Option String :=
  if !decide (0 < M.unit ∧ M.unit % 2 = 0) then some "unit"
  else if !decide (M.centres.size = 8) then some "centres"
  else if !M.triangles.all (fun t => decide
      (t.p0.k < M.vertices.size ∧ t.p1.k < M.vertices.size ∧ t.p2.k < M.vertices.size ∧
       t.o.k < 8 ∧ t.q.k < 8 ∧ t.o ≠ t.q)) then some "triangle or cell reference"
  else
    let cs := M.cones
    if !cs.all (fun κ => decide (0 < M.det κ)) then some "tetrahedron not positive"
    else
      match (List.range 8).find? (fun c => !cellOK M cs c) with
      | some c =>
        let mine := cs.filter (fun κ => κ.cell == c)
        let E := mine.flatMap Cone.edges
        let keys := (E.map Edge.key).mergeSort Nat.ble
        if !E.all Edge.small then some s!"edge outside the coded range (cell {c})"
        else if !strictSorted keys then some s!"edge used twice (cell {c})"
        else if !(((E.map Edge.rev).map Edge.key).mergeSort Nat.ble == keys) then
          some s!"open edge (cell {c})"
        else some s!"volume not 1 (cell {c})"
      | none =>
        if r.length != M.triangles.length then some "number of area bounds"
        else if !(M.triangles.zip r).all
            (fun p => decide (M.crossSq p.1 * scale ^ 2 < p.2 ^ 2 * M.unit ^ 4)) then
          some "area bound too small"
        else none

/-- A decimal number `a.b` as a fraction. -/
def decimal? (s : String) : Option (Nat × Nat) :=
  match s.splitOn "." with
  | [a] => a.toNat?.map (fun n => (n, 1))
  | [a, b] =>
    match (a ++ b).toNat? with
    | some n => some (n, 10 ^ b.length)
    | none => none
  | _ => none

def pad12 (n : Nat) : String :=
  let s := toString n
  String.mk (List.replicate (12 - s.length) '0') ++ s

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.println "usage: lake env lean --run Replay.lean FILE [TARGET]"
    return 2
  | file :: rest =>
    let text ← IO.FS.readFile file
    match Mesh.parse text with
    | .error e =>
      IO.println s!"REJECTED: the file cannot be read ({e})"
      return 1
    | .ok M =>
      let r := M.roots
      if !M.check r then
        let why := (firstFailure M r).getD "unnamed"
        IO.println s!"REJECTED: {why}"
        return 1
      let total := r.sum
      let counts := (List.range 8).map (fun c => (M.cellCones c).length)
      IO.println s!"{M.vertices.size} vertices {M.triangles.length} triangles; per cell {counts}"
      IO.println s!"sum of the area bounds: {total}"
      IO.println s!"vertices distinct modulo the period: {M.distinctCheck}"
      let den := 8 * scale
      let up := (total * 10 ^ 12 + den - 1) / den
      match rest with
      | t :: _ =>
        match decimal? t with
        | none =>
          IO.println s!"REJECTED: target {t} is not a decimal number"
          return 1
        | some (num, d) =>
          if total * d < num * den then pure ()
          else
            IO.println s!"REJECTED: target not met ({t})"
            return 1
      | [] => pure ()
      IO.println s!"CERTIFIED: the statements of Mesh.Certified hold; S <= {up / 10 ^ 12}.{pad12 (up % 10 ^ 12)}"
      match rest with
      | t :: _ => IO.println s!"below target {t}"
      | [] => pure ()
      return 0
