/-
Writes the mesh that Lean reads from a mesh file, one record per line, for comparison
with another reader (`compare_decoding.py`).

  lake env lean --run Dump.lean FILE OUT
-/
import Kelvin.Mesh.Json

open Kelvin

def showVec (v : Vec) : String := s!"{v.x} {v.y} {v.z}"

def showRef (r : Ref) : String := s!"{r.k} {showVec r.s}"

def main (args : List String) : IO UInt32 := do
  match args with
  | [file, out] =>
    match Mesh.parse (← IO.FS.readFile file) with
    | .error e =>
      IO.println s!"the file cannot be read ({e})"
      return 1
    | .ok M =>
      let h ← IO.FS.Handle.mk out .write
      h.putStrLn s!"U {M.unit}"
      for v in M.centres do
        h.putStrLn s!"C {showVec v}"
      for v in M.vertices do
        h.putStrLn s!"V {showVec v}"
      for t in M.triangles do
        h.putStrLn s!"T {showRef t.p0} {showRef t.p1} {showRef t.p2} {showRef t.o} {showRef t.q}"
      h.flush
      IO.println s!"wrote {1 + M.centres.size + M.vertices.size + M.triangles.length} records"
      return 0
  | _ =>
    IO.println "usage: lake env lean --run Dump.lean FILE OUT"
    return 2
