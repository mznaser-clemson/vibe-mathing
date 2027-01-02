/-
Reader of the data files.

`Slab.ofJson` turns the text of a file `slabs/s_*.json` into a `Slab`.  Every number in
such a file is an integer `n` that stands for `n / 2^30`.  This reader is part of the
statement (the theorems speak about `Slab.ofJson` of the embedded text), so it is trusted;
`Dump.lean` prints what it decodes, for comparison with the Python reader of the original
files.  `Hints.ofJson` reads the hints; nothing about it is trusted.
-/
import Payne.Check

namespace Payne

/-- The part of JSON that the files use: integers, strings without escapes, arrays, objects. -/
inductive J where
  | num (n : Int)
  | str (s : String)
  | arr (a : Array J)
  | obj (kv : Array (String × J))
deriving Inhabited

/-- A container that is being read. -/
inductive Frame where
  | arr (a : Array J)
  | obj (kv : Array (String × J)) (key : Option String)

/-- The state of the reader: the open containers, the finished value, a number that is being
read (negative?, digits so far), a string that is being read, and an error mark. -/
structure St where
  stack : List Frame := []
  out : Option J := none
  num : Option (Bool × Nat) := none
  str : Option String := none
  bad : Bool := false

namespace J

/-- A finished value goes into the innermost open container. -/
def emit (v : J) (st : St) : St :=
  match st.stack with
  | [] => if st.out.isSome then { st with bad := true } else { st with out := some v }
  | .arr a :: r => { st with stack := .arr (a.push v) :: r }
  | .obj kv none :: r =>
    match v with
    | .str k => { st with stack := .obj kv (some k) :: r }
    | _ => { st with bad := true }
  | .obj kv (some k) :: r => { st with stack := .obj (kv.push (k, v)) none :: r }

/-- A number that is being read ends here. -/
def flush (st : St) : St :=
  match st.num with
  | none => st
  | some (neg, n) => emit (.num (if neg then -(n : Int) else (n : Int))) { st with num := none }

/-- Read one character. -/
def step (st : St) (c : Char) : St :=
  match st.str with
  | some t => if c = '"' then emit (.str t) { st with str := none } else { st with str := some (t.push c) }
  | none =>
    if c.isDigit then
      let d := c.toNat - '0'.toNat
      match st.num with
      | none => { st with num := some (false, d) }
      | some (neg, n) => { st with num := some (neg, 10 * n + d) }
    else
      let st := flush st
      if c = '-' then { st with num := some (true, 0) }
      else if c = '"' then { st with str := some "" }
      else if c = '[' then { st with stack := .arr #[] :: st.stack }
      else if c = '{' then { st with stack := .obj #[] none :: st.stack }
      else if c = ']' then
        match st.stack with
        | .arr a :: r => emit (.arr a) { st with stack := r }
        | _ => { st with bad := true }
      else if c = '}' then
        match st.stack with
        | .obj kv none :: r => emit (.obj kv) { st with stack := r }
        | _ => { st with bad := true }
      else if c = ',' || c = ':' || c = ' ' || c = '\n' || c = '\r' || c = '\t' then st
      else { st with bad := true }

/-- The whole text as one value; `none` if the text is not of the expected form. -/
def parse (s : String) : Option J :=
  let st := flush (s.foldl step {})
  if st.bad || !st.stack.isEmpty || st.str.isSome then none else st.out

def field (j : J) (k : String) : Option J :=
  match j with
  | .obj kv => (kv.find? fun x => x.1 = k).map (·.2)
  | _ => none

def int? : J → Option Int
  | .num n => some n
  | _ => none

def arr? : J → Option (Array J)
  | .arr a => some a
  | _ => none

end J

/-- The number `n / 2^30`, reduced. -/
def q30 (n : Int) : Q := Q.mk' n (2 ^ 30)

def qOf (j : J) : Option Q := (j.int?).map q30

def qArr (j : J) : Option (Array Q) := do
  let a ← j.arr?
  a.mapM qOf

def qArr3 (j : J) : Option (Array (Array (Array Q))) := do
  let a ← j.arr?
  a.mapM fun x => do
    let b ← x.arr?
    b.mapM qArr

/-- The file without content; it fails the first condition of `Slab.Certified`. -/
def Slab.empty : Slab :=
  { dm := 0, dp := 0, ka := 0, ph := #[], b0 := 0, b1 := #[], b2 := #[], C := #[], rho := #[],
    far := #[] }

def getQ (j : J) (k : String) : Option Q := (j.field k).bind qOf
def getA (j : J) (k : String) : Option (Array Q) := (j.field k).bind qArr

/-- The fields of a file; `none` if one is missing or `scale` is not 30. -/
def Slab.read (j : J) : Option Slab :=
  (getQ j "dm").bind fun dm => (getQ j "dp").bind fun dp => (getQ j "KA2").bind fun ka =>
  (getA j "PH").bind fun ph => (getQ j "B0").bind fun b0 => (getA j "b1").bind fun b1 =>
  (getA j "b2").bind fun b2 => ((j.field "C").bind qArr3).bind fun C =>
  (getA j "rho").bind fun rho => (getA j "far").bind fun far =>
  if (j.field "scale").bind J.int? = some 30 then
    some { dm := dm, dp := dp, ka := ka, ph := ph, b0 := b0, b1 := b1, b2 := b2, C := C,
           rho := rho, far := far }
  else none

/-- The content of a file `slabs/s_*.json`; the empty file if the text is not of that form. -/
def Slab.ofJson (text : String) : Slab := ((J.parse text).bind Slab.read).getD Slab.empty

/-! ### Hints (not trusted) -/

def intArr (j : J) : Array Int :=
  match j with
  | .arr a => a.map fun x => (x.int?).getD 0
  | _ => #[]

partial def cellTree (j : J) : Tree (List (List (Array Int))) :=
  match j.field "m" with
  | some (.arr a) => .leaf (a.toList.map fun l => match l with
      | .arr b => b.toList.map intArr
      | _ => [])
  | _ =>
    match j.field "d", j.field "l", j.field "r" with
    | some (.num d), some l, some r => .split (d == 1) (cellTree l) (cellTree r)
    | _, _, _ => .leaf []

partial def wallTree (j : J) : Tree Unit :=
  match j.field "d", j.field "l", j.field "r" with
  | some (.num d), some l, some r => .split (d == 1) (wallTree l) (wallTree r)
  | _, _, _ => .leaf ()

def Hints.ofJson (text : String) : Hints :=
  match J.parse text with
  | none => default
  | some j =>
    let qs := fun (k : String) => ((j.field k).map fun x => (intArr x).map q30).getD #[]
    let ts := fun (k : String) => ((j.field k).bind J.arr?).getD #[]
    ⟨qs "cuts", (ts "cells").map cellTree, qs "wallcuts", (ts "wall").map wallTree,
     ((j.field "far").map intArr).getD #[]⟩

end Payne
