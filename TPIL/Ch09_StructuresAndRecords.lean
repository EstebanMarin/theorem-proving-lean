/-!
# Chapter 9 — Structures and Records
https://lean-lang.org/theorem_proving_in_lean4/structures_and_records.html

Topics: declaring structures, objects, inheritance.
-/

namespace Ch09

/-! ## Declaring structures -/
structure Point (α : Type) where
  mk ::
  x : α
  y : α
  deriving Repr

#check Point.mk   -- constructor
#check Point.x    -- projection

def Point.add (p q : Point Nat) : Point Nat :=
  ⟨p.x + q.x, p.y + q.y⟩

def p : Point Nat := { x := 1, y := 2 }
#eval p.add ⟨3, 4⟩    -- { x := 4, y := 6 }

/-! ## Default values and record update -/
structure Config where
  verbose : Bool := false
  level   : Nat  := 1
  deriving Repr

#eval ({} : Config)                       -- defaults
#eval { ({} : Config) with level := 3 }   -- update syntax

/-! ## Structures carrying proofs -/
structure PosNat where
  val : Nat
  pos : 0 < val

def three : PosNat := ⟨3, by decide⟩

/-! ## Inheritance -/
inductive Color where
  | red | green | blue
  deriving Repr

structure Point3 (α : Type) extends Point α where
  z : α
  deriving Repr

structure ColorPoint3 (α : Type) extends Point3 α where
  c : Color
  deriving Repr

def cp : ColorPoint3 Nat := { x := 1, y := 2, z := 3, c := .red }
#eval cp.x                 -- inherited field
#eval cp.toPoint3.z        -- parent projection

example : cp.toPoint = { x := 1, y := 2 } := rfl

end Ch09
