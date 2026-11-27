/-!
# Chapter 2 — Dependent Type Theory
https://lean-lang.org/theorem_proving_in_lean4/dependent_type_theory.html

Topics: simple types, types as objects, function abstraction/evaluation,
definitions, local definitions, variables & sections, namespaces,
dependent types, implicit arguments.
-/

namespace Ch02

/-! ## Simple type theory -/
def m : Nat := 1
def b1 : Bool := true
#check m            -- Nat
#check Nat → Nat    -- function type
#check (5, 9)       -- Nat × Nat
#eval 5 * 4         -- 20

/-! ## Types as objects: types themselves have types -/
#check Nat          -- Type
#check Type         -- Type 1
#check List         -- Type u → Type u
#check Prod         -- Type u → Type v → Type (max u v)

/-! ## Function abstraction and evaluation -/
#check fun (x : Nat) => x + 5
#eval (fun x : Nat => x + 5) 10   -- 15

def compose (α β γ : Type) (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)

def double (x : Nat) : Nat := x + x
def square (x : Nat) : Nat := x * x
#eval compose Nat Nat Nat double square 3   -- 18

/-! ## Local definitions -/
def twiceDouble (x : Nat) : Nat :=
  let y := x + x
  y * y
#eval twiceDouble 2   -- 16

/-! ## Variables and sections -/
section useful
  variable (α β γ : Type)
  variable (g : β → γ) (f : α → β) (h : α → α)
  variable (x : α)

  def compose' := g (f x)
  def doTwice := h (h x)
end useful

/-! ## Namespaces -/
namespace Foo
  def a : Nat := 5
  def f (x : Nat) : Nat := x + 7
end Foo
#eval Foo.f Foo.a   -- 12
open Foo in
#eval f a           -- 12

/-! ## Dependent types: the type of the result depends on an argument -/
#check @List.cons   -- {α : Type u} → α → List α → List α

universe u
def ident {α : Sort u} (x : α) : α := x

-- A Sigma type: second component's type depends on the first.
def pairWithVector : (n : Nat) × Fin (n + 1) := ⟨3, 2⟩
#eval pairWithVector.1  -- 3

/-! ## Implicit arguments -/
#check ident 1            -- α inferred as Nat
#check @ident Nat 1       -- made explicit with @
#check (ident : Nat → Nat)

end Ch02
