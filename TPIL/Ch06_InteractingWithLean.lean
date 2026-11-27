/-!
# Chapter 6 — Interacting with Lean
https://lean-lang.org/theorem_proving_in_lean4/interacting_with_lean.html

Topics: messages (#check/#eval/#print/#reduce), more on sections & namespaces,
attributes, more on implicit arguments, notation, coercions, displaying
information, setting options, auto-bound implicits.
-/

namespace Ch06

/-! ## Displaying information -/
#check Nat.add_comm
#print Nat
#reduce (fun x : Nat => x + 2) 3

/-! ## Sections and `variable` -/
section
variable (α : Type) (xs : List α)
def isPrefix (l₁ l₂ : List α) : Prop := ∃ t, l₁ ++ t = l₂
end

/-! ## Attributes: register a lemma for `simp` -/
@[simp] theorem List.isPrefix_self {α : Type} (as : List α) : isPrefix α as as :=
  ⟨[], by simp⟩

example : isPrefix Nat [1, 2, 3] [1, 2, 3] := by simp

/-! ## Notation -/
infixl:65 " +++ " => List.append
#eval [1, 2] +++ [3]   -- [1, 2, 3]

notation:max "‖" x "‖" => Int.natAbs x
#eval ‖(-7 : Int)‖     -- 7

/-! ## Coercions -/
def n : Nat := 5
def i : Int := 3
#check i + n           -- n is coerced to Int: `i + ↑n : Int`
#eval i + n            -- 8

/-! ## Setting options -/
set_option pp.all true in
#check 1 + 1

/-! ## Auto-bound implicits: `α` is introduced automatically -/
def myCompose (g : β → γ) (f : α → β) : α → γ := fun x => g (f x)
#check @myCompose

/-! ## Implicit lambdas / strict implicits -/
def ex1 ⦃α : Type⦄ (x : α) : α := x
#check ex1

end Ch06
