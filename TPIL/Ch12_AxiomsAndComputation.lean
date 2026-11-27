/-!
# Chapter 12 — Axioms and Computation
https://lean-lang.org/theorem_proving_in_lean4/axioms_and_computation.html

Topics: propositional extensionality, function extensionality,
quotients, choice, the law of the excluded middle.
-/

namespace Ch12

/-! ## Propositional extensionality -/
#check @propext   -- (a ↔ b) → a = b

example (p q : Prop) (h : p ↔ q) (hp : p) : q := by
  rw [← propext h]; exact hp

/-! ## Function extensionality (a theorem, proved from quotients) -/
#check @funext

example : (fun x : Nat => x + 0) = (fun x => x) := by
  funext x
  simp

/-! ## Quotients: integers mod 2 as a quotient of Nat -/
def ParityRel (a b : Nat) : Prop := a % 2 = b % 2

instance paritySetoid : Setoid Nat where
  r := ParityRel
  iseqv := {
    refl  := fun _ => rfl
    symm  := fun h => h.symm
    trans := fun h₁ h₂ => h₁.trans h₂ }

def Parity := Quotient paritySetoid

def Parity.mk (n : Nat) : Parity := Quotient.mk _ n

-- Lifting a function that respects the relation
def Parity.isEven : Parity → Bool :=
  Quotient.lift (fun n => n % 2 == 0) (fun _ _ h => by
    show (_ % 2 == 0) = (_ % 2 == 0)
    have : _ % 2 = _ % 2 := h
    rw [this])

example : Parity.mk 3 = Parity.mk 7 := Quotient.sound (show 3 % 2 = 7 % 2 from rfl)
#eval (Parity.mk 10).isEven   -- true

/-! ## Choice -/
#check @Classical.choice   -- Nonempty α → α

noncomputable def pick (α : Type) [h : Nonempty α] : α := Classical.choice h

/-! ## The law of the excluded middle (derived from choice — Diaconescu) -/
#check @Classical.em

open Classical in
example (p : Prop) : ¬¬p → p := fun h =>
  (em p).elim id (fun hn => absurd hn h)

/-! ## Inspecting which axioms a proof depends on -/
theorem uses_em (p : Prop) : p ∨ ¬p := Classical.em p
#print axioms uses_em   -- propext, Classical.choice, Quot.sound

end Ch12
