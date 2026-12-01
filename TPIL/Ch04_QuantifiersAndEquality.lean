/-!
# Chapter 4 — Quantifiers and Equality
https://lean-lang.org/theorem_proving_in_lean4/quantifiers_and_equality.html

Topics: universal quantifier, equality, calculational proofs,
existential quantifier.
-/

namespace Ch04

/-! ## The universal quantifier -/

example (α : Type) (p q : α → Prop) : (∀ x, p x ∧ q x) → ∀ y, p y :=
  (λh: ∀ x, p x ∧ q x => λhα: α => (h hα).left)

example (α : Type) (p q : α → Prop) : (∀ x : α, p x ∧ q x) → ∀ x : α, p x :=
  (λh => λhα => (h hα).left)

/-! ## Equality -/

example (α : Type) (a b c : α) (hab : a = b) (hcb : c = b) : a = c :=
  hab.trans hcb.symm

example (α : Type) (a b : α) (p : α → Prop) (h1 : a = b) (h2 : p a) : p b :=
  h1 ▸ h2   -- substitution

example : 2 + 3 = 5 := rfl

/-! ## Calculational proofs -/

theorem calc_example (a b c d e : Nat)
    (h1 : a = b) (h2 : b = c + 1) (h3 : c = d) (h4 : e = 1 + d)
    : a = e := calc
  a = b := h1
  _ = c + 1 := h2
  _ = d + 1 := congrArg Nat.succ h3
  _ = 1 + d := Nat.add_comm d 1
  _ = e := h4.symm

example (x y : Nat) : (x + y) * (x + y) = x * x + y * x + x * y + y * y := calc
  (x + y) * (x + y) = (x + y) * x + (x + y) * y := Nat.mul_add _ _ _
  _ = x * x + y * x + (x + y) * y := by rw [Nat.add_mul]
  _ = x * x + y * x + (x * y + y * y) := by rw [Nat.add_mul]
  _ = x * x + y * x + x * y + y * y := by rw [← Nat.add_assoc]

/-! ## The existential quantifier -/

example : ∃ x : Nat, x > 0 := ⟨1, Nat.zero_lt_one⟩

def IsEven (n : Nat) : Prop := ∃ m, n = m + m

theorem even_add {a b : Nat} (h1 : IsEven a) (h2 : IsEven b) : IsEven (a + b) :=
  match h1, h2 with
  | ⟨w1, hw1⟩, ⟨w2, hw2⟩ => ⟨w1 + w2, by rw [hw1, hw2]; omega⟩

example (α : Type) (p q : α → Prop) (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  let ⟨w, hpw, hqw⟩ := h
  ⟨w, hqw, hpw⟩

/-! ## Exercise: the barber paradox -/

example (men : Type) (barber : men) (shaves : men → men → Prop)
    (h : ∀ x : men, shaves barber x ↔ ¬shaves x x)
    : False :=
  have ⟨f, g⟩ := h barber
  have hn : ¬shaves barber barber := fun hs => f hs hs
  hn (g hn)

end Ch04
