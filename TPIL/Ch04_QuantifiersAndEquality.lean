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
    : a = e := by rw [h1, h2, h3, Nat.add_comm, h4]

example (x y : Nat) : (x + y) * (x + y) = x * x + y * x + x * y + y * y := calc
  (x + y) * (x + y) = (x + y) * x + (x + y) * y := Nat.mul_add _ _ _
  _ = x * x + y * x + (x + y) * y := by rw [Nat.add_mul]
  _ = x * x + y * x + (x * y + y * y) := by rw [Nat.add_mul]
  _ = x * x + y * x + x * y + y * y := by rw [← Nat.add_assoc]

/-! ## The existential quantifier -/

example : ∃ x : Nat, x > 0 := ⟨(1 : Nat), Nat.zero_lt_one⟩

def IsEven (n : Nat) : Prop := ∃ m, n = m + m

theorem even_add {a b : Nat} (h₁ : IsEven a) (h₂ : IsEven b) : IsEven (a + b) :=
  match h₁, h₂ with
  | ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩ => ⟨w₁ + w₂, by rw [hw₁, hw₂]; omega⟩

example (α : Type) (p q : α → Prop) (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  let ⟨w, hwp, hwq⟩ := h
  ⟨w, hwq, hwp⟩

/-! ## Exercise: the barber paradox -/

example (men : Type) (barber : men) (shaves : men → men → Prop)
    (h : ∀ x : men, shaves barber x ↔ ¬shaves x x)
    : False :=
  have ⟨f, g⟩ := h barber
  have hn : ¬shaves barber barber := λ hs => f hs hs
  hn (g hn)

/- Excercises -/

variable (α : Type) (p q : α → Prop)

--example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) := sorry
--example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) := sorry
--example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x := sorry

example : (∀ x: α, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
  Iff.intro
    -- forward (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x)
    (λh: (∀x: α, p x ∧ q x) =>
      ⟨λα => (h α).left, λα => (h α).right⟩)
    -- backward (∀ x, p x) ∧ (∀ x, q x) ↔  (∀ x, p x ∧ q x)
    (λh: (∀ x: α, p x) ∧ (∀ x: α, q x) =>
      λx => ⟨h.left x, h.right x⟩)

example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) :=
  λhpq => λhp => λx => hpq x (hp x)

example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x :=
  λhpq =>
    λx =>
      Or.elim hpq (λhp => Or.inl (hp x)) (λhq => Or.inr (hq x))

-- try to demostrate this is not possible

-- (∀ x, p x ∨ q x) → (∀ x, p x) ∨ (∀ x, q x) is false in general.
-- Counterexample on Bool: every Bool is true or false, but not all are true
-- and not all are false.
example : ¬ (∀ (p q : Bool → Prop), (∀ x, p x ∨ q x) → (∀ x, p x) ∨ (∀ x, q x)) :=
  λ h =>
    have every : ∀ x : Bool, x = true ∨ x = false :=
      λ x =>
        match x with
        | true => Or.inl rfl
        | false => Or.inr rfl
    match h (λ x => x = true) (λ x => x = false) every with
    | Or.inl allTrue => nomatch allTrue false
    | Or.inr allFalse => nomatch allFalse true

-- ∃ distributes over ∧ in one direction only.
example : (∃ x, p x ∧ q x) → (∃ x, p x) ∧ (∃ x, q x) :=
  λ h =>
    match h with
    | ⟨w, hp, hq⟩ => ⟨⟨w, hp⟩, ⟨w, hq⟩⟩

-- The converse is false: some Bool is true and some Bool is false, but no
-- Bool is both.
example : ¬ (∀ (p q : Bool → Prop), (∃ x, p x) ∧ (∃ x, q x) → ∃ x, p x ∧ q x) :=
  λ h =>
    match h (λ x => x = true) (λ x => x = false) ⟨⟨true, rfl⟩, ⟨false, rfl⟩⟩ with
    | ⟨_w, h1, h2⟩ =>
        have bad : true = false := h1.symm.trans h2
        nomatch bad

end Ch04
