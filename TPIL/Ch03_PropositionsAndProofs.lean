/-!
# Chapter 3 — Propositions and Proofs
https://lean-lang.org/theorem_proving_in_lean4/propositions_and_proofs.html

Topics: propositions as types, working with propositions, propositional
logic connectives (∧ ∨ ¬ ↔), classical logic.
-/

namespace Ch03

variable {p q r s : Prop}

/-! ## Propositions as types: a proof of `p → q` is a function -/

theorem t1 : p → q → p := λ hp => λ _ => hp

theorem t1m : p → q → p :=
  λ hp : p =>
    λ _ : q =>
      show p from hp

axiom hp : p

#print t1
#print t1m
#check t1
#check t1m

/-! ## The book's thought experiment: building logic by hand
Lean doesn't need this: `Proof p` is just `p`, `Implies p q` is just `p → q`. -/

namespace Scaffold
def Implies (p q : Prop) : Prop := p → q

structure Proof (p : Prop) : Type where
  proof : p

axiom and_commut (p q : Prop) : Proof (Implies (And p q) (And q p))
axiom modus_ponens (p q : Prop) : Proof (Implies p q) → Proof p → Proof q
end Scaffold

-- The real Lean way: no scaffolding needed (t1 and hp are declared above)
theorem t2 : q → p := t1 hp
#check t2

theorem t1rewrite {p q : Prop} (hp : p) (_ : q) : p := hp
#print t1rewrite

example (p q : Prop) : p ∧ q → q ∧ p := λ ⟨hp, hq⟩ => ⟨hq, hp⟩

-- function composition
theorem t₁ (h₁ : p → r) (h₂ : r → s) : p → s :=
  λ h₃ : p =>
    show s from h₂ (h₁ h₃)
#check t₁

theorem t₂ (h₁ : p → r) (h₂ : r → s) : p → s := by
  intro h₃      -- goal: s
  apply h₂      -- goal: r   (h₂ ends in s)
  apply h₁      -- goal: p   (h₁ ends in r)
  exact h₃
#check t₂

#check p → q → p ∧ q
#check ¬p → p ↔ False
#check p ∧ q → q ∧ p

/-! ## Conjunction -/

example (hp : p) (hq : q) : p ∧ q := And.intro hp hq
example (h : p ∧ q) : q ∧ p := ⟨h.right, h.left⟩   -- anonymous constructor

example (h₁ : p ∧ q) : q := And.right h₁

example (h₁ : p ∧ q) : q ∧ p :=
  And.intro (And.right h₁) (And.left h₁)

example (h₁ : p ∧ q) : q ∧ p := ⟨h₁.right, h₁.left⟩

example (h₁ : p ∧ q) : q ∧ p ∧ p :=
  ⟨h₁.right, h₁.left, h₁.left⟩

/-! ## Disjunction -/

example (hp : p) : p ∨ q := Or.inl hp

example (h : p ∨ q) : q ∨ p :=
  Or.elim h (λ hp : p => Or.inr hp) (λ hq : q => Or.inl hq)

example (hp : p) : p ∨ q := Or.inl hp

example (h : p ∨ q) : q ∨ p :=
  Or.elim h (λ hp => Or.inr hp) (λ hq => Or.inl hq)

/-! ## Negation and falsity -/

example (hpq : p → q) (hnq : ¬q) : ¬p :=
  λ hp =>
    show False from hnq (hpq hp)

example (hp : p) (hnp : ¬p) : q := absurd hp hnp

/-! ## Logical equivalence -/

theorem and_swap : p ∧ q ↔ q ∧ p :=
  Iff.intro
    (λ h : p ∧ q => show q ∧ p from And.intro (And.right h) (And.left h))
    (λ h : q ∧ p => show p ∧ q from And.intro (And.right h) (And.left h))

-- example (h : p ∧ q) : q ∧ p := (and_swap).mp h

/-! ## Auxiliary subgoals with `have` and `suffices` -/

example (h : p ∧ q) : q ∧ p :=
  have hp : p := h.left
  have hq : q := h.right
  show q ∧ p from ⟨hq, hp⟩

/-! ## Classical logic -/

-- `open Classical in` applies only to the NEXT command, so it goes right above it
open Classical in
#check em p

open Classical in
theorem dne (h : ¬¬p) : p :=
  Or.elim (em p)                    -- em p : p ∨ ¬p
    (λ hp : p => hp)
    (λ hnp : ¬p => absurd hnp h)    -- second case is ¬p (not ¬¬p)

#print axioms dne

/-! ## Examples of propositional validities -/

-- Commutativity
example : p ∧ q ↔ q ∧ p :=
  Iff.intro
    (λ h : p ∧ q => show q ∧ p from And.intro (And.right h) (And.left h))
    (λ h : q ∧ p => show p ∧ q from And.intro (And.right h) (And.left h))

-- Commutativity
example : p ∨ q ↔ q ∨ p :=
  Iff.intro
    (λ h : p ∨ q => Or.elim h (λ hp => Or.inr hp) (λ hq => Or.inl hq))
    (λ h : q ∨ p => Or.elim h (λ h => Or.inr h) (λ h => Or.inl h))

-- Associativity
example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
  Iff.intro
    (λ h : (p ∧ q) ∧ r => ⟨h.left.left, ⟨h.left.right, h.right⟩⟩)
    (λ h : p ∧ q ∧ r => ⟨⟨h.left, h.right.left⟩, h.right.right⟩)

-- Associativity
example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) :=
  Iff.intro
    -- forward: (p ∨ q) ∨ r → p ∨ q ∨ r
    (λ h₁ : (p ∨ q) ∨ r =>
      Or.elim h₁
        (λ hpq : p ∨ q =>
          Or.elim hpq
            (λ hp : p => show p ∨ q ∨ r from Or.inl hp)
            (λ hq : q => show p ∨ q ∨ r from Or.inr (Or.inl hq)))
        (λ hr : r => Or.inr (Or.inr hr)))
    -- backward: p ∨ (q ∨ r) → (p ∨ q) ∨ r
    (λ h₂ : p ∨ (q ∨ r) =>
      Or.elim h₂
        (λ hp : p => show (p ∨ q) ∨ r from Or.inl (Or.inl hp))
        (λ hqr : q ∨ r =>
          Or.elim hqr
            (λ hq : q => show (p ∨ q) ∨ r from Or.inl (Or.inr hq))
            (λ hr : r => show (p ∨ q) ∨ r from Or.inr hr)))

-- distributivity
example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  Iff.intro
    -- forward p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r)
    (λ h₁: p ∧ (q ∨ r) =>
      have hp: p := h₁.left
      have hqr: q ∨ r := h₁.right
      Or.elim hqr
        (λ hq => show (p ∧ q) ∨ (p ∧ r) from Or.inl ⟨hp, hq⟩)
        (λ hr => show (p ∧ q) ∨ (p ∧ r) from Or.inr ⟨hp, hr⟩))
    -- backward (p ∧ q) ∨ (p ∧ r) ↔  p ∧ (q ∨ r)
    (λ h₂: p ∧ q ∨ p ∧ r =>
      Or.elim h₂
        (λ h₃: p ∧ q => show p ∧ (q ∨ r) from ⟨h₃.left, Or.inl h₃.right⟩)
        (λ h₄: p ∧ r => show p ∧ (q ∨ r) from ⟨h₄.left, Or.inr h₄.right⟩))

-- distributivity
example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  Iff.intro
    -- forward p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r)
    (λ h₁: p ∨ (q ∧ r) =>
      Or.elim h₁ (λhp: p => ⟨Or.inl hp, Or.inl hp⟩)
        (λhqr: q ∧ r => ⟨Or.inr hqr.left, Or.inr hqr.right⟩))
    -- backwards  (p ∨ q) ∧ (p ∨ r) ↔  p ∨ (q ∧ r)
    (λ h₂: (p ∨ q) ∧ (p ∨ r) =>
      have hpq: p ∨ q := h₂.left
      have hpr: p ∨ r := h₂.right
      Or.elim hpq (λ hp : p => Or.inl hp)
        (λ hq : q =>
          Or.elim hpr (λ hp : p => Or.inl hp) (λ hr : r => Or.inr ⟨hq, hr⟩)))

-- other properties
example : (p → (q → r)) ↔ (p ∧ q → r) :=
  Iff.intro (λ h: p → q → r => λ hpq => h hpq.left hpq.right)
    (λ h: (p ∧ q → r) => λ hp: p => λ hq: q => h ⟨hp,hq⟩)

example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) :=
  Iff.intro
    (λh: (p ∨ q) → r =>
      -- forward
      show (p → r) ∧ (q → r) from ⟨λhp => h (Or.inl hp), λhq => h (Or.inr hq)⟩)
    (λh: (p → r) ∧ (q → r) =>
      -- backward
      show p ∨ q → r from have h₂: p → r := h.left
      have h₃: q → r := h.right
      (λhpq: p ∨ q => Or.elim hpq (λhp => h₂ hp) (λhq => h₃ hq)))

example : ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
  Iff.intro
    -- forwards
    (λh₂: ¬(p ∨ q) =>
      show ¬p ∧ ¬q from ⟨
        λhp => show False from h₂ (Or.inl hp),
        λhq => show False from h₂ (Or.inr hq)
      ⟩)
    -- backwards
    (λh₃: ¬p ∧ ¬q =>
      show ¬(p ∨ q) from λhpq: p ∨ q =>
        have h₄: ¬p := h₃.left
        have h₅: ¬q := h₃.right
        Or.elim hpq (λhp => show False from h₄ hp) (λhq => show False from h₅ hq))

example : ¬p ∨ ¬q → ¬(p ∧ q) :=
  (λhnpq: ¬p ∨ ¬q =>
    show ¬(p ∧ q) from (λhpq: p ∧ q =>
                          show False from Or.elim hnpq (λhnp => hnp hpq.left)
                            (λhnq => hnq hpq.right)))

example : ¬(p ∧ ¬p) :=
  (λh => show False from h.right h.left)

example : p ∧ ¬q → ¬(p → q) :=
  (λh: p ∧ ¬q => λh₂: p → q => h.right (h₂ h.left))

example : ¬p → (p → q) :=
  (λhnp => λhp => absurd hp hnp)

example : (¬p ∨ q) → (p → q) :=
  (λhnpq: ¬p ∨ q => Or.elim hnpq (λhnp => λhp => absurd hnp hp) (λhq => λ_ => hq))

example : p ∨ False ↔ p :=
  Iff.intro (λh => Or.elim h (λh₁ => h₁) (λh₂ => False.elim h₂)) (λh₃ => Or.inl h₃)

example : p ∧ False ↔ False :=
  Iff.intro (λh => h.right) (λh => False.elim h)

example : (p → q) → (¬q → ¬p) :=
  (λh => λhnq => λhp => hnq (h hp))

-- proving using classical

open Classical in
example : (p → q ∨ r) → ((p → q) ∨ (p → r)) :=
  (λh: p → q ∨ r =>
    Or.elim (em p)
      (λ hp => Or.elim (h hp) (λhq => Or.inl (λ_ => hq)) (λhr => Or.inr (λ_ => hr)))
      (λ hnp => Or.inl (λhp => absurd hp hnp)))

open Classical in
example : ¬(p ∧ q) → ¬p ∨ ¬q :=
  (λh => Or.elim (em p) (λhp => Or.inr (λhq => h ⟨hp, hq⟩)) (λhnp => Or.inl hnp))

open Classical in
example : ¬(p → q) → p ∧ ¬q :=
  (λh =>
    Or.elim (em p)
      (λhp => ⟨hp, λhq => h (λ_ => hq)⟩)
      (λhnp => False.elim (h (λhp => absurd hp hnp))))

open Classical in
example : (p → q) → (¬p ∨ q) :=
  (λhptq => Or.elim (em p) (λhp => Or.inr (hptq hp)) (λhnp => Or.inl hnp))

open Classical in
example : (¬q → ¬p) → (p → q) :=
  (λh => Or.elim (em q) (λhq => λ_ => hq) (λhnq => λhp => absurd hp (h hnq)))

open Classical in
example : p ∨ ¬p :=
  Or.elim (em p) (λhp => Or.inl hp) (λhnp => Or.inr hnp)

open Classical in
example : (((p → q) → p) → p) :=
  λh => Or.elim (em p) (λhp => hp) (λhnp => h (λhp => absurd hp hnp))

end Ch03
