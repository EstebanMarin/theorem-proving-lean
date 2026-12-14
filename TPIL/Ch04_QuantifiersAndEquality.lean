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
-- Counterexample world: Bool, with p = "is true" and q = "is false".

-- Step 1: name the two properties.
def IsT (b : Bool) : Prop := b = true
def IsF (b : Bool) : Prop := b = false

-- Step 2: the "if" part holds: every Bool is T or F (check both Bools).
theorem every_t_or_f : ∀ x : Bool, IsT x ∨ IsF x :=
  λ x =>
    match x with
    | true => Or.inl rfl
    | false => Or.inr rfl

-- Step 3: the "then" part fails on each side.
-- If every Bool were T, then false = true, which is impossible.
theorem not_all_t : ¬ (∀ x : Bool, IsT x) :=
  λ allT => nomatch allT false

-- If every Bool were F, then true = false, which is impossible.
theorem not_all_f : ¬ (∀ x : Bool, IsF x) :=
  λ allF => nomatch allF true

-- Step 4: so neither side of the ∨ holds (pure Chapter 3).
theorem not_either : ¬ ((∀ x : Bool, IsT x) ∨ (∀ x : Bool, IsF x)) :=
  λ h => Or.elim h not_all_t not_all_f

-- Step 5: plug IsT/IsF into the claim, satisfy its "if", refute its "then".
example : ¬ (∀ (p q : Bool → Prop), (∀ x, p x ∨ q x) → (∀ x, p x) ∨ (∀ x, q x)) :=
  λ h => not_either (h IsT IsF every_t_or_f)

-- ∃ distributes over ∧ in one direction only.
example : (∃ x, p x ∧ q x) → (∃ x, p x) ∧ (∃ x, q x) :=
  λ h =>
    match h with
    | ⟨w, hp, hq⟩ => ⟨⟨w, hp⟩, ⟨w, hq⟩⟩

-- The converse is false. Same world, same IsT / IsF.

-- Step 1: the "if" part holds: some Bool is T, and some Bool is F.
theorem some_t : ∃ x : Bool, IsT x := ⟨true, rfl⟩
theorem some_f : ∃ x : Bool, IsF x := ⟨false, rfl⟩

-- Step 2: the "then" part fails: no Bool is both T and F.
-- Open the box: a witness w with w = true and w = false.
-- Chain them: true = w = false, which is impossible.
theorem none_both : ¬ (∃ x : Bool, IsT x ∧ IsF x) :=
  λ h =>
    match h with
    | ⟨w, ht, hf⟩ =>
        have wt : w = true := ht
        have wf : w = false := hf
        have bad : true = false := wt.symm.trans wf
        nomatch bad

-- Step 3: plug IsT/IsF into the claim, satisfy its "if", refute its "then".
example : ¬ (∀ (p q : Bool → Prop), (∃ x, p x) ∧ (∃ x, q x) → ∃ x, p x ∧ q x) :=
  λ h => none_both (h IsT IsF ⟨some_t, some_f⟩)

-- It is often possible to bring a component of a formula outside a universal quantifier, when it does not depend on the quantified variable. Try proving these (one direction of the second of these requires classical logic):

example : α → ((∀ _ : α, r) ↔ r) :=
  λx => Iff.intro (λh => h x) (λhr => λ_ => hr)

open Classical in
example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r :=
  Iff.intro
    (λh =>
      Or.elim (em r) (λhr => Or.inr hr)
        (λhnr => Or.inl (λx => Or.elim (h x) (λhp => hp) (λhr => absurd hr hnr))))
    (λh => Or.elim h (λhpx => λhx => Or.inl (hpx hx)) (λhr => λ_ => Or.inr hr))

example : (∀ x, r → p x) ↔ (r → ∀ x, p x) :=
  Iff.intro (λg => λhr => λx => g x hr) (λg => λx => λhr => g hr x)

-- more excercises

def even (n : Nat) : Prop := ∃ k, n = k * 2

-- #eval even 3  -- a Prop is a statement, not data: #eval can't run it

#check even 3
#check even 4

example: even 4 := ⟨2, rfl⟩

#check (2 : Nat) ∣ 6
example: (2 : Nat) ∣ 6 := by decide

-- example: (4 : Nat) ∣ 6 := by decide  -- fails on purpose: 4 does not divide 6

#check ∀ m : Nat, m ∣ 6
--  "every m divides 6". It parses, but it's the wrong meaning. It's only a start.

#check ∀ m : Nat, m ∣ 6 → m = 1

#check ∀ m: Nat, m ∣ 6 → m = 1 ∨ m = 6

def prime (n : Nat) : Prop :=
  n ≥ 2 ∧ ∀ m: Nat, m ∣ n → m = n ∨ m = 1

#check prime 7

-- to hard to test for the moment
-- example: prime 7 := ⟨7, rfl⟩

def infinitely_many_primes : Prop := ∀ n : Nat, ∃ p: Nat, prime p ∧ p > n

def Fermat_prime (n : Nat) : Prop := prime n ∧ ∃ k, n = 2 ^ (2 ^ k) + 1

example : ∃ k, 17 = 2 ^ (2 ^ k) + 1 := ⟨2, rfl⟩

def infinitely_many_Fermat_primes : Prop := ∀ n : Nat, ∃ p : Nat, Fermat_prime p ∧ p > n

-- Every even number greater than 2 is the sum of two primes.
def goldbach_conjecture : Prop :=
  ∀ n : Nat, even n ∧ n > 2 → ∃ p q : Nat, prime p ∧ prime q ∧ n = p + q

-- Every odd number greater than 5 is the sum of three primes.
def Goldbach's_weak_conjecture : Prop :=
  ∀ n : Nat, ¬ even n ∧ n > 5 → ∃ p q r : Nat, prime p ∧ prime q ∧ prime r ∧ n = p + q + r

-- For n > 2 there are no positive a, b, c with a^n + b^n = c^n.
def Fermat's_last_theorem : Prop :=
  ∀ n : Nat, n > 2 → ¬ ∃ a b c : Nat, a > 0 ∧ b > 0 ∧ c > 0 ∧ a ^ n + b ^ n = c ^ n

/-! ## Exercises: the existential quantifier
Prove as many as you can. Some need classical logic (`em`, or `byContradiction`).
-/

section ExistsExercises
open Classical

variable (r : Prop)

example : (∃ _ : α, r) → r :=
  λ h =>
    match h with
    | ⟨_, hr⟩ => hr

example : (∃ _ : α, r) → r := λ ⟨_, hr⟩ => hr

example (a : α) : r → (∃ _ : α, r) :=
  λ hr => ⟨a, hr⟩

example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r :=
  Iff.intro
    (λh =>
      let ⟨w, hw⟩ := h
      ⟨⟨w, hw.left⟩, hw.right⟩)
    (λh =>
      let ⟨w, hw⟩ := h.left
      ⟨w, ⟨hw, h.right⟩⟩)

example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
  Iff.intro
    (λh =>
      let ⟨w, hw⟩ := h
      Or.elim hw (λh₁ => Or.inl ⟨w,h₁⟩) (λh₂ => Or.inr ⟨w, h₂⟩))
    (λh => Or.elim h (λ ⟨w, hw⟩ => ⟨w, Or.inl hw⟩) (λ ⟨w, hw⟩ => ⟨w, Or.inr hw⟩))

example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) :=
  Iff.intro (λ h => (λ ⟨w, hnp⟩ => absurd (h w) hnp))
    (λ h => (λx => Or.elim (em (p x)) (λhp => hp) (λhno => absurd ⟨x, hno⟩ h)))

example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) :=
  Iff.intro
    (λ⟨w, hw⟩ => λ hall => hall w hw)
    -- No witness in hand: split on the goal itself. If it were false, nothing
    -- would have p, which is exactly the ∀ that h forbids.
    (λh =>
      Or.elim (em (∃ x, p x)) (λhe => he)
        (λhne => False.elim (h (λ x => λ hp => hne ⟨x, hp⟩))))

-- Constructive both ways: "no box exists" and "every x lacks p" carry the
-- same information.
example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) :=
  Iff.intro (λ h => λ x => λ hp => h ⟨x, hp⟩) (λ h => λ ⟨w, hw⟩ => h w hw)

-- Forward is classical: assume no counterexample, then every x has p (by em),
-- contradicting h.
example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) :=
  Iff.intro
    (λ h =>
      Or.elim (em (∃ x, ¬ p x)) (λ he => he)
        (λ hne =>
          False.elim
            (h (λ x => Or.elim (em (p x)) (λ hp => hp) (λ hnp => absurd ⟨x, hnp⟩ hne)))))
    (λ ⟨w, hnw⟩ => λ hall => hnw (hall w))

-- "Every x with p gives r" is the same as "some x has p, so r".
example : (∀ x, p x → r) ↔ (∃ x, p x) → r :=
  Iff.intro (λ h => λ ⟨w, hw⟩ => h w hw) (λ h => λ x => λ hp => h ⟨x, hp⟩)

-- Backward is classical. If some w lacks p, w works vacuously; otherwise
-- every x has p, so h gives r and any witness (a) works.
example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r :=
  Iff.intro
    (λ ⟨w, hw⟩ => λ hall => hw (hall w))
    (λ h =>
      Or.elim (em (∃ x, ¬ p x))
        (λ ⟨w, hnw⟩ => ⟨w, λ hp => absurd hp hnw⟩)
        (λ hne =>
          ⟨
            a,
            λ _ =>
              h (λ x => Or.elim (em (p x)) (λ hp => hp) (λ hnp => absurd ⟨x, hnp⟩ hne))
          ⟩))

-- Forward is classical: split on r. If r, use h's witness; if ¬r, any
-- witness (a) works vacuously.
example (a : α) : (r → ∃ x, p x) ↔ (∃ x, r → p x) :=
  Iff.intro
    (λ h =>
      Or.elim (em r)
        (λ hr =>
          let ⟨w, hw⟩ := h hr
          ⟨w, λ _ => hw⟩)
        (λ hnr => ⟨a, λ hr => absurd hr hnr⟩))
    (λ ⟨w, hw⟩ => λ hr => ⟨w, hw hr⟩)

end ExistsExercises

end Ch04
