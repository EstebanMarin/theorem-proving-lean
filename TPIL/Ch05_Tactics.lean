/-!
# Chapter 5 — Tactics
https://lean-lang.org/theorem_proving_in_lean4/tactics.html

Topics: entering tactic mode, basic tactics (intro, exact, apply, constructor,
cases, rfl, repeat), structuring proofs, combinators, rewriting, simp,
split, extensible tactics.
-/

namespace Ch05

/-! ## Entering tactic mode -/
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  exact hp
  apply And.intro
  exact hq
  exact hp

/-! ## intro / cases / constructor -/
example (p q : Prop) : p ∧ q → q ∧ p := by
  intro ⟨hp, hq⟩
  constructor
  · exact hq
  · exact hp

example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq

/-! ## Existentials in tactic mode -/
example (x : Nat) : ∃ y, y = x + 1 := by
  exact ⟨x + 1, rfl⟩

example (p q : Nat → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x := by
  intro ⟨w, _, hq⟩
  exact ⟨w, hq⟩

/-! ## Tactic combinators: `<;>`, `first`, `repeat`, `all_goals` -/
example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  repeat (first | constructor | assumption)

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor <;> assumption

/-! ## Rewriting -/
example (f : Nat → Nat) (k : Nat) (h1 : f 0 = 0) (h2 : k = 0) : f k = 0 := by
  rw [h2, h1]

example (a b c : Nat) : a + b + c = a + (c + b) := by
  rw [Nat.add_assoc, Nat.add_comm b]

/-! ## Using the simplifier -/
example (xs : List Nat) : (xs ++ []).length = xs.length := by
  simp

example (x y z : Nat) (p : Nat → Prop) (h : p (x * y)) :
    p ((x + 0) * (0 + y * 1 + z * 0)) := by
  simp
  assumption

/-! ## `match` / `split` -/
def f (x y z : Nat) : Nat :=
  match x, y, z with
  | 5, _, _ => y
  | _, 5, _ => y
  | _, _, 5 => y
  | _, _, _ => 1

example (x y z : Nat) : x ≠ 5 → y ≠ 5 → z ≠ 5 → z = w → f x y w = 1 := by
  intros
  simp [f]
  split
  · contradiction
  · contradiction
  · contradiction
  · rfl

/-! ## Decision procedures -/
example (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
example : 10 * 10 = 100 := by decide

end Ch05
