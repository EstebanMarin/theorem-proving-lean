/-!
# Chapter 11 — The Conversion Tactic Mode
https://lean-lang.org/theorem_proving_in_lean4/conv.html

Topics: basic navigation and rewriting, pattern matching, structuring
conversion tactics, other tactics inside conversion mode.
-/

namespace Ch11

/-! ## Basic navigation: `lhs`, `rhs`, `arg i`, `congr` -/
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv =>
    lhs          -- focus on `a * (b * c)`
    arg 2        -- focus on `b * c`
    rw [Nat.mul_comm]

/-! ## Entering binders with `intro` / `ext` -/
example : (fun x : Nat => 0 + x) = (fun x => x) := by
  conv =>
    lhs
    intro x
    rw [Nat.zero_add]

/-! ## Pattern matching: `conv in <pattern>` -/
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv in b * c => rw [Nat.mul_comm]

/-! ## Structuring with `congr` and bullets -/
example (a b c : Nat) : (0 + a) * (b * c) = a * (c * b) := by
  conv =>
    lhs
    congr
    · rw [Nat.zero_add]
    · rw [Nat.mul_comm]

/-! ## Other tactics in conv: `simp`, `change`, `enter` -/
example (g : Nat → Nat → Nat) (h₁ : ∀ x, x ≠ 0 → g x x = 1) (h₂ : x ≠ 0) :
    g x x + x = 1 + x := by
  conv =>
    lhs
    arg 1
    rw [h₁ x h₂]

example (a b : Nat) : a + (b + 0) = a + b := by
  conv => enter [1, 2]; simp   -- `enter` = sequence of arg/intro

end Ch11
