/-!
# Chapter 5 — Tactics, step by step
https://lean-lang.org/theorem_proving_in_lean4/Tactics/

How to use this file:
* Each step is one idea: a short insight, a worked example, then a tiny
  exercise with `sorry` for you.
* Read each worked example by moving the cursor down its `by` block one line
  at a time and watching `*Lean Goal*`. In tactic mode the goal window
  follows the cursor, so every line shows you the state after that line.
* Replace each `sorry`. When a step has no errors and no `sorry`, it's done.
* Companion page: explainers/ch05-tactics.html
-/

namespace Ch05

variable (p q r : Prop)

/-! ## Step 1 — `by` and `exact`

* A tactic proof is a script of instructions that *builds a term for you*.
* `by` can go anywhere a term is expected.
* `exact e` closes the goal with the term `e`. Everything you know from term
  mode still works, just after `exact`.
* `#print` shows the term your tactics built.
-/

theorem step1 (hp : p) (hq : q) : p ∧ q := by
  exact ⟨hp, hq⟩

#print step1

-- Your turn: same idea, the other order, written with `And.intro`.
example (hp : p) (hq : q) : q ∧ p := by
  apply And.intro
  exact hq
  exact hp

/-! ## Step 2 — `apply`: work backwards

* `apply f` matches the *conclusion* of `f` with the goal, and leaves one new
  goal for each argument of `f` you still owe.
* The new goals get names. `apply And.intro` gives `case left` and
  `case right`; you'll see them in the goal window.
* `exact` is the strict version: it must close the goal completely. Prefer
  it when you can, because a mistake then fails right where it is.
-/

theorem test (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  exact hp
  apply And.intro
  exact hp
  exact hq

-- Your turn: two `apply`s and one `exact`. What does `hqr` conclude?
example (hpq : p → q) (hqr : q → r) (hp : p) : r := by
  apply hqr
  apply hpq
  apply hp

example (hpq : p → q) (hqr : q → r) (hp : p) : r := by
  apply hqr
  apply hpq
  exact hp

/-! ## Step 3 — Structure: bullets `·` and `case`

* After `apply And.intro` there are two goals. A bullet `·` (typed `\.`)
  focuses on the first one and must finish it.
* `case right => …` focuses on a goal by name, in any order.
* Both hide the other goals while you work, so the window stays small, and
  both fail loudly if you leave the focused goal unfinished.
-/

example (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  · exact hp
  · apply And.intro
    · exact hq
    · exact hp

example (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  case right =>
    apply And.intro
    case left => exact hq
    case right => exact hp
  case left => exact hp

-- Your turn: use `apply And.intro` and bullets.
example (hp : p) (hq : q) (hr : r) : (p ∧ q) ∧ r := by
  apply And.intro
  · apply And.intro
    · exact hp
    · exact hq
  · exact hr

/-! ## Step 4 — `intro`: the tactic λ

* `intro h` is `λ h =>`. Give one name per arrow; `∀` and `¬` are arrows too.
* `intro` takes patterns: `intro ⟨w, hpw, hqw⟩` opens a box as it arrives.
* `intros` introduces everything, but the names come out hidden (`a✝`).
  Prefer naming things yourself.
-/

example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intro a b c h₁ h₂
  exact Eq.trans (Eq.symm h₂) h₁

example (α : Type) (p q : α → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x := by
  intro ⟨w, hpw, hqw⟩
  exact ⟨w, hqw, hpw⟩

-- Your turn (from Ch04): count the arrows first.
example (α : Type) (p q : α → Prop) : (∀ x, p x → q x) → (∀ x, p x) → ∀ x, q x := by
  intro hpq hp x
  apply hpq x (hp x)

/-! ## Step 5 — `assumption`, `rfl`, `repeat`

* `assumption` looks through the hypotheses for one that matches the goal.
* `rfl` closes `a = a`, including when both sides compute to the same thing.
* `repeat t` runs `t` until it fails.
* `apply Eq.trans h₁` leaves a goal for the missing middle step.
-/

example (x y z w : Nat) (h₁ : x = y) (h₂ : y = z) (h₃ : z = w) : x = w := by
  apply Eq.trans h₁
  apply Eq.trans h₂
  assumption

example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intros
  apply Eq.trans
  apply Eq.symm
  assumption
  assumption

example : 2 + 3 = 5 := by
  rfl

example (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  repeat (first | apply And.intro | assumption)

-- Your turn: `apply Eq.trans`, then `assumption` twice.
example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by
  apply Eq.trans
  assumption
  assumption

/-! ## Step 6 — `cases`: take a hypothesis apart

* `cases h` is `Or.elim` / `match` as a tactic.
* On `h : A ∨ B` it makes two goals, `inl` and `inr`, one per side.
* On `h : A ∧ B` or `h : ∃ x, …` it gives you the pieces.
* `left` and `right` are short for `apply Or.inl` and `apply Or.inr`.
-/

example : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp => apply Or.inr; exact hp
  | inr hq => apply Or.inl; exact hq

example : p ∧ q → q ∧ p := by
  intro h
  cases h with
  | intro hp hq => exact ⟨hq, hp⟩

-- `cases h <;> assumption`: run `assumption` on both goals cases makes.
example : p ∨ p → p := by
  intro h
  cases h <;> assumption

-- Your turn (the book's first big example, which you did in term mode):
example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  sorry

/-! ## Step 7 — `constructor`, `exists`, `contradiction`, `exfalso`

* `constructor` splits a goal `A ∧ B` or `A ↔ B` into its parts.
* `exists w` gives the witness for a goal `∃ x, …`, and tries to finish.
* `contradiction` closes any goal when you have `h : A` and `hn : ¬A`
  (or `h : False`).
* `exfalso` swaps the goal for `False`: "I'll prove it's impossible".
-/

example (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq

example : ∃ x : Nat, x + 2 = 5 := by
  exists 3

example (hp : p) (hnp : ¬p) : q := by
  contradiction

-- Your turn (from Ch03): two intros, then derive False.
example : (p → q) → ¬q → ¬p := by
  sorry

/-! ## Step 8 — `have` and `show`

* `have h : A := e` adds a new hypothesis in the middle of a proof.
* `have h : A := by …` proves it with its own little tactic block.
* `show A` restates the goal. It documents the proof and checks you're
  where you think you are.
-/

example (h : p ∧ q) : q ∧ p := by
  have hp : p := h.left
  have hq : q := h.right
  show q ∧ p
  exact ⟨hq, hp⟩

-- Your turn: `intro`, then a `have` for the middle step `q`.
example (hpq : p → q) (hqr : q → r) : p → r := by
  sorry

/-! ## Step 9 — Combinators: `<;>`, `first`, `try`, `all_goals`

* `t <;> s` runs `s` on every goal that `t` produced.
* `first | t | s` tries `t`, and if it fails, tries `s`.
* `try t` runs `t` and never fails.
* `all_goals t` runs `t` on every open goal.
-/

example (hp : p) (hq : q) : p ∧ q := by
  constructor <;> assumption

example (hq : q) : p ∨ q := by
  first | (left; assumption) | (right; assumption)

example (hp : p) (hq : q) : p ∧ q := by
  constructor
  all_goals assumption

-- Your turn (book exercise): one line. Hint: you need to split `∧`s and
-- pick `∨` sides, over and over. Recall `repeat (first | … | …)` from
-- Step 5, and that `(apply Or.inl; assumption)` fails if `p` isn't there.
example (hp : p) : (p ∨ q ∨ r) ∧ (q ∨ p ∨ r) ∧ (q ∨ r ∨ p) := by
  sorry

/-! ## Step 10 — `rw`: rewrite with an equation

* `rw [h]` with `h : a = b` replaces every `a` in the goal with `b`.
* `rw [← h]` goes the other way, `b` to `a`.
* `rw [h] at h₂` rewrites a hypothesis instead of the goal.
* After rewriting, `rw` tries `rfl`, so it often closes the goal by itself.
* Lemmas work too: `rw [Nat.add_comm b]` fixes which `+` gets swapped.
-/

example (f : Nat → Nat) (k : Nat) (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  rw [h₂, h₁]

example (a b c : Nat) : a + b + c = a + (c + b) := by
  rw [Nat.add_assoc, Nat.add_comm b]

example (f : Nat → Nat) (a : Nat) (h : a + 0 = 0) : f a = f 0 := by
  rw [Nat.add_zero] at h
  rw [h]

-- Your turn: one `rw` with two equations. Is one of them backwards?
example (a b c : Nat) (h₁ : a = b) (h₂ : c = b) : a = c := by
  sorry

/-! ## Step 11 — `simp`: the simplifier

* `simp` rewrites with a large library of simplification lemmas
  (`x + 0 = x`, `xs ++ [] = xs`, …) until nothing more applies.
* `simp at h` simplifies a hypothesis. `simp [h₁, h₂]` also uses your own
  equations. `simp [*]` uses every hypothesis.
* `simp` is powerful but opaque. `rw` is precise. Use `simp` to clean up
  arithmetic noise, and `rw` when you want control.
-/

example (xs : List Nat) : (xs ++ []).length = xs.length := by
  simp

example (x y z : Nat) (p : Nat → Prop) (h : p (x * y))
    : p ((x + 0) * (0 + y * 1 + z * 0)) := by
  simp
  assumption

example (x : Nat) (h : x + 0 = 3) : x = 3 := by
  simp at h
  exact h

-- Your turn: one `simp` call, using the two hypotheses.
example (f : Nat → Nat) (k : Nat) (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  sorry

/-! ## Step 12 — `split`: case analysis on `match` and `if`

* When the goal contains a `match` or `if-then-else`, `split` makes one goal
  per branch, each with the hypothesis that says which branch you're in.
-/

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

-- Your turn: `split`, then close each branch.
example (n : Nat) : (if n = 0 then 1 else n) > 0 := by
  sorry

/-! ## Step 13 — Automation: `decide` and `omega`

Not in this chapter of the book, but worth knowing now:
* `decide` computes the answer for a statement with finitely many cases.
* `omega` proves linear arithmetic over `Nat` and `Int` (`+`, `-`, `<`,
  constants times variables).
-/

example : 10 * 10 = 100 := by decide

example (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

/-! ## Step 14 — Extending tactics

* You can define your own tactic names. `syntax` declares the name;
  each `macro_rules` adds a way it can expand. Lean tries them, the
  most recently added first.
-/

syntax "triv" : tactic
macro_rules
  | `(tactic| triv) => `(tactic| assumption)
macro_rules
  | `(tactic| triv) => `(tactic| rfl)

example (x : Nat) : x = x := by triv
example (hp : p) : p := by triv

/-! ## Book exercises

1. Go back to Ch03 and Ch04 and redo as many exercises as you can with
   tactics. Start with the ones you found hardest in term mode.
2. The one-liner in Step 9.
-/

end Ch05
