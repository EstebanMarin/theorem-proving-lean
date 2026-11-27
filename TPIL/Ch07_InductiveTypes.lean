/-!
# Chapter 7 — Inductive Types
https://lean-lang.org/theorem_proving_in_lean4/inductive_types.html

Topics: enumerated types, constructors with arguments, inductively defined
propositions, recursive types, tactics for inductive types,
inductive families, mutual and nested inductive types.
-/

namespace Ch07

/-! ## Enumerated types -/
inductive Weekday where
  | sunday | monday | tuesday | wednesday | thursday | friday | saturday
  deriving Repr, DecidableEq

open Weekday in
def Weekday.next : Weekday → Weekday
  | sunday => monday | monday => tuesday | tuesday => wednesday
  | wednesday => thursday | thursday => friday | friday => saturday
  | saturday => sunday

#eval Weekday.sunday.next   -- Weekday.monday

theorem next_seven (d : Weekday) :
    d.next.next.next.next.next.next.next = d := by
  cases d <;> rfl

/-! ## Constructors with arguments -/
inductive MyProd (α β : Type) where
  | mk : α → β → MyProd α β

def MyProd.fst {α β : Type} : MyProd α β → α
  | .mk a _ => a

/-! ## Inductively defined propositions -/
inductive MyOr (a b : Prop) : Prop where
  | inl : a → MyOr a b
  | inr : b → MyOr a b

/-! ## Recursive types: natural numbers from scratch -/
inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr

namespace MyNat
def add : MyNat → MyNat → MyNat
  | m, zero   => m
  | m, succ n => succ (add m n)

instance : Add MyNat := ⟨add⟩

theorem add_zero (m : MyNat) : m + zero = m := rfl

theorem zero_add (n : MyNat) : zero + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => show succ (zero + n) = succ n; rw [ih]
end MyNat

/-! ## Binary trees -/
inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

def Tree.size {α : Type} : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

/-! ## Inductive families: length-indexed vectors -/
inductive Vect (α : Type) : Nat → Type where
  | nil  : Vect α 0
  | cons : α → Vect α n → Vect α (n + 1)

def Vect.head {α : Type} : Vect α (n + 1) → α
  | .cons a _ => a      -- no `nil` case needed!

/-! ## Inductive predicates -/
inductive IsEven : Nat → Prop where
  | zero : IsEven 0
  | step : IsEven n → IsEven (n + 2)

example : IsEven 4 := .step (.step .zero)

theorem not_even_one : ¬IsEven 1 := by intro h; cases h

/-! ## Mutual inductive types -/
mutual
  inductive Even : Nat → Prop where
    | zero : Even 0
    | succ : Odd n → Even (n + 1)
  inductive Odd : Nat → Prop where
    | succ : Even n → Odd (n + 1)
end

example : Odd 1 := .succ .zero

end Ch07
