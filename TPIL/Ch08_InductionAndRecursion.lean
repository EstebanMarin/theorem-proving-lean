/-!
# Chapter 8 — Induction and Recursion
https://lean-lang.org/theorem_proving_in_lean4/induction_and_recursion.html

Topics: pattern matching, wildcards & overlapping patterns, structural
recursion & induction, well-founded recursion, functional induction,
mutual recursion, dependent pattern matching, match expressions.
-/

namespace Ch08

/-! ## Pattern matching -/
def isZero : Nat → Bool
  | 0     => true
  | _ + 1 => false

def swap {α β : Type} : α × β → β × α
  | (a, b) => (b, a)

/-! ## Structural recursion -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

#eval fib 10    -- 55

def append {α : Type} : List α → List α → List α
  | [],      bs => bs
  | a :: as, bs => a :: append as bs

theorem append_nil {α : Type} (as : List α) : append as [] = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [append, ih]

/-! ## Structural induction via recursive theorems -/
theorem zero_add : ∀ n : Nat, 0 + n = n
  | 0     => rfl
  | n + 1 => congrArg (· + 1) (zero_add n)

/-! ## Well-founded recursion -/
def div (x y : Nat) : Nat :=
  if h : 0 < y ∧ y ≤ x then
    div (x - y) y + 1
  else
    0
termination_by x
decreasing_by omega

#eval div 17 5   -- 3

-- Ackermann: termination by lexicographic order is found automatically
def ack : Nat → Nat → Nat
  | 0,     y     => y + 1
  | x + 1, 0     => ack x 1
  | x + 1, y + 1 => ack x (ack (x + 1) y)

#eval ack 2 3   -- 9

/-! ## Mutual recursion -/
mutual
  def isEven : Nat → Bool
    | 0     => true
    | n + 1 => isOdd n
  def isOdd : Nat → Bool
    | 0     => false
    | n + 1 => isEven n
end

#eval isEven 10   -- true

/-! ## Dependent pattern matching -/
inductive Vect (α : Type) : Nat → Type where
  | nil  : Vect α 0
  | cons : α → Vect α n → Vect α (n + 1)

def Vect.zip {α β : Type} : Vect α n → Vect β n → Vect (α × β) n
  | .nil,       .nil       => .nil
  | .cons a as, .cons b bs => .cons (a, b) (zip as bs)

/-! ## Match expressions -/
def filterMap' {α β : Type} (f : α → Option β) : List α → List β
  | [] => []
  | a :: as =>
    match f a with
    | some b => b :: filterMap' f as
    | none   => filterMap' f as

#eval filterMap' (fun n => if n % 2 == 0 then some (n * 10) else none) [1, 2, 3, 4]

end Ch08
