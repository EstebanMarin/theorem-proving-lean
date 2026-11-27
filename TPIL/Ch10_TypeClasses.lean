/-!
# Chapter 10 — Type Classes
https://lean-lang.org/theorem_proving_in_lean4/type_classes.html

Topics: classes & instances, chaining instances, ToString, numerals,
output parameters, default instances, local instances, scoped instances,
decidable propositions, coercions using type classes.
-/

namespace Ch10

/-! ## Declaring a class and instances -/
class MyAdd (α : Type) where
  add : α → α → α

instance : MyAdd Nat := ⟨Nat.add⟩

def double {α : Type} [MyAdd α] (x : α) : α := MyAdd.add x x
#eval double (10 : Nat)   -- 20

/-! ## Inhabited and chaining instances -/
class Default (α : Type) where
  default : α

instance : Default Nat := ⟨0⟩
instance {α β : Type} [Default α] [Default β] : Default (α × β) :=
  ⟨(Default.default, Default.default)⟩

#eval (Default.default : Nat × Nat)    -- (0, 0)

/-! ## ToString -/
structure Person where
  name : String
  age  : Nat

instance : ToString Person where
  toString p := s!"{p.name} ({p.age})"

#eval toString ({ name := "Ada", age := 36 } : Person)

/-! ## Numerals via OfNat -/
structure Rational where
  num : Int
  den : Nat

instance : OfNat Rational n := ⟨⟨n, 1⟩⟩
#check (2 : Rational)

/-! ## Output parameters -/
class HMul' (α β : Type) (γ : outParam Type) where
  hmul : α → β → γ

instance : HMul' Nat (List Nat) (List Nat) where
  hmul n xs := xs.map (n * ·)

#eval HMul'.hmul 3 [1, 2, 3]   -- [3, 6, 9]

/-! ## Local / scoped instances -/
namespace Reverse
  scoped instance : LE Nat := ⟨fun a b => b ≤ a⟩  -- only active when opened
end Reverse

/-! ## Decidable propositions -/
def isSmall (n : Nat) : Prop := n < 10
instance (n : Nat) : Decidable (isSmall n) := inferInstanceAs (Decidable (n < 10))

#eval if isSmall 3 then "small" else "big"
example : isSmall 5 := by decide

/-! ## Coercions via type classes -/
structure Pos where
  val : Nat
  deriving Repr

instance : Coe Pos Nat := ⟨Pos.val⟩
def addToNat (p : Pos) (n : Nat) : Nat := p + n   -- `p` coerced
#eval addToNat ⟨4⟩ 1    -- 5

end Ch10
