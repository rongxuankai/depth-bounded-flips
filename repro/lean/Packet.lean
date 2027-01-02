import CellBound

namespace Paren.Weighted
open Tree Length
variable {α : Type}

inductive Chunk (α : Type) where
 | single (x : α)
 | pair (x y : α)
 deriving Repr

def wt (w : α → Nat) : Chunk α → Nat
 | .single x => w x - 1
 | .pair x y => max (w x) (w y)

/-- Count one unit for every pair and every positive singleton. -/
def price (w : α → Nat) : Chunk α → Nat
 | .single x => if w x = 0 then 0 else 1
 | .pair _ _ => 1

def flat : List (Chunk α) → List α
 | [] => []
 | .single x :: xs => x :: flat xs
 | .pair x y :: xs => x :: y :: flat xs

def clean (w : α → Nat) : List (Chunk α) → Prop
 | [] => True
 | .single x :: xs => (w x = 0 → ∀ y ys, flat xs = y :: ys → w y ≠ 0) ∧ clean w xs
 | .pair x y :: xs => w x = 0 ∧ w y = 0 ∧ clean w xs

def unpack : Tree (Chunk α) → Tree α
 | .tip (.single x) => .tip x
 | .tip (.pair x y) => .tip x ◇ .tip y
 | .fork l r => unpack l ◇ unpack r

end Paren.Weighted
