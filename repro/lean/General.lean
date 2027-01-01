import Bridge
import Telescope

/-!
The linear protected-path theorem. Here n = sz a counts boundary sides
apart from the prescribed base, and H is the larger of the two heights.
The dissection may have arbitrary depth and arbitrary cell sizes.
-/
namespace Paren.Protected.CellBound
variable {P : B → Prop} {c d q : Nat} {a b : B}

theorem weighted_nine : WeightedBudget 9 := by
  intro α w s t h hs ht eq
  exact Weighted.bridge hs ht eq

theorem protected_linear (M : Hierarchy P c d q) (u : P a) (v : P b) :
    Link (max (ht a) (ht b) + 1) P
      (9 * (2 * (sz a - 1) - max (ht a) (ht b))) a b :=
  M.telescope weighted_nine u v

/-- Either the local or global construction can be shorter. -/
theorem protected_min (M : Hierarchy P c d q) (u : P a) (v : P b) :
    Link (max (ht a) (ht b) + 1) P
      (min q (9 * (2 * (sz a - 1) - max (ht a) (ht b)))) a b := by
  rcases Nat.le_total q (9 * (2 * (sz a - 1) - max (ht a) (ht b))) with h|h
  · rw [Nat.min_eq_left h];exact (by_cells M u v).1
  · rw [Nat.min_eq_right h];exact protected_linear M u v

/-- At most 18 moves per diagonal of the ambient triangulation.
For triangles the budget is zero. -/
theorem protected_uniform (M : Hierarchy P c d q) (u : P a) (v : P b) :
    Link (max (ht a) (ht b) + 1) P (18 * (sz a - 2)) a b := by
  by_cases e : sz a ≤ 2
  · apply (by_free_diagonals M u v).pad
    rw [show sz a - 2 = 0 by omega]
    simp
  have two : 2 ≤ ht a := by
    by_cases f : ht a ≤ 1
    · have r := bound f; simp at r;omega
    · omega
  exact (protected_linear M u v).pad (by omega)

end Paren.Protected.CellBound

namespace Paren
#print axioms Protected.CellBound.weighted_nine
#print axioms Protected.CellBound.protected_linear
#print axioms Protected.CellBound.protected_min
#print axioms Protected.CellBound.protected_uniform
end Paren
