import CellBound

/-!
If each cell has at most k+3 vertices, the sum of squared local budgets
is at most k times the number of free diagonals.
-/
namespace Paren.Protected.CellBound

variable {α : Type} {a b : B} {P : B → Prop} {k c d q : Nat}

/-- A hierarchy with the additional condition that every cell has
at most k free diagonals. -/
inductive Small (k : Nat) : (B → Prop) → Nat → Nat → Nat → Prop where
  | edge : Small k (fun a => a = o) 0 0 0
  | region {α : Type} (G : α → B → Prop) (s : Tree α)
      (cells free charge : α → Nat) (wide : 1 < (word s).length)
      (distinct : (word s).Nodup)
      (limit : (word s).length - 2 ≤ k)
      (children : ∀ x, Small k (G x) (cells x) (free x) (charge x)) :
      Small k (Cell G (word s)) (total cells (word s) + 1)
        (total free (word s) + ((word s).length-2))
        (total charge (word s) + ((word s).length-2)^2)

theorem Small.forget (M : Small k P c d q) : Hierarchy P c d q := by
  induction M with
  | edge => exact .edge
  | region G s cells free charge wide distinct _ _ ih =>
    exact .region G s cells free charge wide distinct ih

theorem total_linear {u v : α → Nat} (e : ∀ x, u x ≤ k * v x) (xs : List α) :
    total u xs ≤ k * total v xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have low := Nat.add_le_add (e x) ih
    rw [←Nat.mul_add] at low
    exact low

theorem Small.linear (M : Small k P c d q) : q ≤ k * d := by
  induction M with
  | edge => exact Nat.zero_le _
  | region G s cells free charge wide distinct limit children ih =>
    rw [Nat.mul_add,Nat.pow_two]
    exact Nat.add_le_add (total_linear ih (word s)) (Nat.mul_le_mul_right _ limit)

theorem small_cells (M : Small k P c d q) (u : P a) (v : P b) :
    Link (max (ht a) (ht b)+1) P (k * (sz a - 2 - (c-1))) a b := by
  have path := (by_cells M.forget u v).1
  apply path.pad
  by_cases zero : c = 0
  · cases M with
    | edge => exact Nat.zero_le _
    | region => omega
  · have eq := M.forget.size a u
    have width : sz a - 2 - (c-1) = d := by omega
    rw [width]
    exact M.linear

theorem triangles_and_quadrilaterals (M : Small 1 P c d q) (u : P a) (v : P b) :
    Link (max (ht a) (ht b)+1) P (sz a - 2 - (c-1)) a b := by
  simpa only [Nat.one_mul] using small_cells M u v

end Paren.Protected.CellBound

namespace Paren
#print axioms Protected.CellBound.Small.forget
#print axioms Protected.CellBound.total_linear
#print axioms Protected.CellBound.Small.linear
#print axioms Protected.CellBound.small_cells
#print axioms Protected.CellBound.triangles_and_quadrilaterals
end Paren
