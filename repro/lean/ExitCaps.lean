import Bridge

/-!
Individual depth caps with bounded spread. Give leaves distinct labels for
independent caps. Labels may repeat if their caps are required to agree.
-/
namespace Paren.Weighted
open Protected.CellBound
variable {α : Type} {a b : Tree α} {w u : α → Nat} {xs : List α} {h D : Nat}

/-- Each weight is bounded by the spread of the exit caps. -/
theorem total_bounded (bound : ∀ x ∈ xs, w x ≤ D) :
    total w xs ≤ xs.length * D := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := bound x (by simp)
    have tail := ih (fun y m => bound y (List.mem_cons_of_mem _ m))
    rw [List.length_cons, Nat.succ_mul]
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

/-- Deducting the maximum pays for at least the first weight. -/
theorem fuel_bounded (bound : ∀ x ∈ xs, w x ≤ D) :
    fuel w xs ≤ (xs.length - 1) * (D+1) := by
  cases xs with
  | nil => simp [fuel, total]
  | cons x xs =>
    have tail := total_bounded (xs:=xs) (w:=w) (D:=D)
      (fun y m => bound y (List.mem_cons_of_mem _ m))
    rw [List.length_cons, Nat.succ_sub_one, Nat.mul_succ]
    simp only [fuel, total, List.map_cons, List.foldr_cons, List.sum_cons,
      List.length_cons, Nat.succ_sub_one] at *
    omega

/-- Exit caps in an interval of width D need at most 6(r-1)(D+1)
rotations when each cap can increase by one throughout the walk. -/
theorem exit_caps (sa : Fits u 0 a) (sb : Fits u 0 b) (eq : word a = word b)
    (range : ∀ x ∈ word a, u x ≤ h ∧ h ≤ u x + D) :
    Safe (fun x => u x + 1) (6 * ((word a).length - 1) * (D+1)) a b := by
  have ha : ∀ x ∈ word a, u x ≤ h := fun x m => (range x m).1
  have hb : ∀ x ∈ word b, u x ≤ h := by rw [←eq]; exact ha
  have ca : cost (fun x => h-u x) a ≤ h := (by_cost ha 0 0).mpr sa
  have cb : cost (fun x => h-u x) b ≤ h := (by_cost hb 0 0).mpr sb
  apply guard _ ha
  apply (bridge ca cb eq).pad
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply fuel_bounded
  intro x m
  have := (range x m).2
  omega

end Paren.Weighted
namespace Paren
#print axioms Weighted.total_bounded
#print axioms Weighted.fuel_bounded
#print axioms Weighted.exit_caps
end Paren
