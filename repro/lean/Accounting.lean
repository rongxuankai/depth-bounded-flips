import Packet

namespace Paren.Weighted
open Protected.CellBound
variable {α : Type}

/-- Subtract the heaviest attachment so its height need not be charged at
every ancestor in a nested dissection. -/
def fuel (w : α → Nat) (xs : List α) :=
  xs.length-1 + total w xs - (xs.map w).foldr max 0

theorem peak_le_mass (w : α → Nat) (xs : List α) :
    (xs.map w).foldr max 0 ≤ total w xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.foldr_cons] at *
    omega

theorem peak_step (w : α → Nat) (cs : List (Chunk α)) :
    ((flat cs).map w).foldr max 0 ≤ (cs.map (wt w)).foldr max 0 + 1 := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    cases c <;> simp only [flat, wt, List.map_cons, List.foldr_cons] <;> omega

/-- Compression saves one unit of mass per positive singleton or pair. -/
theorem pair_mass {w : α → Nat} {cs : List (Chunk α)} (ok : clean w cs) :
    cs.length + total (wt w) cs + total (price w) cs =
      (flat cs).length + total w (flat cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | single x =>
      specialize ih ok.2
      simp only [flat, List.length_cons, total, List.map_cons, List.sum_cons, wt, price] at *
      split <;> omega
    | pair x y =>
      specialize ih ok.2.2
      have := ok.1
      have := ok.2.1
      simp only [flat, List.length_cons, total, List.map_cons, List.sum_cons, wt, price] at *
      omega

/-- Only a one-unit loss is possible when deducting the maximum. -/
theorem drop {w : α → Nat} {cs : List (Chunk α)} (ok : clean w cs)
    (ne : cs ≠ []) :
    total (price w) cs + fuel (wt w) cs ≤ fuel w (flat cs) + 1 := by
  have a := peak_le_mass w (flat cs)
  have b := peak_le_mass (wt w) cs
  have c := peak_step w cs
  have d := pair_mass ok
  have k := List.length_pos_iff.mpr ne
  unfold fuel
  omega

end Paren.Weighted

namespace Paren
#print axioms Weighted.peak_le_mass
#print axioms Weighted.peak_step
#print axioms Weighted.pair_mass
#print axioms Weighted.drop
end Paren
