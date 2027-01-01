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

/-- A positive singleton pays for the possible unpaired zero immediately
before it. Only the very last zero may remain uncharged. -/
theorem pair_mass {w : α → Nat} {cs : List (Chunk α)} (ok : clean w cs) :
    2*(cs.length + total (wt w) cs) ≤ (flat cs).length + 2*total w (flat cs) + 1 ∧
    ((∀ y ys, flat cs = y :: ys → w y ≠ 0) →
      2*(cs.length + total (wt w) cs) ≤ (flat cs).length + 2*total w (flat cs)) := by
  induction cs with
  | nil => exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | cons c cs ih =>
    cases c with
    | single x =>
      rw [clean] at ok
      obtain ⟨a,b⟩ := ih ok.2
      have b := fun e => b (ok.1 e)
      simp only [flat, List.length_cons, total, List.map_cons, List.sum_cons, wt] at *
      constructor
      · by_cases e : w x = 0
        · specialize b e
          omega
        · omega
      · intro h
        have := h x (flat cs) rfl
        omega
    | pair x y =>
      rw [clean] at ok
      have a := (ih ok.2.2).1
      simp only [flat, List.length_cons, total, List.map_cons, List.sum_cons, wt] at *
      constructor
      · omega
      · intro h
        exact False.elim (h x (y :: flat cs) rfl ok.1)

/-- Both endpoint passes are paid for by the decrease in fuel. -/
theorem drop {w : α → Nat} {cs : List (Chunk α)} (ok : clean w cs)
    (big : 11 ≤ (flat cs).length) :
    4*((flat cs).length-2) + 9*fuel (wt w) cs ≤ 9*fuel w (flat cs) := by
  have a := peak_le_mass w (flat cs)
  have b := peak_le_mass (wt w) cs
  have c := peak_step w cs
  have d := (pair_mass ok).1
  have k : 1 ≤ cs.length := by
    cases cs with
    | nil => simp [flat] at big
    | cons => simp
  unfold fuel
  omega

end Paren.Weighted

namespace Paren
#print axioms Weighted.peak_le_mass
#print axioms Weighted.peak_step
#print axioms Weighted.pair_mass
#print axioms Weighted.drop
end Paren
