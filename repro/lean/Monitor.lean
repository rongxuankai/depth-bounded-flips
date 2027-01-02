import Std

/- The monitored quantity is a signed difference, with 0-based exit index. -/
namespace Monitor

def hit (a b i : Nat) : Int := if a ≤ i ∧ i < b then 1 else 0

theorem delta {a b c d : Nat} (ab : a < b) (bc : b < c) (cd : c < d) (i : Nat) :
    hit b d i - hit a c i = hit c d i - hit a b i := by
  unfold hit
  split <;> split <;> split <;> split <;> omega

/-- Translating by the larger of the two endpoint budgets permits either
simultaneous global limit to be checked using one inequality per exit. -/
theorem joint {b B o x : Nat} (bB : b ≤ B) :
    x + max o (B-b) ≤ B + 1 ↔ x ≤ b+1 ∧ x+o ≤ B+1 := by omega

theorem combine (p q : Int) : max p q ≤ 0 ↔ p ≤ 0 ∧ q ≤ 0 := by omega

theorem lazy_add (p q v : Int) : max (p+v) (q+v) = max p q + v := by omega

#print axioms delta
#print axioms joint
#print axioms combine
#print axioms lazy_add
end Monitor
