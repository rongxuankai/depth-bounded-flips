import Protected

/-! The two six-leaf cores have no common proper interval of length
at least two. Each added leaf contributes exactly one common diagonal. -/
namespace Paren.Obstruction
open Forced

def S : B := ((o ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ o))
def T : B := (((o ◇ o) ◇ (o ◇ o)) ◇ (o ◇ o))
def wrap : Nat → B → B
  | 0, t => t
  | k+1, t => o ◇ wrap k t

theorem common_core (i j : Nat) (h : i + 2 ≤ j) (hj : j ≤ 6) :
    (has i j S = true ∧ has i j T = true) ↔ (j = 6 ∧ i = 0) := by
  have check : ∀ x y : Fin 7, x.val + 2 ≤ y.val →
      ((has x.val y.val S = true ∧ has x.val y.val T = true) ↔
        (y.val = 6 ∧ x.val = 0)) := by decide +kernel
  exact check ⟨i,by omega⟩ ⟨j,by omega⟩ h

theorem core_width (k : Nat) (a : B) (e : sz a = 6) : sz (wrap k a) = 6+k := by
  induction k with
  | zero => exact e
  | succ k ih => rw [wrap,sz_node,sz_o,ih]; omega

theorem common_full (k i j : Nat) (h : i + 2 ≤ j) (hj : j ≤ 6+k) :
    (has i j (wrap k S) = true ∧ has i j (wrap k T) = true) ↔
      (j = 6+k ∧ i ≤ k) := by
  induction k generalizing i j with
  | zero =>
    rw [wrap,wrap,common_core i j h hj]
    omega
  | succ k ih =>
    rw [wrap,wrap]
    by_cases zero : i = 0
    · subst i
      have ws := core_width k S rfl
      have wt := core_width k T rfl
      simp [has,sz_o,ws,wt,show ¬j ≤ 1 by omega]
      omega
    · have hi : sz o ≤ i := by rw [sz_o]; omega
      rw [has_right hi (by omega),has_right hi (by omega),sz_o,
        ih (i-1) (j-1) (by omega) (by omega)]
      omega

theorem common_iff (k i j : Nat) (h : i + 2 ≤ j) (hj : j ≤ 6+k)
    (proper : i ≠ 0 ∨ j ≠ 6+k) :
    (has i j (wrap k S) = true ∧ has i j (wrap k T) = true) ↔
      (j = 6+k ∧ 1 ≤ i ∧ i ≤ k) := by
  rw [common_full k i j h hj]
  omega

end Paren.Obstruction

namespace Paren
#print axioms Obstruction.common_core
#print axioms Obstruction.core_width
#print axioms Obstruction.common_full
#print axioms Obstruction.common_iff
end Paren
