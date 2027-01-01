import Packet

/-!
The two outside spines pay for all transfers across a root split.
Canonical packing depends only on the leaf word and its weights.
-/
namespace Paren.Weighted
open Tree Length
variable {α : Type}

def ls : Tree α → Nat
  | .tip _ => 0
  | .fork l _ => ls l + 1

def rs : Tree α → Nat
  | .tip _ => 0
  | .fork _ r => rs r + 1

/-- Pop the leftmost leaf. Suppressing its parent shortens either
surviving outside spine by at most one edge. -/
theorem popFirst {t : Tree α} {x : α} {xs : List α} {w : α → Nat}
    (eq : word t = x :: xs) (big : xs ≠ []) :
    ∃ r, word r = xs ∧ cost w r ≤ cost w t ∧ ls t ≤ ls r + 1 ∧
      rs r ≤ rs t ∧ rs t ≤ rs r + 1 ∧
      Length.Walk w (cost w t + 1) (ls t - 1) t (.tip x ◇ r) := by
  induction t generalizing x xs with
  | tip y => simp [word] at eq; exact False.elim (big eq.2)
  | fork l r il _ =>
    rw [word] at eq
    cases l with
    | tip z =>
      simp only [word,List.singleton_append,List.cons.injEq] at eq
      rcases eq with ⟨rfl,rfl⟩
      exact ⟨r,rfl,by rw [cost]; omega,by rw [ls,ls]; omega,
        by rw [rs]; omega,by rw [rs]; omega,.refl (Nat.le_succ _)⟩
    | fork a b =>
      have small : 1 < (word (a ◇ b)).length := by
        have := List.length_pos_iff.mpr (nonempty a)
        have := List.length_pos_iff.mpr (nonempty b)
        rw [word,List.length_append]; omega
      cases el : word (a ◇ b) with
      | nil => exact False.elim (nonempty _ el)
      | cons y ys =>
        rw [el,List.cons_append] at eq
        cases eq
        have ne : ys ≠ [] := by intro z; rw [el,z] at small; exact (Nat.lt_irrefl 1) small
        obtain ⟨s,es,hs,sl,_,_,p⟩ := il el ne
        refine ⟨s ◇ r, by rw [word,es], ?_, ?_, ?_, ?_, ?_⟩
        · rw [cost,cost]; omega
        · change ls (a ◇ b)+1 ≤ (ls s+1)+1; omega
        · exact Nat.le_refl _
        · rw [rs,rs]; omega
        · have d := p.erase.stop
          rw [cost] at d
          let H := max (cost w (a ◇ b)) (cost w r)
          have hl : cost w (a ◇ b) ≤ H := Nat.le_max_left _ _
          have hr : cost w r ≤ H := Nat.le_max_right _ _
          have pre := (p.up (k:=H+1) (by omega)).liftL (c:=r) (by omega)
          have rot := Length.rot (a:=tip x) (b:=s) (w:=w) (h:=H)
            (by omega) (by omega) hr
          rw [cost,ls]
          apply (pre.thenP rot).pad
          rw [ls]
          omega

/-- A clean list pairs consecutive zeros, starting afresh after
every positive leaf. Two clean lists decoding the same word coincide. -/
theorem unique {w : α → Nat} {a b : List (Chunk α)}
    (ha : clean w a) (hb : clean w b) (eq : flat a = flat b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons t ts => cases t <;> simp [flat] at eq
  | cons t ts ih =>
    cases b with
    | nil => cases t <;> simp [flat] at eq
    | cons v vs =>
      cases t <;> cases v <;>
        simp only [clean,flat,List.cons.injEq] at ha hb eq
      · rcases eq with ⟨rfl,e⟩
        rw [ih ha.2 hb.2 e]
      · rcases eq with ⟨rfl,e⟩
        exact False.elim (ha.1 hb.1 _ _ e hb.2.1)
      · rcases eq with ⟨rfl,e⟩
        exact False.elim (hb.1 ha.1 _ _ e.symm ha.2.1)
      · rcases eq with ⟨rfl,rfl,e⟩
        rw [ih ha.2.2 hb.2.2 e]

end Paren.Weighted

namespace Paren
#print axioms Weighted.popFirst
#print axioms Weighted.unique
end Paren
