import Accounting
import Pass

namespace Paren.Weighted

/-- A single extra level suffices for arbitrary nonnegative leaf weights.
Each global pass decreases the available depth by one. -/
theorem bridge {α : Type} {w : α → Nat} {s t : Tree α} {h : Nat}
    (hs : cost w s ≤ h) (ht : cost w t ≤ h) (e : word s = word t) :
    Length.Walk w (h+1) (6*fuel w (word s)) s t := by
  induction h generalizing α with
  | zero =>
    cases s with
    | fork l r => rw [cost] at hs; omega
    | tip x => exact (Length.bounded hs ht e).pad (by simp [word])
  | succ h ih =>
    by_cases big : 5 ≤ (word s).length
    · obtain ⟨p,i,cp,bp,left,feeL⟩ := shorten (w:=w) s big
      obtain ⟨q,j,cq,bq,right,feeR⟩ := shorten (w:=w) t (by rwa [←e])
      have ef : flat (word p) = word s :=
        (unpack_word p).symm.trans left.erase.same.symm
      have eg : flat (word q) = word t :=
        (unpack_word q).symm.trans right.erase.same.symm
      have same := unique cp cq (ef.trans (e.trans eg.symm))
      have mid := ih (w:=wt w) (s:=p) (t:=q) (by omega) (by omega) same
      have lower := left.up (k:=h+2) (by omega)
      have upper := right.sym.up (k:=h+2) (by omega)
      apply ((lower.thenP (lift mid)).thenP upper).pad
      have saved := drop cp (nonempty p)
      rw [ef] at saved
      rw [←same] at feeR
      omega
    · apply (Length.bounded hs ht e).pad
      have := peak_le_mass w (word s)
      unfold fuel
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)

end Paren.Weighted

namespace Paren
#print axioms Weighted.bridge
end Paren
