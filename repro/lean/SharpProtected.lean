import ProtectedPolygon

/-!
One prescribed diagonal suffices for a linear lower bound.
Two opposite combs live inside the same proper subpolygon. Removing
the last side projects every ambient walk to a walk of no greater length.
-/
namespace Paren.Polygon
open Tight Tight.Padding Tight.Sharp Protected Forced
variable {a b : B} {h k m : Nat}

def lockOne (k i j : Nat) : Prop := i = 0 ∧ j = k+2

theorem lock_valid (k : Nat) : ∀ i j, lockOne k i j → i < j ∧ j ≤ k+3 := by
  rintro i j ⟨rfl,rfl⟩
  omega

theorem wrap_mark (e : sz a = k+2) : Marked (k+3) (lockOne k) (a ◇ o) := by
  refine ⟨by rw [sz_node,e,sz_o],?_⟩
  rintro i j ⟨rfl,rfl⟩
  rw [has_left (by omega),←e]
  exact CellBound.Realize.whole a

theorem wrap (e : sz a = k+2) (w : W h m a b) :
    Link (h+1) (Marked (k+3) (lockOne k)) m (a ◇ o) (b ◇ o) := by
  induction w with
  | refl d =>
    have g : ht _ ≤ h := d
    exact (Link.refl (by rw [ht_node,ht_o];omega) (wrap_mark e)).pad (Nat.zero_le _)
  | @cons s t u j d r path ih =>
    have ds : ht s ≤ h := d
    have dt : ht t ≤ h := path.erase.start
    have et := (step_sz r).symm.trans e
    have one : Link (h+1) (Marked (k+3) (lockOne k)) 1 (s ◇ o) (t ◇ o) :=
      .flip (by rw [ht_node,ht_o];omega) (wrap_mark e) (.underL o r)
        (by rw [ht_node,ht_o];omega) (wrap_mark et)
    exact (one.join (ih et)).pad (by omega)

/-- A (k+4)-gon with one fixed internal diagonal. Exactly k flips
suffice at endpoint depth and k are needed even with unlimited depth. -/
theorem protected_lower (k : Nat) :
    ∃ u v, Legal 0 (k+3) u ∧ Legal 0 (k+3) v ∧
      Keeps (k+3) (lockOne k) u ∧ Keeps (k+3) (lockOne k) v ∧
      depth u = k+2 ∧ depth v = k+2 ∧ FixedWalk (k+3) (k+2) (lockOne k) k u v ∧
      ∀ h i, FlipWalk 0 (k+3) h i u v → k ≤ i := by
  let a := rev (comb (k+1))
  let b := comb (k+1)
  obtain ⟨sa,sb,ha,hb,_,ex⟩ := comb_exact k
  have da : ht (a ◇ o) = k+2 := by rw [ht_node,ht_o,show ht a = k+1 from ha];omega
  have db : ht (b ◇ o) = k+2 := by rw [ht_node,ht_o,show ht b = k+1 from hb];omega
  obtain ⟨la,ma,_⟩ := encode_marked (lock_valid k) (wrap_mark sa) (Nat.le_of_eq da)
  obtain ⟨lb,mb,_⟩ := encode_marked (lock_valid k) (wrap_mark sb) (Nat.le_of_eq db)
  refine ⟨fill 0 (a ◇ o),fill 0 (b ◇ o),la,lb,ma,mb,?_,?_,?_,?_⟩
  · rw [←depth_ok,retrieve,da]
  · rw [←depth_ok,retrieve,db]
  · exact encode_fixed (lock_valid k) (wrap sa ((ex (k+1) k).mpr ⟨Nat.le_refl _,Nat.le_refl _⟩))
  · intro h i p
    have g := p.decode
    rw [retrieve,retrieve] at g
    exact ((ex h i).mp (project g)).2

end Paren.Polygon

namespace Paren
#print axioms Polygon.lock_valid
#print axioms Polygon.wrap_mark
#print axioms Polygon.wrap
#print axioms Polygon.protected_lower
end Paren
