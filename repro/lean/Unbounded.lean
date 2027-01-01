import Common

/-! There is no fixed arity of joint preservation tests.
The full set of common proper intervals can be minimally infeasible.
Positions are measured from the left, with the first leaf at [0,1].
In Keep k r the unique interval permitted to disappear starts at r.
Setting r=0 locks all k proper common intervals. -/
namespace Paren.Obstruction
open Forced Protected Tight Tight.Stable Tight.Replay
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {k r m h i : Nat} {a b : B}

def Keep (k r : Nat) (t : B) : Prop :=
  sz t = 6+k ∧ ∀ i, 1 ≤ i → i ≤ k → i ≠ r → has i (6+k) t = true

theorem height (k : Nat) (u : ht a = 3) : ht (wrap k a) = 3+k := by
  induction k with
  | zero => exact u
  | succ k ih => rw [wrap,ht_node,ht_o,ih]; omega

theorem fullspan (a : B) : has 0 (sz a) a = true := by
  cases a with
  | tip x => cases x; rfl
  | fork l r => simp [has]

theorem prepend (p : Keep k r a) : Keep (k+1) (r+1) (o ◇ a) := by
  refine ⟨by rw [sz_node,sz_o,p.1];omega,?_⟩
  intro j l u ne
  rw [has_right (by rw [sz_o];omega) (by omega),sz_o,
      show 6+(k+1)-1 = 6+k by omega]
  by_cases e : j=1
  · rw [e,Nat.sub_self,← p.1];exact fullspan a
  · exact p.2 _ (by omega) (by omega) (by omega)

theorem extend (p : Keep k 0 a) : Keep (k+1) 0 (o ◇ a) := by
  refine ⟨by rw [sz_node,sz_o,p.1];omega,?_⟩
  intro j l u _
  rw [has_right (by rw [sz_o];omega) (by omega),sz_o,
      show 6+(k+1)-1 = 6+k by omega]
  by_cases e : j=1
  · rw [e,Nat.sub_self,← p.1];exact fullspan a
  · exact p.2 _ (by omega) (by omega) (by omega)

theorem strip (p : Keep (k+1) 0 a) : a = o ◇ east a ∧ Keep k 0 (east a) := by
  obtain ⟨d,q⟩ := p
  obtain ⟨l,u,rfl⟩ := forked a (by omega)
  have f := q 1 (by decide) (by omega) (by decide)
  rw [sz_node] at d
  have hl : sz l = 1 := by
    have := pos l
    have := pos u
    by_cases ne : sz l = 1
    · exact ne
    simp [has,show ¬6+(k+1) ≤ sz l by omega,show ¬sz l ≤ 1 by omega] at f
  rw [unit_size hl] at q ⊢
  refine ⟨rfl,by change sz u = _;omega,?_⟩
  intro j x y _
  have f' := q (j+1) (by omega) (by omega) (by omega)
  rw [has_right (by rw [sz_o];omega) (by omega),sz_o,
      show 6+(k+1)-1 = 6+k by omega,Nat.add_sub_cancel] at f'
  exact f'

theorem in_right (p : Step (o ◇ a) (o ◇ b)) : Step a b := by
  cases p with
  | underR _ e => exact e
  | underL _ e => cases e

theorem project (p : Link (h+1) (Keep (k+1) 0) m a b) :
    Link h (Keep k 0) m (east a) (east b) := by
  induction p with
  | refl d g => exact .refl (children d).2 (strip g).2
  | flip d g v e j =>
    have x := (strip g).1
    have y := (strip j).1
    rw [x,y] at v
    exact .flip (children d).2 (strip g).2 (in_right v) (children e).2 (strip j).2
  | join _ _ x y => exact x.join y
  | pad _ l x => exact x.pad l

theorem blocked (k m : Nat) : ¬ Link (3+k) (Keep k 0) m (wrap k S) (wrap k T) := by
  induction k with
  | zero =>
    intro p
    have e : Algo.linked 3 S T = true := (Algo.linked_iff ..).mpr p.erase.erase
    have f : Algo.linked 3 S T = false := by decide +kernel
    rw [f] at e
    contradiction
  | succ k ih =>
    intro p
    exact ih (project (h:=3+k) p)

theorem convert (p : W h m a b) (d : sz a = 6+k)
    (g : ∀ j, 1 ≤ j → j ≤ k → j = r) : Link h (Keep k r) m a b := by
  induction p with
  | refl x => exact (Link.refl x ⟨d,fun j l u ne => (ne (g j l u)).elim⟩).pad (Nat.zero_le _)
  | cons x e w ih =>
    have d' := (step_sz e).symm.trans d
    have f : Link h (Keep k r) 1 _ _ :=
      Link.flip x ⟨d,fun j l u ne => (ne (g j l u)).elim⟩ e w.erase.start
        ⟨d',fun j l u ne => (ne (g j l u)).elim⟩
    exact (f.join (ih d')).pad (by omega)

theorem free_core (k : Nat) : Link (4+k) (Keep k 0) 4 (wrap k S) (wrap k T) := by
  induction k with
  | zero =>
    have p : W 4 4 S T := (accept (a:=S) (b:=T) (h:=4) (xs:=[2,3,1,2]) (by decide)).1
    exact convert (k:=0) p rfl (by intros;omega)
  | succ k ih =>
    exact ih.map (fun x => o ◇ x) (by intro x l; rw [ht_node,ht_o];omega)
      (fun e => .underR _ e) (fun _ w => extend w)

theorem seven : Link 4 (Keep 1 1) 8 (wrap 1 S) (wrap 1 T) := by
  have p : W 4 8 (wrap 1 S) (wrap 1 T) :=
    (accept (a:=wrap 1 S) (b:=wrap 1 T) (h:=4) (xs:=[0,3,2,0,4,3,0,2]) (by decide)).1
  exact convert (k:=1) p rfl (by intros;omega)

theorem doubled (p : Keep k 0 a) : Keep (k+2) 1 ((o ◇ o) ◇ a) := by
  refine ⟨by rw [sz_node,sz_node,sz_o,p.1];omega,?_⟩
  intro j l u ne
  rw [has_right (by simp only [sz_node,sz_o];omega) (by omega),sz_node,sz_o,
      show 6+(k+2)-(1+1) = 6+k by omega]
  by_cases e : j=2
  · rw [e,show 2-(1+1) = 0 by decide,← p.1];exact fullspan a
  · exact p.2 _ (by omega) (by omega) (by omega)

theorem ok (k : Nat) (s : sz a = 6) : Keep k 0 (wrap k a) := by
  induction k with
  | zero => exact ⟨s,by intros;omega⟩
  | succ k ih => exact extend ih

theorem outside (k : Nat) (s : sz a = 6) (d : ht a = 3) :
    Link (3+(k+2)) (Keep (k+2) 1) 1 (wrap (k+2) a) ((o ◇ o) ◇ wrap k a) := by
  have u := ok k s
  refine Link.flip (Nat.le_of_eq (height _ d)) (prepend (extend u)) (.left ..) ?_ (doubled u)
  rw [ht_node,ht_node,ht_o,height _ d];omega

theorem release_outer (k : Nat) :
    Link (3+(k+2)) (Keep (k+2) 1) 6 (wrap (k+2) S) (wrap (k+2) T) := by
  have w : Link (3+(k+2)) (Keep (k+2) 1) 4 ((o ◇ o) ◇ wrap k S) ((o ◇ o) ◇ wrap k T) :=
    (free_core k).map (fun t => (o ◇ o) ◇ t)
      (by intro t d; rw [ht_node,ht_node,ht_o];omega)
      (fun e => .underR _ e) (fun _ d => doubled d)
  exact ((outside k (a:=S) rfl rfl).join w).join (outside k (a:=T) rfl rfl).sym

/-- Releasing the innermost diagonal costs at most eight flips.
Every other release needs at most six. -/
theorem release (k r : Nat) (l : 1 ≤ r) (u : r ≤ k) :
    Link (3+k) (Keep k r) (if r=k then 8 else 6) (wrap k S) (wrap k T) := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    by_cases one : r=1
    · subst r
      cases k with
      | zero => exact seven
      | succ j =>
        rw [if_neg (by omega)]
        exact release_outer j
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      rw [show (if i+1=k+1 then 8 else 6 : Nat) = (if i=k then 8 else 6) by simp]
      exact (ih i (by omega) (by omega)).map (fun t => o ◇ t)
        (by intro t d;rw [ht_node,ht_o];omega) (fun e => .underR _ e) (fun _ d => prepend d)

def Prescribe (k : Nat) (P : Nat → Prop) (t : B) : Prop :=
  sz t = 6+k ∧ ∀ i, 1 ≤ i → i ≤ k → P i → has i (6+k) t = true

/-- P indexes the chosen subset of the common diagonals. There is a
path at the endpoint cap precisely when at least one is left free. -/
theorem criterion (k : Nat) (P : Nat → Prop) :
    (∃ m, Link (3+k) (Prescribe k P) m (wrap k S) (wrap k T)) ↔
    ∃ r, 1 ≤ r ∧ r ≤ k ∧ ¬ P r := by
  constructor
  · rintro ⟨m,p⟩
    apply Classical.byContradiction
    intro no
    apply blocked k m
    exact p.up (Nat.le_refl _) (fun _ d => ⟨d.1,fun i l u _ =>
      d.2 i l u (Classical.byContradiction fun f => no ⟨i,l,u,f⟩)⟩)
  · rintro ⟨r,l,u,ne⟩
    exact ⟨_,(release k r l u).up (Nat.le_refl _) (fun _ d =>
      ⟨d.1,fun i x y g => d.2 i x y (fun eq => ne (eq ▸ g))⟩)⟩

theorem endpoints (k : Nat) :
    sz (wrap k S) = 6+k ∧ sz (wrap k T) = 6+k ∧
    ht (wrap k S) = 3+k ∧ ht (wrap k T) = 3+k :=
  ⟨core_width _ _ rfl,core_width _ _ rfl,height _ rfl,height _ rfl⟩

end Paren.Obstruction

namespace Paren
#print axioms Obstruction.height
#print axioms Obstruction.fullspan
#print axioms Obstruction.prepend
#print axioms Obstruction.extend
#print axioms Obstruction.strip
#print axioms Obstruction.in_right
#print axioms Obstruction.project
#print axioms Obstruction.blocked
#print axioms Obstruction.convert
#print axioms Obstruction.free_core
#print axioms Obstruction.seven
#print axioms Obstruction.doubled
#print axioms Obstruction.ok
#print axioms Obstruction.outside
#print axioms Obstruction.release_outer
#print axioms Obstruction.release
#print axioms Obstruction.criterion
#print axioms Obstruction.endpoints
end Paren
