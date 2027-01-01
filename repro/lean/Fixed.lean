import General

/-!
A direct walk in the interval triangulations of the polygon 0,...,n.
At each step the current cut is legal, respects the depth cap, and
contains every prescribed edge. The base of a recursive subpolygon
is an edge. This predicate is defined without reference to trees.
-/
namespace Paren.Polygon
open Protected Forced

def hasEdge (l r : Nat) : Cut → Nat → Nat → Prop
  | .side, i, j => i=l ∧ j=r
  | .fan k a b, i, j =>
    (i=l ∧ j=r) ∨ hasEdge l k a i j ∨ hasEdge k r b i j

variable {l r i j n h k m : Nat} {u v z : Cut} {C : Nat → Nat → Prop}

theorem edge_range (e : Legal l r u) (p : hasEdge l r u i j) :
    l ≤ i ∧ i < j ∧ j ≤ r := by
  induction u generalizing l r with
  | side => rw [Legal] at e; rw [hasEdge] at p;omega
  | fan x a b ia ib =>
    rw [Legal] at e
    rw [hasEdge] at p
    rcases p with w | w | w
    · omega
    · have := ia e.2.2.1 w; omega
    · have := ib e.2.2.2 w; omega

theorem edge_iff (e : Legal l r u) (lo : l ≤ i) (ij : i < j) (hi : j ≤ r) :
    hasEdge l r u i j ↔ has (i-l) (j-l) (tree u) = true := by
  induction u generalizing l r with
  | side =>
    rw [Legal] at e
    simp only [hasEdge,tree,o,has,decide_eq_true_eq]
    omega
  | fan x a b ia ib =>
    rw [Legal] at e
    have sl := endpoints e.2.2.1
    have sr := endpoints e.2.2.2
    rw [hasEdge,tree]
    by_cases le : j ≤ x
    · rw [has_left (by omega),←ia e.2.2.1 lo le]
      have no : ¬ hasEdge x r b i j := fun w => by
        have := edge_range e.2.2.2 w; omega
      simp [no, show j ≠ r by omega]
    by_cases ge : x ≤ i
    · rw [has_right (by omega) (by omega), Nat.sub_sub,Nat.sub_sub,←sl,
        ←ib e.2.2.2 ge hi]
      have no : ¬ hasEdge l x a i j := fun w => by
        have := edge_range e.2.2.1 w;omega
      simp [no, show i ≠ l by omega]
    have nl : ¬ hasEdge l x a i j := fun w => by
      have := edge_range e.2.2.1 w;omega
    have nr : ¬ hasEdge x r b i j := fun w => by
      have := edge_range e.2.2.2 w;omega
    simp [nl,nr,has,show ¬ j-l ≤ sz (tree a) by omega,
      show ¬ sz (tree a) ≤ i-l by omega]
    omega

def Keeps (n : Nat) (C : Nat → Nat → Prop) (u : Cut) :=
  ∀ i j, C i j → hasEdge 0 n u i j

inductive FixedWalk (n h : Nat) (C : Nat → Nat → Prop) : Nat → Cut → Cut → Prop where
  | refl {s k} : Legal 0 n s → Keeps n C s → depth s ≤ h → FixedWalk n h C k s s
  | cons {s t r k} : Legal 0 n s → Keeps n C s → depth s ≤ h → Flip s t →
      FixedWalk n h C k t r → FixedWalk n h C (k+1) s r

theorem FixedWalk.forget (p : FixedWalk n h C k u v) : FlipWalk 0 n h k u v := by
  induction p with
  | refl l _ d => exact .refl l d
  | cons l _ d e _ ih => exact .cons l d e ih

theorem FixedWalk.pad (p : FixedWalk n h C k u v) (le : k ≤ m) :
    FixedWalk n h C m u v := by
  induction p generalizing m with
  | refl l f d => exact .refl l f d
  | cons l f d e _ ih =>
    cases m with
    | zero => omega
    | succ j => exact .cons l f d e (ih (by omega))

theorem FixedWalk.join (p : FixedWalk n h C k u v) (q : FixedWalk n h C m v z) :
    FixedWalk n h C (k+m) u z := by
  induction p with
  | refl => exact q.pad (by omega)
  | cons l f d e _ ih =>
    rw [Nat.succ_add]
    exact .cons l f d e (ih q)

def Marked (n : Nat) (C : Nat → Nat → Prop) (a : B) :=
  sz a = n ∧ ∀ i j, C i j → has i j a = true

theorem marked_of_keeps (e : Legal 0 n u) (p : Keeps n C u) :
    Marked n C (tree u) := by
  refine ⟨by simpa using (endpoints e).symm,?_⟩
  intro i j d
  have t := p i j d
  have r := edge_range e t
  exact (edge_iff e r.1 r.2.1 r.2.2).mp t

theorem encode_marked {a : B} (valid : ∀ i j, C i j → i < j ∧ j ≤ n)
    (p : Marked n C a) (d : ht a ≤ h) :
    Legal 0 n (fill 0 a) ∧ Keeps n C (fill 0 a) ∧ depth (fill 0 a) ≤ h := by
  have l := legal_fill a 0
  rw [p.1,Nat.zero_add] at l
  refine ⟨l,?_,by rw [←depth_ok,retrieve];exact d⟩
  intro i j t
  have w := valid i j t
  apply (edge_iff l (Nat.zero_le _) w.1 w.2).mpr
  rw [retrieve]
  exact p.2 i j t

theorem encode_fixed {a b : B} (valid : ∀ i j, C i j → i < j ∧ j ≤ n)
    (path : Link h (Marked n C) k a b) :
    FixedWalk n h C k (fill 0 a) (fill 0 b) := by
  induction path with
  | refl d p =>
    obtain ⟨l,f,z⟩ := encode_marked valid p d
    exact .refl l f z
  | flip d p e d' p' =>
    obtain ⟨l,f,z⟩ := encode_marked valid p d
    obtain ⟨L,F,Z⟩ := encode_marked valid p' d'
    exact .cons l f z (to_flip e 0) (.refl L F Z)
  | join _ _ x y => exact x.join y
  | pad _ g x => exact x.pad g

end Paren.Polygon
namespace Paren
#print axioms Polygon.edge_range
#print axioms Polygon.edge_iff
#print axioms Polygon.FixedWalk.forget
#print axioms Polygon.FixedWalk.pad
#print axioms Polygon.FixedWalk.join
#print axioms Polygon.marked_of_keeps
#print axioms Polygon.encode_marked
#print axioms Polygon.encode_fixed
end Paren
