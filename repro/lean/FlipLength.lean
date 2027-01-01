import Refinements

/-!
Rooted interval triangulations. A cut on [i,j] has j-i non-base sides.
FlipWalk counts one local quadrilateral flip at a time, at any depth.
The cap and legality apply to the entire sequence, including both ends.
-/
namespace Paren.Polygon
open Tight

inductive FlipWalk (i j h : Nat) : Nat → Cut → Cut → Prop where
  | refl {u k} : Legal i j u → depth u ≤ h → FlipWalk i j h k u u
  | cons {u v w k} : Legal i j u → depth u ≤ h → Flip u v →
      FlipWalk i j h k v w → FlipWalk i j h (k+1) u w

variable {i j h k n : Nat} {u v : Cut} {a b : B}

theorem FlipWalk.erase (p : FlipWalk i j h k u v) : Run i j h u v := by
  induction p with
  | refl l d => exact .refl l d
  | cons l d e _ ih => exact .cons l d e ih

theorem FlipWalk.decode (p : FlipWalk i j h k u v) : W h k (tree u) (tree v) := by
  induction p with
  | refl _ d => exact stay (by rw [depth_ok]; exact d)
  | cons _ d e _ ih =>
    apply Length.Walk.cons _ (to_step e) ih
    change ht _ ≤ _
    rw [depth_ok]
    exact d

theorem encode_walk (p : W h k a b) (i : Nat) :
    FlipWalk i (i+sz a) h k (fill i a) (fill i b) := by
  induction p with
  | refl d =>
    apply FlipWalk.refl (legal_fill _ _)
    rw [←depth_ok,retrieve]
    exact d
  | cons d e _ ih =>
    apply FlipWalk.cons (legal_fill _ _) _ (to_flip e i)
    · rw [step_sz e]; exact ih
    · rw [←depth_ok,retrieve]; exact d

/-- The same two bounds work in either representation for every pair. -/
theorem flip_budget_iff (p : Legal i j u) (q : Legal i j v) :
    FlipWalk i j h k u v ↔ W h k (tree u) (tree v) := by
  refine ⟨FlipWalk.decode, fun t => ?_⟩
  have w := encode_walk t i
  rw [restore p,restore q,←endpoints p] at w
  exact w

theorem size_interval (p : Legal i j u) : sz (tree u) = j-i := by
  have := endpoints p
  omega

/-- The uniform bound holds at both the outer cap and the least feasible cap. -/
theorem flip_bounds (p : Legal i j u) (q : Legal i j v) (r : Run i j h u v) :
    let s := j-i
    let K := min (60000*s) (40000*(2^h-s))
    FlipWalk i j h K u v ∧ FlipWalk i j (Algo.peak (tree u) (tree v)) K u v := by
  have t := (flip_iff p q).mp r
  have f := both_bounds t
  have g := minpeak_bounds t
  rw [size_interval p] at f g
  exact ⟨(flip_budget_iff p q).mpr f, (flip_budget_iff p q).mpr g⟩

/-- The outer cap selects the reachable pairs. The function H selects
the depth at which the number of flips is measured for each pair. -/
def CoversAt (h n k : Nat) (H : B → B → Nat) : Prop :=
  ∀ u v, Legal 0 n u → Legal 0 n v → Run 0 n h u v →
    FlipWalk 0 n (H (tree u) (tree v)) k u v

theorem covers_at_iff (H : B → B → Nat) :
    CoversAt h n k H ↔ ∀ a b, sz a = n → R h a b → W (H a b) k a b := by
  constructor
  · intro p a b e r
    have ea := legal_fill a 0
    have eb := legal_fill b 0
    have m := encode_run r 0
    rw [←r_size r,e,Nat.zero_add] at eb
    rw [e,Nat.zero_add] at ea m
    simpa only [retrieve] using (p _ _ ea eb m).decode
  · intro p u v l r t
    exact (flip_budget_iff l r).mpr (p _ _ (by simpa using size_interval l) ((flip_iff l r).mp t))

def FlipWorst (h n D : Nat) : Prop :=
  CoversAt h n D (fun _ _ => h) ∧ ∀ k, CoversAt h n k (fun _ _ => h) → D ≤ k

def FlipPeakWorst (h n D : Nat) : Prop :=
  CoversAt h n D Algo.peak ∧ ∀ k, CoversAt h n k Algo.peak → D ≤ k

theorem flip_worst_iff : FlipWorst h n k ↔ Worst h n k := by
  simp only [FlipWorst,covers_at_iff,Worst,Covers]

theorem flip_peak_worst_iff : FlipPeakWorst h n k ↔ PeakWorst h n k := by
  simp only [FlipPeakWorst,covers_at_iff,PeakWorst,PeakCovers]

theorem flip_sharp_order (lo : 0 < n) (hi : n ≤ 2^h) :
    ∃ D, FlipWorst h n D ∧
      min (n/3) (2^h-n) ≤ D ∧ D ≤ min (60000*n) (40000*(2^h-n)) ∧
      min (n-2) (2^h-n) ≤ 3*D ∧ D ≤ 180000*min (n-2) (2^h-n) := by
  simpa only [flip_worst_iff] using sharp_order lo hi

theorem flip_peak_max (h n : Nat) :
    ∃ D, FlipPeakWorst h n D ∧ (∃ g, g ≤ h ∧ FlipWorst g n D) ∧
      ∀ g, g ≤ h → ∀ d, FlipWorst g n d → d ≤ D := by
  simpa only [flip_peak_worst_iff,flip_worst_iff] using peak_prefix_max h n

theorem hexagon : FlipWorst 3 5 5 ∧ FlipWorst 4 5 4 ∧ FlipPeakWorst 4 5 5 := by
  simpa only [flip_peak_worst_iff,flip_worst_iff] using Contrast.five_contrast

theorem hexagon_minimal (sm : n ≤ 4 ∨ h ≤ 3) :
    FlipPeakWorst h n k ↔ FlipWorst h n k := by
  simp only [flip_peak_worst_iff,flip_worst_iff,PeakWorst,Worst,Contrast.minimal sm]

theorem flip_stabilizes {δ c m : Nat} (margin : 2*δ < 2^c) (slots : δ ≤ 2^m) :
    ∃ D, ∀ h, c+m ≤ h → FlipWorst h (2^h-δ) D := by
  simpa only [flip_worst_iff] using Stable.log_stabilizes margin slots

/-- Query reduction works even for endpoints in distinct components. -/
theorem flip_reduction (p : Legal i j u) (q : Legal i j v) (l : depth u ≤ h) (r : depth v ≤ h) :
    let plan := Query.reduce h (tree u) (tree v)
    let s := j-i
    Query.valid plan ∧ Query.mass plan ≤ min s (3*(2^h-s)) ∧
    Query.candidates plan < 5^(2^h-s) ∧
    ∀ k, FlipWalk i j h k u v ↔ Query.fits plan k := by
  have t := Query.exact_reduction (a:=tree u) (b:=tree v) (h:=h)
    (by rw [depth_ok]; exact l) (by rw [depth_ok]; exact r)
    ((size_interval p).trans (size_interval q).symm)
  simpa only [flip_budget_iff p q,size_interval p] using t

end Paren.Polygon

namespace Paren
#print axioms Polygon.FlipWalk.erase
#print axioms Polygon.FlipWalk.decode
#print axioms Polygon.encode_walk
#print axioms Polygon.flip_budget_iff
#print axioms Polygon.size_interval
#print axioms Polygon.flip_bounds
#print axioms Polygon.covers_at_iff
#print axioms Polygon.flip_worst_iff
#print axioms Polygon.flip_peak_worst_iff
#print axioms Polygon.flip_sharp_order
#print axioms Polygon.flip_peak_max
#print axioms Polygon.hexagon
#print axioms Polygon.hexagon_minimal
#print axioms Polygon.flip_stabilizes
#print axioms Polygon.flip_reduction
end Paren
