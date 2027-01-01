import Examples

/-! # The maximum distance when every pair uses its least possible peak
The outer cap h selects the admissible pairs. For each pair the inner
cap is the least one permitting that pair. All budgets count single turns.
-/
namespace Paren.Tight

def PeakCovers (h n i : Nat) : Prop :=
  ∀ a b : B, sz a = n → R h a b → W (Algo.peak a b) i a b

def PeakWorst (h n D : Nat) : Prop :=
  PeakCovers h n D ∧ ∀ i, PeakCovers h n i → D ≤ i

/-- Per-pair optimal peaks are covered exactly by covering every smaller cap. -/
theorem peak_envelope (h n i : Nat) :
    PeakCovers h n i ↔ ∀ g, g ≤ h → Covers g n i := by
  constructor
  · intro p g le a b s r
    exact (p a b s (r.up le)).up ((Algo.peak_correct (r_size r)).2 g r)
  · intro p a b s r
    have q := Algo.peak_correct (r_size r)
    exact p _ (q.2 h r) a b s q.1

/-- The worst finite distance at pair-specific minimum peaks is exactly
the largest ordinary component diameter over caps 0,...,h. Caps admitting
no trees have least uniform budget zero and do not affect the maximum. -/
theorem peak_prefix_max (h n : Nat) :
    ∃ D, PeakWorst h n D ∧ (∃ g, g ≤ h ∧ Worst g n D) ∧
      ∀ g, g ≤ h → ∀ d, Worst g n d → d ≤ D := by
  have uniform : PeakCovers h n (budget n) := by
    intro a b e r
    rw [←e]
    exact (peak_walk (r_size r)).1
  obtain ⟨D,w,m⟩ := least_budget _ uniform
  have all := (peak_envelope h n D).mp w
  refine ⟨D,⟨w,m⟩,?_,fun g le d q => q.2 D (all g le)⟩
  by_cases zero : D = 0
  · exact ⟨h,Nat.le_refl _,all h (Nat.le_refl _),fun _ _ => by omega⟩
  have witness : ∃ g, g ≤ h ∧ ¬ Covers g n (D-1) := by
    apply Classical.byContradiction
    intro no
    have p : PeakCovers h n (D-1) := by
      apply (peak_envelope h n _).mpr
      intro g le
      exact Classical.byContradiction (fun bad => no ⟨g,le,bad⟩)
    have := m _ p
    omega
  obtain ⟨g,le,bad⟩ := witness
  refine ⟨g,le,all g le,?_⟩
  intro i p
  exact Nat.le_of_not_lt (fun t => bad (fun a b e r => (p a b e r).pad (by omega)))

/-- Above half capacity, every admissible pair already needs the entire cap. -/
theorem peak_dense {h n : Nat} (dense : 2^h < 2*n) (i : Nat) :
    PeakCovers h n i ↔ Covers h n i := by
  constructor
  · intro p
    exact (peak_envelope _ _ _).mp p h (Nat.le_refl _)
  · intro p a b e r
    have q := Algo.peak_correct (r_size r)
    have maximal : Algo.peak a b = h := by
      have le := q.2 h r
      have cap := bound (st q.1)
      apply Nat.le_antisymm le
      apply Nat.le_of_not_lt
      intro t
      have lt := Nat.pow_le_pow_right (n:=2) (by decide)
        (show Algo.peak a b + 1 ≤ h from t)
      rw [Nat.pow_succ] at lt
      omega
    rw [maximal]
    exact p a b e r

theorem peak_dense_worst {h n : Nat} (dense : 2^h < 2*n) (D : Nat) :
    PeakWorst h n D ↔ Worst h n D := by
  simp only [PeakWorst,Worst,peak_dense dense]

end Paren.Tight

/-! # Five leaves distinguish a common cap from pairwise optimal peaks. -/
namespace Paren.Tight.Contrast
open Stable Replay Frame

/-- Retain only five-leaf shapes before making any pair comparisons. -/
def fiveShapes := (levels 4).filter (fun t => decide (sz t = 5))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem five_table :
    fiveShapes.length = 14 ∧
    (fiveShapes.all fun a => fiveShapes.all fun b => test 4 b 4 a) = true := by
  decide

theorem five_all {a b : B} (ha : ht a ≤ 4) (hb : ht b ≤ 4)
    (ea : sz a = 5) (eb : sz b = 5) : W 4 4 a b := by
  have u : a ∈ fiveShapes := List.mem_filter.mpr ⟨in_levels ha,decide_eq_true ea⟩
  have v : b ∈ fiveShapes := List.mem_filter.mpr ⟨in_levels hb,decide_eq_true eb⟩
  exact test_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp five_table.2 a u) b v)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem extreme_pair :
    (W 3 5 first goalTree ∧ ¬ W 3 4 first goalTree) ∧
    (W 4 4 first goalTree ∧ ¬ W 4 3 first goalTree) := by
  refine ⟨Frame.five, five_all (by decide) (by decide) rfl rfl,?_⟩
  intro p
  have f : test 4 goalTree 3 first = false := by decide
  have v := test_iff.mpr p
  rw [f] at v
  contradiction

theorem five_contrast : Worst 3 5 5 ∧ Worst 4 5 4 ∧ PeakWorst 4 5 5 := by
  have small : Worst 3 5 5 := firstWorst (h:=3) (δ:=3) (by decide) (by decide)
  have large : Worst 4 5 4 := by
    constructor
    · intro a b e r
      exact five_all (st r) (en r) e ((r_size r).symm.trans e)
    · intro i p
      have v := p first goalTree rfl extreme_pair.2.1.erase
      exact Nat.le_of_not_lt (fun j => extreme_pair.2.2 (v.pad (by omega)))
  refine ⟨small,large,(peak_envelope 4 5 5).mpr ?_,?_⟩
  · intro g le a b e r
    by_cases four : g = 4
    · subst g
      exact (large.1 a b e r).pad (by decide)
    by_cases three : g = 3
    · subst g
      exact small.1 a b e r
    have cap := bound (a:=a) (h:=2) (Nat.le_trans (st r) (by omega))
    omega
  · intro i p
    exact small.2 i ((peak_envelope 4 5 i).mp p 3 (by decide))

/-- No smaller leaf count or smaller outer cap can separate the budgets. -/
theorem minimal {h n : Nat} (sm : n ≤ 4 ∨ h ≤ 3) (i : Nat) :
    PeakCovers h n i ↔ Covers h n i := by
  rw [peak_envelope]
  refine ⟨fun p => p h (Nat.le_refl _),?_⟩
  intro p g le a b e r
  have path := p a b e (r.up le)
  by_cases eq : g = h
  · subst g
    exact path
  by_cases fit : n ≤ g+1
  · exact Padding.recap path (by omega)
  have cap := bound (st r)
  have full : sz a = 2^g := by
    have : g ≤ 2 := by omega
    match g with
    | 0 | 1 | 2 => omega
  have same := unique_full (st r) (en r) full ((r_size r).symm.trans full)
  rw [←same]
  exact stay (st r)

end Paren.Tight.Contrast

/-! ## Counting candidate states with the exact size and remaining cap.
All counts below are upper bounds on distinct shapes. Duplicates, if any,
would only increase the count. No traversal or time model is assumed. -/
namespace Paren.Tight.Query
open Stable
variable {a b : B} {h n : Nat}

def weight : List B → Nat
  | [] => 0
  | t :: ts => 2^sz t + weight ts

theorem weight_append (xs ys : List B) :
    weight (xs++ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => simp only [List.cons_append,weight,ih,Nat.add_assoc]

theorem weight_row (l : B) (xs : List B) :
    weight (xs.map (fun r => l ◇ r)) = 2^sz l * weight xs := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    simp only [List.map_cons,weight,sz_node,Nat.pow_add,ih,Nat.mul_add]

theorem weight_product (xs ys : List B) :
    weight (xs.flatMap (fun l => ys.map (fun r => l ◇ r))) =
    weight xs * weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    rw [List.flatMap_cons,weight_append,weight_row,ih,weight,Nat.add_mul]

def total (j : Nat) := weight (levels j)

theorem total_next (j : Nat) : total (j+1) = 2+total j * total j := by
  unfold total
  rw [levels,weight,weight_product,sz_o,Nat.pow_one]

theorem total_pos (j : Nat) : 1 ≤ total j := by
  cases j with
  | zero => decide
  | succ j => rw [total_next];omega

theorem weighted_growth (k : Nat) : total (k+2)+1 ≤ 39^(2^k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have p := total_pos (k+2)
    have m := Nat.mul_le_mul ih ih
    rw [show k+1+2=k+2+1 by omega,total_next,Nat.pow_succ 2 k,Nat.pow_mul,Nat.pow_two]
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at m
    omega

def bucket (h n : Nat) := (levels h).filter (fun t => decide (sz t=n))

theorem represents (ha : ht a ≤ h) (ea : sz a=n) : a ∈ bucket h n :=
  List.mem_filter.mpr ⟨in_levels ha,decide_eq_true ea⟩

theorem take_weight (xs : List B) (s : Nat) :
    (xs.filter (fun u => decide (sz u=s))).length * 2^s ≤ weight xs := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    by_cases e : sz x=s
    · simp only [List.filter_cons,decide_eq_true_eq,e,↓reduceIte,List.length_cons,
        Nat.succ_mul,weight]
      omega
    · simp only [List.filter_cons,decide_eq_true_eq,e,↓reduceIte,weight]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem compare_weights {m e s : Nat} (t : m ≤ e) (f : e+s=4*m) :
    39^m ≤ 5^e * 2^s := by
  let j := e-m
  have a : j+s = 3*m := by unfold j;omega
  have b : m+j = e := by unfold j;omega
  calc
    39^m ≤ 40^m := Nat.pow_le_pow_left (by decide) m
    _ = 5^m * 2^(j+s) := by
      rw [a,Nat.pow_mul,← Nat.mul_pow]
    _ ≤ 5^m * (5^j * 2^s) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) j))
    _ = 5^e * 2^s := by rw [←Nat.mul_assoc,←Nat.pow_add,b]

/-- A fixed-size block at or below three quarters capacity. -/
theorem block_count (small : 4*n ≤ 3*2^h) :
    (bucket h n).length + 1 ≤ 5^(2^h-n) := by
  have w : (bucket h n).length * 2^n ≤ total h := take_weight (levels h) n
  apply Nat.lt_of_mul_lt_mul_right (a:=2^n)
  cases h with
  | zero =>
    rw [Nat.pow_zero] at small
    rw [show n=0 by omega];decide
  | succ j =>
    cases j with
    | zero =>
      rw [Nat.pow_one] at small
      have : n=0 ∨ n=1 := by omega
      rcases this with rfl|rfl <;> decide
    | succ k =>
      have c := weighted_growth k
      have eq : 2^(k+2) = 4*2^k := cap2
      have f := compare_weights (m:=2^k) (e:=2^(k+2)-n) (s:=n) (by omega) (by omega)
      exact Nat.lt_of_le_of_lt w (Nat.lt_of_lt_of_le c f)

def candidates : Plan → Nat
  | .done | .reject => 0
  | .block j s _ => (bucket j (sz s)).length
  | .join l r => candidates l + candidates r

theorem add_bound {x y p q : Nat} (a : x+1 ≤ 5^p) (b : y+1 ≤ 5^q) :
    x+y+1 ≤ 5^(p+q) := by
  have m := Nat.mul_le_mul a b
  rw [Nat.pow_add]
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at m
  omega

/-- Every residual search retains the specified leaf count. The sum of
all corresponding candidate list lengths is strictly smaller than 5^δ. -/
theorem search_bound (ha : ht a ≤ h) (b : B) :
    candidates (reduce h a b)+1 ≤ 5^(2^h-sz a) ∧ mass (reduce h a b) ≤ sz a := by
  induction h generalizing a b with
  | zero => exact ⟨Nat.pow_pos (by decide),Nat.zero_le _⟩
  | succ h ih =>
    rw [reduce]
    split
    · exact ⟨Nat.pow_pos (by decide),Nat.zero_le _⟩
    split
    · exact ⟨block_count (by rw [Nat.pow_succ]; omega),Nat.le_refl _⟩
    split
    · have q := Nat.two_pow_pos h
      obtain ⟨l,r,rfl⟩ := forked a (by omega)
      rw [ht_node] at ha
      have hl : ht l ≤ h := by omega
      have hr : ht r ≤ h := by omega
      have := bound hl
      have := bound hr
      obtain ⟨u,v⟩ := ih hl (west b)
      obtain ⟨w,z⟩ := ih hr (east b)
      rw [candidates,mass,west,east,sz_node,Nat.pow_succ]
      rw [show 2^h*2 - (sz l+sz r) = (2^h-sz l)+(2^h-sz r) by omega]
      exact ⟨add_bound u w,Nat.add_le_add v z⟩
    · exact ⟨Nat.pow_pos (by decide),Nat.zero_le _⟩

theorem exact_reduction (ha : ht a ≤ h) (hb : ht b ≤ h) (e : sz a=sz b) :
    valid (reduce h a b) ∧ mass (reduce h a b) ≤ min (sz a) (3*(2^h-sz a)) ∧
    candidates (reduce h a b) < 5^(2^h-sz a) ∧
    ∀ i, W h i a b ↔ fits (reduce h a b) i := by
  obtain ⟨v,m,p⟩ := reduce_ok ha hb e
  obtain ⟨x,y⟩ := search_bound ha b
  exact ⟨v,Nat.le_min.mpr ⟨y,m⟩,x,p⟩
end Paren.Tight.Query

namespace Paren
#print axioms Tight.peak_envelope
#print axioms Tight.peak_prefix_max
#print axioms Tight.peak_dense
#print axioms Tight.peak_dense_worst
#print axioms Tight.Contrast.five_table
#print axioms Tight.Contrast.five_all
#print axioms Tight.Contrast.extreme_pair
#print axioms Tight.Contrast.five_contrast
#print axioms Tight.Contrast.minimal
#print axioms Tight.Query.weight_append
#print axioms Tight.Query.weight_row
#print axioms Tight.Query.weight_product
#print axioms Tight.Query.total_next
#print axioms Tight.Query.total_pos
#print axioms Tight.Query.weighted_growth
#print axioms Tight.Query.represents
#print axioms Tight.Query.take_weight
#print axioms Tight.Query.compare_weights
#print axioms Tight.Query.block_count
#print axioms Tight.Query.add_bound
#print axioms Tight.Query.search_bound
#print axioms Tight.Query.exact_reduction
end Paren
