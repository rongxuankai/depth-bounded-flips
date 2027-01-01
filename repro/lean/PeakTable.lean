import Forced

/-!
A second possible entry at the same depth cap forces the free label.
For an entry chosen in the right child, paths to the left child take
at least minD(right) + 1 + ht(left) triangles in the worst case.
The local inequality below is only necessary for the second entry.
-/
namespace Paren.PeakTable
open Tag

def minD : B → Nat
  | .tip _ => 0
  | .fork a b => min (minD a) (minD b) + 1

variable {a b u v : B} {k h : Nat} {g : B → Tag}

theorem min_le (a : B) : minD a ≤ ht a := by
  induction a with
  | tip t => cases t; exact Nat.le_refl _
  | fork l r il ir => rw [minD,ht_node]; omega

theorem leaf_of_zero (d : minD a = 0) : a = o := by
  cases a with
  | tip t => cases t; rfl
  | fork l r => rw [minD] at d; omega

theorem short_width (d : minD a ≤ 1) (e : ht a ≤ k+2) :
    sz a ≤ 2*2^k+1 := by
  cases a with
  | tip x => cases x; rw [sz_o]; omega
  | fork l r =>
    rw [minD] at d
    rw [ht_node] at e
    have L := bound (h:=k+1) (a:=l) (by omega)
    have R := bound (h:=k+1) (a:=r) (by omega)
    rw [cap1] at L R
    rw [sz_node]
    by_cases z : minD l = 0
    · rw [leaf_of_zero z, sz_o]; omega
    · rw [leaf_of_zero (a:=r) (by omega), sz_o]; omega

/-- The second child of the split is treated in either orientation.
With a shallow exit the two possible outer blocks cannot lock the triple. -/
theorem free_triples (e : ht a + min (minD u) (minD v) ≤ k+2)
    (hu : ht u ≤ k+2) (hv : ht v ≤ k+2) :
    tri k g (sz a) u (sz v) = F (sz a+sz u+sz v) ∧
    tri k g (sz v) u (sz a) = F (sz v+sz u+sz a) := by
  have posq := Nat.two_pow_pos k
  cases u with
  | tip z =>
    cases z
    have L : Light (k+2) o := light_self (by rw [ht_o]; omega)
    simp only [tri,if_pos L,sz_o]
    exact ⟨tuneF (by omega),tuneF (by omega)⟩
  | fork l r =>
    rw [ht_node] at hu
    rw [minD] at e
    have L := bound (h:=k+1) (a:=l) (by omega)
    have R := bound (h:=k+1) (a:=r) (by omega)
    rw [cap1] at L R
    have cut : sz a ≤ 2*2^k ∨ sz v = 1 := by
      by_cases hgt : ht a ≤ k+1
      · have A := bound hgt
        rw [cap1] at A
        exact .inl A
      · right; rw [leaf_of_zero (a:=v) (by omega),sz_o]
    have fine : sz a ≤ 2^k ∨ sz v ≤ 3*2^k ∨ sz l = 1 ∨ sz r = 1 := by
      by_cases hgt : ht a ≤ k
      · exact .inl (bound hgt)
      by_cases short : minD v ≤ 1
      · have := short_width short hv
        omega
      by_cases z : minD l = 0
      · rw [leaf_of_zero z,sz_o]; omega
      · rw [leaf_of_zero (a:=r) (by omega),sz_o]; omega
    by_cases light : Light (k+2) (l ◇ r)
    · simp only [tri,if_pos light]
      exact ⟨tuneF (by omega),tuneF (by omega)⟩
    simp only [tri,if_neg light,if_neg (show ¬ (2*2^k < sz a ∧ 2*2^k < sz v) by omega),
      if_neg (show ¬ (2*2^k < sz v ∧ 2*2^k < sz a) by omega),rescue,sz_node]
    constructor <;> split <;> rw [tuneF (by omega)] <;> simp only [Nat.add_assoc]

theorem free_pair (ha : ht a ≤ k+2) (hb : ht b ≤ k+3)
    (e : ht a + minD b ≤ k+3) :
    label (k+4) (a ◇ b) = F (sz (a ◇ b)) ∧
    label (k+4) (b ◇ a) = F (sz (b ◇ a)) := by
  constructor
  · rw [label,big,byLeft _ (sound _).1 (light_self ha),sz_node]
    cases b with
    | tip t => cases t; rfl
    | fork l r =>
      rw [minD] at e
      rw [ht_node] at hb
      rw [nearR,sz_node,←Nat.add_assoc]
      exact (free_triples (a:=a) (u:=l) (v:=r) (k:=k) (by omega) (by omega) (by omega)).1
  · rw [label,big,byRight _ _ (light_self ha),sz_node]
    cases b with
    | tip t => cases t; rfl
    | fork l r =>
      rw [minD] at e
      rw [ht_node] at hb
      rw [nearL,sz_node]
      exact (free_triples (a:=a) (u:=r) (v:=l) (k:=k) (by omega) (by omega) (by omega)).2

theorem cross_free (legal : ht (a ◇ b) ≤ h) (e : ht a + 1 + minD b ≤ h) :
    label h (a ◇ b) = F (sz (a ◇ b)) ∧
    label h (b ◇ a) = F (sz (b ◇ a)) := by
  rw [ht_node] at legal
  match h with
  | 0 | 1 | 2 => exact ⟨rfl,rfl⟩
  | 3 =>
    have sm : sz a ≤ 2 ∨ sz b = 1 := by
      by_cases d : minD b = 0
      · rw [leaf_of_zero d,sz_o]; omega
      · exact .inl (bound (h:=1) (by omega))
    simp only [label,bar,sz_node,Nat.pow_one]
    constructor <;> rw [if_neg (by omega)]
  | k+4 =>
    by_cases s : ht a ≤ k+2
    · exact free_pair s (by omega) (by omega)
    have := min_le a
    have z : ht b = 0 := by rw [leaf_of_zero (a:=b) (by omega),ht_o]
    exact (free_pair (k:=k) (a:=b) (b:=a) (by omega) (by omega) (by omega)).symm

/-- A necessary condition for an alternative boundary entry at cap h. -/
def Other (h : Nat) : B → Prop
  | .tip _ => False
  | .fork a b => ht a + 1 + minD b ≤ h ∨ ht b + 1 + minD a ≤ h

theorem other_free (legal : ht a ≤ h) (e : Other h a) : label h a = F (sz a) := by
  cases a with
  | tip _ => exact False.elim e
  | fork l r =>
    rcases e with x | y
    · exact (cross_free legal x).1
    · have legal' : ht (r ◇ l) ≤ h := by rw [ht_node,Nat.max_comm]; exact legal
      exact (cross_free legal' y).2

theorem other_reachable (same : sz a = sz b) (ha : ht a ≤ h) (hb : ht b ≤ h)
    (ea : Other h a) (eb : Other h b) : R h a b := by
  apply (classify ha hb).mpr
  rw [other_free ha ea,other_free hb eb,same]

theorem other_peak (same : sz a = sz b)
    (ea : Other (max (ht a) (ht b)) a) (eb : Other (max (ht a) (ht b)) b) :
    Algo.peak a b = max (ht a) (ht b) := by
  have p := other_reachable same (Nat.le_max_left _ _) (Nat.le_max_right _ _) ea eb
  have u := Algo.peak_correct same
  have := u.2 _ p
  have := st u.1
  have := en u.1
  omega


/-- Re-enter the rooted triangulation through a chosen non-base edge.
The first argument is the remaining interval. The second argument
is the complementary ordered tree, initially just the old base. -/
inductive Enter : B → B → B → Prop where
  | atEdge {p : B} : Enter o p p
  | left {p l r t : B} : Enter l (r ◇ p) t → Enter (l ◇ r) p t
  | right {p l r t : B} : Enter r (p ◇ l) t → Enter (l ◇ r) p t

theorem enter_lower {p : B} (move : Enter a p b) : ht p + minD a ≤ ht b := by
  induction move with
  | atEdge => exact Nat.le_refl _
  | left _ ih | right _ ih =>
    rw [ht_node] at ih
    rw [minD]
    omega

theorem enter_other (branch : 1 < sz a) (move : Enter a o b) (valid : ht b ≤ h) :
    Other h a := by
  cases move with
  | atEdge => rw [sz_o] at branch; omega
  | left m =>
    have d := enter_lower m
    rw [ht_node] at d
    rw [Other]
    right; omega
  | right m =>
    have d := enter_lower m
    rw [ht_node] at d
    rw [Other]
    left; omega

variable {ι : Type} {s t : ι → B} {i j : ι}

/-- The fixed-base readings of a single polygon. -/
def Family (s : ι → B) : Prop :=
  (∀ i, 1 < sz (s i)) ∧ ∀ i j, i ≠ j → Enter (s i) o (s j)

def baseline (s t : ι → B) (i : ι) := max (ht (s i)) (ht (t i))

theorem rival_exact (S : Family s) (T : Family t) (same : ∀ i, sz (s i) = sz (t i))
    (ne : i ≠ j) (low : baseline s t j ≤ baseline s t i) :
    Algo.peak (s i) (t i) = baseline s t i := by
  unfold baseline at low
  exact other_peak (same i)
    (enter_other (S.1 i) (S.2 i j ne) (by omega))
    (enter_other (T.1 i) (T.2 i j ne) (by omega))

theorem unique_excess (S : Family s) (T : Family t) (same : ∀ i, sz (s i) = sz (t i))
    (fi : Algo.peak (s i) (t i) ≠ baseline s t i)
    (fj : Algo.peak (s j) (t j) ≠ baseline s t j) : i = j := by
  by_cases ne : i = j
  · exact ne
  rcases Nat.le_total (baseline s t j) (baseline s t i) with X | X
  · exact False.elim (fi (rival_exact S T same ne X))
  · exact False.elim (fj (rival_exact S T same (Ne.symm ne) X))

/-- One peak query at any minimizer and the endpoint heights elsewhere. -/
theorem all_peaks [DecidableEq ι] (S : Family s) (T : Family t)
    (same : ∀ i, sz (s i) = sz (t i)) (best : ∀ j, baseline s t i ≤ baseline s t j) :
    ∀ j, Algo.peak (s j) (t j) =
      if j = i then Algo.peak (s i) (t i) else baseline s t j := by
  intro j
  split
  · rename_i e; subst j; rfl
  · rename_i ne; exact rival_exact S T same ne (best j)

theorem baseline_minimizer (S : Family s) (T : Family t)
    (same : ∀ i, sz (s i) = sz (t i)) (best : ∀ j, baseline s t i ≤ baseline s t j) :
    ∀ j, Algo.peak (s i) (t i) ≤ Algo.peak (s j) (t j) := by
  intro j
  by_cases ne : i = j
  · subst j; exact Nat.le_refl _
  rw [rival_exact S T same (Ne.symm ne) (best j)]
  by_cases low : baseline s t j ≤ baseline s t i
  · rw [rival_exact S T same ne low]
    exact best j
  unfold baseline at low ⊢
  simp only [Algo.peak]
  split <;> omega

end Paren.PeakTable

namespace Paren
#print axioms PeakTable.min_le
#print axioms PeakTable.leaf_of_zero
#print axioms PeakTable.short_width
#print axioms PeakTable.free_triples
#print axioms PeakTable.free_pair
#print axioms PeakTable.cross_free
#print axioms PeakTable.other_free
#print axioms PeakTable.other_reachable
#print axioms PeakTable.other_peak
#print axioms PeakTable.enter_lower
#print axioms PeakTable.enter_other
#print axioms PeakTable.rival_exact
#print axioms PeakTable.unique_excess
#print axioms PeakTable.all_peaks
#print axioms PeakTable.baseline_minimizer
end Paren
