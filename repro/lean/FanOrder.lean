import Std

/-!
Depth accounting for a sequence of diagonal exchanges toward a fan.
The input is a schedule of ordered gaps. This file works in the interval
model and does not assume any geometric orientation predicates.
-/
namespace FanOrder

abbrev Delta := Nat → Int

/-- The contribution of an internal diagonal to the depth at exit i. -/
def hit (a b i : Nat) : Int := if a < i ∧ i ≤ b then 1 else 0

def right (p a c b : Nat) : Delta := fun i => hit p c i - hit a b i
def left (p a c b : Nat) : Delta := fun i => hit c p i - hit a b i

/-- Process the adjacent subgap first. A forest of gaps in the same
order may be concatenated. Indices of a and b bound the whole forest. -/
inductive East (p : Nat) : Nat → Nat → List Delta → Prop
  | empty {a b} : a ≤ b → East p a b []
  | node {a c b u v} : p < a → a < c → c < b → East p a c u → East p c b v →
      East p a b (right p a c b :: (u ++ v))
  | join {a c d b u v} : c ≤ d → East p a c u → East p d b v → East p a b (u ++ v)

inductive West (p : Nat) : Nat → Nat → List Delta → Prop
  | empty {a b} : a ≤ b → West p a b []
  | node {a c b u v} : b < p → a < c → c < b → West p c b u → West p a c v →
      West p a b (left p a c b :: (u ++ v))
  | join {a c d b u v} : c ≤ d → West p d b u → West p a c v → West p a b (u ++ v)

/-- No decrease can occur after an increase at this exit. -/
def Valley (i : Nat) (u : List Delta) :=
  u.Pairwise (fun x y => 0 < x i → 0 ≤ y i)

def EProps (p i a b : Nat) (u : List Delta) :=
  a ≤ b ∧ Valley i u ∧ ∀ x ∈ u, (0 < x i → p < i ∧ i ≤ b) ∧ (x i < 0 → p < i ∧ a < i)

def WProps (p i a b : Nat) (u : List Delta) :=
  a ≤ b ∧ Valley i u ∧ ∀ x ∈ u, (0 < x i → i ≤ p ∧ a < i) ∧ (x i < 0 → i ≤ p ∧ i ≤ b)

variable {p i a b c d : Nat} {u v : List Delta}

theorem east_join (h : c ≤ d) (l : EProps p i a c u) (r : EProps p i d b v) :
    EProps p i a b (u ++ v) := by
  obtain ⟨x,y,z⟩ := l
  obtain ⟨s,t,w⟩ := r
  refine ⟨by omega, List.pairwise_append.mpr ⟨y,t,?_⟩,?_⟩
  · intro l hl r hr up
    have := (z l hl).1 up; have := (w r hr).2; omega
  · intro m hm
    rcases List.mem_append.mp hm with k|k
    · have := z m k;omega
    · have := w m k;omega

theorem west_join (h : c ≤ d) (r : WProps p i d b u) (l : WProps p i a c v) :
    WProps p i a b (u ++ v) := by
  obtain ⟨x,y,z⟩ := r
  obtain ⟨s,t,w⟩ := l
  refine ⟨by omega, List.pairwise_append.mpr ⟨y,t,?_⟩,?_⟩
  · intro l hl r hr up
    have := (z l hl).1 up; have := (w r hr).2; omega
  · intro m hm
    rcases List.mem_append.mp hm with k|k
    · have := z m k;omega
    · have := w m k;omega

theorem east_signs (s : East p a b u) (i : Nat) : EProps p i a b u := by
  induction s with
  | empty h => exact ⟨h,.nil,by simp⟩
  | join h _ _ hu hv => exact east_join h hu hv
  | node x y z _ _ hu hv =>
    obtain ⟨h,g,t⟩ := east_join (Nat.le_refl _) hu hv
    refine ⟨h, List.pairwise_cons.mpr ⟨?_,g⟩,?_⟩
    · intro m hm up
      have := (t m hm).2
      unfold right hit at up
      split at up <;> split at up <;> omega
    · intro m hm
      rcases List.mem_cons.mp hm with rfl|e
      · unfold right hit
        split <;> split <;> omega
      exact t m e

theorem west_signs (s : West p a b u) (i : Nat) : WProps p i a b u := by
  induction s with
  | empty h => exact ⟨h,.nil,by simp⟩
  | join h _ _ hu hv => exact west_join h hu hv
  | node x y z _ _ hu hv =>
    obtain ⟨h,g,t⟩ := west_join (Nat.le_refl _) hu hv
    refine ⟨h, List.pairwise_cons.mpr ⟨?_,g⟩,?_⟩
    · intro m hm up
      have := (t m hm).2
      unfold left hit at up
      split at up <;> split at up <;> omega
    · intro m hm
      rcases List.mem_cons.mp hm with rfl|e
      · unfold left hit
        split <;> split <;> omega
      exact t m e

theorem peripheral (e : East p a b u) (w : West p c d v) (i : Nat) :
    Valley i (u ++ v) ∧ Valley i (v ++ u) := by
  obtain ⟨_,x,q⟩ := east_signs e i
  obtain ⟨_,y,t⟩ := west_signs w i
  constructor
  · refine List.pairwise_append.mpr ⟨x,y,?_⟩
    intro l hl r hr up
    have := (q l hl).1 up;have := (t r hr).2;omega
  · refine List.pairwise_append.mpr ⟨y,x,?_⟩
    intro l hl r hr up
    have := (t l hl).1 up;have := (q r hr).2;omega

def shift (i : Nat) : List Delta → Int
  | [] => 0
  | x :: xs => x i + shift i xs

theorem shift_join (i : Nat) (x y : List Delta) :
    shift i (x++y) = shift i x + shift i y := by
  induction x with
  | nil => simp [shift]
  | cons x xs ih => simp only [List.cons_append,shift,ih];omega

theorem shift_nonneg (ok : ∀ x ∈ u, 0 ≤ x i) : 0 ≤ shift i u := by
  induction u with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    have := ok x List.mem_cons_self
    have := ih (fun m e => ok m (List.mem_cons_of_mem x e))
    rw [shift];omega

theorem valley_bound (ok : Valley i u) (k : Nat) :
    shift i (u.take k) ≤ max 0 (shift i u) := by
  have dec := List.take_append_drop k u
  have ord := ok
  rw [←dec] at ord
  have split := (List.pairwise_append.mp ord).2.2
  by_cases good : ∀ x ∈ u.take k, x i ≤ 0
  · have aux : ∀ l : List Delta, (∀ x ∈ l, x i ≤ 0) → shift i l ≤ 0 := by
      intro l
      induction l with
      | nil => intro _;exact Int.le_refl _
      | cons x xs ih =>
        intro h
        have := h x List.mem_cons_self
        have := ih (fun m e => h m (List.mem_cons_of_mem x e))
        rw [shift];omega
    have := aux _ good;omega
  have h : ∀ y ∈ u.drop k, 0 ≤ y i := by
    intro y ey
    apply Int.le_of_not_gt
    intro neg
    apply good
    intro x ex
    have := split x ex y ey;omega
  have := shift_nonneg h
  have e := shift_join i (u.take k) (u.drop k)
  rw [dec] at e
  omega

/-- The central gap expands on one of its two sides until the base is
reached. Early stopping is allowed. -/
inductive Center (p : Nat) : Nat → Nat → List Delta → Prop
  | stop {a b} : Center p a b []
  | growL {a b c t} : a < p → p < b → c < a → Center p c b t →
      Center p a b (left p a c b :: t)
  | growR {a b c t} : a < p → p < b → b < c → Center p a c t →
      Center p a b (right p a c b :: t)

theorem center_bound (s : Center p a b u) (i k : Nat) :
    shift i (u.take k) ≤ if a < i ∧ i ≤ b then 0 else 1 := by
  induction s generalizing k with
  | stop =>
    simp only [List.take_nil,shift];split <;> omega
  | growL _ _ _ _ ih =>
    cases k with
    | zero => simp only [List.take_zero,shift];split <;> omega
    | succ k =>
      have := ih k
      simp only [List.take_succ_cons, shift, left, hit]
      split at this <;> split <;> split <;> omega
  | growR _ _ _ _ ih =>
    cases k with
    | zero => simp only [List.take_zero,shift];split <;> omega
    | succ k =>
      have := ih k
      simp only [List.take_succ_cons, shift, right, hit]
      split at this <;> split <;> split <;> omega

theorem take_join (k : Nat) (u v : List Delta) :
    (u++v).take k = u.take k ++ v.take (k-u.length) := by
  induction u generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k => simp [ih,Nat.succ_sub_succ_eq_sub]

theorem ordered_peak {a b : Nat} (central : Center p a b u) (ord : Valley i v)
    (k : Nat) (start fan : Int) (finish : start + shift i (u ++ v) = fan) :
    start + shift i ((u ++ v).take k) ≤ max (start+1) fan := by
  have uc := center_bound central i u.length
  rw [List.take_length] at uc
  have a1 : shift i u ≤ 1 := by split at uc <;> omega
  rw [shift_join] at finish
  rw [take_join,shift_join]
  by_cases small : k ≤ u.length
  · rw [show k-u.length=0 by omega, List.take_zero, shift]
    have t := center_bound central i k
    split at t <;> omega
  rw [List.take_of_length_le (by omega : u.length ≤ k)]
  have := valley_bound ord (k-u.length)
  omega

theorem near_first {x y : Nat} {s : List Delta}
    (central : Center p x y s) (e : East p a b u) (w : West p c d v)
    (i k : Nat) (start fan : Int) (finish : start + shift i (s ++ (u ++ v)) = fan) :
    start + shift i ((s ++ (u ++ v)).take k) ≤ max (start+1) fan :=
  ordered_peak central (peripheral e w i).1 k start fan finish

#print axioms east_signs
#print axioms west_signs
#print axioms peripheral
#print axioms valley_bound
#print axioms center_bound
#print axioms ordered_peak
#print axioms near_first
end FanOrder
