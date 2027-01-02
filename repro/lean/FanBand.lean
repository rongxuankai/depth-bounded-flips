import FanFilter

/-!
Testing a whole band of fan centers. Exit indices are one-based.
Weights are bounded above by M. The end pivots 0 and n have a separate
one-unit correction and do not enter the interior interval theorem.
-/
namespace FanBand

open FanFilter

def Bounded (w : Nat → Nat) (n M : Nat) :=
  ∀ i, 1 ≤ i → i ≤ n → w i ≤ M

/-- At equality exit i is possible as the last exit of the branch,
but a longer branch costs an additional unit at that exit. -/
def stopAt (w : Nat → Nat) (h i : Nat) :=
  if h < w i + i then i-1 else i

def scan (w : Nat → Nat) (h n : Nat) : Nat → Nat → Nat
  | _, 0 => n-1
  | a, m+1 =>
    if h ≤ w a + a then stopAt w h a else scan w h n (a+1) m

def limit (w : Nat → Nat) (h n M : Nat) :=
  let a := max 1 (h-M)
  scan w h n a (min n h + 1 - a)

def cutoff (w : Nat → Nat) (h n L : Nat) :=
  (L = n-1 ∧ ∀ j, 1 ≤ j → j ≤ n → w j + j < h) ∨
  ∃ i, 1 ≤ i ∧ i ≤ n ∧ h ≤ w i + i ∧
    (∀ j, 1 ≤ j → j < i → w j + j < h) ∧ L = stopAt w h i

variable {w : Nat → Nat} {n h M k p : Nat}

theorem scan_spec (w : Nat → Nat) (h n a m : Nat) :
    (scan w h n a m = n-1 ∧ ∀ j, a ≤ j → j < a+m → w j+j < h) ∨
    ∃ i, a ≤ i ∧ i < a+m ∧ h ≤ w i + i ∧
      (∀ j, a ≤ j → j < i → w j+j < h) ∧ scan w h n a m = stopAt w h i := by
  induction m generalizing a with
  | zero => exact .inl ⟨rfl,fun _ _ _ => by omega⟩
  | succ m ih =>
    rw [scan]
    split
    · rename_i b
      exact .inr ⟨a,by omega,by omega,b,fun _ _ _ => by omega,rfl⟩
    · rename_i b
      rcases ih (a+1) with ⟨e,f⟩|⟨i,u,v,g,l,e⟩
      · refine .inl ⟨e,?_⟩
        intro j x y
        by_cases t : j=a
        · subst j; omega
        exact f j (by omega) (by omega)
      · refine .inr ⟨i,by omega,by omega,g,?_,e⟩
        intro j x y
        by_cases t : j=a
        · subst j; omega
        exact l j (by omega) y

theorem first_exit (b : Bounded w n M) (pos : 1 ≤ h) :
    cutoff w h n (limit w h n M) := by
  let a := max 1 (h-M)
  have early : ∀ j, 1 ≤ j → j ≤ n → j < a → w j + j < h := by
    intro j x y z
    have := b j x y
    unfold a at z
    omega
  have low : 1 ≤ a := by unfold a;omega
  have high : a ≤ h := by unfold a;omega
  rcases scan_spec w h n a (min n h+1-a) with ⟨e,f⟩|⟨i,u,v,g,l,e⟩
  · refine .inl ⟨e,?_⟩
    intro j x y
    by_cases t : j < a
    · exact early j x y t
    by_cases nn : n < h
    · exact f j (by omega) (by omega)
    have := f h high (by omega)
    omega
  · refine .inr ⟨i,by omega,by omega,g,?_,e⟩
    intro j x y
    by_cases t : j < a
    · exact early j x (by omega) t
    exact l j (by omega) y

theorem branch_limit (b : Bounded w n M) (pos : 1 ≤ h) (lt : k < n) :
    branchMax w k ≤ h ↔ k ≤ limit w h n M := by
  rw [branch_iff]
  rcases first_exit b pos with ⟨e,f⟩|⟨i,u,v,g,l,e⟩
  · rw [e]
    constructor
    · intro _;omega
    · intro _ j x y
      have := f j x (by omega)
      omega
  rw [e,stopAt]
  constructor
  · intro good
    by_cases t : i ≤ k
    · have := good i u t
      split <;> omega
    split <;> omega
  · intro eligible j x y
    by_cases eq : j=i
    · subst j
      split at eligible <;> omega
    have ji : j < i := by split at eligible <;> omega
    have := l j x ji
    omega

def lo (w : Nat → Nat) (h n M : Nat) :=
  max 1 (n-limit (reverseWeights n w) h n M)
def hi (w : Nat → Nat) (h n M : Nat) :=
  min (n-1) (limit w h n M)

theorem reversed (b : Bounded w n M) : Bounded (reverseWeights n w) n M := by
  intro i x y
  exact b (n+1-i) (by omega) (by omega)

theorem band_iff (b : Bounded w n M) (pos : 1 ≤ h) (l : 1 ≤ p) (r : p < n) :
    fits n p h w = true ↔ lo w h n M ≤ p ∧ p ≤ hi w h n M := by
  rw [fits,decide_eq_true_eq,peakRaw,correction,if_neg (by omega : ¬(p=0 ∨ p=n)),
    Nat.add_zero,Nat.max_le,branch_limit b pos r,
    branch_limit (reversed b) pos (by omega : n-p < n),lo,hi]
  omega

theorem between (b : Bounded w n M) (pos : 1 ≤ h)
    {j k : Nat} (l : 1 ≤ j) (r : k < n) (jp : j ≤ p) (pk : p ≤ k)
    (f : fits n j h w = true) (g : fits n k h w = true) :
    fits n p h w = true := by
  rw [band_iff b pos l (by omega)] at f
  rw [band_iff b pos (by omega) r] at g
  rw [band_iff b pos (by omega) (by omega)]
  omega

theorem branch_floor (w : Nat → Nat) (k : Nat) : k ≤ branchMax w k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => rw [branchMax];omega

/-- The two inexpensive rejection rules for cells and boundary pivots. -/
theorem cap_floor (hr : 2 ≤ n) (hp : p ≤ n) (fit : fits n p h w = true) :
    n ≤ 2*h ∧ ((p=0 ∨ p=n) → n-1 ≤ h) := by
  rw [fits,decide_eq_true_eq,peakRaw,correction] at fit
  have := branch_floor w p
  have := branch_floor (reverseWeights n w) (n-p)
  split at fit <;> omega

/-- A term farther from the pivot than M cannot increase the branch
maximum, since the innermost exit already contributes at least k. -/
theorem radius_iff (b : Bounded w n M) (bound : k ≤ n) (z : Nat) :
    branchMax w k ≤ z ↔
      (1 ≤ k → w k + k ≤ z) ∧
      (∀ i, 1 ≤ i → k-M ≤ i → i < k → w i+i+1 ≤ z) := by
  rw [branch_iff]
  constructor
  · intro f
    constructor
    · intro t;have := f k t (by omega);omega
    · intro i x _ y
      have := f i x (by omega)
      omega
  · rintro ⟨endpoint,near⟩ i x y
    have := endpoint (by omega)
    by_cases eq : i=k
    · subst i;omega
    by_cases close : k-M ≤ i
    · have := near i x close (by omega);omega
    have := b i x (by omega)
    omega

/-- The interior band together with two separately tested boundary
pivots is exactly the set of pivots passing all static exit limits. -/
theorem screen (b : Bounded w n M) (hr : 2 ≤ n) (hp : p ≤ n) :
    (∀ i, 1 ≤ i → i ≤ n → w i + depth n p i ≤ h) ↔
      n ≤ 2*h ∧ ((lo w h n M ≤ p ∧ p ≤ hi w h n M) ∨
        ((p=0 ∨ p=n) ∧ n-1 ≤ h ∧ peakRaw n p w ≤ h+1)) := by
  rw [←fits_iff hr hp w]
  constructor
  · intro good
    obtain ⟨x,y⟩ := cap_floor hr hp good
    refine ⟨x,?_⟩
    by_cases edge : p=0 ∨ p=n
    · rw [fits,decide_eq_true_eq,correction,if_pos edge] at good
      exact .inr ⟨edge,y edge,good⟩
    exact .inl ((band_iff b (by omega) (by omega) (by omega)).mp good)
  · rintro ⟨x,⟨y,z⟩|⟨edge,_,good⟩⟩
    · have l := y
      have r := z
      unfold lo at l
      unfold hi at r
      exact (band_iff b (by omega) (by omega) (by omega)).mpr ⟨y,z⟩
    · rw [fits,decide_eq_true_eq,correction,if_pos edge]
      exact good

#print axioms scan_spec
#print axioms first_exit
#print axioms branch_limit
#print axioms reversed
#print axioms band_iff
#print axioms between
#print axioms branch_floor
#print axioms cap_floor
#print axioms radius_iff
#print axioms screen

end FanBand
