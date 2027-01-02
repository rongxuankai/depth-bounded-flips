import Std

/-!
A cell has vertices 0,...,r in boundary order, base [0,r] and exit
[i-1,i] for each i = 1,...,r. All subtractions here are in Nat.
-/

namespace FanFilter

/-- Count the successful tests among j = 0,...,n-1. -/
def tally (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n + (if f n then 1 else 0)

/-- The spoke [p,j] is internal and separates the given exit from the base. -/
def separates (r p i j : Nat) : Bool :=
  decide (min p j + 1 < max p j ∧ ¬(min p j = 0 ∧ max p j = r) ∧
          min p j < i ∧ i ≤ max p j)

/-- Count the first triangle and one triangle per separating diagonal. -/
def depth (r p i : Nat) := 1 + tally (separates r p i) (r+1)

def correction (r p : Nat) := if p = 0 ∨ p = r then 1 else 0

def raw (r p i : Nat) :=
  if i ≤ p then min (i+1) p else min (r-i+2) (r-p)

theorem interval (f : Nat → Bool) (a b n : Nat)
    (h : ∀ j, j < n → (f j = true ↔ a ≤ j ∧ j < b)) :
    tally f n = min b n - a := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally, ih (fun j hj => h j (by omega))]
    have step := h n (by omega)
    by_cases le : b ≤ n
    · rw [Nat.min_eq_left le, Nat.min_eq_left (by omega : b ≤ n+1), if_neg (by
        intro h'; have := step.mp h'; omega)]
      omega
    · rw [Nat.min_eq_right (by omega : n ≤ b), Nat.min_eq_right (by omega : n+1 ≤ b)]
      by_cases h₀ : a ≤ n
      · rw [if_pos (step.mpr ⟨h₀,by omega⟩)];omega
      · rw [if_neg (fun e => h₀ (step.mp e).1)];omega

theorem depth_add {r p i : Nat} (hr : 2 ≤ r) (hp : p ≤ r)
    (hi : 1 ≤ i) (hi' : i ≤ r) :
    depth r p i + correction r p = raw r p i := by
  unfold depth raw correction
  by_cases side : i ≤ p
  · rw [if_pos side]
    rw [interval (separates r p i) (if p = r then 1 else 0) (min i (p-1)) (r+1)]
    · split <;> split <;> omega
    · intro j hj
      simp only [separates, decide_eq_true_eq]
      by_cases jle : j ≤ p
      · rw [Nat.min_eq_right jle, Nat.max_eq_left jle]
        split <;> omega
      · rw [Nat.min_eq_left (by omega : p ≤ j), Nat.max_eq_right (by omega : p ≤ j)]
        split <;> omega
  · rw [if_neg side]
    rw [interval (separates r p i) (max i (p+2)) (if p = 0 then r else r+1) (r+1)]
    · split <;> split <;> omega
    · intro j hj
      simp only [separates, decide_eq_true_eq]
      by_cases jle : j ≤ p
      · rw [Nat.min_eq_right jle, Nat.max_eq_left jle]
        split <;> omega
      · rw [Nat.min_eq_left (by omega : p ≤ j), Nat.max_eq_right (by omega : p ≤ j)]
        split <;> omega

theorem closed_form {r p i : Nat} (hr : 2 ≤ r) (hp : p ≤ r)
    (hi : 1 ≤ i) (hi' : i ≤ r) :
    depth r p i = raw r p i - correction r p := by
  have := depth_add hr hp hi hi'
  omega

/-- A prefix table for attachment heights w, indexed from one. -/
def prefixMax (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => max (prefixMax w k) (w (k+1) + (k+1) + 1)

def branchMax (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => max (prefixMax w k) (w (k+1) + (k+1))

def reverseWeights (r : Nat) (w : Nat → Nat) (j : Nat) := w (r+1-j)

def peakRaw (r p : Nat) (w : Nat → Nat) :=
  max (branchMax w p) (branchMax (reverseWeights r w) (r-p))

def fits (r p h : Nat) (w : Nat → Nat) :=
  decide (peakRaw r p w ≤ h + correction r p)

theorem prefix_iff (w : Nat → Nat) (k H : Nat) :
    prefixMax w k ≤ H ↔ ∀ i, 1 ≤ i → i ≤ k → w i + i + 1 ≤ H := by
  induction k with
  | zero =>
    rw [prefixMax]
    exact ⟨fun _ _ u v => by omega,fun _ => Nat.zero_le _⟩
  | succ k ih =>
    rw [prefixMax,Nat.max_le,ih]
    constructor
    · intro t i u v
      by_cases a : i = k+1
      · subst i;exact t.2
      exact t.1 i u (by omega)
    · intro f
      exact ⟨fun i u v => f i u (by omega), f (k+1) (by omega) (by omega)⟩

theorem branch_iff (w : Nat → Nat) (k H : Nat) :
    branchMax w k ≤ H ↔ ∀ i, 1 ≤ i → i ≤ k → w i + min (i+1) k ≤ H := by
  cases k with
  | zero =>
    rw [branchMax]
    exact ⟨fun _ _ u v => by omega,fun _ => Nat.zero_le _⟩
  | succ k =>
    rw [branchMax,Nat.max_le,prefix_iff]
    constructor
    · intro t i u v
      by_cases a : i = k+1
      · subst i;have := t.2; omega
      have := t.1 i u (by omega)
      omega
    · intro f
      constructor
      · intro i u v
        have := f i u (by omega)
        omega
      · have := f (k+1) (by omega) (by omega)
        omega

theorem peak_iff {r p : Nat} (hp : p ≤ r) (w : Nat → Nat) (H : Nat) :
    peakRaw r p w ≤ H ↔ ∀ i, 1 ≤ i → i ≤ r → w i + raw r p i ≤ H := by
  rw [peakRaw,Nat.max_le,branch_iff,branch_iff]
  constructor
  · intro t i u v
    unfold raw
    by_cases g : i ≤ p
    · rw [if_pos g]
      exact t.1 i u g
    rw [if_neg g]
    have q := t.2 (r+1-i) (by omega) (by omega)
    rw [reverseWeights,show r+1-(r+1-i)=i by omega,
        show r+1-i+1=r-i+2 by omega] at q
    exact q
  · intro f
    constructor
    · intro i u v
      have q := f i u (by omega)
      rw [raw,if_pos v] at q
      exact q
    · intro j u v
      have q := f (r+1-j) (by omega) (by omega)
      rw [raw,if_neg (by omega : ¬ r+1-j ≤ p),
          show r-(r+1-j)+2=j+1 by omega] at q
      exact q

/-- A successful filter is equivalent to the fan state itself fitting
all weighted exit limits. The formula does not certify any intermediate
states of the paths to or from the fan. -/
theorem fits_iff {r p h : Nat} (hr : 2 ≤ r) (hp : p ≤ r) (w : Nat → Nat) :
    fits r p h w = true ↔ ∀ i, 1 ≤ i → i ≤ r → w i + depth r p i ≤ h := by
  simp only [fits, decide_eq_true_eq, peak_iff hp]
  constructor <;> intro f i u v <;> have := f i u v <;>
    have := depth_add hr hp u v <;> omega

/-- A rejected pivot rules out every cap-feasible route passing through
that fan with these attachments, independently of the order of its flips.
The states record local exit depths. -/
theorem reject {r p h : Nat} (hr : 2 ≤ r) (hp : p ≤ r)
    {w : Nat → Nat} (bad : fits r p h w = false)
    (states : List (Nat → Nat))
    (legal : ∀ t ∈ states, ∀ i, 1 ≤ i → i ≤ r → w i + t i ≤ h) :
    depth r p ∉ states := by
  intro mem
  have yes := (fits_iff (h:=h) hr hp w).mpr (legal _ mem)
  rw [bad] at yes
  contradiction

#print axioms interval
#print axioms depth_add
#print axioms closed_form
#print axioms prefix_iff
#print axioms branch_iff
#print axioms peak_iff
#print axioms fits_iff
#print axioms reject
end FanFilter
