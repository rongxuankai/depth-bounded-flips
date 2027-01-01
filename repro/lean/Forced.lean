import FlipLength
/-! Four common diagonals must all be absent at some state within each block. -/
namespace Paren.Forced
open Tight Tight.Replay Tight.Stable
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {a b c : B} {h i k n d : Nat}

/-- The specified interval of non-base sides occurs as a subtree.
Includes the current tree's own interval. Indices are local to this tree. -/
def has (i j : Nat) : B → Bool
  | .tip _ => decide (i = 0 ∧ j = 1)
  | .fork l r => decide (i=0 ∧ j=sz l+sz r) ||
      (if j ≤ sz l then has i j l else if sz l ≤ i then has (i-sz l) (j-sz l) r else false)

def marked (z : Nat) (t : B) : Bool :=
  has z (z+3) t || has (z+1) (z+3) t || has (z+6) (z+8) t || has (z+6) (z+9) t

def four (z : Nat) (t : B) : Bool :=
  has z (z+3) t && has (z+1) (z+3) t && has (z+6) (z+8) t && has (z+6) (z+9) t

-- BEGIN
def startT : B := (((o ◇ (o ◇ o)) ◇ o) ◇ ((o ◇ o) ◇ ((o ◇ o) ◇ o)))
def endT : B := (((o ◇ (o ◇ o)) ◇ (o ◇ o)) ◇ (o ◇ ((o ◇ o) ◇ o)))

def entries : List (B × Nat) := [
  ((((o ◇ (o ◇ o)) ◇ o) ◇ ((o ◇ o) ◇ ((o ◇ o) ◇ o))), 0),
  (((((o ◇ o) ◇ o) ◇ o) ◇ ((o ◇ o) ◇ ((o ◇ o) ◇ o))), 1),
  ((((o ◇ (o ◇ o)) ◇ o) ◇ (((o ◇ o) ◇ (o ◇ o)) ◇ o)), 1),
  (((o ◇ ((o ◇ o) ◇ o)) ◇ ((o ◇ o) ◇ ((o ◇ o) ◇ o))), 1),
  ((((o ◇ (o ◇ o)) ◇ o) ◇ ((o ◇ o) ◇ (o ◇ (o ◇ o)))), 1),
  (((((o ◇ o) ◇ o) ◇ o) ◇ (((o ◇ o) ◇ (o ◇ o)) ◇ o)), 2),
  ((((o ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ ((o ◇ o) ◇ o))), 2),
  (((((o ◇ o) ◇ o) ◇ o) ◇ ((o ◇ o) ◇ (o ◇ (o ◇ o)))), 2),
  (((o ◇ ((o ◇ o) ◇ o)) ◇ (((o ◇ o) ◇ (o ◇ o)) ◇ o)), 2),
  (((o ◇ (o ◇ (o ◇ o))) ◇ ((o ◇ o) ◇ ((o ◇ o) ◇ o))), 2),
  (((o ◇ ((o ◇ o) ◇ o)) ◇ ((o ◇ o) ◇ (o ◇ (o ◇ o)))), 2),
  ((((o ◇ (o ◇ o)) ◇ o) ◇ (((o ◇ o) ◇ o) ◇ (o ◇ o))), 2),
  ((((o ◇ o) ◇ (o ◇ o)) ◇ (((o ◇ o) ◇ (o ◇ o)) ◇ o)), 3),
  (((((o ◇ o) ◇ (o ◇ o)) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ o)), 3),
  ((((o ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ (o ◇ (o ◇ o)))), 3),
  (((((o ◇ o) ◇ o) ◇ o) ◇ (((o ◇ o) ◇ o) ◇ (o ◇ o))), 3),
  (((o ◇ (o ◇ (o ◇ o))) ◇ (((o ◇ o) ◇ (o ◇ o)) ◇ o)), 3),
  (((o ◇ (o ◇ (o ◇ o))) ◇ ((o ◇ o) ◇ (o ◇ (o ◇ o)))), 3),
  (((o ◇ ((o ◇ o) ◇ o)) ◇ (((o ◇ o) ◇ o) ◇ (o ◇ o))), 3),
  ((((o ◇ (o ◇ o)) ◇ o) ◇ ((o ◇ (o ◇ o)) ◇ (o ◇ o))), 3),
  (((((o ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ (o ◇ o))) ◇ o), 4),
  ((((o ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o))) ◇ ((o ◇ o) ◇ o)), 4),
  (((((o ◇ o) ◇ (o ◇ o)) ◇ (o ◇ o)) ◇ (o ◇ (o ◇ o))), 4),
  ((((o ◇ o) ◇ (o ◇ o)) ◇ (((o ◇ o) ◇ o) ◇ (o ◇ o))), 4),
  (((((o ◇ o) ◇ o) ◇ o) ◇ ((o ◇ (o ◇ o)) ◇ (o ◇ o))), 4),
  (((o ◇ (o ◇ (o ◇ o))) ◇ (((o ◇ o) ◇ o) ◇ (o ◇ o))), 4),
  (((o ◇ ((o ◇ o) ◇ o)) ◇ ((o ◇ (o ◇ o)) ◇ (o ◇ o))), 4),
  ((((o ◇ (o ◇ o)) ◇ o) ◇ (o ◇ ((o ◇ o) ◇ (o ◇ o)))), 4),
  (((o ◇ o) ◇ (((o ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ o))), 5),
  ((((o ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o))) ◇ (o ◇ (o ◇ o))), 5),
  (((((o ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ o)) ◇ (o ◇ o)), 5),
  ((((o ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ (o ◇ o)) ◇ (o ◇ o))), 5),
  (((((o ◇ o) ◇ o) ◇ o) ◇ (o ◇ ((o ◇ o) ◇ (o ◇ o)))), 5),
  (((o ◇ (o ◇ (o ◇ o))) ◇ ((o ◇ (o ◇ o)) ◇ (o ◇ o))), 5),
  (((o ◇ ((o ◇ o) ◇ o)) ◇ (o ◇ ((o ◇ o) ◇ (o ◇ o)))), 5),
  (((o ◇ o) ◇ (((o ◇ o) ◇ (o ◇ o)) ◇ (o ◇ (o ◇ o)))), 6),
  (((((o ◇ o) ◇ (o ◇ o)) ◇ (o ◇ (o ◇ o))) ◇ (o ◇ o)), 6),
  ((((o ◇ o) ◇ (o ◇ o)) ◇ (o ◇ ((o ◇ o) ◇ (o ◇ o)))), 6),
  (((o ◇ (o ◇ (o ◇ o))) ◇ (o ◇ ((o ◇ o) ◇ (o ◇ o)))), 6),
  (((((o ◇ o) ◇ (o ◇ o)) ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o))), 7),
  (((((o ◇ o) ◇ (o ◇ o)) ◇ o) ◇ (((o ◇ o) ◇ o) ◇ o)), 8),
  ((((o ◇ o) ◇ ((o ◇ o) ◇ o)) ◇ ((o ◇ o) ◇ (o ◇ o))), 8),
  (((((o ◇ o) ◇ (o ◇ o)) ◇ o) ◇ (o ◇ (o ◇ (o ◇ o)))), 8),
  ((((o ◇ o) ◇ ((o ◇ o) ◇ o)) ◇ (((o ◇ o) ◇ o) ◇ o)), 9),
  (((((o ◇ o) ◇ (o ◇ o)) ◇ o) ◇ ((o ◇ (o ◇ o)) ◇ o)), 9),
  (((o ◇ o) ◇ (((o ◇ o) ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o)))), 9),
  ((((o ◇ o) ◇ (o ◇ (o ◇ o))) ◇ ((o ◇ o) ◇ (o ◇ o))), 9),
  ((((o ◇ o) ◇ ((o ◇ o) ◇ o)) ◇ (o ◇ (o ◇ (o ◇ o)))), 9),
  (((((o ◇ o) ◇ (o ◇ o)) ◇ o) ◇ (o ◇ ((o ◇ o) ◇ o))), 9),
  ((((o ◇ o) ◇ (o ◇ (o ◇ o))) ◇ (((o ◇ o) ◇ o) ◇ o)), 10),
  ((((o ◇ o) ◇ ((o ◇ o) ◇ o)) ◇ ((o ◇ (o ◇ o)) ◇ o)), 10),
  (((o ◇ o) ◇ ((o ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ (o ◇ o)))), 10),
  (((((o ◇ o) ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ (o ◇ o))), 10),
  ((((o ◇ o) ◇ (o ◇ (o ◇ o))) ◇ (o ◇ (o ◇ (o ◇ o)))), 10),
  ((((o ◇ o) ◇ ((o ◇ o) ◇ o)) ◇ (o ◇ ((o ◇ o) ◇ o))), 10),
  (((((o ◇ o) ◇ o) ◇ (o ◇ o)) ◇ (((o ◇ o) ◇ o) ◇ o)), 11),
  ((((o ◇ o) ◇ (o ◇ (o ◇ o))) ◇ ((o ◇ (o ◇ o)) ◇ o)), 11),
  ((((o ◇ (o ◇ o)) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ (o ◇ o))), 11),
  ((((o ◇ o) ◇ o) ◇ ((o ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o)))), 11),
  (((((o ◇ o) ◇ o) ◇ (o ◇ o)) ◇ (o ◇ (o ◇ (o ◇ o)))), 11),
  ((((o ◇ o) ◇ (o ◇ (o ◇ o))) ◇ (o ◇ ((o ◇ o) ◇ o))), 11),
  ((((o ◇ (o ◇ o)) ◇ (o ◇ o)) ◇ (((o ◇ o) ◇ o) ◇ o)), 12),
  (((((o ◇ o) ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ (o ◇ o)) ◇ o)), 12),
  (((o ◇ ((o ◇ o) ◇ (o ◇ o))) ◇ ((o ◇ o) ◇ (o ◇ o))), 12),
  (((o ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o)))), 12),
  ((((o ◇ (o ◇ o)) ◇ (o ◇ o)) ◇ (o ◇ (o ◇ (o ◇ o)))), 12),
  ((((o ◇ o) ◇ o) ◇ (((o ◇ o) ◇ (o ◇ o)) ◇ (o ◇ o))), 12),
  (((((o ◇ o) ◇ o) ◇ (o ◇ o)) ◇ (o ◇ ((o ◇ o) ◇ o))), 12),
  (((o ◇ ((o ◇ o) ◇ (o ◇ o))) ◇ (((o ◇ o) ◇ o) ◇ o)), 13),
  ((((o ◇ (o ◇ o)) ◇ (o ◇ o)) ◇ ((o ◇ (o ◇ o)) ◇ o)), 13),
  ((o ◇ (((o ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ (o ◇ o)))), 13),
  (((o ◇ ((o ◇ o) ◇ (o ◇ o))) ◇ (o ◇ (o ◇ (o ◇ o)))), 13),
  (((o ◇ (o ◇ o)) ◇ (((o ◇ o) ◇ (o ◇ o)) ◇ (o ◇ o))), 13),
  ((((o ◇ (o ◇ o)) ◇ (o ◇ o)) ◇ (o ◇ ((o ◇ o) ◇ o))), 13),
  (((((o ◇ o) ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o))) ◇ (o ◇ o)), 13),
  (((o ◇ ((o ◇ o) ◇ (o ◇ o))) ◇ ((o ◇ (o ◇ o)) ◇ o)), 14),
  (((o ◇ ((o ◇ o) ◇ (o ◇ o))) ◇ (o ◇ ((o ◇ o) ◇ o))), 14),
  ((((o ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ (o ◇ o))) ◇ (o ◇ o)), 14)]
-- END
/-- Independently checked local conditions suffice. No assumption that
the entries are unique or that they exhaust all nine-leaf trees. -/
def localOK (x : B × Nat) : Bool :=
  (decide (x.1 ≠ endT) || decide (13 ≤ x.2)) &&
  (decide (x.2 ≠ 7) || !marked 0 x.1) &&
  (options x.1).all (fun u => decide (4 < ht u) ||
    entries.any (fun y => decide (u = y.1 ∧ y.2 ≤ x.2+1)))

theorem check_entries : entries.all localOK = true := by decide +kernel

theorem short_path : W 5 3 startT endT :=
  (accept (h:=5) (a:=startT) (b:=endT) (xs:=[4,1,2]) (by decide)).1

theorem long_path : W 4 13 startT endT :=
  (accept (h:=4) (a:=startT) (b:=endT) (xs:=[3,2,6,5,6,4,1,2,4,3,4,5,6]) (by decide)).1

theorem next_entry (inA : (a,d) ∈ entries) (e : Step a b) (l : ht b ≤ 4) :
    ∃ v, (b,v) ∈ entries ∧ v ≤ d+1 := by
  have t := List.all_eq_true.mp check_entries _ inA
  simp only [localOK,Bool.and_eq_true] at t
  have u := List.all_eq_true.mp t.2 _ (option_ok.mpr e)
  have n : ¬4 < ht b := by omega
  simp only [n, decide_false, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at u
  obtain ⟨⟨x,v⟩,hx,eq,f⟩ := u
  change b = x at eq
  exact ⟨v,eq.symm ▸ hx,f⟩

/-- A budgeted path subject to any additional state predicate. -/
inductive Route (h : Nat) (P : B → Bool) : Nat → B → B → Prop where
  | refl {u k} : ht u ≤ h → P u = true → Route h P k u u
  | cons {u v w k} : ht u ≤ h → P u = true → Step u v → Route h P k v w →
      Route h P (k+1) u w

variable {P Q : B → Bool}
theorem route_start (p : Route h P i a b) : ht a ≤ h ∧ P a = true := by
  cases p <;> exact ⟨by assumption,by assumption⟩

theorem route_all (p : W h i a b) : Route h (fun _ => true) i a b := by
  induction p with
  | refl d => exact .refl d rfl
  | cons d e _ ih => exact .cons d rfl e ih

theorem entry_end (inA : (a,d) ∈ entries) (eq : a = endT) : 13 ≤ d := by
  have chk := List.all_eq_true.mp check_entries _ inA
  simp only [localOK,Bool.and_eq_true] at chk
  have t := chk.1.1
  simpa [eq] using t

theorem entry_gate (inA : (a,d) ∈ entries) (m : marked 0 a = true) : d ≠ 7 := by
  have chk := List.all_eq_true.mp check_entries _ inA
  simp only [localOK,Bool.and_eq_true] at chk
  have t := chk.1.2
  simpa [m] using t

theorem entry_distance (p : Route 4 P i a b) (init : (a,d) ∈ entries) (eq : b = endT) :
    13 ≤ d+i := by
  induction p generalizing d with
  | refl => have := entry_end init eq; omega
  | cons _ _ e v ih =>
    obtain ⟨r,hr,t⟩ := next_entry init e (route_start v).1
    have := ih hr eq
    omega

theorem entry_break (p : Route 4 (marked 0) i a b) (init : (a,d) ∈ entries)
    (low : d ≤ 6) (eq : b = endT) : False := by
  induction p generalizing d with
  | refl => have := entry_end init eq; omega
  | cons _ _ e v ih =>
    obtain ⟨r,hr,t⟩ := next_entry init e (route_start v).1
    have := entry_gate hr (route_start v).2
    exact ih hr (by omega) eq

/-- Each internal node of the outer skeleton has the same size on both sides.
Neither child can fit two levels below the root. -/
theorem rigid (e : Step a b) (la : ht a ≤ h+1) (lb : ht b ≤ h+1)
    (x : sz (west a) = n) (y : sz (east a) = n) (heavy : 2^h < 2*n) :
    sz (west b) = n ∧ sz (east b) = n ∧
    ((Step (west a) (west b) ∧ east a = east b) ∨
     (west a = west b ∧ Step (east a) (east b))) := by
  cases e with
  | right l m r =>
    simp only [ht_node] at lb
    change sz r = n at y
    have := twice (a:=r) (h:=h) (by omega)
    omega
  | left l m r =>
    simp only [ht_node] at lb
    change sz l = n at x
    have := twice (a:=l) (h:=h) (by omega)
    omega
  | underL _ f => exact ⟨(step_sz f).symm.trans x, y, Or.inl ⟨f,rfl⟩⟩
  | underR _ f => exact ⟨x,(step_sz f).symm.trans y, Or.inr ⟨rfl,f⟩⟩

theorem separate_routes {L R : B → Bool}
    (p : Route (h+1) P i a b) (x : sz (west a) = n) (y : sz (east a) = n)
    (heavy : 2^h < 2*n)
    (guard : ∀ t, sz (west t) = n → sz (east t) = n → P t = true →
      L (west t) = true ∧ R (east t) = true) :
    ∃ u v, u+v ≤ i ∧ Route h L u (west a) (west b) ∧ Route h R v (east a) (east b) := by
  induction p with
  | refl la ha =>
    obtain ⟨f,g⟩ := guard _ x y ha
    obtain ⟨l,r⟩ := children la
    exact ⟨0,0,Nat.zero_le _,.refl l f,.refl r g⟩
  | cons la ha e w ih =>
    obtain ⟨f,g⟩ := guard _ x y ha
    obtain ⟨l,r⟩ := children la
    obtain ⟨x',y',dir⟩ := rigid e la (route_start w).1 x y heavy
    obtain ⟨u,v,uv,pu,pv⟩ := ih x' y'
    rcases dir with ⟨e',d⟩|⟨d,e'⟩
    · exact ⟨u+1,v,by omega,.cons l f e' pu,by rw [d]; exact pv⟩
    · exact ⟨u,v+1,by omega,by rw [d]; exact pu,.cons r g e' pv⟩

def copies : Nat → B → B
  | 0,t => t
  | j+1,t => copies j t ◇ copies j t

theorem width (s : sz a = 9) : sz (copies k a) = 9*2^k := by
  induction k with
  | zero => simpa [copies] using s
  | succ k ih => rw [copies,sz_node,ih,Nat.pow_succ,←Nat.mul_assoc]; omega

theorem tall (s : ht a = 4) : ht (copies k a) = 4+k := by
  induction k with
  | zero => exact s
  | succ k ih => simp only [copies,ht_node,ih,Nat.max_self,Nat.add_assoc]

theorem replicate (p : W h i a b) : W (h+k) (i*2^k) (copies k a) (copies k b) := by
  induction k with
  | zero => simpa [copies] using p
  | succ k ih =>
    rw [copies,copies,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
    exact both ih ih

theorem density (k : Nat) : 2^(4+k) < 2*(9*2^k) := by
  rw [Nat.pow_add]; have := Nat.two_pow_pos k; omega

theorem tight_lower (p : Route (4+k) (fun _ => true) i (copies k startT) (copies k endT)) :
    13*2^k ≤ i := by
  induction k generalizing i with
  | zero =>
    have v := entry_distance (d:=0) p (List.mem_cons_self ..) rfl
    simpa using v
  | succ k ih =>
    rw [copies,copies] at p
    have f : sz (copies k startT) = 9*2^k := width rfl
    obtain ⟨x,y,w,u,v⟩ := separate_routes (L:=fun _ => true) (R:=fun _ => true)
      (h:=4+k) p f f (density k) (fun _ _ _ _ => ⟨rfl,rfl⟩)
    have h1 := ih u
    have h2 := ih v
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega

theorem has_left {j : Nat} (lt : j ≤ sz a) : has i j (a ◇ b) = has i j a := by
  have := pos b
  simp [has,lt,show j ≠ sz a + sz b by omega]

theorem has_right {j : Nat} (lo : sz a ≤ i) (hi : i < j) :
    has i j (a ◇ b) = has (i-sz a) (j-sz a) b := by
  have := pos a
  simp [has,lo,show i ≠ 0 by omega,show ¬j ≤ sz a by omega]

theorem left_marks (l : i+9 ≤ sz a) :
    (marked i (a ◇ b) = marked i a) ∧ (four i (a ◇ b) = four i a) := by
  unfold marked four
  rw [has_left (by omega),has_left (by omega),has_left (by omega),has_left (by omega)]
  exact ⟨rfl,rfl⟩

theorem right_marks (l : sz a ≤ i) :
    (marked i (a ◇ b) = marked (i-sz a) b) ∧ (four i (a ◇ b) = four (i-sz a) b) := by
  unfold marked four
  rw [has_right l (by omega),has_right (by omega) (by omega),has_right (by omega) (by omega),
      has_right (by omega) (by omega)]
  rw [show i+3-sz a = i-sz a+3 by omega,show i+1-sz a = i-sz a+1 by omega,
      show i+6-sz a = i-sz a+6 by omega,show i+8-sz a = i-sz a+8 by omega,
      show i+9-sz a = i-sz a+9 by omega]
  exact ⟨rfl,rfl⟩

theorem marked_L (t : B) (l : i+9 ≤ sz (west t)) (m : marked i t = true) :
    marked i (west t) = true := by
  cases t with
  | tip u => change i+9 ≤ 1 at l; omega
  | fork a b => exact (left_marks (a:=a) (b:=b) l).1.symm.trans m

theorem marked_R (t : B) (l : sz (west t) ≤ i) (m : marked i t = true) :
    marked (i-sz (west t)) (east t) = true := by
  cases t with
  | tip u => simp [marked,has] at m
  | fork a b => exact (right_marks (a:=a) (b:=b) l).1.symm.trans m

theorem endpoint (s : sz a = 9) (ok : four 0 a = true) (block : n < 2^k) :
    four (9*n) (copies k a) = true := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_zero] at block
    rw [show n = 0 by omega];exact ok
  | succ j ih =>
    rw [Nat.pow_succ] at block
    have sz0 : sz (copies j a) = 9*2^j := width s
    rw [copies]
    by_cases e : n < 2^j
    · rw [(left_marks (by omega)).2]
      exact ih e
    · rw [(right_marks (by omega)).2,sz0,←Nat.mul_sub]
      exact ih (by omega)

/-- It is impossible to keep even one of the four marked intervals
present at each step, even if its identity may vary along the path. -/
theorem forced (block : n < 2^k) :
    ¬ Route (4+k) (marked (9*n)) i (copies k startT) (copies k endT) := by
  intro p
  induction k generalizing n i with
  | zero =>
    rw [Nat.pow_zero] at block
    rw [show n=0 by omega] at p
    exact entry_break (d:=0) p (List.mem_cons_self ..) (by decide) rfl
  | succ j ih =>
    rw [copies,copies] at p
    rw [Nat.pow_succ] at block
    have f : sz (copies j startT) = 9*2^j := width rfl
    by_cases small : n < 2^j
    · obtain ⟨_,_,_,u,_⟩ := separate_routes (h:=4+j) (L:=marked (9*n)) (R:=fun _ => true)
        p f f (density j) (fun t x _ h0 => ⟨marked_L t (by omega) h0,rfl⟩)
      exact ih small u
    · have g : ∀ t, sz (west t) = 9*2^j → sz (east t) = 9*2^j → marked (9*n) t = true →
            true = true ∧ marked (9*(n-2^j)) (east t) = true := by
        intro t x _ h0
        have v := marked_R t (by omega) h0
        rw [x,←Nat.mul_sub] at v
        exact ⟨rfl,v⟩
      obtain ⟨_,_,_,_,v⟩ := separate_routes (h:=4+j) (L:=fun _ => true) (R:=marked (9*(n-2^j)))
        p f f (density j) g
      exact ih (by omega) v

/-- Count target intervals (0,5), (3,5), (5,9) modulo translation by nine.
An interval is specified by its start residue and its length. -/
def watch (z m : Nat) : Nat :=
  if (z=0 ∧ m=5) ∨ (z=3 ∧ m=2) ∨ (z=5 ∧ m=4) then 1 else 0

theorem watch_bound (z m : Nat) : watch z m ≤ 1 := by unfold watch; split <;> decide

def score (z : Nat) : B → Nat
  | .tip _ => 0
  | .fork a b => watch z (sz a+sz b) + score z a + score ((z+sz a)%9) b

theorem gain (e : Step a b) (z : Nat) : score z b ≤ score z a+1 := by
  induction e generalizing z with
  | right l m r | left l m r =>
    simp only [score,sz_node,Nat.add_assoc,
      show ((z+sz l)%9+sz m)%9=(z+(sz l+sz m))%9 by
        rw [Nat.mod_add_mod,Nat.add_assoc]]
    have := watch_bound ((z+sz l)%9) (sz m + sz r)
    have := watch_bound z (sz l+sz m)
    omega
  | underL r e ih =>
    simp only [score,step_sz e]
    have := ih z
    omega
  | underR l e ih =>
    simp only [score,step_sz e]
    have := ih ((z+sz l)%9)
    omega

theorem changes (p : W h i a b) : score 0 b ≤ score 0 a+i := by
  induction p with
  | refl => omega
  | cons _ e _ ih => have := gain e 0; omega

theorem scores (s : sz a = 9) (k : Nat) :
    score 0 (copies k a) = score 0 a * 2^k := by
  induction k with
  | zero => simp [copies]
  | succ j ih =>
    rw [copies,score,width s]
    have w : watch 0 (9*2^j + 9*2^j) = 0 := by
      have := Nat.two_pow_pos j
      unfold watch; split <;> omega
    rw [w,Nat.zero_add,Nat.zero_add,Nat.mul_mod_right,ih,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem loose_lower (p : W h i (copies k startT) (copies k endT)) : 3*2^k ≤ i := by
  have f := changes p
  rw [scores (a:=endT) rfl,scores (a:=startT) rfl,
      show score 0 endT = 3 by decide,show score 0 startT = 0 by decide,Nat.zero_mul,Nat.zero_add] at f
  exact f

theorem exact_costs (k : Nat) :
    let s := copies k startT
    let t := copies k endT
    let r := 2^k
    sz s = 9*r ∧ sz t = 9*r ∧ ht s = 4+k ∧ ht t = 4+k ∧
    (∀ i, W (4+k) i s t ↔ 13*r ≤ i) ∧
    (∀ i, W (5+k) i s t ↔ 3*r ≤ i) ∧
    (∀ h i, W h i s t → 3*r ≤ i) ∧
    ∀ j, j < r → four (9*j) s = true ∧ four (9*j) t = true ∧
        ∀ i, ¬Route (4+k) (marked (9*j)) i s t := by
  refine ⟨width rfl,width rfl,tall rfl,tall rfl,?_,?_,?_,?_⟩
  · exact fun _ => ⟨fun p => tight_lower (route_all p),
      fun c => (replicate (k:=k) long_path).pad c⟩
  · exact fun _ => ⟨loose_lower,fun c => (replicate (k:=k) short_path).pad c⟩
  · exact fun _ _ => loose_lower
  · intro j u
    exact ⟨endpoint rfl (by decide) u, endpoint rfl (by decide) u,fun _ => forced u⟩

end Paren.Forced
namespace Paren
#print axioms Forced.check_entries
#print axioms Forced.short_path
#print axioms Forced.long_path
#print axioms Forced.entry_distance
#print axioms Forced.entry_break
#print axioms Forced.rigid
#print axioms Forced.separate_routes
#print axioms Forced.replicate
#print axioms Forced.tight_lower
#print axioms Forced.endpoint
#print axioms Forced.forced
#print axioms Forced.gain
#print axioms Forced.loose_lower
#print axioms Forced.exact_costs
end Paren
