import LinearHeight

/-! ## Exact stabilization at fixed deficit -/
namespace Paren.Tight.Stable
variable {a b : B} {h i j c δ n m : Nat}

def west : B → B
  | .tip _ => o
  | .fork l _ => l

def east : B → B
  | .tip _ => o
  | .fork _ r => r

theorem children (ha : ht a ≤ h+1) : ht (west a) ≤ h ∧ ht (east a) ≤ h := by
  cases a with
  | tip u => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | fork l r => rw [ht_node] at ha;exact ⟨by change ht l ≤ h;omega,by change ht r ≤ h;omega⟩

theorem twice (ha : ht a + 1 ≤ h) : 2*sz a ≤ 2^h := by
  have p := bound (a:=a ◇ a) (h:=h) (by rw [ht_node];omega)
  rw [sz_node] at p
  omega

theorem inside (e : Step a b) (ha : ht a ≤ h+1) (hb : ht b ≤ h+1)
    (dense : 3*2^h < 2*sz a) :
    (Step (west a) (west b) ∧ east a = east b) ∨
    (west a = west b ∧ Step (east a) (east b)) := by
  cases e with
  | right l t r | left l t r =>
    simp only [ht_node] at ha hb
    simp only [sz_node] at dense
    have := twice (a:=l) (h:=h) (by omega)
    have := twice (a:=t) (h:=h) (by omega)
    have := twice (a:=r) (h:=h) (by omega)
    omega
  | underL _ e => exact Or.inl ⟨e,rfl⟩
  | underR _ e => exact Or.inr ⟨rfl,e⟩

/-- No rotation changes the root split. Each move belongs to one of the
two subpaths, and their combined length is bounded by the original budget. -/
theorem separate (p : W (h+1) i a b) (dense : 3*2^h < 2*sz a) :
    ∃ x y, x+y ≤ i ∧ W h x (west a) (west b) ∧ W h y (east a) (east b) := by
  induction p with
  | refl ha =>
    obtain ⟨u,v⟩ := children ha
    exact ⟨0,0,Nat.zero_le _,stay u,stay v⟩
  | cons ha e w ih =>
    obtain ⟨x,y,s,l,r⟩ := ih (by rw [←step_sz e];exact dense)
    obtain ⟨u,v⟩ := children ha
    rcases inside e ha (start w) dense with ⟨f,g⟩ | ⟨f,g⟩
    · exact ⟨x+1,y,by omega,.cons u f l,by rw [g];exact r⟩
    · exact ⟨x,y+1,by omega,by rw [f];exact l,.cons v g r⟩

/-- In any fixed dense split the parent budget can be apportioned to
two uniform child budgets. The proof minimizes twice and needs no choice
of a farthest pair in either child graph. -/
theorem apportion (p : Covers (h+1) (n+m) i) (dense : 3*2^h < 2*(n+m))
    (nl : 0 < n) (nu : n ≤ 2^h) (ml : 0 < m) (mu : m ≤ 2^h) :
    ∃ x y, x+y ≤ i ∧ Covers h n x ∧ Covers h m y := by
  obtain ⟨s,es,hs⟩ := make nl nu
  obtain ⟨t,et,ht'⟩ := make ml mu
  have joint : ∀ (a b l r : B), sz a = n → sz l = m → R h a b → R h l r →
      ∃ x y, x+y ≤ i ∧ W h x a b ∧ W h y l r := by
    intro a b l r ea el u v
    have e : sz (a ◇ l) = n+m := by rw [sz_node,ea,el]
    exact separate (p _ _ e (u.pair v)) (by rw [e];exact dense)
  have cover : Covers h n i := by
    intro a b ea u
    obtain ⟨x,y,z,w,_⟩ := joint a b t t ea et u (rr ht')
    exact w.pad (by omega)
  obtain ⟨j,f,mj⟩ := least_budget _ cover
  have ji := mj i cover
  refine ⟨j,i-j,by omega,f,?_⟩
  intro l r el v
  obtain ⟨x,y,z,_,w⟩ := joint s s l r es el (rr hs) v
  obtain ⟨k,q,mk⟩ := least_budget (A:=fun k => W h k l r) y w
  have ky := mk y w
  have left : Covers h n (i-k) := by
    intro a b ea u
    obtain ⟨x',y',z',g,g'⟩ := joint a b l r ea el u v
    have := mk y' g'
    exact g.pad (by omega)
  have := mj (i-k) left
  exact q.pad (by omega)

theorem descend (margin : 2*δ < 2^h) (p : Covers (h+1) (2^(h+1)-δ) i) :
    Covers h (2^h-δ) i := by
  have eq : 2^(h+1)-δ = 2^h-δ+2^h := by rw [Nat.pow_succ]; omega
  rw [eq] at p
  obtain ⟨x,y,z,l,_⟩ := apportion p (by omega) (by omega) (by omega)
    (Nat.two_pow_pos h) (Nat.le_refl _)
  intro a b e r
  exact (l a b e r).pad (by omega)

theorem distribute {u v : Nat} (q : 2*δ < 2^h) (s : u+v = δ)
    (p : Covers (h+1) (2^(h+1)-δ) i) :
    ∃ x y, x+y ≤ i ∧ Covers h (2^h-u) x ∧ Covers h (2^h-v) y := by
  have e : 2^(h+1)-δ = (2^h-u)+(2^h-v) := by rw [Nat.pow_succ]; omega
  rw [e] at p
  exact apportion p (by omega) (by omega) (by omega) (by omega) (by omega)

/-- A budget valid for the whole deficit at h also works at h+1.
When both children have a positive deficit, their individual deficits
are strictly smaller, so the induction gains back the lost level. -/
theorem ascend (margin : 2*δ < 2^c) (tall : c+δ ≤ h) (p : Covers h (2^h-δ) i) :
    Covers (h+1) (2^(h+1)-δ) i := by
  induction δ using Nat.strongRecOn generalizing h i with
  | ind d ih =>
    intro a b ea r
    have eb := (r_size r).symm.trans ea
    by_cases zero : d=0
    · subst d
      have f := unique_full (st r) (en r) ea eb
      rw [←f]
      exact stay (st r)
    obtain ⟨g,gh⟩ : ∃ g, h = g+1 := ⟨h-1,by omega⟩
    subst h
    have q : 2*d < 2^g := Nat.lt_of_lt_of_le margin
      (Nat.pow_le_pow_right (n:=2) (by decide) (by omega))
    have big : 1 < 2^(g+1+1)-d := by rw [Nat.pow_succ,Nat.pow_succ];omega
    obtain ⟨l,s,rfl⟩ := forked a (by omega)
    obtain ⟨u,v,rfl⟩ := forked b (by omega)
    have dense : 3*2^(g+1) < 2*sz (l ◇ s) := by
      rw [ea,Nat.pow_succ 2 (g+1),Nat.pow_succ 2 g];omega
    have w := (bounded_iff (h:=g+1+1) (a:=l ◇ s) (b:=u ◇ v)).mp
      ((Algo.linked_iff _ _ _).mpr r)
    obtain ⟨x,y,_,left,right⟩ := separate w dense
    have L : R (g+1) l u := left.erase
    have S : R (g+1) s v := right.erase
    rw [sz_node,Nat.pow_succ 2 (g+1)] at ea
    have bl := bound (st L)
    have bs := bound (st S)
    by_cases lfull : sz l = 2^(g+1)
    · have f := unique_full (st L) (en L) lfull ((r_size L).symm.trans lfull)
      rw [←f]
      exact rightW (p s v (by omega) S) (st L)
    by_cases sfull : sz s = 2^(g+1)
    · have f := unique_full (st S) (en S) sfull ((r_size S).symm.trans sfull)
      rw [←f]
      exact leftW (p l u (by omega) L) (st S)
    let a₁ := 2^(g+1)-sz l
    let a₂ := 2^(g+1)-sz s
    have sum : a₁+a₂=d := by unfold a₁ a₂;omega
    have z₁ : a₁<d := by unfold a₂ at sum;omega
    have z₂ : a₂<d := by unfold a₁ at sum;omega
    obtain ⟨j,k,cost,A,B'⟩ := distribute q sum p
    have l' := ih a₁ z₁ (by omega) (by omega) A
    have s' := ih a₂ z₂ (by omega) (by omega) B'
    exact (both (l' l u (by unfold a₁;omega) L) (s' s v (by unfold a₂;omega) S)).pad cost

theorem same_budgets (margin : 2*δ < 2^c) (tall : c+δ ≤ h) (k : Nat) :
    Covers (h+k) (2^(h+k)-δ) i ↔ Covers h (2^h-δ) i := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    have q : 2*δ < 2^(h+k) := Nat.lt_of_lt_of_le margin
      (Nat.pow_le_pow_right (n:=2) (by decide) (by omega))
    exact ⟨fun p => ih.mp (descend q p),fun p => ascend (h:=h+k) margin (by omega) (ih.mpr p)⟩

/-- Fixed vacancies give an exactly constant worst finite distance once
h ≥ c + δ, for any c satisfying 2δ < 2^c. -/
theorem stabilizes (margin : 2*δ < 2^c) :
    ∃ D, ∀ h, c+δ ≤ h → Worst h (2^h-δ) D := by
  have p : Covers (c+δ) (2^(c+δ)-δ) (budget (2^(c+δ)-δ)) := by
    intro a b e r
    rw [←e]
    exact bounded_iff.mp ((Algo.linked_iff _ _ _).mpr r)
  obtain ⟨D,u,v⟩ := least_budget _ p
  refine ⟨D,?_⟩
  intro h tall
  obtain ⟨k,rfl⟩ : ∃ k, h=c+δ+k := ⟨h-(c+δ),by omega⟩
  refine ⟨(same_budgets margin (Nat.le_refl _) _).mpr u,?_⟩
  intro j q
  exact v j ((same_budgets margin (Nat.le_refl _) _).mp q)

end Paren.Tight.Stable


/-! ## Exact partition formula and logarithmic stabilization -/
namespace Paren.Tight.Stable
variable {a b : B} {h i j k c δ : Nat}

abbrev Parts := List (Nat × Nat)

/-- Each pair records a positive number of holes and the worst finite
distance for exactly that deficit in a block of height c. -/
def Valid (c : Nat) (xs : Parts) : Prop :=
  ∀ p ∈ xs, 0 < p.1 ∧ Worst c (2^c-p.1) p.2

def holes : Parts → Nat
  | [] => 0
  | p :: xs => p.1 + holes xs

def bill : Parts → Nat
  | [] => 0
  | p :: xs => p.2 + bill xs

theorem holes_append (xs ys : Parts) : holes (xs++ys) = holes xs + holes ys := by
  induction xs with
  | nil => simp [holes]
  | cons p xs ih => simp [holes,ih,Nat.add_assoc]

theorem bill_append (xs ys : Parts) : bill (xs++ys) = bill xs + bill ys := by
  induction xs with
  | nil => simp [bill]
  | cons p xs ih => simp [bill,ih,Nat.add_assoc]

theorem valid_append (xs ys : Parts) : Valid c (xs++ys) ↔ Valid c xs ∧ Valid c ys := by
  constructor
  · intro p
    exact ⟨fun x hx => p x (List.mem_append.mpr (Or.inl hx)),
      fun y hy => p y (List.mem_append.mpr (Or.inr hy))⟩
  · rintro ⟨u,v⟩ p hp
    exact (List.mem_append.mp hp).elim (u p) (v p)

theorem valid_length {xs : Parts} (p : Valid c xs) : xs.length ≤ holes xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have q : Valid c xs := fun y hy => p y (List.mem_cons_of_mem x hy)
    have := (p x (List.mem_cons_self ..)).1
    have := ih q
    rw [List.length_cons,holes]
    omega

theorem some_worst (h n : Nat) : ∃ D, Worst h n D := by
  have p : Covers h n (budget n) := by
    intro a b e r
    rw [←e]
    exact bounded_iff.mp ((Algo.linked_iff _ _ _).mpr r)
  exact least_budget _ p

/-- Any list of positive deficits fitting the slot count can be placed
under the skeleton. A uniform budget for the whole tree must cover the sum
of the worst distances for all these blocks. -/
theorem repack (k : Nat) (margin : 2*δ < 2^c)
    (p : Covers (c+k) (2^(c+k)-δ) i)
    (xs : Parts) (v : Valid c xs) (e : holes xs = δ) (size : xs.length ≤ 2^k) :
    bill xs ≤ i := by
  induction k generalizing δ i xs with
  | zero =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      rw [List.length_cons,Nat.pow_zero] at size
      have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      have w := (v x (List.mem_cons_self ..)).2
      change x.1 + 0 = δ at e
      rw [Nat.add_zero] at e
      rw [←e] at p
      exact w.2 i p
  | succ k ih =>
    let l := xs.take (2^k)
    let r := xs.drop (2^k)
    have t : l++r = xs := List.take_append_drop _ _
    have total : holes l + holes r = δ := by rw [←holes_append,t,e]
    have ok := (valid_append l r (c:=c)).mp (by rw [t]; exact v)
    have q : 2*δ < 2^(c+k) := Nat.lt_of_lt_of_le margin
      (Nat.pow_le_pow_right (n:=2) (by decide) (by omega))
    obtain ⟨x,y,cost,a,b⟩ := distribute q total p
    have ll : l.length ≤ 2^k := by unfold l;rw [List.length_take];omega
    have rr : r.length ≤ 2^k := by
      rw [Nat.pow_succ] at size
      unfold r
      rw [List.length_drop]
      omega
    have al := ih (by omega) a l ok.1 rfl ll
    have ar := ih (by omega) b r ok.2 rfl rr
    rw [←t,bill_append]
    omega

/-- Cut the tree after k levels. Its non-full blocks give a list
whose charge covers this particular pair. -/
theorem partition_path (k : Nat) (margin : 2*δ < 2^c)
    (ea : sz a = 2^(c+k)-δ) (r : R (c+k) a b) :
    ∃ xs : Parts, Valid c xs ∧ holes xs = δ ∧ xs.length ≤ 2^k ∧ W (c+k) (bill xs) a b := by
  induction k generalizing δ a b with
  | zero =>
    by_cases z : δ=0
    · subst δ
      have f := unique_full (st r) (en r) ea ((r_size r).symm.trans ea)
      rw [←f]
      exact ⟨[],by simp [Valid],rfl,Nat.zero_le _,stay (st r)⟩
    obtain ⟨d,w⟩ := some_worst c (2^c-δ)
    refine ⟨[(δ,d)],?_,rfl,Nat.le_refl 1, w.1 _ _ ea r⟩
    intro p hp
    have eq : p = (δ,d) := by simpa using hp
    subst p
    exact ⟨by change 0 < δ;omega,w⟩
  | succ k ih =>
    have q : 2*δ < 2^(c+k) := Nat.lt_of_lt_of_le margin
      (Nat.pow_le_pow_right (n:=2) (by decide) (by omega))
    change sz a = 2^(c+k+1)-δ at ea
    have eb := (r_size r).symm.trans ea
    have big : 1 < 2^(c+k+1)-δ := by rw [Nat.pow_succ];omega
    obtain ⟨l,s,rfl⟩ := forked a (by omega)
    obtain ⟨u,v,rfl⟩ := forked b (by omega)
    have dense : 3*2^(c+k) < 2*sz (l ◇ s) := by
      rw [ea,Nat.pow_succ 2 (c+k)];omega
    have w := (bounded_iff (h:=c+k+1) (a:=l ◇ s) (b:=u ◇ v)).mp
      ((Algo.linked_iff _ _ _).mpr r)
    obtain ⟨x,y,_,left,right⟩ := separate w dense
    have L : R (c+k) l u := left.erase
    have S : R (c+k) s v := right.erase
    rw [sz_node,Nat.pow_succ 2 (c+k)] at ea
    have bl := bound (st L)
    have bs := bound (st S)
    let d₁ := 2^(c+k)-sz l
    let d₂ := 2^(c+k)-sz s
    have sum : d₁+d₂=δ := by unfold d₁ d₂;omega
    have e₁ : sz l = 2^(c+k)-d₁ := by unfold d₁;omega
    have e₂ : sz s = 2^(c+k)-d₂ := by unfold d₂;omega
    obtain ⟨xs,f,hx,tx,wx⟩ := ih (by omega) e₁ L
    obtain ⟨ys,g,hy,ty,wy⟩ := ih (by omega) e₂ S
    exact ⟨xs++ys,(valid_append _ _).mpr ⟨f,g⟩,by rw [holes_append,hx,hy,sum],
      by rw [List.length_append,Nat.pow_succ];omega,
      by rw [bill_append];exact both wx wy⟩

/-- Exact optimization over partitions of δ into at most 2^k positive
parts. The value of a part u is the worst distance at (c, 2^c-u). -/
theorem partition_formula (k : Nat) (margin : 2*δ < 2^c) :
    Covers (c+k) (2^(c+k)-δ) i ↔
      ∀ xs : Parts, Valid c xs → holes xs = δ → xs.length ≤ 2^k → bill xs ≤ i := by
  constructor
  · exact repack k margin
  · intro p a b ea r
    obtain ⟨xs,v,e,l,w⟩ := partition_path k margin ea r
    exact w.pad (p xs v e l)

theorem uncapped (k : Nat) (margin : 2*δ < 2^c) (slots : δ ≤ 2^k) :
    Covers (c+k) (2^(c+k)-δ) i ↔
      ∀ xs : Parts, Valid c xs → holes xs = δ → bill xs ≤ i := by
  rw [partition_formula k margin]
  constructor
  · intro p xs v e
    have := valid_length v
    exact p xs v e (by omega)
  · intro p xs v e _
    exact p xs v e

/-- As soon as every partition fits, the worst finite distance no
longer changes. Choosing 2^c > 2δ and 2^k ≥ δ gives a logarithmic threshold. -/
theorem log_stabilizes (margin : 2*δ < 2^c) (slots : δ ≤ 2^k) :
    ∃ D, ∀ h, c+k ≤ h → Worst h (2^h-δ) D := by
  obtain ⟨D,u,v⟩ := some_worst (c+k) (2^(c+k)-δ)
  refine ⟨D,?_⟩
  intro h tall
  obtain ⟨j,e⟩ : ∃ j, h=c+j := ⟨h-c,by omega⟩
  have sj : δ ≤ 2^j := Nat.le_trans slots (Nat.pow_le_pow_right (n:=2) (by decide) (by omega))
  rw [e]
  refine ⟨(uncapped j margin sj).mpr ((uncapped k margin slots).mp u),?_⟩
  intro i p
  exact v i ((uncapped k margin slots).mpr ((uncapped j margin sj).mp p))

end Paren.Tight.Stable


/-! ## Decomposing an exact distance query into independent small instances -/
namespace Paren.Tight.Query
open Stable

inductive Plan where
  | done
  | reject
  | block (h : Nat) (a b : B)
  | join (l r : Plan)
  deriving Repr

/-- Total leaf count of the residual source trees. -/
def mass : Plan → Nat
  | .done | .reject => 0
  | .block _ a _ => sz a
  | .join l r => mass l + mass r

/-- Every residual query is a legal pair of equal-sized inputs. -/
def valid : Plan → Prop
  | .done | .reject => True
  | .block h a b => ht a ≤ h ∧ ht b ≤ h ∧ sz a = sz b
  | .join l r => valid l ∧ valid r

def fits : Plan → Nat → Prop
  | .done, _ => True
  | .reject, _ => False
  | .block h a b, i => W h i a b
  | .join l r, i => ∃ j k, j+k ≤ i ∧ fits l j ∧ fits r k

/-- Discard equal subtrees, then recurse only when root rotation is impossible. -/
def reduce : Nat → B → B → Plan
  | 0, _, _ => .done
  | h+1, a,b =>
    if a=b then .done
    else if 2*sz a ≤ 3*2^h then .block (h+1) a b
    else if sz (west a) = sz (west b) then
      .join (reduce h (west a) (west b)) (reduce h (east a) (east b))
    else .reject

/-- No assumption of connectivity. The equivalence preserves every budget. -/
theorem reduce_ok {h : Nat} {a b : B}
    (ha : ht a ≤ h) (hb : ht b ≤ h) (e : sz a=sz b) :
    valid (reduce h a b) ∧ mass (reduce h a b) ≤ 3*(2^h-sz a) ∧
    ∀ i, W h i a b ↔ fits (reduce h a b) i := by
  induction h generalizing a b with
  | zero =>
    have t := bound ha
    have f := pos a
    have eq := (unit_size (a:=a) (by omega)).trans (unit_size (a:=b) (by omega)).symm
    subst b
    exact ⟨True.intro,Nat.zero_le _,fun _ => ⟨fun _ => True.intro,fun _ => stay ha⟩⟩
  | succ h ih =>
    rw [reduce]
    split
    · rename_i eq
      subst b
      exact ⟨True.intro,Nat.zero_le _,fun _ => ⟨fun _ => True.intro,fun _ => stay ha⟩⟩
    split
    · exact ⟨⟨ha,hb,e⟩,by rw [mass,Nat.pow_succ]; omega,fun _ => Iff.rfl⟩
    rename_i dense
    have dd : 3*2^h < 2*sz a := by omega
    have t := Nat.two_pow_pos h
    obtain ⟨l,r,rfl⟩ := forked a (by omega)
    obtain ⟨u,v,rfl⟩ := forked b (by omega)
    rw [ht_node] at ha hb
    rw [sz_node,sz_node] at e
    simp only [west,east]
    split
    · rename_i sameL
      have hl : ht l ≤ h := by omega
      have hr : ht r ≤ h := by omega
      obtain ⟨vl,ml,pl⟩ := ih hl (b:=u) (by omega) sameL
      obtain ⟨vr,mr,pr⟩ := ih hr (b:=v) (by omega) (by omega)
      have := bound hl
      have := bound hr
      refine ⟨⟨vl,vr⟩,?_,?_⟩
      · rw [mass,sz_node,Nat.pow_succ 2 h];omega
      intro i
      constructor
      · intro p
        obtain ⟨x,y,xy,w,z⟩ := separate p dd
        exact ⟨x,y,xy,(pl x).mp w,(pr y).mp z⟩
      · rintro ⟨x,y,xy,w,z⟩
        exact (both ((pl x).mpr w) ((pr y).mpr z)).pad xy
    · rename_i bad
      refine ⟨True.intro,Nat.zero_le _,fun i => ⟨?_,False.elim⟩⟩
      intro p
      obtain ⟨_,_,_,w,_⟩ := separate p dd
      exact bad (same w)

end Paren.Tight.Query

namespace Paren
#print axioms Tight.Stable.inside
#print axioms Tight.Stable.separate
#print axioms Tight.Stable.apportion
#print axioms Tight.Stable.stabilizes
#print axioms Tight.Stable.partition_formula
#print axioms Tight.Stable.uncapped
#print axioms Tight.Stable.log_stabilizes
#print axioms Tight.Query.reduce_ok
end Paren
