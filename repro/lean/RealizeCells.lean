import CellBound

/-!
A set of prescribed intervals selects a hierarchy of cells whenever
there is at least one ordered tree satisfying it. Positions are numbered
from zero. The index pair (i,j) denotes the leaves i through j-1.
-/
namespace Paren.Protected.CellBound.Realize
open Forced

variable {C : Nat → Nat → Prop} {l r i j k n : Nat} {a b : B}

def Obeys (C : Nat → Nat → Prop) (l r : Nat) (t : B) : Prop :=
  l + sz t = r ∧ ∀ i j, l ≤ i → i < j → j ≤ r → C i j → has (i-l) (j-l) t = true

theorem Obeys.split (e : Obeys C l r (a ◇ b)) :
    Obeys C l (l+sz a) a ∧ Obeys C (l+sz a) r b := by
  have h := e.1
  rw [sz_node] at h
  constructor
  · refine ⟨rfl,?_⟩
    intro i j z d hi p
    have m := e.2 i j z d (by omega) p
    rw [has_left (by omega)] at m
    exact m
  · refine ⟨by omega,?_⟩
    intro i j z d hi p
    have m := e.2 i j (by omega) d hi p
    rw [has_right (by omega) (by omega),Nat.sub_sub,Nat.sub_sub] at m
    exact m

theorem Obeys.separate (e : Obeys C l r (a ◇ b)) (lo : l ≤ i) (ij : i < j)
    (hi : j ≤ r) (mark : C i j) (p : i ≠ l ∨ j ≠ r) :
    j ≤ l+sz a ∨ l+sz a ≤ i := by
  have h := e.1
  rw [sz_node] at h
  by_cases left : j ≤ l+sz a
  · exact Or.inl left
  by_cases right : l+sz a ≤ i
  · exact Or.inr right
  have t := e.2 i j lo ij hi mark
  simp [has, show ¬ j-l ≤ sz a by omega, show ¬sz a ≤ i-l by omega] at t
  omega

/-- A top-level block has its own absolute position. A repeated
attachment shape does not identify labels at different positions. -/
structure Block (C : Nat → Nat → Prop) (n : Nat) where
  lo : Nat
  hi : Nat
  pos : lo < hi
  small : hi - lo < n
  locked : C lo hi ∨ hi = lo+1
  live : ∃ t, Obeys C lo hi t

theorem Block.eq {x y : Block C n} (e : x.lo = y.lo) (f : x.hi = y.hi) : x = y := by
  cases x
  cases y
  simp_all

def region (x : Block C n) := Obeys C x.lo x.hi

inductive Chain : Nat → Nat → List (Block C n) → Prop where
  | nil (i) : Chain i i []
  | cons {x : Block C n} {xs : List (Block C n)} {r : Nat} :
      Chain x.hi r xs → Chain x.lo r (x :: xs)

variable {xs ys : List (Block C n)} {x : Block C n} {s : Tree (Block C n)}

theorem Chain.head (p : Chain l r (x::xs)) : x.lo = l ∧ Chain x.hi r xs := by
  cases p with | cons u => exact ⟨rfl,u⟩

theorem Chain.append (p : Chain l k xs) (q : Chain k r ys) : Chain l r (xs ++ ys) := by
  induction p with
  | nil => exact q
  | cons _ ih => exact .cons (ih q)

theorem Chain.split (p : Chain l r (xs ++ ys)) : ∃ k, Chain l k xs ∧ Chain k r ys := by
  induction xs generalizing l with
  | nil => exact ⟨l,.nil l,p⟩
  | cons x xs ih =>
    have e := p.head
    obtain ⟨k,u,v⟩ := ih e.2
    exact ⟨k,e.1 ▸ .cons u,v⟩

theorem Chain.le (p : Chain l r xs) : l ≤ r := by
  induction p with
  | nil => exact Nat.le_refl _
  | @cons x _ _ _ ih => exact Nat.le_trans (Nat.le_of_lt x.pos) ih

theorem Chain.bounds (p : Chain l r xs) (m : x ∈ xs) : l ≤ x.lo ∧ x.hi ≤ r := by
  induction p with
  | nil => contradiction
  | @cons y ys r p ih =>
    rcases List.mem_cons.mp m with eq|e
    · subst x
      exact ⟨Nat.le_refl _,p.le⟩
    · have t := ih e
      have := y.pos
      omega

theorem Chain.distinct (p : Chain l r xs) : xs.Nodup := by
  induction p with
  | nil => exact .nil
  | @cons x xs r p ih =>
    rw [List.nodup_cons]
    exact ⟨fun m => Nat.not_lt_of_ge (p.bounds m).1 x.pos, ih⟩

def Refines (xs ys : List (Block C n)) : Prop :=
  ∀ x ∈ xs, ∃ y ∈ ys, y.lo ≤ x.lo ∧ x.hi ≤ y.hi

theorem Refines.first {y : Block C n} (m : Refines (x::xs) (y::ys))
    (p : Chain l r (x::xs)) (q : Chain l r (y::ys)) : x.hi ≤ y.hi := by
  obtain ⟨z,w,lo,hi⟩ := m x (by simp)
  rcases List.mem_cons.mp w with e|t
  · subst z; exact hi
  have := p.head.1
  have := q.head.1
  have := y.pos
  have := (q.head.2.bounds t).1
  omega

theorem Refines.rest (m : Refines (x::xs) (x::ys)) (p : Chain x.hi r xs) :
    Refines xs ys := by
  intro u v
  obtain ⟨z,w,lo,hi⟩ := m u (by simp [v])
  rcases List.mem_cons.mp w with e|t
  · subst z
    have := (p.bounds v).1
    have := u.pos
    omega
  · exact ⟨z,t,lo,hi⟩

theorem Chain.unique (p : Chain l r xs) (q : Chain l r ys)
    (f : Refines xs ys) (g : Refines ys xs) : xs = ys := by
  induction xs generalizing l ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have h := g y (by simp); simp at h
  | cons x xs ih =>
    cases ys with
    | nil => have h := f x (by simp); simp at h
    | cons y ys =>
      have e := Block.eq (p.head.1.trans q.head.1.symm)
        (Nat.le_antisymm (f.first p q) (g.first q p))
      subst y
      exact congrArg (List.cons x) (ih p.head.2 q.head.2 (f.rest p.head.2) (g.rest q.head.2))

def Covers (l r : Nat) (xs : List (Block C n)) : Prop :=
  ∀ i j, l ≤ i → i < j → j ≤ r → (C i j ∨ j = i+1) → (i ≠ l ∨ j ≠ r) →
    ∃ x ∈ xs, x.lo ≤ i ∧ j ≤ x.hi

theorem Covers.refines (f : Covers l r ys) (p : Chain l r xs) (len : r-l = n) :
    Refines xs ys := by
  intro x v
  have h := p.bounds v
  have := x.small
  exact f _ _ h.1 x.pos h.2 x.locked (by omega)

def Complete (l r : Nat) (xs : List (Block C n)) : Prop :=
  ∀ i j, l ≤ i → i < j → j ≤ r → (C i j ∨ j = i+1) →
    (r-l < n ∨ i ≠ l ∨ j ≠ r) → ∃ x ∈ xs, x.lo ≤ i ∧ j ≤ x.hi

theorem extract (e : Obeys C l r a) (wide : 1 < n) (le : sz a ≤ n) :
    ∃ s : Tree (Block C n), Chain l r (word s) ∧ Complete l r (word s) ∧ FitsCell region s a := by
  induction a generalizing l r with
  | tip x =>
    cases x
    have h : l+1 = r := e.1
    let y : Block C n := ⟨l,r,by omega,by omega,.inr h.symm,o,e⟩
    exact ⟨.tip y,Chain.cons (x:=y) (.nil r), fun i j s _ t _ _ => ⟨y,by simp [word],s,t⟩,e⟩
  | fork a b ia ib =>
    have h := e.1
    rw [sz_node] at h le
    have pa := pos a
    have pb := pos b
    by_cases mark : r-l < n ∧ C l r
    · let y : Block C n := ⟨l,r,by omega,mark.1,.inl mark.2,a ◇ b,e⟩
      exact ⟨.tip y,Chain.cons (x:=y) (.nil r), fun i j s _ t _ _ => ⟨y,by simp [word],s,t⟩,e⟩
    obtain ⟨u,p,f,lu⟩ := ia e.split.1 (by omega)
    obtain ⟨v,q,g,rv⟩ := ib e.split.2 (by omega)
    refine ⟨u ◇ v,p.append q,?_,lu,rv⟩
    intro i j lo ij hi hC prop
    have pin : i ≠ l ∨ j ≠ r := by
      by_cases eq : i = l ∧ j = r
      · obtain ⟨rfl,rfl⟩ := eq
        rcases hC with z|z
        · exact False.elim (mark ⟨by omega,z⟩)
        · omega
      omega
    have cases : j ≤ l+sz a ∨ l+sz a ≤ i := by
      rcases hC with z|z
      · exact e.separate lo ij hi z pin
      · omega
    rcases cases with left|right
    · obtain ⟨x,m,ok⟩ := f i j lo ij left hC (.inl (by omega))
      exact ⟨x,List.mem_append.mpr (.inl m),ok⟩
    · obtain ⟨x,m,ok⟩ := g i j right ij hi hC (.inl (by omega))
      exact ⟨x,List.mem_append.mpr (.inr m),ok⟩

theorem Chain.single (p : Chain l r ([] : List (Block C n))) : l = r := by cases p; rfl

theorem Chain.wide (p : Chain l r xs) (e : r-l = n) (hp : 0 < n) :
    1 < xs.length := by
  cases p with
  | nil => omega
  | @cons x xs _ p =>
    cases xs with
    | nil =>
      have := x.small
      have := p.single
      omega
    | cons => simp

theorem marked_inside (p : Chain l r (word s)) (f : FitsCell region s a) :
    l + sz a = r ∧ ∀ x ∈ word s, ∀ i j, x.lo ≤ i → i < j → j ≤ x.hi → C i j →
      has (i-l) (j-l) a = true := by
  induction s generalizing a l r with
  | tip x =>
    obtain ⟨eq,d⟩ := p.head
    have end_eq := d.single
    subst r
    change Obeys C x.lo x.hi a at f
    subst l
    refine ⟨f.1,?_⟩
    intro y mem
    simp only [word,List.mem_singleton] at mem
    subst y
    exact f.2
  | fork u v iu iv =>
    cases a with
    | tip => exact False.elim f
    | fork a b =>
      obtain ⟨k,pl,pr⟩ := p.split
      obtain ⟨sa,A⟩ := iu pl f.1
      obtain ⟨sb,B⟩ := iv pr f.2
      refine ⟨by rw [sz_node];omega,?_⟩
      intro x mem i j lo ij hi mark
      rcases List.mem_append.mp mem with m|m
      · have := pl.bounds m
        rw [has_left (by omega)]
        exact A x m i j lo ij hi mark
      · have := pr.bounds m
        rw [has_right (by omega) (by omega),Nat.sub_sub,Nat.sub_sub,sa]
        exact B x m i j lo ij hi mark

theorem whole (a : B) : has 0 (sz a) a = true := by
  cases a with
  | tip u => cases u; rfl
  | fork a b => simp [has]

theorem realize_cell (p : Chain l r xs) (cov : Covers l r xs)
    (len : r-l = n) (wide : 1 < n) :
    Obeys C l r = Cell region xs := by
  funext t
  apply propext
  constructor
  · intro e
    have h := e.1
    obtain ⟨s,chain,f,g⟩ := extract e wide (by omega)
    have sub : Covers l r (word s) := fun i j i1 i2 i3 c z => f i j i1 i2 i3 c (.inr z)
    exact ⟨s,chain.unique p (cov.refines chain len) (sub.refines p len),g⟩
  · rintro ⟨s,e,v⟩
    subst xs
    obtain ⟨size,covered⟩ := marked_inside p v
    refine ⟨size,?_⟩
    intro i j lo ij hi mark
    by_cases ends : i = l ∧ j = r
    · rw [ends.1,ends.2,←size,Nat.sub_self,Nat.add_sub_cancel_left]
      exact whole t
    obtain ⟨x,m,ll,rr⟩ := cov i j lo ij hi (.inl mark) (by omega)
    exact covered x m i j ll ij rr mark

/-- Recursively realize all blocks, including ones with nested constraints.
The measure n is the number of leaves spanned by the current cell. -/
theorem hierarchy (e : Obeys C l r a) :
    ∃ c d q, Hierarchy (Obeys C l r) c d q := by
  suffices ∀ n l r a, r-l = n → Obeys C l r a →
      ∃ c d q, Hierarchy (Obeys C l r) c d q from this _ _ _ _ rfl e
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l r a len ok
    have size := ok.1
    by_cases wide : 1 < n
    · obtain ⟨s,p,f,_⟩ := extract ok wide (by omega)
      have cov : Covers l r (word s) := fun i j i1 i2 i3 c z => f i j i1 i2 i3 c (.inr z)
      rw [realize_cell p cov len wide]
      have subs : ∀ x : Block C n, ∃ c d q, Hierarchy (region x) c d q := by
        intro x
        obtain ⟨u,fit⟩ := x.live
        exact ih _ x.small x.lo x.hi u rfl fit
      let cs := fun x => Classical.choose (subs x)
      let ds := fun x => Classical.choose (Classical.choose_spec (subs x))
      let qs := fun x => Classical.choose (Classical.choose_spec (Classical.choose_spec (subs x)))
      have subcells : ∀ x, Hierarchy (region x) (cs x) (ds x) (qs x) :=
        fun x => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (subs x)))
      exact ⟨_,_,_,Hierarchy.region region s cs ds qs (p.wide len (by omega)) p.distinct subcells⟩
    · have same : Obeys C l r = (fun t => t = o) := by
        funext u
        apply propext
        constructor
        · intro b
          have := b.1
          have := pos u
          exact unit_size (by omega)
        · intro b
          have := pos a
          rw [b,←unit_size (a:=a) (by omega)]
          exact ok
      rw [same]
      exact ⟨0,0,0,.edge⟩

/-- The constraints may be given by any predicate. A witness for all
specified intervals suffices. No supplied dissection or cell decomposition
is required. -/
theorem realize (C : Nat → Nat → Prop) (a : B)
    (valid : ∀ i j, C i j → i < j ∧ j ≤ sz a ∧ Forced.has i j a = true) :
    ∃ c d q, Hierarchy (fun t => sz t = sz a ∧ ∀ i j, C i j → Forced.has i j t = true) c d q := by
  have e : Obeys C 0 (sz a) a :=
    ⟨Nat.zero_add _,fun i j _ _ _ p => (valid i j p).2.2⟩
  have eq : (fun t => sz t = sz a ∧ ∀ i j, C i j → Forced.has i j t = true) =
      Obeys C 0 (sz a) := by
    funext t
    apply propext
    constructor
    · rintro ⟨len,r⟩
      exact ⟨by omega,fun i j _ _ _ p => r i j p⟩
    · rintro ⟨len,r⟩
      exact ⟨by omega,fun i j p => r i j (Nat.zero_le _) (valid i j p).1 (valid i j p).2.1 p⟩
  rw [eq]
  exact hierarchy e


theorem valid_has (e : Forced.has i j a = true) : i < j ∧ j ≤ sz a := by
  induction a generalizing i j with
  | tip u =>
    cases u
    simp [has] at e
    rw [e.1,e.2]
    exact ⟨by decide,Nat.le_refl 1⟩
  | fork x y hx hy =>
    have u := pos x
    have v := pos y
    rw [sz_node]
    rw [has,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with e|e
    · omega
    by_cases p : j ≤ sz x
    · rw [if_pos p] at e
      have := hx e
      omega
    rw [if_neg p] at e
    by_cases q : sz x ≤ i
    · rw [if_pos q] at e
      have := hy e
      omega
    rw [if_neg q] at e
    contradiction

theorem realize_marked (C : Nat → Nat → Prop) (a : B)
    (valid : ∀ i j, C i j → Forced.has i j a = true) :
    ∃ c d q, Hierarchy (fun t => sz t = sz a ∧ ∀ i j, C i j → Forced.has i j t = true) c d q :=
  realize C a (fun i j p => ⟨(valid_has (valid i j p)).1,
    (valid_has (valid i j p)).2,valid i j p⟩)

end Paren.Protected.CellBound.Realize

namespace Paren
#print axioms Protected.CellBound.Realize.Obeys.split
#print axioms Protected.CellBound.Realize.Obeys.separate
#print axioms Protected.CellBound.Realize.Block.eq
#print axioms Protected.CellBound.Realize.Chain.head
#print axioms Protected.CellBound.Realize.Chain.append
#print axioms Protected.CellBound.Realize.Chain.split
#print axioms Protected.CellBound.Realize.Chain.le
#print axioms Protected.CellBound.Realize.Chain.bounds
#print axioms Protected.CellBound.Realize.Chain.distinct
#print axioms Protected.CellBound.Realize.Refines.first
#print axioms Protected.CellBound.Realize.Refines.rest
#print axioms Protected.CellBound.Realize.Chain.unique
#print axioms Protected.CellBound.Realize.Covers.refines
#print axioms Protected.CellBound.Realize.extract
#print axioms Protected.CellBound.Realize.Chain.single
#print axioms Protected.CellBound.Realize.Chain.wide
#print axioms Protected.CellBound.Realize.marked_inside
#print axioms Protected.CellBound.Realize.whole
#print axioms Protected.CellBound.Realize.realize_cell
#print axioms Protected.CellBound.Realize.hierarchy
#print axioms Protected.CellBound.Realize.realize
#print axioms Protected.CellBound.Realize.valid_has
#print axioms Protected.CellBound.Realize.realize_marked
end Paren
