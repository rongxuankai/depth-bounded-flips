import Stability

/-! ## The first three deficits -/
namespace Paren.Tight.Stable
variable {a b : B} {h i δ : Nat}

def levels : Nat → List B
  | 0 => [o]
  | j+1 => o :: (levels j).flatMap (fun l => (levels j).map (fun r => l ◇ r))

theorem in_levels (ha : ht a ≤ h) : a ∈ levels h := by
  induction h generalizing a with
  | zero =>
    have := bound ha
    have := pos a
    rw [unit_size (a:=a) (by omega)]
    exact List.mem_cons_self ..
  | succ j ih =>
    cases a with
    | tip u => cases u;exact List.mem_cons_self ..
    | fork l r =>
      rw [ht_node] at ha
      rw [levels]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨l,ih (by omega),List.mem_map.mpr ⟨r,ih (by omega),rfl⟩⟩)

def firstCost (d : Nat) := if d=3 then 5 else d

def row (d : Nat) := (levels 3).filter (fun t => decide (sz t=8-d))

def tested (d : Nat) : Bool :=
  (row d).all fun l => (row d).all fun r =>
    (! Algo.linked 3 l r) || Replay.test 3 r (firstCost d) l

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem checked (s : δ ≤ 3) : tested δ = true := by
  have : δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem cap3Upper (s : δ ≤ 3) : Covers 3 (8-δ) (firstCost δ) := by
  intro a b e r
  have f := (r_size r).symm.trans e
  have u : a ∈ row δ := List.mem_filter.mpr ⟨in_levels (st r),decide_eq_true e⟩
  have v : b ∈ row δ := List.mem_filter.mpr ⟨in_levels (en r),decide_eq_true f⟩
  have t := checked s
  unfold tested at t
  have w := List.all_eq_true.mp (List.all_eq_true.mp t a u) b v
  rw [(Algo.linked_iff 3 a b).mpr r] at w
  exact Replay.test_iff.mp w

theorem parentCost (u v : Nat) (s : u+v=δ) (small : δ≤3) :
    firstCost u+firstCost v ≤ firstCost δ := by
  unfold firstCost
  split <;> split <;> split <;> omega

/-- The only finite computation is at height three. At larger heights
the root is frozen and the individual deficits add. -/
theorem firstUpper (tall : 3 ≤ h) (s : δ ≤ 3) : Covers h (2^h-δ) (firstCost δ) := by
  induction tall generalizing δ with
  | refl => exact cap3Upper s
  | @step h tall ih =>
    intro a b ea r
    have q : 8 ≤ 2^h := Nat.pow_le_pow_right (n:=2) (by decide) tall
    have eb := (r_size r).symm.trans ea
    rw [Nat.pow_succ] at ea eb
    obtain ⟨l,t,rfl⟩ := forked a (by omega)
    obtain ⟨u,v,rfl⟩ := forked b (by omega)
    have w := (bounded_iff (h:=h+1) (a:=l ◇ t) (b:=u ◇ v)).mp
      ((Algo.linked_iff _ _ _).mpr r)
    obtain ⟨x,y,_,left,right⟩ := separate w (by omega)
    have L : R h l u := left.erase
    have S : R h t v := right.erase
    rw [sz_node] at ea
    have bl := bound (st L)
    have bt := bound (st S)
    have eq : (2^h-sz l)+(2^h-sz t)=δ := by omega
    have g := ih (δ:=2^h-sz l) (by omega) l u (by omega) L
    have f := ih (δ:=2^h-sz t) (by omega) t v (by omega) S
    exact (both g f).pad (parentCost _ _ eq s)

end Paren.Tight.Stable

namespace Paren.Tight.Frame
open Stable Replay

def perf : Nat → B
  | 0 => o
  | k+1 => perf k ◇ perf k

theorem perf_info (k : Nat) : ht (perf k) = k ∧ sz (perf k) = 2^k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp [perf,ih.1,ih.2,Nat.pow_succ,Nat.mul_two]

def pad (t : B) : Nat → B
  | 0 => t
  | k+1 => pad t k ◇ perf (k+3)

def src (k : Nat) := pad first k
def goalTree : B := ((o ◇ o) ◇ (o ◇ o)) ◇ o
def dst (k : Nat) := pad goalTree k

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem five : W 3 5 first goalTree ∧ ¬ W 3 4 first goalTree := by
  have p := accept (a:=first) (b:=goalTree) (h:=3) (xs:=[0,2,0,2,1]) (by decide)
  refine ⟨p.1,?_⟩
  intro q
  have fail : test 3 goalTree 4 first = false := by decide
  have yes := test_iff.mpr q
  rw [fail] at yes
  contradiction

/-- A five-leaf obstruction in a perfect frame of arbitrary height. -/
theorem framed (k : Nat) :
    sz (src k) + 3 = 2^(k+3) ∧ sz (dst k) = sz (src k) ∧
    ht (src k) = k+3 ∧ ht (dst k) = k+3 ∧
    W (k+3) 5 (src k) (dst k) ∧ ¬W (k+3) 4 (src k) (dst k) := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl,rfl,five⟩
  | succ k ih =>
    obtain ⟨s,t,e,f,u,v⟩ := ih
    have z : src (k+1) = src k ◇ perf (k+3) := rfl
    have w : dst (k+1) = dst k ◇ perf (k+3) := rfl
    obtain ⟨l,m⟩ := perf_info (k+3)
    have p := Nat.pow_le_pow_right (n:=2) (by decide) (show 3 ≤ k+3 by omega)
    rw [z,w,show k+1+3 = k+3+1 by omega]
    refine ⟨by rw [sz_node,m,Nat.pow_succ 2 (k+3)];omega,by rw [sz_node,sz_node,t],
      by rw [ht_node,e,l,Nat.max_self],by rw [ht_node,f,l,Nat.max_self],
      leftW u (Nat.le_of_eq l),?_⟩
    intro r
    obtain ⟨i,j,fee,a,_⟩ := separate r (by rw [sz_node,m];omega)
    exact v (a.pad (by omega))

theorem case1021 : sz (src 7) = 1021 ∧ Minimum 10 (src 7) (dst 7) ∧
    ∀ i, W 10 i (src 7) (dst 7) ↔ 5 ≤ i := by
  obtain ⟨s,_,e,_,p,q⟩ := framed 7
  refine ⟨by omega,⟨p.erase,fun _ r => Nat.le_trans (Nat.le_of_eq e.symm) (st r)⟩,?_⟩
  intro i
  refine ⟨fun t => ?_,fun t => p.pad t⟩
  exact Nat.le_of_not_lt (fun j => q (t.pad (by omega)))

end Paren.Tight.Frame

namespace Paren.Tight.Stable
theorem firstWorst {h δ : Nat} (tall : 3 ≤ h) (s : δ ≤ 3) :
    Worst h (2^h-δ) (firstCost δ) := by
  refine ⟨firstUpper tall s,?_⟩
  intro i p
  have q : 8 ≤ 2^h := Nat.pow_le_pow_right (n:=2) (by decide) tall
  unfold firstCost
  split
  · rename_i eq
    subst δ
    obtain ⟨k,rfl⟩ : ∃ k, h=k+3 := ⟨h-3,by omega⟩
    obtain ⟨z,_,_,_,w,v⟩ := Frame.framed k
    have r := p _ _ (by omega) w.erase
    exact Nat.le_of_not_lt (fun t => v (r.pad (by omega)))
  · obtain ⟨D,⟨_,b⟩,low,_⟩ := sharp_order (h:=h) (n:=2^h-δ) (by omega) (by omega)
    have := b i p
    omega

end Paren.Tight.Stable

namespace Paren
#print axioms Tight.Stable.checked
#print axioms Tight.Stable.cap3Upper
#print axioms Tight.Stable.firstUpper
#print axioms Tight.Frame.five
#print axioms Tight.Frame.framed
#print axioms Tight.Frame.case1021
#print axioms Tight.Stable.firstWorst
end Paren
