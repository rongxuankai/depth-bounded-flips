import Fixed

/-!
Guarded substitution in a sequence of polygon walks. A candidate records a
certified depth cap and an upper bound on its length. The planner compares
these numbers. Its correctness assumes the walks specified by Certified.
-/
namespace Paren.Polygon

variable {n h j k : Nat} {C : Nat → Nat → Prop} {u v : Cut}

theorem FixedWalk.raiseCap (p : FixedWalk n j C k u v) (le : j ≤ h) :
    FixedWalk n h C k u v := by
  induction p with
  | refl l f d => exact .refl l f (Nat.le_trans d le)
  | cons l f d e _ ih => exact .cons l f (Nat.le_trans d le) e ih

namespace Guard

structure Offer where
  cap : Nat
  budget : Nat
  pivot : Option Nat
  deriving Repr, DecidableEq

structure Stage where
  original : Nat
  candidates : List Offer

/-- Use the original stage on a tie. Offers above the cap are ignored. -/
def select (h k : Nat) : List Offer → Offer
  | [] => ⟨h,k,none⟩
  | a :: xs =>
    let b := select h k xs
    if a.cap ≤ h ∧ a.budget < b.budget then a else b

def Best (h k : Nat) (xs : List Offer) (b : Offer) : Prop :=
  b.cap ≤ h ∧ (b = ⟨h,k,none⟩ ∨ (b ∈ xs ∧ b.budget < k)) ∧
  b.budget ≤ k ∧ ∀ a ∈ xs, a.cap ≤ h → b.budget ≤ a.budget

theorem select_best (h k : Nat) (xs : List Offer) :
    Best h k xs (select h k xs) := by
  induction xs with
  | nil => simp [Best,select]
  | cons a xs ih =>
    obtain ⟨cap,mem,old,least⟩ := ih
    simp only [select]
    split
    · rename_i g
      refine ⟨g.1,.inr ⟨List.mem_cons_self,by omega⟩,by omega,?_⟩
      intro c hc fit
      rcases List.mem_cons.mp hc with rfl | tail
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_lt g.2) (least _ tail fit)
    · rename_i g
      refine ⟨cap,mem.imp_right (fun m => ⟨List.mem_cons_of_mem _ m.1,m.2⟩),old,?_⟩
      intro c hc fit
      rcases List.mem_cons.mp hc with rfl | tail
      · omega
      · exact least _ tail fit

def plan (h : Nat) (ss : List Stage) : List Offer :=
  ss.map (fun s => select h s.original s.candidates)

/-- Each stage has the same two polygon endpoints for all its offers.
Consecutive stages share their intermediate endpoint. -/
inductive Certified (n h : Nat) (C : Nat → Nat → Prop) : List Stage → Cut → Cut → Prop where
  | nil {u} : FixedWalk n h C 0 u u → Certified n h C [] u u
  | cons {s ss u v z} : FixedWalk n h C s.original u v →
      (∀ a ∈ s.candidates, FixedWalk n a.cap C a.budget u v) →
      Certified n h C ss v z → Certified n h C (s :: ss) u z

/-- Keep the cap, prescribed edges and final endpoint. The sum of the
selected budgets never exceeds the sum of the original budgets. -/
theorem safe_substitution {ss : List Stage} (valid : Certified n h C ss u v) :
    FixedWalk n h C ((plan h ss).map Offer.budget).sum u v ∧
    ((plan h ss).map Offer.budget).sum ≤ (ss.map Stage.original).sum := by
  induction valid with
  | nil p => exact ⟨p,Nat.le_refl _⟩
  | @cons s ss u v z old offers _ ih =>
    obtain ⟨cap,mem,le,_⟩ := select_best h s.original s.candidates
    have p : FixedWalk n h C (select h s.original s.candidates).budget u v := by
      rcases mem with eq | ⟨m,_⟩
      · rw [eq];exact old
      · exact (offers _ m).raiseCap cap
    exact ⟨p.join ih.1,Nat.add_le_add le ih.2⟩

/-- The first offer is too deep, the second ties, and the last improves. -/
example : select 4 7 [⟨5,1,some 1⟩,⟨4,7,some 2⟩,⟨3,6,some 3⟩] = ⟨3,6,some 3⟩ := by decide
example : select 4 7 [⟨5,1,some 1⟩,⟨4,7,some 2⟩] = ⟨4,7,none⟩ := by decide

end Guard

end Paren.Polygon

namespace Paren
#print axioms Polygon.FixedWalk.raiseCap
#print axioms Polygon.Guard.select_best
#print axioms Polygon.Guard.safe_substitution
end Paren
