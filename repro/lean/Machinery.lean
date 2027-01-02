import Spines

/-!
One level of the weighted construction. A chunk is a singleton or
a pair of neighboring zero-weight leaves. After packing, decrease each
positive weight by one. Expanding any packed walk costs no rotations.
-/
namespace Paren.Weighted
open Tree Length
variable {α : Type} {w : α → Nat} {p q : Tree (Chunk α)} {h i : Nat}

theorem flat_append (a b : List (Chunk α)) : flat (a ++ b) = flat a ++ flat b := by
  induction a with
  | nil => rfl
  | cons c l ih => cases c <;> simp [flat,ih]

theorem unpack_word (p : Tree (Chunk α)) : word (unpack p) = flat (word p) := by
  induction p with
  | tip c => cases c <;> rfl
  | fork l r il ir => rw [unpack,word,word,flat_append,il,ir]

theorem unpack_cost (p : Tree (Chunk α)) : cost w (unpack p) ≤ cost (wt w) p + 1 := by
  induction p with
  | tip c => cases c <;> simp only [cost,unpack,wt] <;> omega
  | fork l r il ir => rw [unpack,cost,cost]; omega

theorem unpack_step (z : Step p q) : Step (unpack p) (unpack q) := by
  induction z with
  | right => exact .right ..
  | left => exact .left ..
  | underL _ _ ih => exact .underL _ ih
  | underR _ _ ih => exact .underR _ ih

theorem lift (z : Length.Walk (wt w) h i p q) :
    Length.Walk w (h+1) i (unpack p) (unpack q) := by
  induction z with
  | refl e => exact .refl (Nat.le_trans (unpack_cost _) (Nat.succ_le_succ e))
  | cons d e _ ih =>
    exact .cons (Nat.le_trans (unpack_cost _) (Nat.succ_le_succ d)) (unpack_step e) ih

def front : Tree (Chunk α) → List (Chunk α)
  | .tip _ => []
  | .fork s t => word s ++ front t

def last : Tree (Chunk α) → Chunk α
  | .tip x => x
  | .fork _ t => last t

theorem split_last (t : Tree (Chunk α)) : word t = front t ++ [last t] := by
  induction t with
  | tip _ => rfl
  | fork s t _ ih => rw [word,front,last,List.append_assoc,← ih]

/-- The greedy rule looks ahead by only one original letter. -/
theorem stitch (cs : List (Chunk α)) {a b : List (Chunk α)}
    (ca : clean w (cs ++ a)) (cb : clean w b)
    (hd : ∀ x xs, flat b = x :: xs → ∃ ys, flat a = x :: ys) :
    clean w (cs ++ b) := by
  induction cs with
  | nil => exact cb
  | cons c cs ih =>
    cases c with
    | pair x y =>
      simp only [List.cons_append,clean] at ca ⊢
      exact ⟨ca.1,ca.2.1,ih ca.2.2⟩
    | single x =>
      simp only [List.cons_append,clean] at ca ⊢
      refine ⟨?_,ih ca.2⟩
      intro e y ys hy
      rw [flat_append] at hy
      cases u : flat cs with
      | nil =>
        rw [u,List.nil_append] at hy
        obtain ⟨zs,k⟩ := hd _ _ hy
        exact ca.1 e y zs (by rw [flat_append,u,List.nil_append,k])
      | cons z zs =>
        rw [u,List.cons_append] at hy
        cases hy
        exact ca.1 e y (zs ++ flat a) (by rw [flat_append,u,List.cons_append])

def pending (w : α → Nat) (t : Tree (Chunk α)) : Prop :=
  ∃ x, last t = .single x ∧ w x = 0

theorem glue (ca : clean w (word p)) (cb : clean w (word q))
    (bar : pending w p → ∀ y ys, flat (word q) = y :: ys → w y ≠ 0) :
    clean w (word (p ◇ q)) := by
  rw [word,split_last p, List.append_assoc]
  rw [split_last p] at ca
  apply stitch _ ca
  · cases e : last p with
    | single x => exact ⟨fun d => bar ⟨x,e,d⟩,cb⟩
    | pair x y =>
      have tail : ∀ cs : List (Chunk α), clean w (cs ++ [.pair x y]) → w x = 0 ∧ w y = 0 := by
        intro cs
        induction cs with
        | nil => exact fun a => ⟨a.1,a.2.1⟩
        | cons c cs ih =>
          cases c
          · exact fun a => ih a.2
          · exact fun a => ih a.2.2
      rw [e] at ca
      exact ⟨(tail _ ca).1,(tail _ ca).2,cb⟩
  · cases last p <;> simp [flat] <;> grind

/-- Insert a borrowed zero into the last open slot. -/
theorem close (t : Tree (Chunk α)) {x y : α} (e : last t = .single x)
    (dx : w x = 0) (dy : w y = 0) :
    ∃ u : Tree (Chunk α), word u = front t ++ [.pair x y] ∧
      last u = .pair x y ∧ ls u = ls t ∧ cost (wt w) u ≤ cost (wt w) t ∧
      Walk w (cost (wt w) t + 2) (rs t) (unpack t ◇ .tip y) (unpack u) := by
  induction t with
  | tip z =>
    change z = .single x at e
    subst z
    exact ⟨.tip (.pair x y),rfl,rfl,rfl,by simp [cost,wt,dx,dy],
      .refl (by simp [unpack,cost,wt,dx,dy])⟩
  | fork l r _ ih =>
    obtain ⟨u,eu,lu,_,cu,p⟩ := ih e
    have dl := unpack_cost (w:=w) l
    have dr := unpack_cost (w:=w) r
    let H := max (cost (wt w) l) (cost (wt w) r)
    have turn := Length.rot (w:=w) (h:=H+1) (a:=unpack l) (b:=unpack r) (c:=.tip y)
      (by dsimp [H];omega) (by dsimp [H];omega) (by rw [cost,dy];omega)
    refine ⟨l ◇ u,by rw [word,front,eu,List.append_assoc],lu,rfl,by rw [cost,cost];omega,?_⟩
    rw [cost,rs,unpack,unpack]
    exact (turn.thenP ((p.up (k:=H+2) (by dsimp [H];omega)).liftR (c:=unpack l) (by dsimp [H];omega))).pad
      (by omega)

end Paren.Weighted
namespace Paren
#print axioms Weighted.flat_append
#print axioms Weighted.unpack_word
#print axioms Weighted.unpack_cost
#print axioms Weighted.unpack_step
#print axioms Weighted.lift
#print axioms Weighted.split_last
#print axioms Weighted.stitch
#print axioms Weighted.glue
#print axioms Weighted.close
end Paren
