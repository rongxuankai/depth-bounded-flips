import Machinery

/-!
A greedy packing pass on a weighted tree. Only adjacent zeros in the
same run are paired. A final zero may request its neighbor across a cut.
The spine terms in the budget pay for exposing and inserting this leaf.
-/
namespace Paren.Weighted
open Tree Length Protected.CellBound
open scoped Classical
variable {α : Type} {w : α → Nat} {t : Tree α} {p : Tree (Chunk α)}

/-- A positive first leaf pays for an open slot to its left. -/
def startsPos (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: _ => if w x = 0 then 0 else 1

theorem starts_append (l r : Tree α) :
    startsPos w (word l ++ word r) = startsPos w (word l) := by
  cases e : word l with
  | nil => exact False.elim (nonempty _ e)
  | cons => rfl

/-- Only an open last symbol can require a future right-spine insertion. -/
noncomputable def reserve (w : α → Nat) (p : Tree (Chunk α)) : Nat :=
  if pending w p then rs p else 2

theorem reserve_fork (u v : Tree (Chunk α)) :
    reserve w (u ◇ v) ≤ reserve w v + 1 := by
  change (if pending w v then rs v + 1 else 2) ≤ (if pending w v then rs v else 2) + 1
  split <;> omega

theorem reserve_join {u v : Tree (Chunk α)} {r : Tree α}
    (bar : ¬ (pending w u ∧ ∃ y ys, word r = y :: ys ∧ w y = 0))
    (ev : word r = flat (word v)) (lv : ls v ≤ ls r) :
    1 + reserve w (u ◇ v) ≤ reserve w u + ls r + reserve w v + startsPos w (word r) := by
  have inc := reserve_fork (w:=w) u v
  by_cases d : pending w u
  · have pos : startsPos w (word r) = 1 := by
      cases e : word r with
      | nil => exact False.elim (nonempty _ e)
      | cons y ys =>
        have ne : w y ≠ 0 := fun z => bar ⟨d,y,ys,e,z⟩
        simp [startsPos,ne]
    cases r with
    | fork l r => rw [ls]; omega
    | tip x =>
      have closed : ¬ pending w v := by
        rintro ⟨a,h,ha⟩
        cases v with
        | fork l r => rw [ls,ls] at lv; omega
        | tip c =>
          change c = .single a at h
          subst c
          change [x] = [a] at ev
          cases ev
          exact bar ⟨d,x,[],rfl,ha⟩
      have eq : reserve w (u ◇ v) = reserve w v := by
        change (if pending w v then rs v + 1 else 2) = (if pending w v then rs v else 2)
        rw [if_neg closed,if_neg closed]
      omega
  · have : reserve w u = 2 := if_neg d
    omega

def Pass (w : α → Nat) (t : Tree α) : Prop :=
  ∃ (p : Tree (Chunk α)) (i : Nat),
    Walk w (cost w t + 1) i t (unpack p) ∧ clean w (word p) ∧
    cost (wt w) p + 1 ≤ max 1 (cost w t) ∧
    ls p ≤ ls t ∧
    i + ls t + reserve w p + startsPos w (word t) ≤ 3 * total (price w) (word p)

theorem singleton {x : α} (e : word t = [x]) : t = .tip x := by
  cases t with
  | tip y => simp [word] at e; rw [e]
  | fork l r =>
    have := List.length_pos_iff.mpr (nonempty l)
    have := List.length_pos_iff.mpr (nonempty r)
    have := congrArg List.length e
    simp only [word,List.length_append,List.length_cons,List.length_nil] at this
    omega

theorem unit_chunk {x : α} (d : w x = 0)
    (e : flat (word p) = [x]) : pending w p := by
  cases q : word p with
  | nil => exact False.elim (nonempty p q)
  | cons y ys =>
    rw [q] at e
    cases y with
    | pair a b => simp [flat] at e
    | single a =>
      simp only [flat,List.cons.injEq] at e
      have h : ys = [] := by
        cases ys with
        | nil => rfl
        | cons z zs => cases z <;> simp [flat] at e
      rw [h,e.1] at q
      rw [singleton q]
      exact ⟨x,rfl,d⟩

theorem closed_clean {x y : α} (e : last p = .single x) (ok : clean w (word p))
    (dx : w x = 0) (dy : w y = 0) :
    clean w (front p ++ [.pair x y]) := by
  rw [split_last p,e] at ok
  refine stitch _ ok ⟨dx,dy,trivial⟩ ?_
  intro a l eq
  simp only [flat,List.cons.injEq] at eq
  exact ⟨[],by simp [flat,eq.1]⟩

theorem pass (w : α → Nat) (t : Tree α) : Pass w t := by
  suffices ∀ n, ∀ a : Tree α, (word a).length ≤ n → Pass w a from
    this _ t (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a hn
    cases a with
    | tip x =>
      refine ⟨.tip (.single x),0,.refl (Nat.le_succ _),?_,?_,Nat.le_refl _,?_⟩
      · simp [word,clean,flat]
      · rw [cost,cost,wt];omega
      · by_cases d : w x = 0 <;>
          simp [reserve, pending, last, ls, rs, startsPos, word, price, total, d]
    | fork l r =>
      rw [word,List.length_append] at hn
      have pl := List.length_pos_iff.mpr (nonempty l)
      have pr := List.length_pos_iff.mpr (nonempty r)
      let H := max (cost w l) (cost w r)
      have hl : cost w l ≤ H := Nat.le_max_left _ _
      have hr : cost w r ≤ H := Nat.le_max_right _ _
      obtain ⟨u,i,wl,cu,hu,lu,cl⟩ := ih _ (show (word l).length < n by omega) l (Nat.le_refl _)
      have left := wl.up (k:=H+1) (by omega)
      have eu := wl.erase.same
      rw [unpack_word] at eu
      unfold Pass
      rw [cost,word,starts_append,ls]
      by_cases borrow : pending w u ∧ ∃ y ys, word r = y :: ys ∧ w y = 0
      case neg =>
        obtain ⟨v,j,wr,cv,hv,lv,cr⟩ := ih _ (show (word r).length < n by omega) r (Nat.le_refl _)
        have posH : 1 ≤ H := by
          apply Classical.byContradiction; intro z
          apply borrow
          have : ∀ a : Tree α, cost w a ≤ H → ∃ x, a = .tip x ∧ w x = 0 := by
            intro a ha
            cases a with
            | tip x => exact ⟨x,rfl,by rw [cost] at ha;omega⟩
            | fork s t => rw [cost] at ha;omega
          obtain ⟨x,ex,dx⟩ := this l hl
          obtain ⟨y,ey,dy⟩ := this r hr
          exact ⟨unit_chunk dx (by rw [←eu,ex];rfl),y,[],by rw [ey];rfl,dy⟩
        have ev := wr.erase.same
        rw [unpack_word] at ev
        have glued : clean w (word (u ◇ v)) := glue cu cv
          (fun d y ys e z => borrow ⟨d,y,ys,ev.trans e,z⟩)
        have A := (left.liftL (c:=r) (by omega)).thenP
          ((wr.up (k:=H+1) (by omega)).liftR (c:=unpack u) left.erase.stop)
        refine ⟨u ◇ v,i+j,A,glued,?_,?_,?_⟩
        · rw [cost];change _ ≤ max 1 (H+1);omega
        · rw [ls]; omega
        · have := reserve_join borrow ev lv
          rw [word,total_append]
          omega
      obtain ⟨⟨x,ex,dx⟩,y,ys,ey,dy⟩ := borrow
      rw [reserve,if_pos (show pending w u from ⟨x,ex,dx⟩)] at cl
      obtain ⟨a,ea,la,lsa,ca,closeA⟩ := close u ex dx dy
      have cleanA : clean w (word a) := by
        rw [ea];exact closed_clean ex cu dx dy
      have closedA : ¬pending w a := by
        rintro ⟨z,ez,_⟩
        rw [la] at ez
        contradiction
      have charge : total (price w) (word a) = total (price w) (word u) + 1 := by
        rw [ea,split_last u,ex,total_append,total_append]
        simp [total,price,dx]
      have first := left.liftL (c:=r) (by omega)
      cases ys with
      | nil =>
        have rr := singleton ey
        subst r
        refine ⟨a,i+rs u,first.thenP (closeA.up ?_),cleanA,?_,?_,?_⟩
        · omega
        · rw [cost,dy];omega
        · omega
        · rw [reserve,if_neg closedA]
          omega
      | cons z zs =>
        obtain ⟨s,es,hs,sl,_,_,pop⟩ := popFirst (w:=w) ey (by simp)
        have small : (word r).length = (word s).length+1 := by rw [ey,es];rfl
        have ps := List.length_pos_iff.mpr (nonempty s)
        have hard : 1 ≤ cost w r ∧ 1 ≤ ls r := by
          cases r with
          | tip x => simp [word] at ey
          | fork a b => rw [cost,ls];omega
        obtain ⟨v,j,wr,cv,hv,_,cr⟩ := ih _ (show (word s).length < n by omega) s (Nat.le_refl _)
        have du : cost w (unpack u) ≤ H := Nat.le_trans (unpack_cost _) (by omega)
        have ext := (pop.up (k:=H+1) (by omega)).liftR (c:=unpack u) (by omega)
        have turn := (Length.rot (h:=H) (w:=w) (a:=unpack u) (b:=.tip y) (c:=s)
          du (by rw [cost,dy];omega) (by omega)).sym
        have ins := closeA.up (k:=H+1) (by omega)
        have tail := (ins.liftL (c:=s) (by omega)).thenP
          ((wr.up (k:=H+1) (by omega)).liftR (c:=unpack a) ins.erase.stop)
        refine ⟨a ◇ v,_,first.thenP (ext.thenP (turn.thenP tail)),
          glue cleanA cv (fun z => False.elim (closedA z)),?_,?_,?_⟩
        · rw [cost];change _ ≤ max 1 (H+1);omega
        · rw [ls]; omega
        · have := reserve_fork (w:=w) a v
          rw [word,total_append]
          omega

theorem flat_length (cs : List (Chunk α)) : (flat cs).length ≤ 2 * cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih => cases c <;> simp only [flat,List.length_cons] <;> omega

theorem reserve_bound (w : α → Nat) (p : Tree (Chunk α)) (big : 3 ≤ (word p).length) :
    3 ≤ ls p + reserve w p := by
  unfold reserve
  cases p with
  | tip x => simp [word] at big
  | fork l r =>
    cases l <;> cases r <;> simp only [ls, rs] <;> split <;> first | omega | simp [word] at big

theorem shorten {w : α → Nat} (t : Tree α) (big : 5 ≤ (word t).length) :
    ∃ (p : Tree (Chunk α)) (i : Nat), clean w (word p) ∧ cost (wt w) p ≤ cost w t - 1 ∧
      Length.Walk w (cost w t + 1) i t (unpack p) ∧ i + 3 ≤ 3 * total (price w) (word p) := by
  obtain ⟨p,i,g,c,d,l,fee⟩ := pass w t
  have e := g.erase.same
  rw [unpack_word] at e
  rw [e] at big
  have := flat_length (word p)
  have := reserve_bound w p (by omega)
  exact ⟨p,i,c,by omega,g,by omega⟩

end Paren.Weighted
namespace Paren
#print axioms Weighted.starts_append
#print axioms Weighted.reserve_fork
#print axioms Weighted.reserve_join
#print axioms Weighted.singleton
#print axioms Weighted.unit_chunk
#print axioms Weighted.closed_clean
#print axioms Weighted.pass
#print axioms Weighted.flat_length
#print axioms Weighted.reserve_bound
#print axioms Weighted.shorten
end Paren
