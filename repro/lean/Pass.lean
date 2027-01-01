import Machinery

/-!
A greedy packing pass on a weighted tree. Only adjacent zeros in the
same run are paired. A final zero may request its neighbor across a cut.
The spine terms in the budget pay for exposing and inserting this leaf.
-/
namespace Paren.Weighted
open Tree Length
variable {α : Type} {w : α → Nat} {t : Tree α} {p : Tree (Chunk α)}

def Pass (w : α → Nat) (t : Tree α) : Prop :=
  ∃ (p : Tree (Chunk α)) (i : Nat),
    Walk w (cost w t + 1) i t (unpack p) ∧ clean w (word p) ∧
    cost (wt w) p + 1 ≤ max 1 (cost w t) ∧
    (pending w p → rs p ≤ rs t) ∧
    i + ls t + rs t ≤ 2*((word t).length - 1)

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
      refine ⟨.tip (.single x),0,.refl (Nat.le_succ _),?_,?_,fun _ => Nat.le_refl _,?_⟩
      · simp [word,clean,flat]
      · rw [cost,cost,wt];omega
      · simp [ls,rs,word]
    | fork l r =>
      rw [word,List.length_append] at hn
      have pl := List.length_pos_iff.mpr (nonempty l)
      have pr := List.length_pos_iff.mpr (nonempty r)
      let H := max (cost w l) (cost w r)
      have hl : cost w l ≤ H := Nat.le_max_left _ _
      have hr : cost w r ≤ H := Nat.le_max_right _ _
      obtain ⟨u,i,wl,cu,hu,ru,cl⟩ := ih _ (show (word l).length < n by omega) l (Nat.le_refl _)
      have left := wl.up (k:=H+1) (by omega)
      have eu := wl.erase.same
      rw [unpack_word] at eu
      unfold Pass
      rw [cost,word,List.length_append,ls,rs]
      by_cases borrow : pending w u ∧ ∃ y ys, word r = y :: ys ∧ w y = 0
      case neg =>
        obtain ⟨v,j,wr,cv,hv,rv,cr⟩ := ih _ (show (word r).length < n by omega) r (Nat.le_refl _)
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
        · intro k
          have := rv k
          rw [rs];omega
        · omega
      obtain ⟨⟨x,ex,dx⟩,y,ys,ey,dy⟩ := borrow
      specialize ru ⟨x,ex,dx⟩
      obtain ⟨a,ea,la,ca,closeA⟩ := close u ex dx dy
      have cleanA : clean w (word a) := by
        rw [ea];exact closed_clean ex cu dx dy
      have closedA : ¬pending w a := by
        rintro ⟨z,ez,_⟩
        rw [la] at ez
        contradiction
      have first := left.liftL (c:=r) (by omega)
      cases ys with
      | nil =>
        have rr := singleton ey
        subst r
        refine ⟨a,i+rs u,first.thenP (closeA.up ?_),cleanA,?_,fun z => False.elim (closedA z),?_⟩
        · omega
        · rw [cost,dy];omega
        · simp only [rs,word,List.length_cons,List.length_nil];omega
      | cons z zs =>
        obtain ⟨s,es,hs,sl,sr,sr',pop⟩ := popFirst (w:=w) ey (by simp)
        have small : (word r).length = (word s).length+1 := by rw [ey,es];rfl
        have ps := List.length_pos_iff.mpr (nonempty s)
        have hard : 1 ≤ cost w r ∧ 1 ≤ ls r := by
          cases r with
          | tip x => simp [word] at ey
          | fork a b => rw [cost,ls];omega
        obtain ⟨v,j,wr,cv,hv,rv,cr⟩ := ih _ (show (word s).length < n by omega) s (Nat.le_refl _)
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
        · intro k
          have := rv k
          rw [rs];omega
        · omega

theorem shorten {w : α → Nat} (t : Tree α) :
    ∃ p : Tree (Chunk α), clean w (word p) ∧ cost (wt w) p ≤ cost w t - 1 ∧
      Length.Walk w (cost w t + 1) (2*((word t).length-2)) t (unpack p) := by
  obtain ⟨p,i,g,c,d,_,fee⟩ := pass w t
  refine ⟨p,c,by omega,g.pad ?_⟩
  cases t with
  | tip x => simp only [word,List.length_cons,List.length_nil] at fee;omega
  | fork l r => rw [ls,rs] at fee;omega

end Paren.Weighted
namespace Paren
#print axioms Weighted.singleton
#print axioms Weighted.unit_chunk
#print axioms Weighted.closed_clean
#print axioms Weighted.pass
#print axioms Weighted.shorten
end Paren
