import Protected

/-!
A prescribed dissection is a hierarchy of polygonal cells.
The children of a cell have distinct position labels, even when they
have equal shapes. The path budget charges each cell only once.
-/
namespace Paren.Protected.CellBound

variable {α : Type} {G : α → B → Prop} {f g : α → B} {s t : Tree α}
  {w : List α} {a b : B} {P : B → Prop} {h q d c : Nat}

def total (u : α → Nat) (xs : List α) := (xs.map u).sum

theorem total_append (u : α → Nat) (xs ys : List α) :
    total u (xs ++ ys) = total u xs + total u ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.cons_append,List.map_cons,List.sum_cons] at *
    omega

theorem total_add {u v z : α → Nat} (e : ∀ x, u x + v x = z x) (xs : List α) :
    total u xs + total v xs = total z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := e x
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem total_sq {u v : α → Nat} (e : ∀ x, u x ≤ (v x)^2) (xs : List α) :
    total u xs ≤ (total v xs)^2 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have d := Nat.add_le_add (e x) ih
    exact Nat.le_trans d (add_sq (Nat.le_refl _))

theorem plug_eq (s : Tree α) (same : ∀ x, x ∈ word s → f x = g x) :
    plug f s = plug g s := by
  induction s with
  | tip x => exact same x (by simp [word])
  | fork l r il ir =>
    rw [plug,plug,il (fun x m => same x (List.mem_append.mpr (.inl m))),
      ir (fun x m => same x (List.mem_append.mpr (.inr m)))]

theorem represent (alive : ∀ x, ∃ u, G x u) (nd : (word s).Nodup)
    (fits : FitsCell G s a) :
    ∃ f, (∀ x, G x (f x)) ∧ plug f s = a := by
  classical
  induction s generalizing a with
  | tip y =>
    refine ⟨fun x => if x = y then a else Classical.choose (alive x),?_,?_⟩
    · intro x
      dsimp only
      split
      · subst x; exact fits
      · exact Classical.choose_spec (alive x)
    · simp [plug]
  | fork l r il ir =>
    cases a with
    | tip x => exact False.elim fits
    | fork u v =>
      rw [word,List.Nodup,List.pairwise_append] at nd
      rw [FitsCell] at fits
      obtain ⟨F,okF,uF⟩ := il nd.1 fits.1
      obtain ⟨J,okJ,vJ⟩ := ir nd.2.1 fits.2
      let H : α → B := fun x => if x ∈ word l then F x else J x
      refine ⟨H,?_,?_⟩
      · intro x
        dsimp [H]
        split
        · exact okF x
        · exact okJ x
      · have L : plug H l = plug F l := plug_eq l (fun x m => if_pos m)
        have R : plug H r = plug J r := plug_eq r (fun x m =>
          if_neg (fun k => nd.2.2 x k x m rfl))
        rw [plug,L,R,uF,vJ]

theorem change (u : α → Nat) (ok : ∀ x, G x (f x)) (goal : ∀ x, G x (g x))
    (low : ∀ x, ht (g x) ≤ ht (f x))
    (paths : ∀ x, Link (ht (f x)+1) (G x) (u x) (f x) (g x)) (s : Tree α) :
    ht (plug g s) ≤ ht (plug f s) ∧
    Link (ht (plug f s)+1) (FitsCell G s) (total u (word s)) (plug f s) (plug g s) := by
  induction s with
  | tip x =>
    simp only [plug,word,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact ⟨low x,paths x⟩
  | fork l r il ir =>
    rw [plug,plug,ht_node,ht_node,word,total_append]
    have left : Link (max (ht (plug f l)) (ht (plug f r))+1+1) (FitsCell G (l ◇ r))
        (total u (word l)) (plug f l ◇ plug f r) (plug g l ◇ plug f r) :=
      il.2.map (fun z => z ◇ plug f r) (fun z e => by rw [ht_node]; omega)
        (fun x => .underL _ x) (fun _ m => ⟨m,plug_ok ok r⟩)
    have right : Link (max (ht (plug f l)) (ht (plug f r))+1+1) (FitsCell G (l ◇ r))
        (total u (word r)) (plug g l ◇ plug f r) (plug g l ◇ plug g r) :=
      ir.2.map (fun z => plug g l ◇ z) (fun z e => by rw [ht_node]; omega)
        (fun x => .underR _ x) (fun _ m => ⟨plug_ok goal l,m⟩)
    exact ⟨by omega,left.join right⟩

/-- Cost in rotations for the complete path and height of its endpoints. -/
def Safe (P : B → Prop) (q : Nat) :=
  ∀ {a b : B} {h : Nat}, P a → P b → ht a ≤ h → ht b ≤ h →
    Link (h+1) P q a b

theorem merge (charges : α → Nat) (move : ∀ x, Safe (G x) (charges x))
    (okF : ∀ x, G x (f x)) (okJ : ∀ x, G x (g x))
    (ws : word s = w) (wt : word t = w)
    (hs : ht (plug f s) ≤ h) (htg : ht (plug g t) ≤ h) :
    Link (h+1) (Cell G w) (total charges w + (w.length-2)^2) (plug f s) (plug g t) := by
  let m := fun x => if ht (f x) ≤ ht (g x) then f x else g x
  let u := fun x => if ht (f x) ≤ ht (g x) then 0 else charges x
  let v := fun x => if ht (f x) ≤ ht (g x) then charges x else 0
  have split_total : total u w + total v w = total charges w := by
    apply total_add
    intro x
    dsimp [u,v]
    split <;> omega
  have good : ∀ x, G x (m x) := by
    intro x; dsimp [m]; split
    · exact okF x
    · exact okJ x
  have lowF : ∀ x, ht (m x) ≤ ht (f x) := by
    intro x; dsimp [m]; split <;> omega
  have lowJ : ∀ x, ht (m x) ≤ ht (g x) := by
    intro x; dsimp [m]; split <;> omega
  have pathsF : ∀ x, Link (ht (f x)+1) (G x) (u x) (f x) (m x) := by
    intro x; dsimp [m,u]; split
    · exact .refl (Nat.le_succ _) (okF x)
    · exact move x (okF x) (okJ x) (Nat.le_refl _) (by omega)
  have pathsJ : ∀ x, Link (ht (g x)+1) (G x) (v x) (g x) (m x) := by
    intro x; dsimp [m,v]; split
    · exact move x (okJ x) (okF x) (Nat.le_refl _) (by omega)
    · exact .refl (Nat.le_succ _) (okJ x)
  obtain ⟨lF,pF⟩ := change u okF good lowF pathsF s
  obtain ⟨lJ,pJ⟩ := change v okJ good lowJ pathsJ t
  have mid := Length.bounded (w:=fun x => ht (m x)) (h:=h)
    (by rw [←plug_ht]; exact Nat.le_trans lF hs)
    (by rw [←plug_ht]; exact Nat.le_trans lJ htg) (ws.trans wt.symm)
  have middle := plug_path good mid
  rw [ws] at pF
  rw [wt] at pJ
  rw [ws,wt] at middle
  have before : Link (h+1) (Cell G w) (total u w) (plug f s) (plug m s) :=
    pF.up (by omega) (fun _ i => ⟨s,ws,i⟩)
  have after : Link (h+1) (Cell G w) (total v w) (plug m t) (plug g t) :=
    pJ.sym.up (by omega) (fun _ i => ⟨t,wt,i⟩)
  exact ((before.join middle).join after).pad (by omega)

theorem cell_safe (charges : α → Nat) (alive : ∀ x, ∃ u, G x u)
    (move : ∀ x, Safe (G x) (charges x)) (nd : w.Nodup) :
    Safe (Cell G w) (total charges w + (w.length-2)^2) := by
  rintro u v h ⟨s,ws,fitU⟩ ⟨t,wt,fitV⟩ hu hv
  obtain ⟨F,okF,rfl⟩ := represent alive (ws.symm ▸ nd) fitU
  obtain ⟨J,okJ,rfl⟩ := represent alive (wt.symm ▸ nd) fitV
  exact merge charges move okF okJ ws wt hu hv

/-- The three indices count cells, free diagonals, and the sum of squared
numbers of free diagonals per cell. A cell with m non-base sides contributes
one cell, m-2 freely flippable diagonals and a budget of (m-2)^2. -/
inductive Hierarchy : (B → Prop) → Nat → Nat → Nat → Prop where
  | edge : Hierarchy (fun a => a = o) 0 0 0
  | region {α : Type} (G : α → B → Prop) (s : Tree α)
      (cells free charge : α → Nat) (wide : 1 < (word s).length)
      (distinct : (word s).Nodup)
      (children : ∀ x, Hierarchy (G x) (cells x) (free x) (charge x)) :
      Hierarchy (Cell G (word s)) (total cells (word s) + 1)
        (total free (word s) + ((word s).length-2))
        (total charge (word s) + ((word s).length-2)^2)

theorem Hierarchy.face (M : Hierarchy P c d q) : Face P := by
  induction M with
  | edge => exact .edge
  | region G s _ _ _ wide _ _ ih => exact .region G s wide ih

theorem Hierarchy.nonempty (M : Hierarchy P c d q) : ∃ a, P a := by
  obtain ⟨a,ok,_⟩ := face_safe M.face
  exact ⟨a,ok⟩

theorem Hierarchy.safe (M : Hierarchy P c d q) : Safe P q := by
  induction M with
  | edge =>
    rintro u v h rfl rfl p _
    exact .refl (by omega) rfl
  | region G s _ _ charges _ nd children ih =>
    exact cell_safe charges (fun x => (children x).nonempty) ih nd

theorem Hierarchy.bound (M : Hierarchy P c d q) : q ≤ d^2 := by
  induction M with
  | edge => exact Nat.zero_le _
  | region G s cells free charges wide nd children ih =>
    have small := total_sq ih (word s)
    exact Nat.le_trans (Nat.add_le_add_right small _) (add_sq (Nat.le_refl _))

theorem count (cells free : α → Nat)
    (sizes : ∀ x u, G x u → sz u = cells x + free x + 1) (e : FitsCell G s a) :
    sz a = total cells (word s) + total free (word s) + (word s).length := by
  induction s generalizing a with
  | tip x =>
    simp only [word,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.length_cons,List.length_nil]
    exact sizes x a e
  | fork l r il ir =>
    cases a with
    | tip x => exact False.elim e
    | fork u v =>
      rw [FitsCell] at e
      have L := il e.1
      have R := ir e.2
      rw [sz_node,word,List.length_append,total_append,total_append]
      omega

theorem Hierarchy.size (M : Hierarchy P c d q) : ∀ u, P u → sz u = c+d+1 := by
  induction M with
  | edge =>
    rintro u rfl
    exact sz_o
  | region G s cells free charges wide nd children ih =>
    rintro u ⟨t,e,ok⟩
    have r := count cells free ih ok
    rw [e] at r
    omega

/-- The cap is one above the larger endpoint height. For a dissection
there is one protected diagonal per non-root cell. -/
theorem by_cells (M : Hierarchy P c d q) (u : P a) (v : P b) :
    Link (max (ht a) (ht b)+1) P q a b ∧ q ≤ (sz a - 2 - (c-1))^2 := by
  refine ⟨M.safe u v (Nat.le_max_left _ _) (Nat.le_max_right _ _),?_⟩
  by_cases zero : c = 0
  · cases M with
    | edge => exact Nat.zero_le _
    | region => omega
  · have eq := M.size a u
    have width : sz a - 2 - (c-1) = d := by omega
    rw [width]
    exact M.bound

theorem by_free_diagonals (M : Hierarchy P c d q) (u : P a) (v : P b) :
    Link (max (ht a) (ht b)+1) P ((sz a - 2 - (c-1))^2) a b :=
  (by_cells M u v).1.pad (by_cells M u v).2

end Paren.Protected.CellBound

namespace Paren
#print axioms Protected.CellBound.total_append
#print axioms Protected.CellBound.total_add
#print axioms Protected.CellBound.total_sq
#print axioms Protected.CellBound.plug_eq
#print axioms Protected.CellBound.represent
#print axioms Protected.CellBound.change
#print axioms Protected.CellBound.merge
#print axioms Protected.CellBound.cell_safe
#print axioms Protected.CellBound.Hierarchy.face
#print axioms Protected.CellBound.Hierarchy.nonempty
#print axioms Protected.CellBound.Hierarchy.safe
#print axioms Protected.CellBound.Hierarchy.bound
#print axioms Protected.CellBound.count
#print axioms Protected.CellBound.Hierarchy.size
#print axioms Protected.CellBound.by_cells
#print axioms Protected.CellBound.by_free_diagonals
end Paren
