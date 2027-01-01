import CellBound

/-!
For a cell with r attachments of heights w, the extra charge is their
sum minus their maximum. In the nested dissection, this term telescopes.
The simultaneous construction transforms each attachment only once.
-/
namespace Paren.Protected.CellBound

variable {α : Type} {G : α → B → Prop} {f g : α → B} {s t : Tree α}
  {w : List α} {a b : B} {P : B → Prop} {h q d c K : Nat}

def WeightedBudget (K : Nat) : Prop :=
  ∀ {α : Type} {w : α → Nat} {s t : Tree α} {h : Nat},
    cost w s ≤ h → cost w t ≤ h → word s = word t →
      Length.Walk w (h+1)
        (K*((word s).length-1 + total w (word s) - ((word s).map w).foldr max 0)) s t

/-- An endpoint-dependent budget measured in units of K. -/
def units (x y : B) := 2*(sz x-1) - max (ht x) (ht y)

theorem units_symm (e : sz a = sz b) : units a b = units b a := by
  unfold units
  rw [e, Nat.max_comm]

theorem units_bound (a b : B) : units a b + ht a ≤ 2*(sz a-1) := by
  have := Tight.htsz a
  unfold units
  omega

theorem total_scale (K : Nat) (u : α → Nat) (xs : List α) :
    total (fun x => K*u x) xs = K * total u xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

theorem weight_max_append (l r : List Nat) :
    (l ++ r).foldr max 0 = max (l.foldr max 0) (r.foldr max 0) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih, Nat.max_assoc]

theorem weight_max_le (z : α → Nat) (xs : List α) :
    (xs.map z).foldr max 0 ≤ total z xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [total, List.map_cons, List.foldr_cons, List.sum_cons] at *
    omega

/-- Accounting for one endpoint, keeping the larger of the two child heights
in the deduction. The first bound accounts for all off-path subtrees. -/
theorem cell_potential (f : α → B) (z r : α → Nat)
    (low : ∀ x, z x ≤ ht (f x))
    (bounded : ∀ x, r x + ht (f x) ≤ 2*(sz (f x)-1)) (s : Tree α) :
    total r (word s) + total z (word s) + 2*(word s).length ≤ 2*sz (plug f s) ∧
    total r (word s) + total z (word s) + 2*(word s).length + ht (plug f s) + 1 ≤
      2*sz (plug f s) + (word s).length + ((word s).map z).foldr max 0 := by
  induction s with
  | tip x =>
    have := low x
    have := bounded x
    have := pos (f x)
    simp only [word, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil, plug]
    omega
  | fork l r il ir =>
    have := List.length_pos_iff.mpr (nonempty l)
    have := List.length_pos_iff.mpr (nonempty r)
    simp only [word, total_append, plug, sz_node, ht_node, List.length_append,
      List.map_append, weight_max_append]
    omega

theorem charge_le (f : α → B) (z r : α → Nat)
    (low : ∀ x, z x ≤ ht (f x))
    (bounded : ∀ x, r x + ht (f x) ≤ 2*(sz (f x)-1)) (s : Tree α) :
    total r (word s) + ((word s).length-1 + total z (word s) -
        ((word s).map z).foldr max 0) + ht (plug f s) ≤ 2*(sz (plug f s)-1) := by
  have e := (cell_potential f z r low bounded s).2
  have := List.length_pos_iff.mpr (nonempty s)
  have := weight_max_le z (word s)
  omega

def Relative (P : B → Prop) (K : Nat) : Prop :=
  ∀ {a b : B} {h : Nat}, P a → P b → ht a ≤ h → ht b ≤ h →
    Link (h+1) P (K * units a b) a b

theorem merge_budget (lin : WeightedBudget K)
    (equal : ∀ x, sz (f x) = sz (g x))
    (size : sz (plug f s) = sz (plug g t))
    (move : ∀ x, Relative (G x) K)
    (okF : ∀ x, G x (f x)) (okJ : ∀ x, G x (g x))
    (ws : word s = w) (wt : word t = w)
    (hs : ht (plug f s) ≤ h) (htg : ht (plug g t) ≤ h) :
    Link (h+1) (Cell G w) (K * units (plug f s) (plug g t)) (plug f s) (plug g t) := by
  let r := fun x => units (f x) (g x)
  let charges := fun x => K * r x
  let m := fun x => if ht (f x) ≤ ht (g x) then f x else g x
  let u := fun x => if ht (f x) ≤ ht (g x) then 0 else charges x
  let v := fun x => if ht (f x) ≤ ht (g x) then charges x else 0
  have split_total : total u w + total v w = K * total r w := by
    rw [←total_scale]
    apply total_add
    intro x
    dsimp [u,v,charges]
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
    · exact (move x (okF x) (okJ x) (by omega) (Nat.le_refl _)).sym
    · exact .refl (Nat.le_succ _) (okJ x)
  obtain ⟨lF,pF⟩ := change u okF good lowF pathsF s
  obtain ⟨lJ,pJ⟩ := change v okJ good lowJ pathsJ t
  let z := fun x => ht (m x)
  have mid := lin (w:=z) (h:=h)
    (by unfold z; rw [←plug_ht]; exact Nat.le_trans lF hs)
    (by unfold z; rw [←plug_ht]; exact Nat.le_trans lJ htg) (ws.trans wt.symm)
  have middle := plug_path good mid
  rw [ws] at pF
  rw [wt] at pJ
  rw [ws,wt] at middle
  have before : Link (h+1) (Cell G w) (total u w) (plug f s) (plug m s) :=
    pF.up (by omega) (fun _ i => ⟨s,ws,i⟩)
  have after : Link (h+1) (Cell G w) (total v w) (plug m t) (plug g t) :=
    pJ.sym.up (by omega) (fun _ i => ⟨t,wt,i⟩)
  have cf := charge_le f z r lowF (fun x => units_bound (f x) (g x)) s
  have cg := charge_le g z r lowJ (fun x => by
    dsimp [r]; rw [units_symm (equal x)]; exact units_bound _ _) t
  rw [ws] at cf
  rw [wt] at cg
  apply ((before.join middle).join after).pad
  rw [Nat.add_right_comm, split_total, ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold units
  omega

theorem Hierarchy.relative (M : Hierarchy P c d q) (lin : WeightedBudget K) :
    Relative P K := by
  induction M with
  | edge =>
    rintro u v h rfl rfl p _
    exact Link.pad (Link.refl (by omega) rfl) (Nat.zero_le _)
  | region G s cells free charges wide nd children ih =>
    rintro u v h ⟨a,ea,fa⟩ ⟨b,eb,fb⟩ hu hv
    have live := fun x => (children x).nonempty
    obtain ⟨F,okF,rfl⟩ := represent live (ea.symm ▸ nd) fa
    obtain ⟨J,okJ,rfl⟩ := represent live (eb.symm ▸ nd) fb
    have M := Hierarchy.region G s cells free charges wide nd children
    exact merge_budget lin
      (fun x => ((children x).size _ (okF x)).trans ((children x).size _ (okJ x)).symm)
      ((M.size _ ⟨a,ea,fa⟩).trans (M.size _ ⟨b,eb,fb⟩).symm)
      ih okF okJ ea eb hu hv

theorem Hierarchy.telescope (M : Hierarchy P c d q) (lin : WeightedBudget K)
    (u : P a) (v : P b) :
    Link (max (ht a) (ht b)+1) P (K*(2*(sz a-1)-max (ht a) (ht b))) a b :=
  M.relative lin u v (Nat.le_max_left _ _) (Nat.le_max_right _ _)

end Paren.Protected.CellBound

namespace Paren
#print axioms Protected.CellBound.units_symm
#print axioms Protected.CellBound.units_bound
#print axioms Protected.CellBound.total_scale
#print axioms Protected.CellBound.weight_max_append
#print axioms Protected.CellBound.weight_max_le
#print axioms Protected.CellBound.cell_potential
#print axioms Protected.CellBound.charge_le
#print axioms Protected.CellBound.merge_budget
#print axioms Protected.CellBound.Hierarchy.relative
#print axioms Protected.CellBound.Hierarchy.telescope
end Paren
