import General

/-!
Nested common cells with prescribed integer costs at the boundary.
The leaf word stores the costs, including repeats, in exit order. Distinct
attachment identifiers are required locally. "mass" is additive at forks.
-/
namespace Paren.Channels
open Protected.CellBound (total total_append total_add total_scale WeightedBudget weighted_six
  weight_max_append weight_max_le)
abbrev E := Tree Nat
def depth (a : E) := cost id a
theorem depth_node (a b : E) : depth (a ◇ b) = max (depth a) (depth b) + 1 := rfl

def mass (a : E) := 2*(word a).length + total id (word a)
theorem mass_node (a b : E) : mass (a ◇ b) = mass a + mass b := by
  simp only [mass, word, List.length_append, total_append]
  omega

theorem enough (a : E) : depth a + 2 ≤ mass a := by
  induction a with
  | tip x => simp [depth, cost, mass, word, total, Nat.add_comm]
  | fork l r il ir =>
    rw [depth_node, mass_node]
    omega

inductive Link (h : Nat) (P : E → Prop) : Nat → E → E → Prop where
  | refl {a} : depth a ≤ h → P a → Link h P 0 a a
  | flip {a b} : depth a ≤ h → P a → Step a b → depth b ≤ h → P b → Link h P 1 a b
  | join {a b c i j} : Link h P i a b → Link h P j b c → Link h P (i+j) a c
  | pad {a b i j} : Link h P i a b → i ≤ j → Link h P j a b

variable {h k i j : Nat} {a b c : E} {P Q : E → Prop}

theorem Link.erase (p : Link h P i a b) : Length.Walk (id : Nat → Nat) h i a b := by
  induction p with
  | refl d _ => exact .refl d
  | flip d _ s e _ => exact .cons d s (.refl e)
  | join _ _ r l => exact r.thenP l
  | pad _ e r => exact r.pad e

theorem Link.sym (p : Link h P i a b) : Link h P i b a := by
  induction p with
  | refl d u => exact .refl d u
  | flip d u s e v => exact .flip e v s.sym d u
  | join _ _ x y => exact (y.join x).pad (by omega)
  | pad _ e r => exact r.pad e

theorem Link.map (p : Link h P i a b) (f : E → E)
    (d : ∀ t, depth t ≤ h → depth (f t) ≤ k)
    (s : ∀ {t u}, Step t u → Step (f t) (f u))
    (g : ∀ t, P t → Q (f t)) : Link k Q i (f a) (f b) := by
  induction p with
  | refl e u => exact .refl (d _ e) (g _ u)
  | flip e u x l v => exact .flip (d _ e) (g _ u) (s x) (d _ l) (g _ v)
  | join _ _ r l => exact r.join l
  | pad _ e r => exact r.pad e

theorem Link.up (p : Link h P i a b) (l : h ≤ k) (g : ∀ t, P t → Q t) :
    Link k Q i a b := p.map id (fun _ e => Nat.le_trans e l) (fun x => x) g

variable {α : Type} {G : α → E → Prop} {f : α → E} {s t : Tree α}

def plug (f : α → E) : Tree α → E
  | .tip x => f x
  | .fork l r => plug f l ◇ plug f r

def FitsCell (G : α → E → Prop) : Tree α → E → Prop
  | .tip x, a => G x a
  | .fork l r, .fork a b => FitsCell G l a ∧ FitsCell G r b
  | .fork _ _, .tip _ => False

def Cell (G : α → E → Prop) (w : List α) (a : E) :=
  ∃ s, word s = w ∧ FitsCell G s a

theorem plug_ht (f : α → E) (s : Tree α) :
    depth (plug f s) = cost (fun x => depth (f x)) s := by
  induction s with
  | tip x => rfl
  | fork l r il ir => rw [plug,depth_node,il,ir,cost]

theorem plug_ok (v : ∀ x, G x (f x)) (s : Tree α) : FitsCell G s (plug f s) := by
  induction s with
  | tip x => exact v x
  | fork l r il ir => exact ⟨il,ir⟩

theorem plug_step (f : α → E) (p : Step s t) : Step (plug f s) (plug f t) := by
  induction p with
  | right l m r => exact .right (plug f l) (plug f m) (plug f r)
  | left l m r => exact .left (plug f l) (plug f m) (plug f r)
  | underL c _ i => exact .underL (plug f c) i
  | underR c _ i => exact .underR (plug f c) i

theorem plug_path (v : ∀ x, G x (f x))
    (p : Length.Walk (fun x => depth (f x)) h i s t) :
    Link h (Cell G (word t)) i (plug f s) (plug f t) := by
  induction p with
  | refl e => exact (.refl (by rw [plug_ht]; exact e) ⟨_,rfl,plug_ok v _⟩ : Link h (Cell G _) 0 _ _).pad (Nat.zero_le _)
  | cons e x p u =>
    have d := p.erase.start
    apply Link.pad (Link.join (Link.flip (by rw [plug_ht]; exact e)
      ⟨_,x.same.trans p.erase.same,plug_ok v _⟩ (plug_step f x)
      (by rw [plug_ht]; exact d) ⟨_,p.erase.same,plug_ok v _⟩) u)
    omega

variable {α : Type} {G : α → E → Prop} {f g : α → E} {s t : Tree α}
  {w : List α} {a b : E} {P : E → Prop} {h q d c : Nat}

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
      let H : α → E := fun x => if x ∈ word l then F x else J x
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
    (low : ∀ x, depth (g x) ≤ depth (f x))
    (paths : ∀ x, Link (depth (f x)+1) (G x) (u x) (f x) (g x)) (s : Tree α) :
    depth (plug g s) ≤ depth (plug f s) ∧
    Link (depth (plug f s)+1) (FitsCell G s) (total u (word s)) (plug f s) (plug g s) := by
  induction s with
  | tip x =>
    simp only [plug,word,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact ⟨low x,paths x⟩
  | fork l r il ir =>
    rw [plug,plug,depth_node,depth_node,word,total_append]
    have left : Link (max (depth (plug f l)) (depth (plug f r))+1+1) (FitsCell G (l ◇ r))
        (total u (word l)) (plug f l ◇ plug f r) (plug g l ◇ plug f r) :=
      il.2.map (fun z => z ◇ plug f r) (fun z e => by rw [depth_node]; omega)
        (fun x => .underL _ x) (fun _ m => ⟨m,plug_ok ok r⟩)
    have right : Link (max (depth (plug f l)) (depth (plug f r))+1+1) (FitsCell G (l ◇ r))
        (total u (word r)) (plug g l ◇ plug f r) (plug g l ◇ plug g r) :=
      ir.2.map (fun z => plug g l ◇ z) (fun z e => by rw [depth_node]; omega)
        (fun x => .underR _ x) (fun _ m => ⟨plug_ok goal l,m⟩)
    exact ⟨by omega,left.join right⟩

/-- Cost in rotations for the complete path and height of its endpoints. -/
def Safe (P : E → Prop) (q : Nat) :=
  ∀ {a b : E} {h : Nat}, P a → P b → depth a ≤ h → depth b ≤ h →
    Link (h+1) P q a b

theorem merge (charges : α → Nat) (move : ∀ x, Safe (G x) (charges x))
    (okF : ∀ x, G x (f x)) (okJ : ∀ x, G x (g x))
    (ws : word s = w) (wt : word t = w)
    (hs : depth (plug f s) ≤ h) (htg : depth (plug g t) ≤ h) :
    Link (h+1) (Cell G w) (total charges w + (w.length-2)^2) (plug f s) (plug g t) := by
  let m := fun x => if depth (f x) ≤ depth (g x) then f x else g x
  let u := fun x => if depth (f x) ≤ depth (g x) then 0 else charges x
  let v := fun x => if depth (f x) ≤ depth (g x) then charges x else 0
  have split_total : total u w + total v w = total charges w := by
    apply total_add
    intro x
    dsimp [u,v]
    split <;> omega
  have good : ∀ x, G x (m x) := by
    intro x; dsimp [m]; split
    · exact okF x
    · exact okJ x
  have lowF : ∀ x, depth (m x) ≤ depth (f x) := by
    intro x; dsimp [m]; split <;> omega
  have lowJ : ∀ x, depth (m x) ≤ depth (g x) := by
    intro x; dsimp [m]; split <;> omega
  have pathsF : ∀ x, Link (depth (f x)+1) (G x) (u x) (f x) (m x) := by
    intro x; dsimp [m,u]; split
    · exact .refl (Nat.le_succ _) (okF x)
    · exact move x (okF x) (okJ x) (Nat.le_refl _) (by omega)
  have pathsJ : ∀ x, Link (depth (g x)+1) (G x) (v x) (g x) (m x) := by
    intro x; dsimp [m,v]; split
    · exact move x (okJ x) (okF x) (Nat.le_refl _) (by omega)
    · exact .refl (Nat.le_succ _) (okJ x)
  obtain ⟨lF,pF⟩ := change u okF good lowF pathsF s
  obtain ⟨lJ,pJ⟩ := change v okJ good lowJ pathsJ t
  have mid := Length.bounded (w:=fun x => depth (m x)) (h:=h)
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


inductive Family : (E → Prop) → Nat → Prop where
  | edge (i : Nat) : Family (fun t => t = Tree.tip i) 0
  | region {α : Type} (G : α → E → Prop) (s : Tree α) (charges : α → Nat)
      (wide : 1 < (word s).length) (nd : (word s).Nodup)
      (children : ∀ x, Family (G x) (charges x)) :
      Family (Cell G (word s)) (total charges (word s) + ((word s).length-2)^2)

theorem Family.nonempty (M : Family P q) : ∃ a, P a := by
  induction M with
  | edge i => exact ⟨_, rfl⟩
  | region G s charges wide nd children ih =>
    exact ⟨plug (fun x => Classical.choose (ih x)) s, s, rfl,
      plug_ok (fun x => Classical.choose_spec (ih x)) s⟩

theorem Family.safe (M : Family P q) : Safe P q := by
  induction M with
  | edge =>
    rintro u v h rfl rfl p _
    exact .refl (by omega) rfl
  | region G s charges _ nd children ih =>
    exact cell_safe charges (fun x => (children x).nonempty) ih nd

theorem Family.equal (M : Family P q) (u : P a) (v : P b) : mass a = mass b := by
  have e := (M.safe u v (Nat.le_max_left _ _) (Nat.le_max_right _ _)).erase.erase.same
  unfold mass
  rw [e]

variable {K : Nat}

def units (x y : E) := (mass x-2) - max (depth x) (depth y)

theorem units_symm (e : mass a = mass b) : units a b = units b a := by
  unfold units
  rw [e, Nat.max_comm]

theorem units_bound (a b : E) : units a b + depth a ≤ (mass a-2) := by
  have := enough a
  unfold units
  omega

theorem cell_potential (f : α → E) (z r : α → Nat)
    (low : ∀ x, z x ≤ depth (f x))
    (bounded : ∀ x, r x + depth (f x) ≤ (mass (f x)-2)) (s : Tree α) :
    total r (word s) + total z (word s) + 2*(word s).length ≤ mass (plug f s) ∧
    total r (word s) + total z (word s) + 2*(word s).length + depth (plug f s) + 1 ≤
      mass (plug f s) + (word s).length + ((word s).map z).foldr max 0 := by
  induction s with
  | tip x =>
    have := low x
    have := bounded x
    have := enough (f x)
    simp only [word, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil, plug]
    omega
  | fork l r il ir =>
    have := List.length_pos_iff.mpr (nonempty l)
    have := List.length_pos_iff.mpr (nonempty r)
    simp only [word, total_append, plug, mass_node, depth_node, List.length_append,
      List.map_append, weight_max_append]
    omega

theorem charge_le (f : α → E) (z r : α → Nat)
    (low : ∀ x, z x ≤ depth (f x))
    (bounded : ∀ x, r x + depth (f x) ≤ (mass (f x)-2)) (s : Tree α) :
    total r (word s) + ((word s).length-1 + total z (word s) -
        ((word s).map z).foldr max 0) + depth (plug f s) ≤ (mass (plug f s)-2) := by
  have e := (cell_potential f z r low bounded s).2
  have := List.length_pos_iff.mpr (nonempty s)
  have := weight_max_le z (word s)
  omega

def Relative (P : E → Prop) (K : Nat) : Prop :=
  ∀ {a b : E} {h : Nat}, P a → P b → depth a ≤ h → depth b ≤ h →
    Link (h+1) P (K * units a b) a b

theorem merge_budget (lin : WeightedBudget K)
    (equal : ∀ x, mass (f x) = mass (g x))
    (size : mass (plug f s) = mass (plug g t))
    (move : ∀ x, Relative (G x) K)
    (okF : ∀ x, G x (f x)) (okJ : ∀ x, G x (g x))
    (ws : word s = w) (wt : word t = w)
    (hs : depth (plug f s) ≤ h) (htg : depth (plug g t) ≤ h) :
    Link (h+1) (Cell G w) (K * units (plug f s) (plug g t)) (plug f s) (plug g t) := by
  let r := fun x => units (f x) (g x)
  let charges := fun x => K * r x
  let m := fun x => if depth (f x) ≤ depth (g x) then f x else g x
  let u := fun x => if depth (f x) ≤ depth (g x) then 0 else charges x
  let v := fun x => if depth (f x) ≤ depth (g x) then charges x else 0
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
  have lowF : ∀ x, depth (m x) ≤ depth (f x) := by
    intro x; dsimp [m]; split <;> omega
  have lowJ : ∀ x, depth (m x) ≤ depth (g x) := by
    intro x; dsimp [m]; split <;> omega
  have pathsF : ∀ x, Link (depth (f x)+1) (G x) (u x) (f x) (m x) := by
    intro x; dsimp [m,u]; split
    · exact .refl (Nat.le_succ _) (okF x)
    · exact move x (okF x) (okJ x) (Nat.le_refl _) (by omega)
  have pathsJ : ∀ x, Link (depth (g x)+1) (G x) (v x) (g x) (m x) := by
    intro x; dsimp [m,v]; split
    · exact (move x (okF x) (okJ x) (by omega) (Nat.le_refl _)).sym
    · exact .refl (Nat.le_succ _) (okJ x)
  obtain ⟨lF,pF⟩ := change u okF good lowF pathsF s
  obtain ⟨lJ,pJ⟩ := change v okJ good lowJ pathsJ t
  let z := fun x => depth (m x)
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

theorem Family.relative (M : Family P q) (lin : WeightedBudget K) :
    Relative P K := by
  induction M with
  | edge =>
    rintro u v h rfl rfl p _
    exact Link.pad (Link.refl (by omega) rfl) (Nat.zero_le _)
  | region G s charges wide nd children ih =>
    rintro u v h ⟨a,ea,fa⟩ ⟨b,eb,fb⟩ hu hv
    have live := fun x => (children x).nonempty
    obtain ⟨F,okF,rfl⟩ := represent live (ea.symm ▸ nd) fa
    obtain ⟨J,okJ,rfl⟩ := represent live (eb.symm ▸ nd) fb
    have M := Family.region G s charges wide nd children
    exact merge_budget lin
      (fun x => (children x).equal (okF x) (okJ x))
      (M.equal ⟨a,ea,fa⟩ ⟨b,eb,fb⟩)
      ih okF okJ ea eb hu hv

theorem Family.telescope (M : Family P q) (lin : WeightedBudget K)
    (u : P a) (v : P b) :
    Link (max (depth a) (depth b)+1) P (K*((mass a-2)-max (depth a) (depth b))) a b :=
  M.relative lin u v (Nat.le_max_left _ _) (Nat.le_max_right _ _)


theorem nested (M : Family P q) (u : P a) (v : P b) :
    Link (max (depth a) (depth b)+1) P
      (min q (6*(mass a-2-max (depth a) (depth b)))) a b := by
  rcases Nat.le_total q (6*(mass a-2-max (depth a) (depth b))) with l|l
  · rw [Nat.min_eq_left l]
    exact M.safe u v (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · rw [Nat.min_eq_right l]
    exact M.telescope weighted_six u v

/-- Subtracting a static offset gives the same per-query allowance. -/
theorem channel (d u v base extra : Nat) (major : max u v ≤ base)
    (allowed : d + (base - max u v) ≤ base+1) :
    d + extra ≤ max (u + extra) (v + extra) + 1 := by omega

end Paren.Channels
#print axioms Paren.Channels.nested
#print axioms Paren.Channels.channel
