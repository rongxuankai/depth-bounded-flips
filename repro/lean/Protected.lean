import PeakTable
/-!
A common dissection is represented by nested cells. A cell fixes
the ordered list of its attached regions and permits any binary
bracketing of those regions. Every step stays in the prescribed face.
-/
namespace Paren.Protected

inductive Link (h : Nat) (P : B → Prop) : Nat → B → B → Prop where
  | refl {a} : ht a ≤ h → P a → Link h P 0 a a
  | flip {a b} : ht a ≤ h → P a → Step a b → ht b ≤ h → P b → Link h P 1 a b
  | join {a b c i j} : Link h P i a b → Link h P j b c → Link h P (i+j) a c
  | pad {a b i j} : Link h P i a b → i ≤ j → Link h P j a b

variable {h k i j : Nat} {a b c : B} {P Q : B → Prop}

theorem Link.erase (p : Link h P i a b) : Length.Walk zeroW h i a b := by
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

theorem Link.map (p : Link h P i a b) (f : B → B)
    (d : ∀ t, ht t ≤ h → ht (f t) ≤ k)
    (s : ∀ {t u}, Step t u → Step (f t) (f u))
    (g : ∀ t, P t → Q (f t)) : Link k Q i (f a) (f b) := by
  induction p with
  | refl e u => exact .refl (d _ e) (g _ u)
  | flip e u x l v => exact .flip (d _ e) (g _ u) (s x) (d _ l) (g _ v)
  | join _ _ r l => exact r.join l
  | pad _ e r => exact r.pad e

theorem Link.up (p : Link h P i a b) (l : h ≤ k) (g : ∀ t, P t → Q t) :
    Link k Q i a b := p.map id (fun _ e => Nat.le_trans e l) (fun x => x) g

variable {α : Type} {G : α → B → Prop} {f : α → B} {s t : Tree α}

def plug (f : α → B) : Tree α → B
  | .tip x => f x
  | .fork l r => plug f l ◇ plug f r

def FitsCell (G : α → B → Prop) : Tree α → B → Prop
  | .tip x, a => G x a
  | .fork l r, .fork a b => FitsCell G l a ∧ FitsCell G r b
  | .fork _ _, .tip _ => False

def Cell (G : α → B → Prop) (w : List α) (a : B) :=
  ∃ s, word s = w ∧ FitsCell G s a

theorem plug_ht (f : α → B) (s : Tree α) :
    ht (plug f s) = cost (fun x => ht (f x)) s := by
  induction s with
  | tip x => rfl
  | fork l r il ir => rw [plug,ht_node,il,ir,cost]

theorem plug_ok (v : ∀ x, G x (f x)) (s : Tree α) : FitsCell G s (plug f s) := by
  induction s with
  | tip x => exact v x
  | fork l r il ir => exact ⟨il,ir⟩

theorem plug_step (f : α → B) (p : Step s t) : Step (plug f s) (plug f t) := by
  induction p with
  | right l m r => exact .right (plug f l) (plug f m) (plug f r)
  | left l m r => exact .left (plug f l) (plug f m) (plug f r)
  | underL c _ i => exact .underL (plug f c) i
  | underR c _ i => exact .underR (plug f c) i

theorem plug_path (v : ∀ x, G x (f x))
    (p : Length.Walk (fun x => ht (f x)) h i s t) :
    Link h (Cell G (word t)) i (plug f s) (plug f t) := by
  induction p with
  | refl e => exact (.refl (by rw [plug_ht]; exact e) ⟨_,rfl,plug_ok v _⟩ : Link h (Cell G _) 0 _ _).pad (Nat.zero_le _)
  | cons e x p u =>
    have d := p.erase.start
    apply Link.pad (Link.join (Link.flip (by rw [plug_ht]; exact e)
      ⟨_,x.same.trans p.erase.same,plug_ok v _⟩ (plug_step f x)
      (by rw [plug_ht]; exact d) ⟨_,p.erase.same,plug_ok v _⟩) u)
    omega

theorem add_sq {a b c : Nat} (low : a+b ≤ c) : a^2 + b^2 ≤ c^2 := by
  simp only [Nat.pow_two]
  have t := Nat.add_le_add (Nat.mul_le_mul_left a (show a ≤ c by omega))
      (Nat.mul_le_mul_left b (show b ≤ c by omega))
  rw [←Nat.add_mul] at t
  exact Nat.le_trans t (Nat.mul_le_mul_right c low)

def Center (P : B → Prop) (c : B) : Prop :=
  P c ∧ ∀ a, P a → ht c ≤ ht a ∧ Link (ht a+1) P ((sz a-2)^2) a c

theorem compact (rep : ∀ x, Center (G x) (f x)) (e : FitsCell G s a) :
    (word s).length ≤ sz a ∧ ht (plug f s) ≤ ht a ∧
      Link (ht a+1) (FitsCell G s) ((sz a-(word s).length)^2) a (plug f s) := by
  induction s generalizing a with
  | tip x =>
    obtain ⟨d,m⟩ := (rep x).2 a e
    have l : sz a-2 ≤ sz a-1 := by omega
    exact ⟨pos a,d,m.pad (by rw [Nat.pow_two,Nat.pow_two]; exact Nat.mul_le_mul l l)⟩
  | fork l r il ir =>
    cases a with
    | tip x => exact False.elim e
    | fork u v =>
      rw [FitsCell] at e
      obtain ⟨wl,dl,L⟩ := il e.1
      obtain ⟨wr,dr,R⟩ := ir e.2
      rw [word,List.length_append,sz_node,plug,ht_node,ht_node]
      have left : Link (max (ht u) (ht v)+1+1) (FitsCell G (l ◇ r))
          ((sz u-(word l).length)^2) (u ◇ v) (plug f l ◇ v) :=
        L.map (fun z => z ◇ v) (fun z d => by rw [ht_node]; omega)
          (fun x => .underL v x) (fun _ w => ⟨w,e.2⟩)
      have right : Link (max (ht u) (ht v)+1+1) (FitsCell G (l ◇ r))
          ((sz v-(word r).length)^2) (plug f l ◇ v) (plug f l ◇ plug f r) :=
        R.map (fun z => plug f l ◇ z) (fun z d => by rw [ht_node]; omega)
          (fun x => .underR _ x) (fun _ w => ⟨plug_ok (fun x => (rep x).1) l,w⟩)
      exact ⟨by omega,by omega,(left.join right).pad (add_sq (by omega))⟩

theorem pick (v : ∃ t, P t) : ∃ t, P t ∧ ∀ u, P u → ht t ≤ ht u := by
  obtain ⟨t,a⟩ := v
  suffices ∀ n, ∀ s, ht s = n → P s → ∃ r, P r ∧ ∀ u, P u → ht r ≤ ht u by
    exact this _ _ rfl a
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s d m
    by_cases low : ∃ u, P u ∧ ht u < n
    · obtain ⟨u,h,l⟩ := low
      exact ih _ l u rfl h
    · exact ⟨s,m,fun u w => by
        by_cases k : ht u < n
        · exact False.elim (low ⟨u,w,k⟩)
        · omega⟩

/-- A finite hierarchy of cells. A boundary edge has no subproblem.
At a cell the skeleton specifies only the cyclically ordered attachments. -/
inductive Face : (B → Prop) → Prop where
  | edge : Face (fun b => b = o)
  | region {α : Type} (G : α → B → Prop) (s : Tree α) :
      1 < (word s).length → (∀ x, Face (G x)) → Face (Cell G (word s))

theorem compose (rep : ∀ x, Center (G x) (f x)) (s : Tree α) (width : 1 < (word s).length) :
    ∃ c, Center (Cell G (word s)) c := by
  have ok : ∀ x, G x (f x) := fun x => (rep x).1
  obtain ⟨b,⟨t,et,v⟩,small⟩ :=
    pick (P:=Cell G (word s)) ⟨plug f s,s,rfl,plug_ok ok _⟩
  refine ⟨plug f t,⟨t,et,plug_ok ok _⟩,?_⟩
  rintro a ⟨u,eu,z⟩
  obtain ⟨wu,da,A⟩ := compact rep z
  have db := Nat.le_trans (compact rep v).2.1 (small a ⟨u,eu,z⟩)
  have e : word u = word t := eu.trans et.symm
  have x := Length.bounded (w:=fun y => ht (f y)) (h:=ht a)
    (by rw [←plug_ht]; exact da) (by rw [←plug_ht]; exact db) e
  have path := plug_path ok x
  rw [et] at path
  have C := A.up (Q:=Cell G (word s)) (Nat.le_refl _) (fun _ x => ⟨u,eu,x⟩)
  rw [←eu] at width
  exact ⟨db,(C.join path).pad (add_sq (by omega))⟩

theorem face_safe (q : Face P) : ∃ c, Center P c := by
  induction q with
  | edge =>
    refine ⟨o,rfl,?_⟩
    rintro a rfl
    exact ⟨Nat.le_refl _, (Link.refl (P:=fun b => b = o) (a:=o) (Nat.le_succ _) rfl).pad (Nat.zero_le _)⟩
  | region G s width _ ih =>
    exact compose (f:=fun x => Classical.choose (ih x))
      (fun x => Classical.choose_spec (ih x)) s width

theorem protect (q : Face P) (u : P a) (v : P b) (x : ht a ≤ h) (y : ht b ≤ h) :
    Link (h+1) P ((sz a-2)^2+(sz b-2)^2) a b := by
  obtain ⟨c,_,m⟩ := face_safe q
  exact ((m a u).2.up (by omega) (fun _ e => e)).join
    ((m b v).2.sym.up (by omega) (fun _ e => e))

end Paren.Protected

namespace Paren
#print axioms Protected.Link.erase
#print axioms Protected.Link.sym
#print axioms Protected.Link.map
#print axioms Protected.Link.up
#print axioms Protected.plug_ht
#print axioms Protected.plug_ok
#print axioms Protected.plug_step
#print axioms Protected.plug_path
#print axioms Protected.add_sq
#print axioms Protected.compact
#print axioms Protected.compose
#print axioms Protected.pick
#print axioms Protected.face_safe
#print axioms Protected.protect
end Paren
