import Std

/-!
# Sharp diameter bounds for height-bounded rotation paths
A stand-alone formal development for Lean 4.19.0. No Mathlib dependency.
The fundamental relation is Path, a finite chain of single rotations.
All leaf counts, path lengths, heights and costs are natural numbers.
Part II proves the linear upper bound by pairing. Part III proves the matching lower bound.
Run with "lean LinearHeight.lean" to inspect the examples and the dependency audit.
-/

/-!
Ordered full binary trees. The score permits arbitrary arrival times at leaves.
Both children of a node use one unit of the available height budget.
-/
namespace Paren

inductive Tree (α : Type) where
  | tip (x : α)
  | fork (a b : Tree α)
  deriving Repr, DecidableEq
open Tree
infixr:68 " ◇ " => Tree.fork
variable {α : Type} {a b c d : Tree α} {w : α → Nat} {h : Nat}

def word : Tree α → List α
  | tip x => [x]
  | fork l r => word l ++ word r

def cost (w : α → Nat) : Tree α → Nat
  | tip x => w x
  | fork l r => max (cost w l) (cost w r) + 1

def rev : Tree α → Tree α
  | tip x => tip x
  | fork l r => rev r ◇ rev l

@[simp] theorem rev_rev (t : Tree α) : rev (rev t) = t := by
  induction t <;> simp_all [rev]
@[simp] theorem rev_cost (t : Tree α) : cost w (rev t) = cost w t := by
  induction t <;> simp_all [cost,rev,Nat.max_comm]
@[simp] theorem rev_word (t : Tree α) : word (rev t) = (word t).reverse := by
  induction t <;> simp_all [rev,word]

theorem nonempty (t : Tree α) : word t ≠ [] := by
  induction t <;> simp_all [word]

/-- An elementary rotation, in either direction and in any context. -/
inductive Step : Tree α → Tree α → Prop where
  | right (s t u) : Step ((s ◇ t) ◇ u) (s ◇ t ◇ u)
  | left (s t u) : Step (s ◇ t ◇ u) ((s ◇ t) ◇ u)
  | underL (t) : Step s s' → Step (s ◇ t) (s' ◇ t)
  | underR (s) : Step t t' → Step (s ◇ t) (s ◇ t')

theorem Step.sym (m : Step a b) : Step b a := by
  induction m with
  | right => exact .left ..
  | left => exact .right ..
  | underL t _ ih => exact .underL t ih
  | underR s _ ih => exact .underR s ih

theorem Step.same (m : Step a b) : word a = word b := by
  induction m <;> simp_all [word]

theorem Step.mirror (m : Step a b) : Step (rev a) (rev b) := by
  induction m with
  | right => exact .left ..
  | left => exact .right ..
  | underL t _ ih => exact .underR (rev t) ih
  | underR s _ ih => exact .underL (rev s) ih

/-- A finite walk consisting exclusively of single rotations. Both endpoints
and every intermediate state must satisfy the same bound. -/
inductive Path (w : α → Nat) (h : Nat) : Tree α → Tree α → Prop where
  | refl {a : Tree α} : cost w a ≤ h → Path w h a a
  | cons {a b c : Tree α} : cost w a ≤ h → Step a b → Path w h b c → Path w h a c

theorem Path.start (m : Path w h a b) : cost w a ≤ h := by cases m <;> assumption
theorem Path.stop (m : Path w h a b) : cost w b ≤ h := by
  induction m <;> assumption
theorem Path.same (m : Path w h a b) : word a = word b := by
  induction m with
  | refl => rfl
  | cons _ e _ ih => exact e.same.trans ih

theorem Path.thenP (m : Path w h a b) (n : Path w h b c) : Path w h a c := by
  induction m with
  | refl => exact n
  | cons ha e _ ih => exact .cons ha e (ih n)

theorem Path.sym (m : Path w h a b) : Path w h b a := by
  induction m with
  | refl ha => exact .refl ha
  | cons ha e p ih => exact ih.thenP (.cons p.start e.sym (.refl ha))

theorem Path.mirror (m : Path w h a b) : Path w h (rev a) (rev b) := by
  induction m with
  | refl ha => exact .refl (by simpa)
  | cons ha e _ ih => exact .cons (by simpa) e.mirror ih

theorem Path.up (m : Path w h a b) {k : Nat} (hk : h ≤ k) : Path w k a b := by
  induction m with
  | refl ha => exact .refl (Nat.le_trans ha hk)
  | cons ha e _ ih => exact .cons (Nat.le_trans ha hk) e ih

theorem Path.liftL (m : Path w h a b) (hc : cost w c ≤ h) :
    Path w (h+1) (a ◇ c) (b ◇ c) := by
  induction m with
  | refl ha => exact .refl (by rw [cost]; omega)
  | cons ha e _ ih => exact .cons (by rw [cost]; omega) (.underL _ e) ih

theorem Path.liftR (m : Path w h a b) (hc : cost w c ≤ h) :
    Path w (h+1) (c ◇ a) (c ◇ b) := by
  induction m with
  | refl ha => exact .refl (by rw [cost]; omega)
  | cons ha e _ ih => exact .cons (by rw [cost]; omega) (.underR _ e) ih

theorem Path.pair (m : Path w h a b) (n : Path w h c d) :
    Path w (h+1) (a ◇ c) (b ◇ d) :=
  (m.liftL n.start).thenP (n.liftR m.stop)

theorem rot (ha : cost w a ≤ h) (hb : cost w b ≤ h) (hc : cost w c ≤ h) :
    Path w (h+2) ((a ◇ b) ◇ c) (a ◇ b ◇ c) := by
  exact .cons (by simp only [cost]; omega) (.right ..) (.refl (by simp only [cost]; omega))

end Paren

namespace Paren
namespace Length
open Tree
variable {α : Type} {a b c : Tree α} {w : α → Nat} {h i j : Nat}

/-- At most i moves. A zero-step path also satisfies any larger step bound. -/
inductive Walk (w : α → Nat) (h : Nat) : Nat → Tree α → Tree α → Prop where
  | refl {t : Tree α} {n} : cost w t ≤ h → Walk w h n t t
  | cons {t u v : Tree α} {n} : cost w t ≤ h → Step t u →
      Walk w h n u v → Walk w h (n+1) t v

theorem Walk.erase (p : Walk w h i a b) : Path w h a b := by
  induction p with
  | refl h => exact .refl h
  | cons h e _ ih => exact .cons h e ih

theorem Walk.pad (p : Walk w h i a b) (lt : i ≤ j) : Walk w h j a b := by
  induction p generalizing j with
  | refl h => exact .refl h
  | cons h e _ ih =>
    cases j with
    | zero => omega
    | succ k => exact .cons h e (ih (by omega))

theorem Walk.thenP (p : Walk w h i a b) (r : Walk w h j b c) : Walk w h (i+j) a c := by
  induction p with
  | refl _ => exact r.pad (by omega)
  | cons _ e _ ih =>
    rw [Nat.succ_add]; exact .cons (by assumption) e (ih r)

theorem Walk.sym (p : Walk w h i a b) : Walk w h i b a := by
  induction p with
  | refl h => exact .refl h
  | cons h e r ih => exact ih.thenP (.cons r.erase.start e.sym (.refl h))

theorem Walk.mirror (p : Walk w h i a b) : Walk w h i (rev a) (rev b) := by
  induction p with
  | refl h => exact .refl (by simpa)
  | cons h e _ ih => exact .cons (by simpa) e.mirror ih

theorem Walk.up (p : Walk w h i a b) {k : Nat} (le : h ≤ k) : Walk w k i a b := by
  induction p with
  | refl h => exact .refl (Nat.le_trans h le)
  | cons h e _ ih => exact .cons (Nat.le_trans h le) e ih

theorem Walk.liftL (p : Walk w h i a b) (hc : cost w c ≤ h) :
    Walk w (h+1) i (a ◇ c) (b ◇ c) := by
  induction p with
  | refl h => exact .refl (by rw [cost];omega)
  | cons h e _ ih => exact .cons (by rw [cost];omega) (.underL _ e) ih

theorem Walk.liftR (p : Walk w h i a b) (hc : cost w c ≤ h) :
    Walk w (h+1) i (c ◇ a) (c ◇ b) := by
  induction p with
  | refl h => exact .refl (by rw [cost];omega)
  | cons h e _ ih => exact .cons (by rw [cost];omega) (.underR _ e) ih

theorem rot (ha : cost w a ≤ h) (hb : cost w b ≤ h) (hc : cost w c ≤ h) :
    Walk w (h+2) 1 ((a ◇ b) ◇ c) (a ◇ b ◇ c) := by
  exact .cons (by simp only [cost]; omega) (.right ..) (.refl (by simp only [cost]; omega))

theorem arith {x y n : Nat} (p : 0<x) (q : 0<y) :
    (x-2)^2 + (n*(x+n+y-2)+(y-2)^2) ≤ (x+n+y-2)^2 := by
  have e : x-1+n+(y-1) = x+n+y-2 := by omega
  have g : (x-2)^2 ≤ (x-1)*(x+n+y-2) := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have r : (y-2)^2 ≤ (y-1)*(x+n+y-2) := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have w := Nat.add_le_add g (Nat.add_le_add_left r (n*(x+n+y-2)))
  rw [Nat.pow_two (x+n+y-2)]
  rw [←Nat.add_assoc ((x-1)*_),←Nat.add_mul,←Nat.add_mul,e] at w
  exact w
theorem headOut {x : α} {xs : List α} (eq : word a = x :: xs) (hne : xs ≠ []) :
    ∃ t, word t = xs ∧ cost w t ≤ cost w a ∧ w x ≤ cost w a ∧
       Walk w (cost w a + 1) (xs.length-1) a (tip x ◇ t) := by
  induction a generalizing x xs with
  | tip y => simp [word] at eq; exact False.elim (hne eq.2)
  | fork l r il _ =>
    rw [word] at eq
    cases el : word l with
    | nil => exact False.elim (nonempty l el)
    | cons y ys =>
      rw [el, List.cons_append] at eq
      cases eq
      cases ys with
      | nil =>
        cases l with
        | tip z =>
          simp [word] at el
          subst_vars
          exact ⟨r,rfl,by simp only [cost]; omega,by simp only [cost]; omega,
            .refl (Nat.le_succ _)⟩
        | fork l₁ l₂ =>
          have l1 := nonempty l₁
          have l2 := nonempty l₂
          have len := congrArg List.length el
          simp only [word,List.length_append,List.length_cons,List.length_nil] at len
          have : 0 < (word l₁).length := List.length_pos_iff.mpr l1
          have : 0 < (word l₂).length := List.length_pos_iff.mpr l2
          omega
      | cons u us =>
        obtain ⟨v,hv,cv,cy,p⟩ := il el (by simp)
        refine ⟨v ◇ r,by simp only [word,hv],by simp only [cost]; omega,
            by simp only [cost]; omega, ?_⟩
        rw [cost]
        have pos := List.length_pos_iff.mpr (nonempty r)
        have big : (u :: us).length-1+1 ≤ (u :: (us ++ word r)).length-1 := by
          simp only [List.length_cons,List.length_append];omega
        apply Walk.pad _ big
        exact ((p.up (k := max (cost w l) (cost w r) + 1) (by omega)).liftL (c:=r) (by omega)).thenP
          (rot (by simp only [cost]; omega) (by omega) (by omega))

theorem tailOut {x : α} {xs : List α} (eq : word a = xs ++ [x]) (hne : xs ≠ []) :
    ∃ t, word t = xs ∧ cost w t ≤ cost w a ∧ w x ≤ cost w a ∧
       Walk w (cost w a + 1) (xs.length-1) a (t ◇ tip x) := by
  obtain ⟨v,hv,cv,cx,p⟩ := headOut (a:=rev a) (w:=w) (x:=x) (xs:=xs.reverse)
    (by simp [eq]) (by simpa)
  exact ⟨rev v,by simp [hv],by simpa using cv,by simpa using cx,by simpa [rev] using p.mirror⟩

/-- Slide an arbitrary intervening word one leaf at a time. -/
theorem slide (mid : List α) {xs zs : List α}
    (ha : cost w a ≤ h) (hb : cost w b ≤ h)
    (ea : word a = xs ++ mid) (eb : word b = mid ++ zs)
    (len : xs ≠ []) (ren : zs ≠ []) :
    ∃ l r, word l = xs ∧ word r = zs ∧ cost w l ≤ h ∧ cost w r ≤ h ∧
       Walk w (h+2) (mid.length*(xs.length+mid.length+zs.length-2)) (l ◇ b) (a ◇ r) := by
  induction mid generalizing xs b with
  | nil =>
    exact ⟨a,b,by simpa using ea,by simpa using eb,ha,hb,.refl (by rw [cost]; omega)⟩
  | cons x more ih =>
    obtain ⟨b',ew,cb,cx,p⟩ := headOut (w:=w) (a:=b) (x:=x) (xs:=more ++ zs)
      eb (by simp [ren])
    obtain ⟨l,r,el,er,cl,cr,f⟩ := ih (xs:=xs ++ [x]) (b:=b') (by omega)
      (by simpa using ea) ew (by simp)
    obtain ⟨l',el',cl',_,g⟩ := tailOut (w:=w) el len
    refine ⟨l',r,el',er,by omega,cr,?_⟩
    have xp := List.length_pos_iff.mpr len
    have zp := List.length_pos_iff.mpr ren
    refine Walk.pad (i:=(more ++ zs).length-1+(1+(xs.length-1+
      more.length*((xs++[x]).length+more.length+zs.length-2)))) ?_ ?_
    case refine_2 =>
      simp only [List.length_append,List.length_cons,List.length_nil]
      rw [Nat.succ_mul,show xs.length+(more.length+1)=xs.length+(0+1)+more.length by omega]
      omega
    exact ((p.up (k:=h+1) (by omega)).liftR (c:=l') (by omega)).thenP
      ((rot (h:=h) (a:=l') (b:=tip x) (c:=b') (w:=w) (by omega)
        (by rw [cost]; omega) (by omega)).sym.thenP
          (((g.up (k:=h+1) (by omega)).sym.liftL (c:=b') (by omega)).thenP f))

/-- Unbounded in input size, cap and alphabet. Arrival weights may repeat. -/
theorem bounded (ha : cost w a ≤ h) (hb : cost w b ≤ h) (eq : word a = word b) :
    Walk w (h+1) (((word a).length-2)^2) a b := by
  induction h generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp [cost,word] at ha hb eq
    subst_vars; exact .refl (by rw [cost]; omega)
  | succ h ih =>
    have go : ∀ {u v s t : Tree α} {m : List α}, cost w (u ◇ v) ≤ h+1 →
        cost w (s ◇ t) ≤ h+1 → word s = word u ++ m → word v = m ++ word t →
        Walk w (h+2) (((word (u ◇ v)).length-2)^2) (u ◇ v) (s ◇ t) := by
      intro u v s t m cu cs es ev
      rw [cost] at cu cs
      obtain ⟨l,r,el,er,cl,cr,p⟩ := slide (w:=w) (h:=h) m (by omega) (by omega)
           es ev (nonempty u) (nonempty t)
      have a1 := (ih (a:=u) (by omega) cl el.symm).liftL (c:=v) (by omega)
      have a2 := (ih (b:=t) cr (by omega) er).liftR (c:=s) (by omega)
      apply (a1.thenP (p.thenP a2)).pad
      simp only [word,ev,er,List.length_append,←Nat.add_assoc]
      rw [Nat.add_assoc]
      exact arith (List.length_pos_iff.mpr (nonempty u)) (List.length_pos_iff.mpr (nonempty t))
    cases a <;> cases b
    · simp [word] at eq; subst_vars; exact .refl (by omega)
    · have := congrArg List.length eq
      rename_i _ l r
      have := List.length_pos_iff.mpr (nonempty l)
      have := List.length_pos_iff.mpr (nonempty r)
      simp only [word,List.length_append,List.length_cons,List.length_nil] at *
      omega
    · have := congrArg List.length eq
      rename_i l r _
      have := List.length_pos_iff.mpr (nonempty l)
      have := List.length_pos_iff.mpr (nonempty r)
      simp only [word,List.length_append,List.length_cons,List.length_nil] at *
      omega
    · simp only [word] at eq
      rcases List.append_eq_append_iff.mp eq with ⟨m,es,ev⟩ | ⟨m,eu,et⟩
      · exact go ha hb es ev
      · have p := (go hb ha eu et).sym
        simp only [word] at p ⊢
        rw [eq]
        exact p
end Length
end Paren

namespace Paren
variable {α : Type} {a b : Tree α} {w : α → Nat} {h : Nat}

theorem oneExtra (ha : cost w a ≤ h) (hb : cost w b ≤ h) (eq : word a = word b) :
    Path w (h+1) a b := (Length.bounded ha hb eq).erase
end Paren


/-! ## Individually specified budgets and a sharp four-port counterexample -/

namespace Paren
open Tree
variable {α : Type} {a b : Tree α} {N i j : Nat} {m : α → Nat}

/-- Every occurrence of x is at depth at most m x. For independent budgets
give each leaf its own identifier, preserving those identifiers from left to right. -/
def Fits (m : α → Nat) (d : Nat) : Tree α → Prop
  | tip x => d ≤ m x
  | fork a b => Fits m (d+1) a ∧ Fits m (d+1) b

inductive Safe (m : α → Nat) : Nat → Tree α → Tree α → Prop where
  | refl {t : Tree α} {n} : Fits m 0 t → Safe m n t t
  | cons {t u v : Tree α} {n} : Fits m 0 t → Step t u → Safe m n u v → Safe m (n+1) t v

theorem bounded_leaves (m : α → Nat) (a : Tree α) : ∀ x ∈ word a, m x ≤ cost m a := by
  induction a with
  | tip y => simp [word,cost]
  | fork l r il ir =>
    intro x h
    rw [word,List.mem_append] at h
    rw [cost]
    rcases h with u | v
    · have := il x u; omega
    · have := ir x v; omega

theorem by_cost (hs : ∀ x ∈ word a, m x ≤ N) (d j : Nat) :
    cost (fun x => N-m x) a + d ≤ N+j ↔ Fits (fun x => m x + j) d a := by
  induction a generalizing d with
  | tip x =>
    have e := hs x (by simp [word])
    simp only [cost,Fits]
    omega
  | fork l r il ir =>
    have L := il (fun x h => hs x (by simp [word,h])) (d+1)
    have R' := ir (fun x h => hs x (by simp [word,h])) (d+1)
    rw [Fits,←L,←R',cost]; omega

theorem guard (p : Length.Walk (fun x => N-m x) (N+1) i a b)
    (hs : ∀ x ∈ word a, m x ≤ N) : Safe (fun x => m x+1) i a b := by
  induction p with
  | refl v => exact .refl ((by_cost hs 0 1).mp v)
  | cons v e _ ih =>
    exact .cons ((by_cost hs 0 1).mp v) e (ih (by rw [←e.same];exact hs))

theorem per_leaf (m : α → Nat) (sa : Fits m 0 a) (sb : Fits m 0 b)
    (eq : word a = word b) :
    Safe (fun x => m x+1) (((word a).length-2)^2) a b := by
  have hx := bounded_leaves m a
  have hy : ∀ x ∈ word b, m x ≤ cost m a := by rw [←eq]; exact hx
  have ca := (by_cost hx 0 0).mpr sa
  have cb := (by_cost hy 0 0).mpr sb
  exact guard (Length.bounded ca cb eq) hx

/-- The same pair can be connected at height 3 with zero arrivals and fail
at time 3 when the two exterior ports each take one extra unit. -/
def A4 : Tree Nat := tip 1 ◇ (tip 0 ◇ tip 0) ◇ tip 1
def B4 : Tree Nat := (tip 1 ◇ tip 0) ◇ (tip 0 ◇ tip 1)

theorem exit_four {t : Tree Nat} (s : Step B4 t) : cost id t = 4 := by
  unfold B4 at s
  cases s with
  | right | left => rfl
  | underL _ m | underR _ m =>
    cases m with
    | underL _ u | underR _ u => cases u

theorem four_sharp :
    cost id A4 = 3 ∧ cost id B4 = 3 ∧ ¬ Path id 3 A4 B4 ∧ Path id 4 A4 B4 ∧
    Path (fun _ => 0) 3 A4 B4 := by
  refine ⟨rfl,rfl,?_,oneExtra (h:=3) (by decide) (by decide) rfl,?_⟩
  · intro p
    have e : B4 ≠ A4 := by decide
    have iso : ∀ u, Path id 3 B4 u → B4=u := by
      intro u s
      cases s with
      | refl => rfl
      | cons _ v w => have := exit_four v; have := w.start; omega
    exact e (iso _ p.sym)
  · exact .cons (by decide) (.underR _ (.right ..))
      (.cons (by decide) (.left ..) (.refl (by decide)))
end Paren

/-! ## Uniform heights, light components, capacity and packing -/

namespace Paren
abbrev B := Tree Unit
abbrev zeroW : Unit → Nat := fun _ => 0
abbrev ht := cost zeroW
abbrev R := Path zeroW
abbrev o : B := Tree.tip ()
def sz (t : B) := (word t).length

variable {a b c d : B} {h i j k n : Nat}
@[simp] theorem sz_o : sz o = 1 := rfl
@[simp] theorem ht_o : ht o = 0 := rfl
@[simp] theorem sz_node : sz (a ◇ b) = sz a + sz b := by simp [sz,word]
@[simp] theorem ht_node : ht (a ◇ b) = max (ht a) (ht b) + 1 := rfl
@[simp] theorem sz_rev (a : B) : sz (rev a) = sz a := by simp [sz]
theorem pos (t : B) : 0 < sz t := List.length_pos_iff.mpr (nonempty _)
theorem forked (t : B) (h : 1 < sz t) : ∃ a b, t = a ◇ b := by
  cases t with
  | tip u => cases u; exact False.elim (Nat.lt_irrefl _ h)
  | fork l r => exact ⟨_,_,rfl⟩
theorem unit_size (h : sz a = 1) : a = o := by
  cases a with
  | tip u => cases u; rfl
  | fork l r => have := pos l; have := pos r; rw [sz_node] at h; omega

theorem word_eq (e : sz a = sz b) : word a = word b := by
  unfold sz at e
  generalize word a = u, word b = v at *
  induction u generalizing v with
  | nil => simpa using e.symm
  | cons x xs ih =>
    cases v with
    | nil => simp at e
    | cons y ys => simp at e; rw [ih ys e]

theorem rr (ha : ht a ≤ h) : R h a a := .refl ha
theorem ll (m : R h a b) (hc : ht c ≤ h) : R (h+1) (a ◇ c) (b ◇ c) := m.liftL hc
theorem lr (m : R h a b) (hc : ht c ≤ h) : R (h+1) (c ◇ a) (c ◇ b) := m.liftR hc
theorem st (p : R h a b) : ht a ≤ h := p.start
theorem en (p : R h a b) : ht b ≤ h := p.stop
theorem r_size (p : R h a b) : sz a = sz b := congrArg List.length p.same
theorem r0 (ha : ht a ≤ h) (hb : ht b ≤ h) (e : sz a = sz b) :
    R (h+1) a b := oneExtra ha hb (word_eq e)

theorem bound (ha : ht a ≤ h) : sz a ≤ 2^h := by
  induction h generalizing a with
  | zero =>
    cases a with
    | tip x => cases x; exact Nat.le_refl 1
    | fork l r => rw [ht_node] at ha; omega
  | succ k ih =>
    cases a with
    | tip x => cases x; exact Nat.two_pow_pos _
    | fork l r =>
      rw [ht_node] at ha
      have := ih (a:=l) (by omega)
      have := ih (a:=r) (by omega)
      rw [sz_node,Nat.pow_succ]; omega

theorem make (lo : 0 < n) (hi : n ≤ 2^h) : ∃ t : B, sz t = n ∧ ht t ≤ h := by
  induction h generalizing n with
  | zero => exact ⟨o,by rw [Nat.pow_zero] at hi; rw [sz_o]; omega, Nat.le_refl _⟩
  | succ k ih =>
    by_cases hn : n=1
    · exact ⟨o,hn.symm,Nat.zero_le _⟩
    rw [Nat.pow_succ] at hi
    obtain ⟨a,ea,ha⟩ := ih (n:=n/2) (by omega) (by omega)
    obtain ⟨b,eb,hb⟩ := ih (n:=n-n/2) (by omega) (by omega)
    exact ⟨a ◇ b,by rw [sz_node]; omega,by rw [ht_node]; omega⟩

theorem unique_full (ha : ht a ≤ h) (hb : ht b ≤ h)
    (ea : sz a = 2^h) (eb : sz b = 2^h) : a = b := by
  induction h generalizing a b with
  | zero => exact (unit_size ea).trans (unit_size eb).symm
  | succ k ih =>
    rw [Nat.pow_succ] at ea eb
    have := Nat.two_pow_pos k
    obtain ⟨l,r,rfl⟩ := forked a (by omega)
    obtain ⟨s,t,rfl⟩ := forked b (by omega)
    rw [sz_node] at ea eb
    rw [ht_node] at ha hb
    have := bound (a:=l) (h:=k) (by omega)
    have := bound (a:=r) (h:=k) (by omega)
    have := bound (a:=s) (h:=k) (by omega)
    have := bound (a:=t) (h:=k) (by omega)
    have e1 := ih (a:=l) (b:=s) (by omega) (by omega) (by omega) (by omega)
    have e2 := ih (a:=r) (b:=t) (by omega) (by omega) (by omega) (by omega)
    rw [e1,e2]

def Light (h : Nat) (a : B) : Prop := ∃ t, R h a t ∧ ht t < h
theorem light_self (ha : ht a ≤ h) : Light (h+1) a :=
  ⟨a, .refl (Nat.le.step ha),Nat.lt_succ_of_le ha⟩
theorem light_iff (p : R h a b) : Light h a ↔ Light h b := by
  constructor
  · rintro ⟨t,m,e⟩; exact ⟨t,p.sym.thenP m,e⟩
  · rintro ⟨t,m,e⟩; exact ⟨t,p.thenP m,e⟩
theorem Light.cap (l : Light (h+1) a) : sz a ≤ 2^h := by
  obtain ⟨t,p,ht'⟩ := l
  rw [r_size p]; exact bound (Nat.le_of_lt_succ ht')
theorem light_join (la : Light (h+1) a) (lb : Light (h+1) b) (e : sz a = sz b) :
    R (h+1) a b := by
  obtain ⟨u,p,hu⟩ := la
  obtain ⟨v,q,hv⟩ := lb
  exact p.thenP ((r0 (h:=h) (by omega) (by omega)
          ((r_size p).symm.trans (e.trans (r_size q)))).thenP q.sym)
theorem step_r (m : Step a b) (ha : ht a ≤ h) (hb : ht b ≤ h) :
    R h a b := .cons ha m (.refl hb)
theorem step_sz (m : Step a b) : sz a = sz b := congrArg List.length m.same

/-- The operation of exposing a cut, for a suitably chosen starting tree. -/
theorem pack (u : 0 < i) (v : 0 < j) (s : i+j ≤ 2^h) :
    ∃ a b t : B, sz a=i ∧ sz b=j ∧ ht a ≤ h ∧ ht b ≤ h ∧ ht t ≤ h ∧
                   R (h+1) (a ◇ b) t := by
  induction h generalizing i j with
  | zero => rw [Nat.pow_zero] at s; omega
  | succ h ih =>
    rw [Nat.pow_succ] at s
    have p := Nat.two_pow_pos h
    obtain ⟨m,em,hm⟩ := make p (Nat.le_refl _)
    by_cases hi : i > 2^h
    · obtain ⟨a,b,t,ea,eb,ha,hb,ht',r⟩ := ih (i:=i-2^h) (j:=j) (by omega) v (by omega)
      exact ⟨m ◇ a,b,m ◇ t,by rw [sz_node]; omega,eb,by rw [ht_node]; omega,by omega,
        by rw [ht_node]; omega,(rot hm ha hb).thenP (r.liftR (Nat.le.step hm))⟩
    by_cases hj : j > 2^h
    · obtain ⟨a,b,t,ea,eb,ha,hb,ht',r⟩ := ih (i:=i) (j:=j-2^h) u (by omega) (by omega)
      exact ⟨a,b ◇ m,t ◇ m,ea,by rw [sz_node]; omega,by omega,by rw [ht_node]; omega,
        by rw [ht_node]; omega,(rot ha hb hm).sym.thenP (r.liftL (Nat.le.step hm))⟩
    obtain ⟨a,ea,ha⟩ := make u (h:=h) (by omega)
    obtain ⟨b,eb,hb⟩ := make v (h:=h) (by omega)
    exact ⟨a,b,a ◇ b,ea,eb,by omega,by omega,by rw [ht_node]; omega,
      rr (by rw [ht_node]; omega)⟩

theorem packR (u : 0 < i) (v : 0 < j) (s : i+j ≤ 2^(h+1)) (y : j ≤ 2^h) :
    ∃ a b t : B, sz a=i ∧ sz b=j ∧ ht a ≤ h+1 ∧ ht b ≤ h ∧ ht t ≤ h+1 ∧
                   R (h+2) (a ◇ b) t := by
  by_cases hi : i ≤ 2^h
  · obtain ⟨a,ea,ha⟩ := make u hi
    obtain ⟨b,eb,hb⟩ := make v y
    exact ⟨a,b,a ◇ b,ea,eb,by omega,hb,by rw [ht_node]; omega,
        rr (by rw [ht_node]; omega)⟩
  obtain ⟨m,em,hm⟩ := make (Nat.two_pow_pos h) (Nat.le_refl _)
  rw [Nat.pow_succ] at s
  obtain ⟨a,b,t,ea,eb,ha,hb,ht',r⟩ :=
      pack (i:=i-2^h) (j:=j) (h:=h) (by omega) v (by omega)
  exact ⟨m ◇ a,b,m ◇ t,by rw [sz_node]; omega,eb,by rw [ht_node]; omega,hb,
     by rw [ht_node]; omega,(rot hm ha hb).thenP (r.liftR (Nat.le.step hm))⟩

end Paren

/-! ## Changing the three block sizes -/

namespace Paren
variable {a b c u v t : B} {h i j k n : Nat}

theorem freedom {a' b' c' : B}
    (ha : ht a ≤ h) (hb : ht b ≤ h) (hc : ht c ≤ h)
    (ha' : ht a' ≤ h) (hc' : ht c' ≤ h)
    (ea : sz a = sz a') (p : R h b b') (ec : sz c=sz c') :
    R (h+2) ((a ◇ b) ◇ c) ((a' ◇ b') ◇ c') := by
  have hb' := en p
  exact (rot ha hb hc).thenP
    (((r0 ha ha' ea).pair (ll p hc)).thenP
      ((rot ha' hb' hc).sym.thenP (lr (r0 hc hc' ec) (by rw [ht_node]; omega))))

noncomputable def pick (h n : Nat) : B :=
  if w : 0 < n ∧ n ≤ 2^h then Classical.choose (make w.1 w.2) else o
theorem spec (p : 0 < n) (e : n ≤ 2^h) : sz (pick h n)=n ∧ ht (pick h n) ≤ h := by
  unfold pick
  rw [dif_pos (And.intro p e)]
  exact Classical.choose_spec (make p e)

noncomputable def triple (k x y z : Nat) : B :=
  (pick (k+2) x ◇ pick (k+1) y) ◇ pick (k+2) z

theorem cap1 : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ,Nat.mul_comm]
theorem cap2 : 2^(k+2) = 4*2^k := by rw [Nat.pow_succ,cap1]; omega
theorem cap3 : 2^(k+3) = 8*2^k := by rw [Nat.pow_succ,cap2]; omega
theorem cap4 : 2^(k+4) = 16*2^k := by rw [Nat.pow_succ,cap3]; omega

theorem useTri {x y z : Nat} (ha : ht a ≤ k+2) (hb : ht b ≤ k+1) (hc : ht c ≤ k+2)
    (ea : sz a=x) (eb : sz b=y) (ec : sz c=z) :
    R (k+4) ((a ◇ b) ◇ c) (triple k x y z) := by
  subst x; subst y; subst z
  obtain ⟨sa,ca⟩ := spec (pos a) (bound ha)
  obtain ⟨sb,cb⟩ := spec (pos b) (bound hb)
  obtain ⟨sc,cc⟩ := spec (pos c) (bound hc)
  exact freedom ha (by omega) hc ca cc sa.symm (r0 hb cb sb.symm) sc.symm

structure Box (k x y z : Nat) : Prop where
  xp : 0<x
  yp : 0<y
  zp : 0<z
  xu : x ≤ 4*2^k
  yu : y ≤ 2*2^k
  zu : z ≤ 4*2^k

variable {x y z l m r : Nat}
theorem Box.flip (p : Box k x y z) : Box k z y x :=
  ⟨p.zp,p.yp,p.xp,p.zu,p.yu,p.xu⟩
theorem outSpec (p : 0<x) (e : x ≤ 4*2^k) :
   sz (pick (k+2) x)=x ∧ ht (pick (k+2) x) ≤ k+2 := spec p (by rw [cap2]; exact e)
theorem midSpec (p : 0<x) (e : x ≤ 2*2^k) :
   sz (pick (k+1) x)=x ∧ ht (pick (k+1) x) ≤ k+1 := spec p (by rw [cap1]; exact e)

theorem triRev (p : Box k x y z) :
    R (k+4) (rev (triple k x y z)) (triple k z y x) := by
  obtain ⟨ea,ha⟩ := outSpec p.xp p.xu
  obtain ⟨eb,hb⟩ := midSpec p.yp p.yu
  obtain ⟨ec,hc⟩ := outSpec p.zp p.zu
  have cr : ht (rev (pick (k+2) z)) ≤ k+2 := by simpa [ht] using hc
  have br : ht (rev (pick (k+1) y)) ≤ k+1 := by simpa [ht] using hb
  have ar : ht (rev (pick (k+2) x)) ≤ k+2 := by simpa [ht] using ha
  exact (rot cr (Nat.le.step br) ar).sym.thenP
    (useTri cr br ar (by simpa using ec) (by simpa using eb) (by simpa using ea))

theorem small_pair (p : Box k x y z) (s : x+y ≤ 4*2^k) :
    R (k+4) (triple k x y z) (pick (k+2) (x+y) ◇ pick (k+2) z) := by
  obtain ⟨a,b,t,ea,eb,ha,hb,ht',w⟩ :=
    packR (h:=k+1) p.xp p.yp (by rw [cap2]; exact s) (by rw [cap1]; exact p.yu)
  obtain ⟨es,hs⟩ := outSpec (x:=x+y) (Nat.add_pos_left p.xp _) s
  obtain ⟨ez,hz⟩ := outSpec p.zp p.zu
  have e := r_size w
  rw [sz_node] at e
  exact (useTri ha hb hz ea eb ez).sym.thenP
    (ll (w.thenP (r0 ht' hs (by omega))) (Nat.le.step hz))

theorem shuttle {A B' C E : B} (a1 : ht A ≤ k+1) (b1 : ht B' ≤ k)
    (c1 : ht C ≤ k) (e1 : ht E ≤ k) :
    R (k+3) ((A ◇ B' ◇ C) ◇ E) ((A ◇ B') ◇ C ◇ E) := by
  have bc : ht (B' ◇ C) ≤ k+1 := by rw [ht_node]; omega
  have ce : ht (C ◇ E) ≤ k+1 := by rw [ht_node]; omega
  exact (rot a1 bc (Nat.le.step e1)).thenP
    ((lr (rot b1 c1 e1) (Nat.le.step a1)).thenP (rot a1 (Nat.le.step b1) ce).sym)

theorem ferry {u v w z : Nat}
    (lu : 2*2^k < u) (hu : u ≤ 3*2^k) (lv : 0<v) (hv : v ≤ 2^k)
    (lw : 0<w) (hw : w ≤ 2^k) (lz : 0<z) (hz : z ≤ 4*2^k) :
    R (k+4) (triple k (u+v) w z) (triple k u (v+w) z) := by
  have q := Nat.two_pow_pos k
  obtain ⟨A,ea,ha⟩ := make (Nat.two_pow_pos (k+1)) (Nat.le_refl _)
  rw [cap1] at ea
  obtain ⟨B',eb,hb⟩ := make (n:=u-2*2^k) (h:=k) (by omega) (by omega)
  obtain ⟨C,ec,hc⟩ := make lv hv
  obtain ⟨E,ee,he⟩ := make lw hw
  obtain ⟨ez,cz⟩ := outSpec lz hz
  have M := ll (shuttle ha hb hc he) (Nat.le.step cz)
  refine (useTri (a:=A ◇ B' ◇ C) (x:=u+v) (b:=E) (k:=k)
    (by simp only [ht_node]; omega) (by omega) cz (by simp only [sz_node]; omega) ee ez).sym.thenP
    (M.thenP (useTri (by rw [ht_node]; omega) (by rw [ht_node]; omega)
      cz (by rw [sz_node]; omega) (by rw [sz_node]; omega) ez))

def Move (k x y : Nat) : Prop := x ≤ 3*2^k ∨ y ≤ 2^k

theorem large_pair (p : Box k x y z) (m : Move k x y) (s : 4*2^k < x+y) :
    R (k+4) (triple k x y z) (triple k (x+y-2^k) (2^k) z) := by
  have q := Nat.two_pow_pos k
  have xu := p.xu; have yu := p.yu; have yp := p.yp
  unfold Move at m
  by_cases h : y=2^k
  · subst y; rw [Nat.add_sub_cancel]
    exact rr (by
      have hx := (outSpec p.xp p.xu).2
      have hy := (midSpec p.yp p.yu).2
      have hz := (outSpec p.zp p.zu).2
      simp only [triple,ht_node]; omega)
  by_cases hy : 2^k < y
  · have w := (ferry (u:=x) (v:=y-2^k) (by omega) (by omega) (by omega) (by omega)
       q (Nat.le_refl _) p.zp p.zu).sym
    rw [show y-2^k+2^k=y by omega,show x+(y-2^k)=x+y-2^k by omega] at w
    exact w
  have w := ferry (u:=x-2^k) (by omega) (by omega) q (Nat.le_refl _) yp (by omega) p.zp p.zu
  have t := (ferry (u:=x-2^k) (by omega) (by omega) yp (by omega) q (Nat.le_refl _) p.zp p.zu).sym
  rw [show x-2^k+2^k=x by omega, Nat.add_comm (2^k) y] at w
  rw [show x-2^k+y=x+y-2^k by omega] at t
  exact w.thenP t

theorem moveL (p : Box k x y z) (p' : Box k l m z)
    (ok : Move k x y) (ok' : Move k l m) (e : x+y=l+m) :
    R (k+4) (triple k x y z) (triple k l m z) := by
  by_cases s : x+y ≤ 4*2^k
  · have w := small_pair p s; rw [e] at w
    exact w.thenP (small_pair p' (by omega)).sym
  have w := large_pair p ok (by omega); rw [e] at w
  exact w.thenP (large_pair p' ok' (by omega)).sym

theorem moveR (p : Box k x y z) (p' : Box k x m r)
    (ok : Move k z y) (ok' : Move k r m) (e : z+y=r+m) :
    R (k+4) (triple k x y z) (triple k x m r) := by
  have w := (triRev p).thenP ((moveL p.flip p'.flip ok ok' e).thenP (triRev p').sym)
  simpa only [rev_rev] using w.mirror
end Paren

/-! ## Connectivity of the remaining configurations -/

namespace Paren
variable {x y z l m r k : Nat}

theorem gridInc (p : Box k x y z) (t : Box k l m r)
    (yp : y ≤ 2^k) (mp : m ≤ 2^k) (e : x+y+z=l+m+r) (xl : x≤l) :
    R (k+4) (triple k x y z) (triple k l m r) := by
  suffices ∀ d : Nat, ∀ x y z, Box k x y z → y ≤ 2^k → x+y+z=l+m+r → l=x+d →
      R (k+4) (triple k x y z) (triple k l m r) from
    this (l-x) x y z p yp e (by omega)
  intro d
  induction d with
  | zero =>
    intro x y z w h eq ex
    simp only [Nat.add_zero] at ex
    subst x
    exact moveR w t (.inr h) (.inr mp) (by omega)
  | succ d ih =>
    intro x y z w h eq ex
    have px := w.xp; have py := w.yp; have pz := w.zp
    have ux := w.xu; have uz := w.zu
    have ul := t.xu; have pm := t.yp; have pr := t.zp
    have q := Nat.two_pow_pos k
    by_cases hi : 1<y
    · have w' : Box k (x+1) (y-1) z := ⟨by omega,by omega,pz,by omega,by omega,uz⟩
      exact (moveL w w' (.inr h) (.inr (by omega)) (by omega)).thenP
        (ih _ _ _ w' (by omega) (by omega) (by omega))
    have w' : Box k x 2 (z-1) := ⟨px,by omega,by omega,ux,by omega,by omega⟩
    have w'' : Box k (x+1) 1 (z-1) := ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
    exact (moveR w w' (.inr h) (by unfold Move; omega) (by omega)).thenP
       ((moveL w' w'' (by unfold Move; omega) (.inr q) (by omega)).thenP
         (ih _ _ _ w'' q (by omega) (by omega)))

theorem shrinkMid (p : Box k x y z) (ok : Move k x y ∨ Move k z y) :
    ∃ a b c, Box k a b c ∧ b ≤ 2^k ∧ a+b+c=x+y+z ∧
        R (k+4) (triple k x y z) (triple k a b c) := by
  have q := Nat.two_pow_pos k
  by_cases h : y ≤ 2^k
  · exact ⟨x,y,z,p,h,rfl,moveL p p (.inr h) (.inr h) rfl⟩
  have px := p.xp; have pz := p.zp; have uy := p.yu
  rcases ok with o | o
  · unfold Move at o
    have s : Box k (x+y-2^k) (2^k) z := ⟨by omega,q,pz,by omega,by omega,p.zu⟩
    exact ⟨_,_,_,s,Nat.le_refl _,by omega,moveL p s (by unfold Move;omega) (.inr (Nat.le_refl _)) (by omega)⟩
  · unfold Move at o
    have s : Box k x (2^k) (z+y-2^k) := ⟨px,q,by omega,p.xu,by omega,by omega⟩
    exact ⟨_,_,_,s,Nat.le_refl _,by omega,moveR p s (by unfold Move;omega) (.inr (Nat.le_refl _)) (by omega)⟩

theorem plain (p : Box k x y z) (t : Box k l m r)
    (ox : Move k x y ∨ Move k z y) (ol : Move k l m ∨ Move k r m)
    (e : x+y+z=l+m+r) : R (k+4) (triple k x y z) (triple k l m r) := by
  obtain ⟨a,b,c,pa,hb,ea,u⟩ := shrinkMid p ox
  obtain ⟨d,f,g,pd,hf,ed,v⟩ := shrinkMid t ol
  by_cases w : a ≤ d
  · exact u.thenP ((gridInc pa pd hb hf (by omega) w).thenP v.sym)
  · exact u.thenP ((gridInc pd pa hf hb (by omega) (by omega)).sym.thenP v.sym)
end Paren

/-! ## Invariance of the four labels along every legal path -/

namespace Paren
inductive Tag where
  | F : Nat → Tag
  | D : Tag → Tag → Tag
  | T : Nat → Tag → Nat → Tag
  | U : Nat → Nat → Nat → Tag
  deriving DecidableEq, Repr
open Tag
open Classical
variable {k h x y z : Nat} {a b c u v : B} {f g : B → Tag}

def Same (h : Nat) (f : B → Tag) : Prop :=
  ∀ {a b : B}, R h a b → f a = f b
def Complete (h : Nat) (f : B → Tag) : Prop :=
  ∀ {a b : B}, ht a ≤ h → ht b ≤ h → f a = f b → R h a b

def tune (k x y z : Nat) : Tag :=
  if 3*2^k < x ∧ 2^k < y ∧ 3*2^k < z then U x y z else F (x+y+z)

def rescue (k x : Nat) (t : B) (z : Nat) : Tag :=
  match t with
  | .tip _ => F (x+1+z)
  | .fork a b => if x ≤ 2*2^k then tune k (x+sz a) (sz b) z
                 else tune k x (sz a) (sz b+z)

noncomputable def tri (k : Nat) (g : B → Tag) (x : Nat) (t : B) (z : Nat) : Tag :=
  if Light (k+2) t then tune k x (sz t) z
  else if 2*2^k < x ∧ 2*2^k < z then T x (g t) z
  else rescue k x t z

noncomputable def nearL (k : Nat) (g : B → Tag) (p : B) (z : Nat) : Tag :=
  match p with
  | .tip _ => F (1+z)
  | .fork a b => tri k g (sz a) b z

noncomputable def nearR (k : Nat) (g : B → Tag) (x : Nat) (p : B) : Tag :=
  match p with
  | .tip _ => F (x+1)
  | .fork a b => tri k g x a (sz b)

noncomputable def combine (k : Nat) (f g : B → Tag) (a b : B) : Tag :=
  if Light (k+3) b then nearL k g a (sz b)
  else if Light (k+3) a then nearR k g (sz a) b else D (f a) (f b)

noncomputable def big (k : Nat) (f g : B → Tag) : B → Tag
  | .tip _ => F 1
  | .fork a b => combine k f g a b

theorem tuneF (h : ¬ (3*2^k < x ∧ 2^k < y ∧ 3*2^k < z)) :
    tune k x y z = F (x+y+z) := if_neg h

theorem root_safe (u : x ≤ 2*2^k ∨ z ≤ 2*2^k)
    (ha : sz a ≤ 2^k) (hc : sz c ≤ 2^k) :
    rescue k x ((a ◇ b) ◇ c) z = rescue k x (a ◇ b ◇ c) z := by
  simp only [rescue,sz_node]
  split
  · rw [tuneF (by omega), tuneF (by omega)]
    simp only [Nat.add_assoc]
  · rw [tuneF (by omega), tuneF (by omega)]
    simp only [Nat.add_assoc]

theorem rescue_step (e : x ≤ 2*2^k ∨ z ≤ 2*2^k) (s : Step a b)
    (ha : ht a ≤ k+2) (hb : ht b ≤ k+2) :
    rescue k x a z = rescue k x b z := by
  cases s with
  | right l m r =>
    simp only [ht_node] at ha hb
    exact root_safe e (bound (by omega)) (bound (by omega))
  | left l m r =>
    simp only [ht_node] at ha hb
    exact (root_safe e (bound (by omega)) (bound (by omega))).symm
  | underL t s | underR t s => simp only [rescue,step_sz s]

theorem tri_step (sig : Same (k+2) g) (x z : Nat) (s : Step a b)
    (ha : ht a ≤ k+2) (hb : ht b ≤ k+2) :
    tri k g x a z = tri k g x b z := by
  have p := step_r s ha hb
  unfold tri
  rw [light_iff p,step_sz s,sig p]
  split
  · rfl
  · split
    · rfl
    · exact rescue_step (by omega) s ha hb

theorem left_root (ha : ht a ≤ k+1) (hc : ht c ≤ k+1) :
    nearL k g ((a ◇ b) ◇ c) z = nearL k g (a ◇ b ◇ c) z := by
  have ua := bound ha
  rw [cap1] at ua
  simp only [nearL,sz_node,tri,if_pos (light_self hc)]
  by_cases L : Light (k+2) (b ◇ c)
  · have s := L.cap
    rw [cap1,sz_node] at s
    rw [if_pos L,tuneF (by omega),tuneF (by omega)]
    simp only [Nat.add_assoc]
  · rw [if_neg L,if_neg (by omega),rescue,if_pos ua]

theorem right_root (ha : ht a ≤ k+1) (hc : ht c ≤ k+1) :
    nearR k g x ((a ◇ b) ◇ c) = nearR k g x (a ◇ b ◇ c) := by
  have uc := bound hc
  rw [cap1] at uc
  simp only [nearR,sz_node,tri,if_pos (light_self ha)]
  by_cases L : Light (k+2) (a ◇ b)
  · have s := L.cap
    rw [cap1,sz_node] at s
    rw [if_pos L,tuneF (by omega),tuneF (by omega)]
    simp only [Nat.add_assoc]
  · rw [if_neg L,if_neg (by omega),rescue]
    split
    · rw [tuneF (by omega),tuneF (by omega)]; simp only [Nat.add_assoc]
    · rfl

theorem nearL_path (sig : Same (k+2) g) (z : Nat) (p : R (k+3) a b) :
    nearL k g a z = nearL k g b z := by
  induction p with
  | refl => rfl
  | cons ha s p ih =>
    have hb := st p
    change ht _ ≤ _ at ha
    refine Eq.trans ?_ ih
    cases s with
    | right l m r =>
      simp only [ht_node] at ha hb
      exact left_root (by omega) (by omega)
    | left l m r =>
      simp only [ht_node] at ha hb
      exact (left_root (by omega) (by omega)).symm
    | underL _ e => simp only [nearL,step_sz e]
    | underR _ e =>
      rw [ht_node] at ha hb
      exact tri_step sig _ _ e (by omega) (by omega)

theorem nearR_path (sig : Same (k+2) g) (x : Nat) (p : R (k+3) a b) :
    nearR k g x a = nearR k g x b := by
  induction p with
  | refl => rfl
  | cons ha s p ih =>
    have hb := st p
    change ht _ ≤ _ at ha
    refine Eq.trans ?_ ih
    cases s with
    | right l m r =>
      simp only [ht_node] at ha hb
      exact right_root (by omega) (by omega)
    | left l m r =>
      simp only [ht_node] at ha hb
      exact (right_root (by omega) (by omega)).symm
    | underR _ e => simp only [nearR,step_sz e]
    | underL _ e =>
      rw [ht_node] at ha hb
      exact tri_step sig _ _ e (by omega) (by omega)

theorem nearL_short (sig : Same (k+2) g) (z : Nat) (L : Light (k+3) a) :
    nearL k g a z = F (sz a+z) := by
  obtain ⟨t,p,ht'⟩ := L
  rw [nearL_path sig z p, r_size p]
  cases t with
  | tip u => cases u; rfl
  | fork u v =>
    rw [ht_node] at ht'
    have us := bound (a:=u) (h:=k+1) (by omega)
    rw [cap1] at us
    have l := light_self (a:=v) (h:=k+1) (by omega)
    simp only [nearL,tri,if_pos l,sz_node]
    exact tuneF (by omega)

theorem nearR_short (sig : Same (k+2) g) (x : Nat) (L : Light (k+3) a) :
    nearR k g x a = F (x+sz a) := by
  obtain ⟨t,p,ht'⟩ := L
  rw [nearR_path sig x p,r_size p]
  cases t with
  | tip u => cases u; rfl
  | fork u v =>
    rw [ht_node] at ht'
    have vs := bound (a:=v) (h:=k+1) (by omega)
    rw [cap1] at vs
    have l := light_self (a:=u) (h:=k+1) (by omega)
    simp only [nearR,tri,if_pos l,sz_node]
    rw [tuneF (by omega),Nat.add_assoc]

theorem byRight (f g : B → Tag) (l : Light (k+3) b) :
    combine k f g a b = nearL k g a (sz b) := if_pos l

theorem byLeft (f : B → Tag) (sig : Same (k+2) g) (l : Light (k+3) a) :
    combine k f g a b = nearR k g (sz a) b := by
  unfold combine
  rw [if_pos l]
  split
  · rename_i lb; rw [nearL_short sig _ l,nearR_short sig _ lb]
  · rfl

theorem combine_path (sf : Same (k+3) f) (sg : Same (k+2) g)
    (p : R (k+3) a u) (q : R (k+3) b v) :
    combine k f g a b = combine k f g u v := by
  unfold combine
  rw [light_iff p,light_iff q,r_size p,r_size q,sf p,sf q,
       nearL_path sg _ p,nearR_path sg _ q]

theorem big_root (sg : Same (k+2) g) (ha : ht a ≤ k+2) (hc : ht c ≤ k+2) :
    big k f g ((a ◇ b) ◇ c) = big k f g (a ◇ b ◇ c) := by
  simp only [big,byRight f g (light_self hc), byLeft f sg (light_self ha),nearL,nearR]

theorem big_same (sf : Same (k+3) f) (sg : Same (k+2) g) : Same (k+4) (big k f g) := by
  intro a b p
  induction p with
  | refl => rfl
  | cons ha s p ih =>
    have hb := st p
    change ht _ ≤ _ at ha
    refine Eq.trans ?_ ih
    cases s with
    | right l m r =>
      simp only [ht_node] at ha hb
      exact big_root sg (by omega) (by omega)
    | left l m r =>
      simp only [ht_node] at ha hb
      exact (big_root sg (by omega) (by omega)).symm
    | underL c e =>
      rw [ht_node] at ha hb
      exact combine_path sf sg (step_r e (by omega) (by omega)) (rr (by omega))
    | underR c e =>
      rw [ht_node] at ha hb
      exact combine_path sf sg (rr (by omega)) (step_r e (by omega) (by omega))
end Paren

/-! ## Normalization and completeness of the labels -/

namespace Paren
open Tag
open Classical

theorem two {a : B} (n : sz a = 2) : a = o ◇ o := by
  obtain ⟨l,r,rfl⟩ := forked a (by omega)
  rw [sz_node] at n
  have := pos l; have := pos r
  rw [unit_size (a:=l) (by omega),unit_size (a:=r) (by omega)]

inductive Core (k : Nat) : Nat → B → Prop
  | small {t : B} : sz t ≤ 2 → ht t ≤ k+4 → Core k (sz t) t
  | grid {x y z : Nat} : Box k x y z → (Move k x y ∨ Move k z y) →
      Core k (x+y+z) (triple k x y z)

inductive Rep (k : Nat) (f g : B → Tag) : Tag → B → Prop
  | main {n a} : Core k n a → Rep k f g (F n) a
  | locked {x y z} : Box k x y z → Rep k f g (U x y z) (triple k x y z)
  | trapped {a b c : B} : ht a ≤ k+2 → ht b ≤ k+2 → ht c ≤ k+2 →
      Rep k f g (T (sz a) (g b) (sz c)) ((a ◇ b) ◇ c)
  | dead {a b : B} : ht a ≤ k+3 → ht b ≤ k+3 → Rep k f g (D (f a) (f b)) (a ◇ b)

variable {a b c t : B} {k n : Nat} {f g : B → Tag} {tag : Tag}

theorem core_path {m : Nat} (p : Core k n a) (r : Core k m b) (e : n=m) : R (k+4) a b := by
  cases p with
  | small h u =>
    have pa := pos a
    cases r with
    | small j v =>
      by_cases ax : sz a = 1
      · have ab := (unit_size ax).trans (unit_size (a:=b) (by omega)).symm
        rw [←ab]; exact rr u
      · have ab := (two (a:=a) (by omega)).trans (two (a:=b) (by omega)).symm
        rw [←ab]; exact rr u
    | grid s _ =>
      have := s.xp; have := s.yp; have := s.zp
      omega
  | grid s ok =>
    cases r with
    | small j _ =>
      have := s.xp; have := s.yp; have := s.zp
      omega
    | grid p op => exact plain s p ok op e

theorem rep_path {t' : Tag} (cf : Complete (k+3) f) (cg : Complete (k+2) g)
    (p : Rep k f g tag a) (r : Rep k f g t' b) (e : tag=t') : R (k+4) a b := by
  cases p <;> cases r <;> simp only [Tag.F.injEq,Tag.D.injEq,Tag.T.injEq,Tag.U.injEq,reduceCtorEq] at e
  · exact core_path ‹Core k _ a› ‹Core k _ b› e
  · rename_i x y z s l m n d
    obtain ⟨rfl,rfl,rfl⟩ := e
    have hx := (outSpec s.xp s.xu).2
    have hy := (midSpec s.yp s.yu).2
    have hz := (outSpec s.zp s.zu).2
    exact rr (by simp only [triple,ht_node]; omega)
  · rename_i h j l _ _ _ h' j' l'
    exact freedom h j l h' l' e.1 (cg j j' e.2.1) e.2.2
  · rename_i h j _ _ h' j'
    exact (cf h h' e.1).pair (cf j j' e.2)

def Normal (k : Nat) (f g : B → Tag) (tag : Tag) (a : B) :=
  ∃ b, R (k+4) a b ∧ Rep k f g tag b

theorem Normal.back (m : Normal k f g tag b) (p : R (k+4) a b) :
    Normal k f g tag a := by
  obtain ⟨t,q,s⟩ := m
  exact ⟨t,p.thenP q,s⟩

theorem norm_mid (ha : ht a ≤ k+2) (hb : ht b ≤ k+1) (hc : ht c ≤ k+2) :
    Normal k f g (tune k (sz a) (sz b) (sz c)) ((a ◇ b) ◇ c) := by
  have ax := bound ha; have by' := bound hb; have cz := bound hc
  rw [cap2] at ax cz; rw [cap1] at by'
  have p : Box k (sz a) (sz b) (sz c) := ⟨pos _,pos _,pos _,ax,by',cz⟩
  refine ⟨_,useTri ha hb hc rfl rfl rfl,?_⟩
  unfold tune
  split
  · exact .locked p
  · exact .main (.grid p (by unfold Move; omega))

theorem turn (ha : ht a ≤ k) (hb : ht b ≤ k) (hc : ht c ≤ k) :
    R (k+2) ((a ◇ b) ◇ c) (a ◇ b ◇ c) := rot ha hb hc

theorem norm_tri (ha : ht a ≤ k+2) (hb : ht b ≤ k+2) (hc : ht c ≤ k+2) :
    Normal k f g (tri k g (sz a) b (sz c)) ((a ◇ b) ◇ c) := by
  unfold tri
  split
  · rename_i e
    obtain ⟨t,p,v⟩ := e
    rw [r_size p]
    exact (norm_mid ha (Nat.le_of_lt_succ v) hc).back (ll (lr p ha) (Nat.le.step hc))
  rename_i neg
  split
  · exact ⟨_,rr (by simp only [ht_node]; omega),.trapped ha hb hc⟩
  rename_i no
  cases b with
  | tip x => cases x; exact False.elim (neg (light_self (Nat.zero_le _)))
  | fork u v =>
    rw [ht_node] at hb
    rw [rescue]
    split
    · rename_i ub
      obtain ⟨a',e,h⟩ := make (pos a) (h:=k+1) (by rw [cap1]; exact ub)
      have p := freedom ha (b:=u ◇ v) (by rw [ht_node]; omega) hc (Nat.le.step h)
        hc e.symm (rr (by rw [ht_node]; omega)) rfl
      have d := ll (turn h (b:=u) (c:=v) (by omega) (by omega)).sym (Nat.le.step hc)
      have m := norm_mid (k:=k) (a:=a' ◇ u) (b:=v) (by rw [ht_node]; omega) (by omega) hc
            (f:=f) (g:=g)
      rw [sz_node,e] at m
      exact m.back (p.thenP d)
    · obtain ⟨c',e,h⟩ := make (pos c) (h:=k+1) (by rw [cap1]; omega)
      have p := freedom ha (b:=u ◇ v) (by rw [ht_node]; omega) hc ha (Nat.le.step h)
        rfl (rr (by rw [ht_node]; omega)) e.symm
      have d := lr (turn (a:=u) (b:=v) (by omega) (by omega) h) (Nat.le.step ha)
      have vu : ht (v ◇ c') ≤ k+2 := by rw [ht_node]; omega
      have m := norm_mid (k:=k) (b:=u) ha (by omega) vu (f:=f) (g:=g)
      rw [sz_node,e] at m
      exact m.back (p.thenP ((turn ha (b:=u ◇ v) (by rw [ht_node]; omega)
         (Nat.le.step h)).thenP (d.thenP (turn ha (b:=u) (by omega) vu).sym)))

theorem normalize (sg : Same (k+2) g) (h : ht t ≤ k+4) :
    Normal k f g (big k f g t) t := by
  cases t with
  | tip u => cases u; exact ⟨_,rr h,.main (.small (t:=o) (by decide) h)⟩
  | fork a b =>
    rw [ht_node] at h
    rw [big]
    by_cases n : sz a+sz b ≤ 2
    · have := pos a; have := pos b
      have ea := unit_size (a:=a) (by omega); have eb := unit_size (a:=b) (by omega)
      subst a b
      rw [byRight f g (light_self (a:=o) (h:=k+2) (Nat.zero_le _))]
      exact ⟨_,rr (by rw [ht_node]; omega),
        .main (.small (t:=o ◇ o) (by decide) (by rw [ht_node];omega))⟩
    by_cases l : Light (k+3) b ∧ 1 < sz a
    · rw [byRight f g l.1]
      obtain ⟨u,v,rfl⟩ := forked a l.2
      obtain ⟨c,p,w⟩ := l.1
      rw [r_size p,nearL]
      have h' : ht (u ◇ v) ≤ k+3 := by omega
      rw [ht_node] at h
      exact (norm_tri (a:=u) (b:=v) (by omega) (by omega)
        (Nat.le_of_lt_succ w)).back (lr p h')
    by_cases m : Light (k+3) a
    · have pb := pos b
      have nb : 1 < sz b := by
        apply Classical.byContradiction; intro fail
        have eb := unit_size (a:=b) (by omega)
        have lb : Light (k+3) b := by rw [eb]; exact light_self (Nat.zero_le _)
        exact l ⟨lb,by omega⟩
      rw [byLeft f sg m]
      obtain ⟨v,u,rfl⟩ := forked b nb
      obtain ⟨d,p,w⟩ := m
      rw [r_size p,nearR]
      have h' : ht (v ◇ u) ≤ k+3 := by omega
      rw [ht_node] at h
      have hv : ht v ≤ k+2 := by omega
      have hu : ht u ≤ k+2 := by omega
      have hd : ht d ≤ k+2 := Nat.le_of_lt_succ w
      exact (norm_tri hd hv hu).back ((ll p h').thenP (turn hd hv hu).sym)
    have pa := pos a
    have na : 1 < sz a := by
      apply Classical.byContradiction; intro fail
      have ea := unit_size (a:=a) (by omega)
      apply m; rw [ea]; exact light_self (Nat.zero_le _)
    have mb : ¬ Light (k+3) b := fun j => l ⟨j,na⟩
    unfold combine; rw [if_neg m,if_neg mb]
    exact ⟨_,rr (by rw [ht_node]; omega),.dead (by omega) (by omega)⟩

theorem big_complete (sg : Same (k+2) g) (cf : Complete (k+3) f)
    (cg : Complete (k+2) g) : Complete (k+4) (big k f g) := by
  intro a b ha hb eq
  obtain ⟨a',p,u⟩ := normalize (f:=f) sg ha
  obtain ⟨b',q,v⟩ := normalize (f:=f) sg hb
  exact p.thenP ((rep_path cf cg u v eq).thenP q.sym)
end Paren

/-! ## Base cases and the fixed-split obstruction -/

namespace Paren
open Tag
variable {h k x n : Nat} {a b c u v w : B}

def Uniform (h : Nat) : Prop :=
  ∀ {a b : B}, ht a ≤ h → ht b ≤ h → sz a = sz b → R h a b

theorem le_two (ha : ht a ≤ h) (_hb : ht b ≤ h) (p : sz a ≤ 2)
    (e : sz a=sz b) : R h a b := by
  have := pos a
  by_cases ax : sz a = 1
  · have ab := (unit_size ax).trans (unit_size (a:=b) (by omega)).symm
    rw [←ab]; exact rr ha
  · have ab := (two (a:=a) (by omega)).trans (two (a:=b) (by omega)).symm
    rw [←ab]; exact rr ha

theorem uni1 : Uniform 1 := by
  intro a b ha hb e
  exact le_two ha hb (bound ha) e

theorem uni2 : Uniform 2 := by
  intro a b ha hb e
  by_cases h : sz a≤2
  · exact le_two ha hb h e
  obtain ⟨l,r,rfl⟩ := forked a (by omega)
  obtain ⟨u,v,rfl⟩ := forked b (by omega)
  rw [ht_node] at ha hb
  simp only [sz_node] at h e
  have hl : ht l ≤ 1 := by omega
  have hr : ht r ≤ 1 := by omega
  have hu : ht u ≤ 1 := by omega
  have hv : ht v ≤ 1 := by omega
  have ul : sz l ≤ 2 := bound hl
  have ur : sz r ≤ 2 := bound hr
  have uu : sz u ≤ 2 := bound hu
  have uv : sz v ≤ 2 := bound hv
  have := pos l; have := pos r; have := pos u; have := pos v
  by_cases a : sz l = sz u
  · exact (uni1 hl hu a).pair (uni1 hr hv (by omega))
  have change1 : ∀ s t : B, sz s=2 → sz t=1 → s ◇ t = (o ◇ o) ◇ o := by
    intro s t i j; rw [two i,unit_size j]
  have change2 : ∀ s t : B, sz s=1 → sz t=2 → s ◇ t = o ◇ o ◇ o := by
    intro s t i j; rw [two j,unit_size i]
  have m := turn (a:=o) (b:=o) (c:=o) (k:=0) (by decide) (by decide) (by decide)
  by_cases eq : sz l=2
  · rw [change1 l r eq (by omega),change2 u v (by omega) (by omega)]; exact m
  · rw [change2 l r (by omega) (by omega),change1 u v (by omega) (by omega)]; exact m.sym

def bar (h : Nat) : B → Tag
  | .tip _ => F 1
  | .fork a b => if 2^h < sz a ∧ 2^h < sz b then D (F (sz a)) (F (sz b)) else F (sz a + sz b)

theorem bar_same (h : Nat) : Same (h+2) (bar h) := by
  intro a b p
  induction p with
  | refl => rfl
  | cons ha s p ih =>
    have hb := st p
    change ht _ ≤ _ at ha
    refine Eq.trans ?_ ih
    cases s with
    | right l m r | left l m r =>
      simp only [ht_node] at ha hb
      have := bound (a:=l) (h:=h) (by omega)
      have := bound (a:=r) (h:=h) (by omega)
      simp only [bar,sz_node]
      rw [if_neg (by omega),if_neg (by omega)]
      simp only [Nat.add_assoc]
    | underL _ e | underR _ e => simp only [bar,step_sz e]

theorem fixed3 (ha : ht (a ◇ b) ≤ 3) (hb : ht (u ◇ v) ≤ 3)
    (e : sz a + sz b = sz u + sz v) (l : sz a=sz u ∨ sz b=sz v) :
    R 3 (a ◇ b) (u ◇ v) := by
  rw [ht_node] at ha hb
  exact (uni2 (by omega) (by omega) (by omega)).pair
    (uni2 (by omega) (by omega) (by omega))

theorem triple3 (ha : ht a ≤ 1) (hb : ht b ≤ 1) (hc : ht c ≤ 1)
    (hu : ht u ≤ 1) (hv : ht v ≤ 1) (hw : ht w ≤ 1)
    (e : sz a+sz b+sz c=sz u+sz v+sz w) :
    R 3 ((a ◇ b) ◇ c) ((u ◇ v) ◇ w) := by
  have p := turn ha hb hc
  have t := turn hu hv hw
  by_cases ex : sz a=sz u
  · exact p.thenP ((fixed3 (en p) (en t) (by simp only [sz_node]; omega) (.inl ex)).thenP t.sym)
  by_cases ez : sz c=sz w
  · exact fixed3 (st p) (st t) (by simp only [sz_node]; omega) (.inr ez)
  have a1 : sz a ≤ 2 := bound ha
  have a2 : sz b ≤ 2 := bound hb
  have a3 : sz c ≤ 2 := bound hc
  have u1 : sz u ≤ 2 := bound hu
  have u2 : sz v ≤ 2 := bound hv
  have u3 : sz w ≤ 2 := bound hw
  have := pos a; have := pos b; have := pos c; have := pos u; have := pos v; have := pos w
  have inter : ∀ a b c u v w : B, ht a≤1 → ht b≤1 → ht c≤1 → ht u≤1 → ht v≤1 → ht w≤1 →
      sz a+sz b+sz c=sz u+sz v+sz w → 0 < sz b+sz c-sz w → sz b+sz c-sz w ≤ 2 →
      R 3 ((a ◇ b) ◇ c) ((u ◇ v) ◇ w) := by
    intro a b c u v w ha hb hc hu hv hw E lo hi
    obtain ⟨m,em,hm⟩ := make (h:=1) lo hi
    have A := turn ha hb hc
    have M := turn ha hm hw
    have B' := turn hu hv hw
    exact A.thenP ((fixed3 (en A) (en M) (by simp only [sz_node]; omega) (.inl rfl)).thenP
      (M.sym.thenP (fixed3 (st M) (st B') (by simp only [sz_node]; omega) (.inr rfl))))
  by_cases valid : 0 < sz b+sz c-sz w ∧ sz b+sz c-sz w ≤ 2
  · exact inter _ _ _ _ _ _ ha hb hc hu hv hw e valid.1 valid.2
  · exact (inter _ _ _ _ _ _ hu hv hw ha hb hc e.symm (by omega) (by omega)).sym

theorem to3 (ha : ht a≤2) (hb : ht b≤2) (e : sz a ≤ 2 ∨ sz b ≤ 2)
    (n : 2<sz a+sz b) :
    ∃ u v w, ht u≤1 ∧ ht v≤1 ∧ ht w≤1 ∧ R 3 (a ◇ b) ((u ◇ v) ◇ w) := by
  have pa := pos a; have pb := pos b
  by_cases z : sz b≤2 ∧ 1<sz a
  · obtain ⟨u,v,rfl⟩ := forked a z.2
    rw [ht_node] at ha
    obtain ⟨w,ew,hw⟩ := make (h:=1) pb z.1
    exact ⟨u,v,w,by omega,by omega,hw,lr (uni2 hb (by omega) ew.symm) (by rw [ht_node]; omega)⟩
  obtain ⟨v,w,rfl⟩ := forked b (by omega)
  rw [ht_node] at hb
  obtain ⟨u,eu,hu⟩ := make (h:=1) pa (by change sz a ≤ 2; omega)
  exact ⟨u,v,w,hu,by omega,by omega,
    (ll (uni2 ha (by omega) eu.symm) (by rw [ht_node]; omega)).thenP
      (turn hu (by omega) (by omega)).sym⟩

theorem complete3 : Complete 3 (bar 1) := by
  intro a b ha hb e
  have sz3 : ∀ t, match bar 1 t with
    | F n => sz t = n
    | D (F x) (F y) => sz t = x+y
    | _ => False := by
    intro t
    cases t with
    | tip z => cases z; rfl
    | fork s t =>
      by_cases u : 2^1 < sz s ∧ 2^1 < sz t
      · simp only [bar, if_pos u, sz_node]
      · simp only [bar, if_neg u, sz_node]
  have eq : sz a=sz b := by
    have ea := sz3 a; have eb := sz3 b
    rw [e] at ea
    generalize bar 1 b = q at ea eb
    split at ea <;> simp_all
  by_cases sm : sz a ≤ 2
  · exact le_two ha hb sm eq
  obtain ⟨l,r,rfl⟩ := forked a (by omega)
  obtain ⟨s,t,rfl⟩ := forked b (by omega)
  rw [sz_node] at sm eq
  rw [sz_node] at eq
  simp only [bar, Nat.pow_one] at e
  by_cases h : 2 < sz l ∧ 2 < sz r
  · rw [if_pos h] at e
    split at e
    · simp only [Tag.D.injEq,Tag.F.injEq] at e
      exact fixed3 ha hb eq (.inl e.1)
    · contradiction
  have h' : ¬(2 < sz s ∧ 2 < sz t) := by
    intro contra; rw [if_pos contra,if_neg h] at e; contradiction
  rw [ht_node] at ha hb
  obtain ⟨a,b,c,A,B',C,p⟩ := to3 (a:=l) (b:=r) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u,v,w,U,V,W,q⟩ := to3 (a:=s) (b:=t) (by omega) (by omega) (by omega) (by omega)
  have ep := r_size p; have eq' := r_size q
  simp only [sz_node] at ep eq'
  exact p.thenP ((triple3 A B' C U V W (by omega)).thenP q.sym)
end Paren

/-! ## Exact reachability and minimum peak -/

namespace Paren
open Tag
open Classical
variable {h k : Nat} {a b : B}

noncomputable def label : Nat → B → Tag
  | 0 | 1 | 2 => fun t => F (sz t)
  | 3 => bar 1
  | k+4 => big k (label (k+3)) (label (k+2))

theorem sound (h : Nat) : Same h (label h) ∧ Complete h (label h) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    match h with
    | 0 | 1 =>
      all_goals
        constructor
        · intro a b p; exact congrArg F (r_size p)
        · intro a b ha hb eq
          apply le_two ha hb
          · have := bound ha; omega
          · exact Tag.F.inj eq
    | 2 =>
      constructor
      · intro a b p; exact congrArg F (r_size p)
      · intro a b ha hb eq; exact uni2 ha hb (Tag.F.inj eq)
    | 3 => exact ⟨bar_same 1,complete3⟩
    | k+4 =>
      have f := ih (k+3) (by omega)
      have g := ih (k+2) (by omega)
      rw [label]
      exact ⟨big_same f.1 g.1,big_complete g.1 f.2 g.2⟩

theorem classify (ha : ht a ≤ h) (hb : ht b ≤ h) :
    R h a b ↔ label h a = label h b := ⟨(sound h).1,(sound h).2 ha hb⟩

theorem short_F (ha : ht a ≤ h) : label (h+1) a = F (sz a) := by
  match h with
  | 0 | 1 => rfl
  | 2 =>
    cases a with
    | tip x => cases x; rfl
    | fork l r =>
      rw [ht_node] at ha
      have := bound (a:=l) (h:=1) (by omega)
      change bar 1 (l ◇ r) = _
      rw [bar,if_neg (by omega),sz_node]
  | k+3 =>
    rw [label]
    cases a with
    | tip x => cases x; rfl
    | fork l r =>
      rw [ht_node] at ha
      have hl := light_self (a:=l) (h:=k+2) (by omega)
      have hr := light_self (a:=r) (h:=k+2) (by omega)
      rw [big,byRight _ _ hr,nearL_short (sound _).1 _ hl,sz_node]

theorem light_test (ha : ht a ≤ h+1) :
    Light (h+1) a ↔ sz a ≤ 2^h ∧ label (h+1) a = F (sz a) := by
  constructor
  · intro L
    refine ⟨L.cap,?_⟩
    obtain ⟨b,p,t⟩ := L
    rw [(sound _).1 p,r_size p]
    exact short_F (Nat.le_of_lt_succ t)
  · rintro ⟨s,e⟩
    obtain ⟨b,u,v⟩ := make (pos a) s
    exact ⟨b,(sound _).2 ha (Nat.le.step v) (by rw [e,short_F v,u]),Nat.lt_succ_of_le v⟩

theorem short_of_size (p : R (h+1) a b) (hb : ht b ≤ h) :
    label (h+1) a = F (sz a) := by
  rw [(sound _).1 p,r_size p,short_F hb]

theorem label_node (_ha : ht a ≤ k+2) (hc : ht b ≤ k+2) (t : B) :
    label (k+4) ((a ◇ t) ◇ b) =
      tri k (label (k+2)) (sz a) t (sz b) := by
  rw [label,big,byRight _ _ (light_self hc),nearL]

def Minimum (h : Nat) (s t : B) : Prop :=
  R h s t ∧ ∀ k, R k s t → h ≤ k

theorem minimum_iff (e : sz a = sz b) (H : Nat) (E : H=max (ht a) (ht b)) :
    Minimum (if label H a = label H b then H else H+1) a b := by
  have ha : ht a ≤ H := by omega
  have hb : ht b ≤ H := by omega
  split
  · rename_i l
    refine ⟨(classify ha hb).mpr l,?_⟩
    intro k p
    have := st p; have := en p; omega
  · rename_i l
    refine ⟨r0 ha hb e,?_⟩
    intro k p
    have := st p; have := en p
    by_cases f : k=H
    · subst k; exact False.elim (l ((classify ha hb).mp p))
    · omega

end Paren

/-! ## An executable decision procedure and its refinement proof -/

/-!
Executable, bottom-up evaluation. A node keeps only its size, its label, the
two sizes at its cut, and the corresponding records of its children.
-/
namespace Paren
open Tag
namespace Algo

/-- Test c * 2^d < n, with a clipped shift so large caps do not create huge integers. -/
def exceeds (c d n : Nat) : Bool :=
  decide (c * (2^min d (n.log2+1)) < n)

theorem exceeds_ok (c d n : Nat) : exceeds c d n = true ↔ c * 2^d < n := by
  unfold exceeds
  rw [decide_eq_true_eq]
  by_cases e : d ≤ n.log2+1
  · rw [Nat.min_eq_left e]
  rw [Nat.min_eq_right (by omega)]
  by_cases z : n = 0
  · subst n; simp
  by_cases u : c = 0
  · subst c; simp
  have a := (Nat.log2_lt (n:=n) (k:=n.log2+1) z).mp (by omega)
  have b := (Nat.log2_lt (n:=n) (k:=d) z).mp (by omega)
  have := Nat.mul_le_mul_right (2^(n.log2+1)) (show 1≤c by omega)
  have := Nat.mul_le_mul_right (2^d) (show 1≤c by omega)
  omega

structure Cell where
  n : Nat
  tag : Tag
  cut : Option (Nat × Nat)
  deriving Repr
structure View where
  me : Cell
  kids : Option (Cell × Cell)
  deriving Repr

def flexible (d : Nat) (r : Cell) : Bool :=
  !exceeds 1 d r.n && decide (r.tag=F r.n)

def finish (k x y z : Nat) : Tag :=
  if exceeds 3 k x && exceeds 1 k y && exceeds 3 k z then U x y z else F (x+y+z)

def repair (k x : Nat) (s : Cell) (z : Nat) : Tag :=
  match s.cut with
  | none => F (x+1+z)
  | some (u,v) => if exceeds 2 k x then finish k x u (v+z)
                 else finish k (x+u) v z

def three (k x : Nat) (s : Cell) (z : Nat) : Tag :=
  if flexible (k+1) s then finish k x s.n z
  else if exceeds 2 k x && exceeds 2 k z then T x s.tag z
  else repair k x s z

def left (k : Nat) (v : View) (z : Nat) : Tag :=
  match v.kids with
  | none => F (1+z)
  | some (a,b) => three k a.n b z

def right (k : Nat) (x : Nat) (v : View) : Tag :=
  match v.kids with
  | none => F (x+1)
  | some (a,b) => three k x a b.n

def which (h : Nat) (a b : View) : Tag :=
  match h with
  | 0 | 1 | 2 => F (a.me.n+b.me.n)
  | 3 => if 2 < a.me.n ∧ 2 < b.me.n then D (F a.me.n) (F b.me.n) else F (a.me.n+b.me.n)
  | k+4 =>
    if flexible (k+2) b.me then left k a b.me.n
    else if flexible (k+2) a.me then right k a.me.n b
    else D a.me.tag b.me.tag

def node (h : Nat) (a b : View) : View :=
  ⟨⟨a.me.n+b.me.n,which h a b,some (a.me.n,b.me.n)⟩,some (a.me,b.me)⟩

def scan (h : Nat) : B → View
  | .tip _ => ⟨⟨1,F 1,none⟩,none⟩
  | .fork a b => node h (scan (h-1) a) (scan (h-1) b)

def linked (h : Nat) (a b : B) : Bool :=
  decide (ht a ≤ h) && decide (ht b ≤ h) && decide ((scan h a).me.tag = (scan h b).me.tag)

def peak (a b : B) : Nat :=
  let H := max (ht a) (ht b)
  if linked H a b then H else H+1

open Classical
noncomputable def cell (h : Nat) (t : B) : Cell :=
  ⟨sz t, label h t,match t with
    | .tip _ => none
    | .fork a b => some (sz a,sz b)⟩
noncomputable def ideal (h : Nat) (t : B) : View :=
  ⟨cell h t,match t with
    | .tip _ => none
    | .fork a b => some (cell (h-1) a,cell (h-1) b)⟩

variable {k h x y z : Nat} {a b t : B}
theorem flex_ok (e : ht t ≤ h+1) : flexible h (cell (h+1) t) = true ↔ Light (h+1) t := by
  have n : (!exceeds 1 h (sz t)) = true ↔ sz t ≤ 2^h := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    rw [ne_eq,exceeds_ok,Nat.one_mul,Nat.not_lt]
  rw [light_test e]
  change (!exceeds 1 h (sz t) && decide (label (h+1) t = F (sz t))) = true ↔ _
  rw [Bool.and_eq_true,n,decide_eq_true_eq]

@[simp] theorem finish_ok (k x y z : Nat) : finish k x y z = tune k x y z := by
  simp only [finish,Bool.and_eq_true,exceeds_ok,Nat.one_mul,tune,and_assoc]

theorem repair_ok (k x z : Nat) (t : B) :
    repair k x (cell (k+2) t) z = rescue k x t z := by
  cases t with
  | tip _ => rfl
  | fork l r =>
    simp only [repair,cell,exceeds_ok,finish_ok,rescue]
    split <;> split <;> first | rfl | omega

theorem three_ok (e : ht t ≤ k+2) :
    three k x (cell (k+2) t) z = tri k (label (k+2)) x t z := by
  simp only [three,flex_ok e,finish_ok,Bool.and_eq_true,exceeds_ok,repair_ok,tri]
  rfl

theorem left_ok (e : ht t ≤ k+3) (z : Nat) :
    left k (ideal (k+3) t) z = nearL k (label (k+2)) t z := by
  cases t with
  | tip _ => rfl
  | fork a b =>
    rw [ht_node] at e
    exact three_ok (k:=k) (x:=sz a) (z:=z) (t:=b) (by omega)

theorem right_ok (e : ht t ≤ k+3) (x : Nat) :
    right k x (ideal (k+3) t) = nearR k (label (k+2)) x t := by
  cases t with
  | tip _ => rfl
  | fork a b =>
    rw [ht_node] at e
    exact three_ok (k:=k) (x:=x) (z:=sz b) (t:=a) (by omega)

theorem which_ok (ha : ht a ≤ h) (hb : ht b ≤ h) :
    which (h+1) (ideal h a) (ideal h b) = label (h+1) (a ◇ b) := by
  match h with
  | 0 | 1 => simp only [which,label,ideal,cell,sz_node]
  | 2 => simp only [which,label,ideal,cell,bar,show 2^1=2 by rfl]
  | k+3 =>
    rw [which,label,big,combine]
    have ca : (ideal (k+3) a).me = cell (k+3) a := rfl
    have cb : (ideal (k+3) b).me = cell (k+3) b := rfl
    rw [ca,cb,left_ok ha,right_ok hb]
    apply ite_congr (propext (flex_ok hb))
    · intro; rfl
    · intro; apply ite_congr (propext (flex_ok ha)) <;> intro <;> rfl

theorem scan_correct (e : ht t ≤ h) : scan h t = ideal h t := by
  induction t generalizing h with
  | tip x =>
    cases x
    match h with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  | fork l r il ir =>
    rw [ht_node] at e
    cases h with
    | zero => omega
    | succ d =>
      have hl : ht l ≤ d := by omega
      have hr : ht r ≤ d := by omega
      rw [scan,Nat.succ_sub_one,il hl,ir hr,node,which_ok hl hr]
      simp only [ideal,cell,sz_node,Nat.succ_sub_one]

theorem linked_iff (h : Nat) (a b : B) : linked h a b = true ↔ R h a b := by
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha,hb⟩,e⟩
    rw [scan_correct ha,scan_correct hb] at e
    exact (classify ha hb).mpr e
  · intro p
    refine ⟨⟨st p,en p⟩,?_⟩
    rw [scan_correct (st p),scan_correct (en p)]
    exact (classify (st p) (en p)).mp p

theorem peak_correct (e : sz a=sz b) : Minimum (peak a b) a b := by
  let H := max (ht a) (ht b)
  have ha : ht a ≤ H := Nat.le_max_left _ _
  have hb : ht b ≤ H := Nat.le_max_right _ _
  change Minimum (if linked H a b then H else H+1) a b
  have eq : (if linked H a b then H else H+1) = (if label H a=label H b then H else H+1) := by
    apply ite_congr (propext ((linked_iff H a b).trans (classify ha hb))) <;> intro <;> rfl
  rw [eq]
  exact minimum_iff e H rfl
end Algo
end Paren

/-! ## The connected range -/

namespace Paren
open Tag
def threshold (h : Nat) := h + 2^h / 3
variable {h k x y z n : Nat} {a b : B}

theorem tpos (h : Nat) : 0 < threshold (h+2) := Nat.lt_of_lt_of_le (Nat.zero_lt_succ (h+1)) (Nat.le_add_right _ _)

theorem small_thresh (k : Nat) : threshold (k+2) ≤ 2*2^k+1 := by
  have v : 3*k + 1 ≤ 2*2^k := by
    induction k with
    | zero => decide
    | succ h ih =>
      rw [cap1]
      cases h with
      | zero => decide
      | succ n => omega
  unfold threshold
  rw [cap2]
  omega

theorem tstep (k : Nat) :
    threshold (k+4) = 4*2^k+2+threshold (k+2) := by
  unfold threshold
  rw [cap4,cap2]; omega

theorem tlow (k : Nat) : threshold (k+4) < 7*2^k+3 := by
  have := Nat.two_pow_pos k
  have := small_thresh k
  rw [tstep]; omega

theorem tcap (k : Nat) : threshold (k+4) ≤ 8*2^k+1 := by
  have := Nat.two_pow_pos k
  have := small_thresh k
  rw [tstep]; omega

theorem ttwice (k : Nat) : threshold (k+4) < 2*threshold (k+3) := by
  unfold threshold
  rw [cap4,cap3]; omega

def Below (h : Nat) := ∀ {a : B}, ht a ≤ h → sz a < threshold h → Light h a

theorem tune_low (v : x+y+z < threshold (k+4)) : tune k x y z = F (x+y+z) := by
  have := tlow k
  exact tuneF (by omega)

theorem tri_low (ih : Below (k+2)) (hb : ht b ≤ k+2)
    (s : x+sz b+z < threshold (k+4)) :
    tri k (label (k+2)) x b z = F (x+sz b+z) := by
  unfold tri
  split
  · exact tune_low s
  rename_i n
  have t : threshold (k+2) ≤ sz b := Nat.le_of_not_gt (fun e => n (ih hb e))
  have := tstep k
  rw [if_neg (by omega)]
  cases b with
  | tip a => cases a; rfl
  | fork l r =>
    rw [sz_node] at s ⊢
    rw [rescue]
    split
    · rw [tune_low (by omega)]; simp only [Nat.add_assoc]
    · rw [tune_low (by omega)]; simp only [Nat.add_assoc]

theorem low_big (ih : Below (k+2)) (ij : Below (k+3))
    (ha : ht a ≤ k+4) (s : sz a < threshold (k+4)) :
    label (k+4) a = F (sz a) := by
  rw [label]
  cases a with
  | tip a => cases a; rfl
  | fork l r =>
    rw [sz_node] at s ⊢
    rw [ht_node] at ha
    rw [big]
    unfold combine
    split
    · cases l with
      | tip u => cases u; rfl
      | fork u v =>
        rw [ht_node] at ha
        rw [sz_node] at s ⊢
        rw [nearL]
        exact tri_low ih (by omega) s
    rename_i hr
    split
    · cases r with
      | tip u => cases u; rfl
      | fork u v =>
        rw [ht_node] at ha
        rw [sz_node] at s ⊢
        rw [nearR,←Nat.add_assoc]
        exact tri_low ih (by omega) (by omega)
    rename_i hl
    have t1 : threshold (k+3) ≤ sz l := Nat.le_of_not_gt (fun e => hl (ij (by omega) e))
    have t2 : threshold (k+3) ≤ sz r := Nat.le_of_not_gt (fun e => hr (ij (by omega) e))
    have := ttwice k; omega

theorem below (h : Nat) (v : 2 ≤ h) : Below h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro a ha n
    match h with
    | 0 | 1 => omega
    | 2 =>
      change sz a < 3 at n
      exact (light_test (h:=1) ha).mpr ⟨by omega,rfl⟩
    | 3 =>
      change sz a < 5 at n
      refine (light_test (h:=2) ha).mpr ⟨by change sz a ≤ 4; omega,?_⟩
      cases a with
      | tip u => cases u; rfl
      | fork l r =>
        rw [sz_node] at n
        rw [label,bar,if_neg (by omega),sz_node]
    | k+4 =>
      have := tcap k
      refine (light_test (h:=k+3) ha).mpr ⟨by rw [cap3]; omega,?_⟩
      exact low_big (ih (k+2) (by omega) (by omega)) (ih (k+3) (by omega) (by omega)) ha n

def AllMeet (h n : Nat) : Prop :=
  ∀ a b : B, ht a ≤ h → ht b ≤ h → sz a=n → sz b=n → R h a b

theorem connected_low (k : Nat) (e : n < threshold (k+2)) : AllMeet (k+2) n := by
  intro a b ha hb ea eb
  exact light_join (below (k+2) (by omega) ha (by omega))
      (below (k+2) (by omega) hb (by omega)) (ea.trans eb.symm)
end Paren

/-! ## Matching obstructions and the full threshold theorem -/

namespace Paren
open Tag
variable {h k x z n : Nat} {a b : B}

theorem witnessT (hb : ht b ≤ k+2) (nb : ¬ Light (k+2) b)
    (lo : 4*2^k+2+sz b ≤ n) (hi : n ≤ 8*2^k+sz b) :
    ∃ t : B, ht t ≤ k+4 ∧ sz t = n ∧ ¬ Light (k+4) t ∧
      ∃ i j, label (k+4) t = T i (label (k+2) b) j ∧
        2*2^k < i ∧ 2*2^k < j ∧ i+sz b+j=n := by
  have := Nat.two_pow_pos k
  obtain ⟨a,ea,ha⟩ := make (n:=(n-sz b)/2) (h:=k+2) (by omega) (by rw [cap2];omega)
  obtain ⟨c,ec,hc⟩ := make (n:=n-sz b-(n-sz b)/2) (h:=k+2) (by omega) (by rw [cap2];omega)
  have H : ht ((a ◇ b) ◇ c) ≤ k+4 := by simp only [ht_node]; omega
  have eq : label (k+4) ((a ◇ b) ◇ c) = T (sz a) (label (k+2) b) (sz c) := by
    rw [label_node ha hc,tri,if_neg nb,if_pos (by omega)]
  refine ⟨_,H,by simp only [sz_node]; omega,?_,sz a,sz c,eq,by omega,by omega,by omega⟩
  intro L
  have e := ((light_test (h:=k+3) H).mp L).2
  rw [eq] at e; contradiction

theorem heavy_first (h : Nat) (v : 2≤h) :
    ∃ t, ht t ≤ h ∧ sz t = threshold h ∧ ¬ Light h t := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    match h with
    | 0 | 1 => omega
    | 2 =>
      obtain ⟨a,e,p⟩ := make (n:=3) (h:=2) (by decide) (by decide)
      refine ⟨a,p,e,?_⟩
      intro L
      have := Light.cap (h:=1) L
      omega
    | 3 =>
      obtain ⟨a,e,p⟩ := make (n:=5) (h:=3) (by decide) (by decide)
      refine ⟨a,p,e,?_⟩
      intro L
      have := Light.cap (h:=2) L
      change sz a ≤ 4 at this; omega
    | k+4 =>
      obtain ⟨b,hb,eb,nb⟩ := ih (k+2) (by omega) (by omega)
      have := Nat.two_pow_pos k
      rw [tstep]
      obtain ⟨a,ha,ea,na,_⟩ := witnessT (n:=4*2^k+2+threshold (k+2)) hb nb (by omega) (by omega)
      exact ⟨a,ha,ea,na⟩

theorem F_exists (lo : 2 ≤ n) (hi : n ≤ 8*2^k+1) :
    ∃ t, ht t ≤ k+4 ∧ sz t=n ∧ label (k+4) t = F n := by
  obtain ⟨a,e,p⟩ := make (n:=n-1) (h:=k+3) (by omega) (by rw [cap3];omega)
  refine ⟨o ◇ a,by simp only [ht_node,ht_o];omega,by simp only [sz_node,sz_o];omega,?_⟩
  have q := Nat.two_pow_pos k
  have good := light_self (a:=o) (h:=k+2) (Nat.zero_le _)
  rw [label,big,byLeft _ (sound _).1 good,sz_o]
  cases a with
  | tip u =>
    cases u
    change (1:Nat)=n-1 at e
    change F (1+1)=F n; congr 1; omega
  | fork b c =>
    rw [sz_node] at e
    rw [ht_node] at p
    rw [nearR,tri]
    split
    · rw [tuneF (by omega)]; congr 1; omega
    rw [if_neg (by omega)]
    cases b with
    | tip x =>
      cases x
      change 1 + sz c=n-1 at e
      change F (1+1+sz c)=F n; congr 1; omega
    | fork l r =>
      rw [ht_node] at p
      rw [sz_node] at e
      have boundl := bound (a:=l) (h:=k+1) (by omega)
      rw [cap1] at boundl
      rw [rescue,if_pos (by omega),tuneF (by omega)]; congr 1; omega

theorem stuck_low (lo : threshold (k+4) ≤ n) (hi : n ≤ 8*2^k+1) :
    ¬ AllMeet (k+4) n := by
  obtain ⟨b,hb,eb,nb⟩ := heavy_first (k+2) (by omega)
  rw [tstep] at lo
  have pb := pos b
  obtain ⟨a,ha,ea,_,i,j,e,_⟩ := witnessT (n:=n) hb nb (by omega) (by omega)
  obtain ⟨c,hc,ec,f⟩ := F_exists (k:=k) (by omega) hi
  intro meet
  have := (sound _).1 (meet _ _ ha hc ea ec)
  rw [e,f] at this; contradiction

theorem stuck_high (lo : 2*2^h+2 ≤ n) (hi : n < 4*2^h) :
    ¬ AllMeet (h+2) n := by
  let s := min (2*2^h-1) (n-(2^h+1))
  have := Nat.two_pow_pos h
  have l : 2^h < s := by unfold s;omega
  have r : 2^h < n-s := by unfold s;omega
  have ll : s+1≤2*2^h := by unfold s;omega
  have rr : n-s≤2*2^h := by unfold s;omega
  obtain ⟨a,ea,ha⟩ := make (h:=h+1) (n:=s) (by omega) (by rw [cap1];omega)
  obtain ⟨b,eb,hb⟩ := make (h:=h+1) (n:=n-s) (by omega) (by rw [cap1];omega)
  obtain ⟨c,ec,hc⟩ := make (h:=h+1) (n:=s+1) (by omega) (by rw [cap1];omega)
  obtain ⟨d,ed,hd⟩ := make (h:=h+1) (n:=n-s-1) (by omega) (by rw [cap1];omega)
  intro meet
  have m := meet (a ◇ b) (c ◇ d) (by rw [ht_node];omega) (by rw [ht_node];omega)
    (by rw [sz_node];omega) (by rw [sz_node];omega)
  have f := bar_same h m
  simp only [bar] at f
  rw [if_pos (by omega)] at f
  split at f
  · simp only [Tag.D.injEq,Tag.F.injEq] at f; omega
  · contradiction

theorem full : AllMeet h (2^h) := by
  intro a b ha hb ea eb
  rw [unique_full ha hb ea eb]
  exact rr hb

theorem connectivity (k n : Nat) (v : n ≤ 2^(k+4)) :
    AllMeet (k+4) n ↔ n < threshold (k+4) ∨ n=2^(k+4) := by
  constructor
  · intro meet
    by_cases lo : n < threshold (k+4)
    · exact .inl lo
    right
    by_cases eq : n=2^(k+4)
    · exact eq
    by_cases mid : n ≤ 8*2^k+1
    · exact False.elim (stuck_low (by omega) mid meet)
    rw [cap4] at v eq
    exact False.elim (stuck_high (h:=k+2) (by rw [cap2];omega) (by rw [cap2];omega) meet)
  · rintro (lo | rfl)
    · exact connected_low (k+2) lo
    · exact full

theorem height_three (v : n ≤ 8) : AllMeet 3 n ↔ n ≠ 6 ∧ n ≠ 7 := by
  constructor
  · intro m
    by_cases s : 6≤n ∧ n≤7
    · exact False.elim (stuck_high (h:=1) (n:=n) (by omega) (by omega) m)
    · omega
  · intro p
    by_cases q : n=8
    · subst n; exact full
    intro a b ha hb ea eb
    have sm : ∀ t, sz t = n → label 3 t = F n := by
      intro t e
      cases t with
      | tip x => cases x; exact congrArg F e
      | fork l r =>
        rw [sz_node] at e
        rw [label,bar,if_neg (by omega),e]
    exact (sound 3).2 ha hb ((sm a ea).trans (sm b eb).symm)
end Paren

/-! ## A recursive description of all component labels -/


namespace Paren
open Tag
open Classical

/-- Labels that occur at a given cap and number of leaves. -/
def Occurs (h n : Nat) (s : Tag) : Prop :=
  ∃ t, ht t ≤ h ∧ sz t=n ∧ label h t=s

def Hard (h n : Nat) (s : Tag) : Prop :=
  ∃ t, ht t ≤ h ∧ sz t=n ∧ label h t=s ∧ ¬ Light h t

/-- Exact, disjoint description of all component labels at height k+4. -/
def Census (k n : Nat) : Tag → Prop
  | F m => m=n ∧ 1≤n ∧ n≤9*2^k
  | D p r => ∃ i j, i+j=n ∧ Hard (k+3) i p ∧ Hard (k+3) j r
  | T x p z => ∃ y, x+y+z=n ∧ 2*2^k<x ∧ x≤4*2^k ∧
                        2*2^k<z ∧ z≤4*2^k ∧ Hard (k+2) y p
  | U x y z => x+y+z=n ∧ 3*2^k<x ∧ x≤4*2^k ∧
                 2^k<y ∧ y≤2*2^k ∧ 3*2^k<z ∧ z≤4*2^k

variable {k h n x y z : Nat} {a b : B} {v : Tag}

theorem size_unique {m : Nat} (p : Occurs h n v) (q : Occurs h m v) : n=m := by
  obtain ⟨a,ha,ea,la⟩ := p
  obtain ⟨b,hb,eb,lb⟩ := q
  exact ea.symm.trans ((r_size ((sound h).2 ha hb (la.trans lb.symm))).trans eb)

theorem count_light {s : Tag} :
    Hard (h+1) n s ↔ Occurs (h+1) n s ∧ ¬ (n ≤ 2^h ∧ s = F n) := by
  constructor
  · rintro ⟨a,p,e,l,u⟩
    refine ⟨⟨a,p,e,l⟩,?_⟩
    rw [←e,←l]; exact mt (light_test p).mpr u
  · rintro ⟨⟨a,p,e,l⟩,u⟩
    refine ⟨a,p,e,l,?_⟩
    rw [←e,←l] at u
    exact mt (light_test p).mp u

theorem tune_count (p : Box k x y z) : Census k (x+y+z) (tune k x y z) := by
  rcases p with ⟨a,b,c,i,j,r⟩
  unfold tune
  split
  · rw [Census]; exact ⟨rfl,by omega,i,by omega,j,by omega,r⟩
  · rw [Census]; exact ⟨rfl,by omega,by omega⟩

theorem tri_count (hb : ht b ≤ k+2)
    (px : 0<x) (pz : 0<z) (ux : x≤4*2^k) (uz : z≤4*2^k) :
    Census k (x+sz b+z) (tri k (label (k+2)) x b z) := by
  unfold tri
  split
  · rename_i l
    have cap := l.cap; rw [cap1] at cap
    exact tune_count ⟨px,pos _,pz,ux,cap,uz⟩
  rename_i n
  split
  · rw [Census]; exact ⟨sz b,rfl,by omega,ux,by omega,uz,b,hb,rfl,rfl,n⟩
  cases b with
  | tip u => cases u; exact False.elim (n (light_self (Nat.zero_le _)))
  | fork l r =>
    rw [ht_node] at hb
    have pl := pos l; have pr := pos r
    have il := bound (a:=l) (h:=k+1) (by omega)
    have ir := bound (a:=r) (h:=k+1) (by omega)
    rw [cap1] at il ir
    rw [sz_node,rescue]
    split
    · rw [←Nat.add_assoc x (sz l)]
      exact tune_count ⟨by omega,pr,pz,by omega,ir,uz⟩
    · rw [Nat.add_assoc,Nat.add_assoc (sz l),←Nat.add_assoc x (sz l)]
      exact tune_count ⟨px,pl,by omega,ux,il,by omega⟩

theorem count_tree (ht' : ht a ≤ k+4) : Census k (sz a) (label (k+4) a) := by
  have q := Nat.two_pow_pos k
  rw [label]
  cases a with
  | tip u =>
    cases u; change Census k 1 (F 1)
    rw [Census]; exact ⟨rfl,Nat.le_refl _,by omega⟩
  | fork l r =>
    rw [ht_node] at ht'
    rw [sz_node,big,combine]
    split
    · rename_i lr
      have ur := lr.cap; rw [cap2] at ur
      have pr := pos r
      cases l with
      | tip u =>
        cases u; change Census k (1+sz r) (F (1+sz r))
        rw [Census]; exact ⟨rfl,by omega,by omega⟩
      | fork s t =>
        rw [ht_node] at ht'
        have us := bound (a:=s) (h:=k+2) (by omega)
        rw [cap2] at us
        rw [nearL,sz_node]
        exact tri_count (by omega) (pos _) pr us ur
    rename_i nr
    split
    · rename_i ll
      have ul := ll.cap; rw [cap2] at ul
      have pl := pos l
      cases r with
      | tip u =>
        cases u; change Census k (sz l+1) (F (sz l+1))
        rw [Census]; exact ⟨rfl,by omega,by omega⟩
      | fork s t =>
        rw [ht_node] at ht'
        have ut := bound (a:=t) (h:=k+2) (by omega)
        rw [cap2] at ut
        rw [nearR,sz_node,←Nat.add_assoc]
        exact tri_count (by omega) pl (pos _) ul ut
    rename_i nl
    rw [Census]
    exact ⟨sz l,sz r,rfl,⟨l,by omega,rfl,rfl,nl⟩,⟨r,by omega,rfl,rfl,nr⟩⟩

theorem tri_make (p : Box k x y z) : Occurs (k+4) (x+y+z) (tune k x y z) := by
  obtain ⟨a,ea,ha⟩ := make p.xp (h:=k+2) (by rw [cap2];exact p.xu)
  obtain ⟨b,eb,hb⟩ := make p.yp (h:=k+1) (by rw [cap1];exact p.yu)
  obtain ⟨c,ec,hc⟩ := make p.zp (h:=k+2) (by rw [cap2];exact p.zu)
  refine ⟨(a ◇ b) ◇ c,by simp only [ht_node];omega,by simp only [sz_node];omega,?_⟩
  rw [label_node ha hc,tri,if_pos (light_self hb),ea,eb,ec]

theorem realize (s : Census k n v) : Occurs (k+4) n v := by
  have q := Nat.two_pow_pos k
  cases v with
  | F m =>
    rw [Census] at s
    obtain ⟨rfl,p,e⟩ := s
    by_cases l : m=1
    · subst m; exact ⟨o,Nat.zero_le _,rfl,rfl⟩
    by_cases j : m≤8*2^k+1
    · exact F_exists (by omega) j
    · have r := tri_make (k:=k) (x:=4*2^k) (z:=4*2^k) (y:=m-8*2^k)
                      ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      rw [tuneF (by omega),show 4*2^k+(m-8*2^k)+4*2^k=m by omega] at r
      exact r
  | D p r =>
    rw [Census] at s
    obtain ⟨i,j,e,⟨a,ha,ea,sa,na⟩,⟨b,hb,eb,sb,nb⟩⟩ := s
    refine ⟨a ◇ b,by rw [ht_node];omega,by rw [sz_node];omega,?_⟩
    rw [label,big,combine,if_neg nb,if_neg na,sa,sb]
  | T x p z =>
    rw [Census] at s
    obtain ⟨y,e,px,ux,pz,uz,b,hb,eb,sb,nb⟩ := s
    obtain ⟨a,ea,ha⟩ := make (n:=x) (h:=k+2) (by omega) (by rw [cap2];exact ux)
    obtain ⟨c,ec,hc⟩ := make (n:=z) (h:=k+2) (by omega) (by rw [cap2];exact uz)
    refine ⟨(a ◇ b) ◇ c,by simp only [ht_node];omega,by simp only [sz_node];omega,?_⟩
    rw [label_node ha hc,tri,if_neg nb,if_pos (by omega),ea,ec,sb]
  | U x y z =>
    rw [Census] at s
    obtain ⟨rfl,px,ux,py,uy,pz,uz⟩ := s
    have p := tri_make (k:=k) (x:=x) (y:=y) (z:=z) ⟨by omega,by omega,by omega,ux,uy,uz⟩
    rw [tune,if_pos ⟨px,py,pz⟩] at p
    exact p

theorem census_iff : Occurs (k+4) n v ↔ Census k n v := by
  constructor
  · rintro ⟨t,h,rfl,rfl⟩; exact count_tree h
  · exact realize
end Paren

/-! ## Counting components at the first disconnected size -/

namespace Paren
open Tag
variable {h k n : Nat} {v : Tag}

def Count (S : Tag → Prop) (n : Nat) : Prop :=
  ∃ l : List Tag, l.Nodup ∧ l.length = n ∧ ∀ v, v ∈ l ↔ S v

theorem at_least (l : 2 ≤ h) (p : Hard h n v) : threshold h ≤ n := by
  obtain ⟨_,ha,e,_,u⟩ := p
  exact Nat.le_of_not_gt (fun m => u (below h l ha (by omega)))

def wrap (k : Nat) (s : Tag) := T (2*2^k+1) s (2*2^k+1)

theorem boundary :
    Occurs (k+4) (threshold (k+4)) v ↔
    v=F (threshold (k+4)) ∨ ∃ s, Hard (k+2) (threshold (k+2)) s ∧ wrap k s = v := by
  rw [census_iff]
  have p := Nat.two_pow_pos k
  have t := tstep k
  have c := tcap k
  have u := ttwice k
  have g := tlow k
  constructor
  · intro r
    cases v with
    | F m =>
      rw [Census] at r
      exact .inl (congrArg F r.1)
    | D a b =>
      rw [Census] at r
      obtain ⟨i,j,e,a',b'⟩ := r
      have := at_least (by omega) a'
      have := at_least (by omega) b'
      omega
    | T x a z =>
      rw [Census] at r
      obtain ⟨y,e,lx,ux,lz,uz,a'⟩ := r
      have := at_least (by omega) a'
      have ey : y=threshold (k+2) := by omega
      subst y
      exact .inr ⟨a,a',by unfold wrap; congr 1 <;> omega⟩
    | U x y z =>
      rw [Census] at r; omega
  · rintro (rfl|⟨s,e,rfl⟩)
    · rw [Census]; exact ⟨rfl,by omega,by omega⟩
    · unfold wrap
      rw [Census]
      exact ⟨_,by omega,by omega,by omega,by omega,by omega,e⟩

theorem map_distinct (l : List Tag) (d : l.Nodup) : (l.map (wrap k)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ d
  intro a b ne eq
  unfold wrap at eq; injection eq with _ q _
  exact ne q

theorem count_step (k : Nat) (s : Count (Hard (k+2) (threshold (k+2))) n) :
    Count (Occurs (k+4) (threshold (k+4))) (n+1) := by
  obtain ⟨l,d,u,w⟩ := s
  refine ⟨F (threshold (k+4)) :: l.map (wrap k),?_,by simp [u],?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_,map_distinct _ d⟩
    simp [wrap]
  · intro v; rw [boundary]
    simp only [List.mem_cons,List.mem_map,w]

theorem count_seed (h : Nat) (u : h=2 ∨ h=3) :
    Count (Hard h (threshold h)) 1 := by
  obtain ⟨a,ha,ea,na⟩ := heavy_first h (by omega)
  have all : AllMeet h (threshold h) := by
    rcases u with rfl | rfl
    · exact fun _ _ h j x y => uni2 h j (x.trans y.symm)
    · exact (height_three (n:=threshold 3) (by decide)).mpr (by decide)
  refine ⟨[label h a], by simp, rfl, ?_⟩
  intro v
  rw [List.mem_singleton]
  constructor
  · rintro rfl; exact ⟨_,ha,ea,rfl,na⟩
  · rintro ⟨t,p,e,rfl,_⟩; exact (sound h).1 (all _ _ p ha e ea)

theorem count_four : Count (Hard 4 (threshold 4)) 2 := by
  have eq : Hard 4 (threshold 4) = Occurs 4 (threshold 4) := by
    funext s
    apply propext
    rw [count_light (h:=3)]
    simp [threshold]
  rw [eq]
  exact count_step 0 (count_seed 2 (by omega))

theorem count_skip (k : Nat) (big : 1≤k)
    (s : Count (Hard (k+2) (threshold (k+2))) n) :
    Count (Hard (k+4) (threshold (k+4))) n := by
  have q : 2≤2^k := Nat.pow_le_pow_right (n:=2) (by omega) (show 1≤k from big)
  have hi : threshold (k+4) ≤ 2^(k+3) := by
    have := small_thresh k
    rw [tstep,cap3]; omega
  obtain ⟨l,d,u,w⟩ := s
  refine ⟨l.map (wrap k),map_distinct _ d,by simp [u],?_⟩
  intro v
  rw [count_light (h:=k+3),boundary,List.mem_map]
  simp only [w]
  constructor
  · rintro ⟨t,e,rfl⟩
    exact ⟨.inr ⟨t,e,rfl⟩,fun h => by cases h.2⟩
  · rintro ⟨rfl|t,ne⟩
    · exact False.elim (ne ⟨hi,rfl⟩)
    · exact t

theorem hard_count (h : Nat) (lo : 2≤h) :
    Count (Hard h (threshold h)) (if 4≤h ∧ h%2=0 then 2 else 1) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    match h with
    | 0 | 1 => omega
    | 2 => exact count_seed 2 (by omega)
    | 3 => exact count_seed 3 (by omega)
    | 4 => exact count_four
    | k+5 =>
      have m := count_skip (k+1) (by omega) (ih (k+3) (by omega) (by omega))
      have eq : (if 4≤k+5 ∧ (k+5)%2=0 then 2 else 1) =
          (if 4≤k+3 ∧ (k+3)%2=0 then 2 else 1) := by split <;> split <;> omega
      rw [eq]; exact m

theorem boundary_count (k : Nat) :
    Count (Occurs (k+4) (threshold (k+4))) (if 6≤k+4 ∧ (k+4)%2=0 then 3 else 2) := by
  have m := count_step k (hard_count (k+2) (by omega))
  have e : (if 6≤k+4 ∧ (k+4)%2=0 then 3 else 2) =
      (if 4≤k+2 ∧ (k+2)%2=0 then 2 else 1)+1 := by split <;> split <;> omega
  rw [e]; exact m

theorem six_count : Count (Occurs 3 6) 2 := by
  refine ⟨[F 6,D (F 3) (F 3)],by simp,rfl,?_⟩
  intro v
  constructor
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl | rfl)
    · exact ⟨(o ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o)),by decide,rfl,rfl⟩
    · exact ⟨(o ◇ o ◇ o) ◇ (o ◇ o ◇ o),by decide,rfl,rfl⟩
  · rintro ⟨t,h,e,rfl⟩
    cases t with
    | tip u => cases u; contradiction
    | fork a b =>
      rw [sz_node] at e
      simp only [List.mem_cons,List.not_mem_nil,or_false,label,bar]
      split
      · right; rw [show sz a=3 by omega,show sz b=3 by omega]
      · left; rw [e]
end Paren

/-! ## Coefficients of the component generating polynomials -/

namespace Paren.Poly
open Tag

/- A polynomial with natural coefficients is stored as a list of exponents.
The coefficient of a given power is its number of occurrences. Addition is
append, and multiplication takes all pairwise sums with repetition. -/

def times {α β γ : Type} (f : α → β → γ) (l : List α) (r : List β) :=
  l.flatMap (fun a => r.map (f a))

variable {α β γ : Type} {l : List α} {r : List β} {s : List γ}
theorem noDupMap (d : l.Nodup) {f : α → β}
    (inj : ∀ a b, f a = f b → a=b) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne e => ne (inj _ _ e)) d

theorem noDupTimes (a : l.Nodup) (b : r.Nodup) {f : α → β → γ}
    (inj : ∀ i j x y, f i x = f j y → i=j ∧ x=y) : (times f l r).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _; exact noDupMap b (fun x y e => (inj i i x y e).2)
  · refine List.Pairwise.imp ?_ a
    intro i j ne x hx y hy e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (inj _ _ _ _ e).1

theorem noDupPlus (a : l.Nodup) {q : List α} (b : q.Nodup)
    (sep : ∀ i, i ∈ l → i ∈ q → False) : (l++q).Nodup :=
  List.pairwise_append.mpr ⟨a,b,fun _ hi _ hj e => sep _ (e ▸ hi) hj⟩

def box3 {α β γ δ : Type} (f : α → β → γ → δ) (xs : List α) (ys : List β)
    (zs : List γ) := times (fun p z => f p.1 p.2 z) (times Prod.mk xs ys) zs

theorem noDup3 {δ : Type} (a : l.Nodup) (b : r.Nodup) (c : s.Nodup)
    {f : α → β → γ → δ}
    (inj : ∀ i j x y u v, f i x u = f j y v → i=j ∧ x=y ∧ u=v) : (box3 f l r s).Nodup := by
  apply noDupTimes (noDupTimes a b (by simp)) c
  rintro ⟨i,x⟩ ⟨j,y⟩ u v e
  obtain ⟨rfl,rfl,rfl⟩ := inj i j x y u v e
  exact ⟨rfl,rfl⟩

theorem mem_times {f : α → β → γ} {g : γ} :
    g ∈ times f l r ↔ ∃ x ∈ l, ∃ y ∈ r, f x y = g := by
  simp [times]
theorem mem_box3 {δ : Type} {f : α → β → γ → δ} {g : δ} :
    g ∈ box3 f l r s ↔ ∃ x ∈ l, ∃ y ∈ r, ∃ z ∈ s, f x y z = g := by
  rw [box3,mem_times]
  constructor
  · rintro ⟨p,h,z,hz,e⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_times.mp h
    exact ⟨x,hx,y,hy,z,hz,e⟩
  · rintro ⟨x,hx,y,hy,z,hz,e⟩
    exact ⟨(x,y),mem_times.mpr ⟨x,hx,y,hy,rfl⟩,z,hz,e⟩

def seg (a b : Nat) := List.range' (a+1) (b-a)
theorem unique (a b : Nat) : (seg a b).Nodup := List.nodup_range' _ (by decide)
@[simp] theorem mem_seg {a b x : Nat} : x ∈ seg a b ↔ a<x ∧ x≤b := by
  rw [seg,List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i,hi,e⟩; omega
  · intro h; exact ⟨x-a-1,by omega,by omega⟩
theorem join {a b : Nat} (le : a≤b) : seg 0 a ++ seg a b = seg 0 b := by
  unfold seg
  simpa [Nat.add_comm,Nat.add_sub_of_le le,Nat.sub_add_cancel le] using
    (List.range'_append (s:=1) (step:=1) (m:=a) (n:=b-a))

def mass : Tag → Nat
  | F n => n
  | D a b => mass a + mass b
  | T x b z => x + mass b + z
  | U x y z => x+y+z

def extra : Nat → List Tag
  | 0 => [F 1]
  | 1 => [F 2]
  | 2 => [F 3,F 4]
  | 3 => [F 5,F 6,D (F 3) (F 3),D (F 3) (F 4),D (F 4) (F 3),D (F 4) (F 4)]
  | k+4 =>
    let q := 2^k
    (seg (8*q) (9*q)).map F ++ (times D (extra (k+3)) (extra (k+3)) ++
      (box3 T (seg (2*q) (4*q)) (extra (k+2)) (seg (2*q) (4*q)) ++
       box3 U (seg (3*q) (4*q)) (seg q (2*q)) (seg (3*q) (4*q))))

def all : Nat → List Tag
  | 0 => [F 1]
  | h+1 => (seg 0 (2^h)).map F ++ extra (h+1)

theorem expand (k : Nat) :
    all (k+4) = (seg 0 (9*2^k)).map F ++
    (times D (extra (k+3)) (extra (k+3)) ++
    (box3 T (seg (2*2^k) (4*2^k)) (extra (k+2)) (seg (2*2^k) (4*2^k)) ++
     box3 U (seg (3*2^k) (4*2^k)) (seg (2^k) (2*2^k)) (seg (3*2^k) (4*2^k)))) := by
  rw [all,extra,cap3,←List.append_assoc,←List.map_append,join (by omega)]

structure Correct (h : Nat) : Prop where
  nd : (all h).Nodup
  spec : ∀ v n, Occurs h n v ↔ v ∈ all h ∧ mass v = n

variable {h n k : Nat} {v : Tag}
theorem Correct.more (p : Correct (h+1)) : (extra (h+1)).Nodup := by
  have d := p.nd
  rw [all] at d
  exact (List.pairwise_append.mp d).2.1

theorem Correct.heavy (p : Correct (h+1)) :
    Hard (h+1) n v ↔ v ∈ extra (h+1) ∧ mass v=n := by
  rw [count_light,p.spec,all,List.mem_append]
  have d := p.nd
  rw [all] at d
  have dis := (List.pairwise_append.mp d).2.2
  constructor
  · rintro ⟨⟨l|r,e⟩,ne⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp l
      rw [mass] at e; subst n; exact False.elim (ne ⟨(mem_seg.mp hx).2,rfl⟩)
    · exact ⟨r,e⟩
  · rintro ⟨r,e⟩
    refine ⟨⟨Or.inr r,e⟩,?_⟩
    rintro ⟨l,rfl⟩
    have m := (p.spec (F n) n).mpr ⟨by rw [all];exact List.mem_append_right _ r,e⟩
    obtain ⟨t,_,et,_⟩ := m
    exact dis _ (List.mem_map.mpr ⟨n,mem_seg.mpr ⟨et ▸ pos t,l⟩,rfl⟩) _ r rfl

theorem nodup_step (a : Correct (k+3)) (b : Correct (k+2)) : (all (k+4)).Nodup := by
  rw [expand]
  apply noDupPlus (noDupMap (unique ..) (by simp))
  · apply noDupPlus (noDupTimes a.more a.more (by simp))
    · apply noDupPlus (noDup3 (unique ..) b.more (unique ..) (by simp))
        (noDup3 (unique ..) (unique ..) (unique ..) (by simp))
      rintro v t u
      obtain ⟨_,_,_,_,_,_,rfl⟩ := mem_box3.mp t
      simp [mem_box3] at u
    · intro v t u
      obtain ⟨_,_,_,_,rfl⟩ := mem_times.mp t
      simp [mem_box3] at u
  · intro v t u
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
    simp [mem_box3,mem_times] at u

theorem correct_step (a : Correct (k+3)) (b : Correct (k+2)) : Correct (k+4) := by
  refine ⟨nodup_step a b,?_⟩
  intro v n
  rw [census_iff,expand]
  cases v with
  | F m =>
    simp only [Census,mass]
    simp [mem_times,mem_box3]
    omega
  | D u w =>
    simp [Census,mass,mem_times,mem_box3,a.heavy]
    constructor
    · rintro ⟨i,j,e,⟨m,rfl⟩,w',rfl⟩; exact ⟨⟨m,w'⟩,e⟩
    · rintro ⟨⟨m,w'⟩,e⟩; exact ⟨_,_,e,⟨m,rfl⟩,w',rfl⟩
  | T x y z =>
    simp [Census,mass,mem_times,mem_box3,b.heavy]
    constructor
    · rintro ⟨_,e,i,j,u,v,p,rfl⟩
      exact ⟨⟨_,⟨i,j⟩,_,p,_,⟨u,v⟩,rfl,rfl,rfl⟩,e⟩
    · rintro ⟨⟨_,⟨i,j⟩,_,p,_,⟨u,v⟩,rfl,rfl,rfl⟩,e⟩
      exact ⟨_,e,i,j,u,v,p,rfl⟩
  | U x y z =>
    simp [Census,mass,mem_times,mem_box3]
    constructor
    · rintro ⟨e,i,j,p,q,u,v⟩
      exact ⟨⟨_,⟨i,j⟩,_,⟨p,q⟩,_,⟨u,v⟩,rfl,rfl,rfl⟩,e⟩
    · rintro ⟨⟨_,⟨i,j⟩,_,⟨p,q⟩,_,⟨u,v⟩,rfl,rfl,rfl⟩,e⟩
      exact ⟨e,i,j,p,q,u,v⟩

theorem tiny (h : Nat) (p : h ≤ 2) : Correct h := by
  have E : all h = (seg 0 (2^h)).map F := by
    match h with
    | 0 | 1 | 2 => rfl
    | _+3 => omega
  refine ⟨E.symm ▸ noDupMap (unique ..) (by simp),?_⟩
  intro v n
  rw [E]
  have m : ∀ t, label h t = F (sz t) := by
    intro t
    match h with
    | 0 | 1 | 2 => rw [label]
    | _+3 => omega
  constructor
  · rintro ⟨t,ht,rfl,rfl⟩
    rw [m];exact ⟨List.mem_map.mpr ⟨_,mem_seg.mpr ⟨pos _,bound ht⟩,rfl⟩,rfl⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp w
    obtain ⟨u,e,a⟩ := make (mem_seg.mp hx).1 (mem_seg.mp hx).2
    exact ⟨u,a,e,by rw [m,e]⟩

def row3 := (seg 0 6).map F ++
  times (fun i j => D (F i) (F j)) (seg 2 4) (seg 2 4)
theorem three : Correct 3 := by
  have eq : all 3 = row3 := by rfl
  refine ⟨by decide,?_⟩
  intro v n
  rw [eq,row3]
  constructor
  · rintro ⟨t,ht,rfl,rfl⟩
    cases t with
    | tip u => cases u; rw [label,bar];exact ⟨by decide,rfl⟩
    | fork a b =>
      rw [ht_node] at ht
      have x : sz a ≤ 4 := bound (h:=2) (by omega)
      have y : sz b ≤ 4 := bound (h:=2) (by omega)
      have u := pos a
      have w := pos b
      rw [sz_node,label,bar];split
      · exact ⟨List.mem_append.mpr (.inr (mem_times.mpr
           ⟨_,mem_seg.mpr (by omega),_,mem_seg.mpr (by omega),rfl⟩)),rfl⟩
      · exact ⟨List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,mem_seg.mpr (by omega),rfl⟩)),rfl⟩
  · rintro ⟨w,rfl⟩
    rcases List.mem_append.mp w with m|m
    · obtain ⟨x,e,rfl⟩ := List.mem_map.mp m
      rw [mem_seg] at e
      by_cases z : x=1
      · subst x;exact ⟨o,by decide,rfl,rfl⟩
      obtain ⟨u,i,a⟩ := make (h:=2) (n:=min 2 (x-1)) (by omega) (by omega)
      obtain ⟨v,j,b⟩ := make (h:=2) (n:=x-min 2 (x-1)) (by omega) (by omega)
      refine ⟨u ◇ v,by rw [ht_node];omega,by rw [sz_node,mass];omega,?_⟩
      rw [label,bar,if_neg (by omega),show sz u + sz v=x by omega]
    · obtain ⟨x,e,y,f,rfl⟩ := mem_times.mp m
      rw [mem_seg] at e f
      obtain ⟨u,i,a⟩ := make (h:=2) (n:=x) (by omega) (by omega)
      obtain ⟨v,j,b⟩ := make (h:=2) (n:=y) (by omega) (by omega)
      refine ⟨u ◇ v,by rw [ht_node];omega,by rw [sz_node,i,j];rfl,?_⟩
      rw [label,bar,if_pos (by omega),i,j]

theorem correct (h : Nat) : Correct h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    match h with
    | 0 | 1 | 2 => exact tiny _ (by omega)
    | 3 => exact three
    | k+4 => exact correct_step (ih (k+3) (by omega)) (ih (k+2) (by omega))

def A (h : Nat) := (all h).map mass
def H (h : Nat) := (extra h).map mass
def mul := times (·+·) (α:=Nat) (β:=Nat) (γ:=Nat)

theorem coeff {S : Tag → Prop} {L : List Tag}
    (d : L.Nodup) (e : ∀ v, S v ↔ v ∈ L ∧ mass v = n) :
    Count S ((L.map mass).count n) := by
  rw [List.count_eq_countP,List.countP_eq_length_filter,List.filter_map,List.length_map]
  refine ⟨_,List.Pairwise.filter _ d,rfl,?_⟩
  intro v
  simp [e v]

theorem coefficient (h n : Nat) : Count (Occurs h n) ((A h).count n) :=
  coeff (correct h).nd (fun v => (correct h).spec v n)
theorem heavy_coefficient (h n : Nat) :
    Count (Hard (h+1) n) ((H (h+1)).count n) :=
  coeff (correct (h+1)).more (fun _ => (correct (h+1)).heavy)
theorem decompose (h : Nat) :
    A (h+1) = seg 0 (2^h) ++ H (h+1) := by
  simp [A,H,all,List.map_map,Function.comp_def,mass]
theorem seeds :
    A 1 = seg 0 2 ∧ A 2 = seg 0 4 ∧ (A 3).Perm (seg 0 8 ++ [6,7]) := by
  refine ⟨rfl,rfl,?_⟩
  exact List.Perm.append_left [1,2,3,4,5,6] (List.perm_append_comm (l₁:=[6,7]) (l₂:=[7,8]))

theorem recurrence (k : Nat) :
    let q := 2^k
    A (k+4) = seg 0 (9*q) ++
      (mul (H (k+3)) (H (k+3)) ++
      (mul (mul (seg (2*q) (4*q)) (H (k+2))) (seg (2*q) (4*q)) ++
       mul (mul (seg (3*q) (4*q)) (seg q (2*q))) (seg (3*q) (4*q)))) := by
  simp only [A,expand,H,mul,box3,times,List.map_append,List.map_flatMap,List.map_map,
             List.flatMap_map,List.flatMap_assoc,Function.comp_def,mass,List.map_id_fun,List.map_id]
  <;> simp
end Paren.Poly

/-! ## Rooted convex-polygon decompositions -/

/-!
Combinatorial model of a triangulated convex polygon. Its vertices are numbered
i,...,j in order and [i,j] is the fixed base. A side has no triangle.
A triangle incident to the base is identified by its third vertex k.
-/
namespace Paren.Polygon
inductive Cut where
  | side
  | fan (k : Nat) (left right : Cut)
  deriving DecidableEq, Repr
open Cut

def Legal (i j : Nat) : Cut → Prop
  | side => j=i+1
  | fan k a b => i<k ∧ k<j ∧ Legal i k a ∧ Legal k j b

def depth : Cut → Nat
  | side => 0
  | fan _ a b => max (depth a) (depth b) + 1

def tree : Cut → B
  | side => o
  | fan _ a b => tree a ◇ tree b

/-- Encode an ordered tree on successive boundary edges, starting at i. -/
def fill (i : Nat) : B → Cut
  | .tip _ => side
  | .fork a b => fan (i + sz a) (fill i a) (fill (i+sz a) b)

inductive Flip : Cut → Cut → Prop where
  | fwd {l m a b c} : l < m → Flip (fan m (fan l a b) c) (fan l a (fan m b c))
  | bwd {l m a b c} : l < m → Flip (fan l a (fan m b c)) (fan m (fan l a b) c)
  | underL {l a a' b} : Flip a a' → Flip (fan l a b) (fan l a' b)
  | underR {l a b b'} : Flip b b' → Flip (fan l a b) (fan l a b')

inductive Run (i j h : Nat) : Cut → Cut → Prop where
  | refl {a} : Legal i j a → depth a≤h → Run i j h a a
  | cons {a b c} : Legal i j a → depth a≤h → Flip a b → Run i j h b c → Run i j h a c

variable {i j h : Nat} {u v : Cut} {a b : B}
@[simp] theorem depth_ok (u : Cut) : ht (tree u) = depth u := by
  induction u <;> simp_all [tree,depth]
@[simp] theorem retrieve (a : B) (i : Nat) : tree (fill i a) = a := by
  induction a generalizing i with
  | tip x => cases x; rfl
  | fork l r hl hr => simp only [fill,tree,hl,hr]

theorem endpoints (e : Legal i j u) : j = i+sz (tree u) := by
  induction u generalizing i j with
  | side => exact e
  | fan k a b ia ib =>
    rw [Legal] at e
    rw [tree,sz_node,ib e.2.2.2,←Nat.add_assoc,←ia e.2.2.1]

theorem restore (e : Legal i j u) : fill i (tree u) = u := by
  induction u generalizing i j with
  | side => rfl
  | fan k a b ia ib =>
    rw [Legal] at e
    rw [tree,fill,←endpoints e.2.2.1,ia e.2.2.1,ib e.2.2.2]

theorem legal_fill (a : B) (i : Nat) : Legal i (i+sz a) (fill i a) := by
  induction a generalizing i with
  | tip x => cases x; rfl
  | fork l r il ir =>
    have := pos l; have := pos r
    rw [sz_node,fill,Legal,←Nat.add_assoc]
    exact ⟨by omega,by omega,il _,ir _⟩

theorem to_step (s : Flip u v) : Step (tree u) (tree v) := by
  induction s with
  | fwd => exact .right ..
  | bwd => exact .left ..
  | underL _ p => exact .underL _ p
  | underR _ p => exact .underR _ p

theorem to_flip (s : Step a b) (i : Nat) : Flip (fill i a) (fill i b) := by
  induction s generalizing i with
  | right a b c =>
    simp only [fill,sz_node,←Nat.add_assoc]
    exact .fwd (Nat.lt_add_of_pos_right (pos _))
  | left a b c =>
    simp only [fill,sz_node,←Nat.add_assoc]
    exact .bwd (Nat.lt_add_of_pos_right (pos _))
  | underL t e p =>
    simp only [fill,step_sz e]
    exact .underL (p _)
  | underR t _ p => exact .underR (p _)

theorem encode_run (p : R h a b) (i : Nat) : Run i (i+sz a) h (fill i a) (fill i b) := by
  induction p with
  | refl ha =>
    apply Run.refl (legal_fill _ _)
    rw [←depth_ok,retrieve];exact ha
  | cons ha e _ ih =>
    apply Run.cons (legal_fill _ _) _ (to_flip e i)
    · rw [step_sz e]; exact ih
    · rw [←depth_ok,retrieve];exact ha

theorem flip_iff (uok : Legal i j u) (vok : Legal i j v) :
    Run i j h u v ↔ R h (tree u) (tree v) := by
  constructor
  · intro p
    induction p with
    | refl _ h => exact rr (by rw [depth_ok];exact h)
    | cons _ h e p ih =>
      have b := show ∀ {a b : Cut} {d : Nat}, Run i j d a b → Legal i j a from by
        intro a b d m;cases m <;> assumption
      apply Path.cons _ (to_step e) (ih (b p) vok)
      change ht _ ≤ _
      rw [depth_ok]; exact h
  · intro p
    have w := encode_run p i
    rw [restore uok,restore vok,←endpoints uok] at w
    exact w

theorem decide_flip (uok : Legal i j u) (vok : Legal i j v) :
    Algo.linked h (tree u) (tree v) = true ↔ Run i j h u v := by
  rw [flip_iff uok vok, Algo.linked_iff]

theorem peak_flip (uok : Legal i j u) (vok : Legal i j v) :
    let d := Algo.peak (tree u) (tree v)
    Run i j d u v ∧ ∀ k, Run i j k u v → d≤k := by
  have a := endpoints uok; have b := endpoints vok
  have p := Algo.peak_correct (a:=tree u) (b:=tree v) (by omega)
  exact ⟨(flip_iff uok vok).mpr p.1,fun _ m => p.2 _ ((flip_iff uok vok).mp m)⟩

def AllFlip (h n : Nat) : Prop :=
  ∀ u v, Legal 0 n u → Legal 0 n v → depth u ≤ h → depth v ≤ h → Run 0 n h u v

theorem all_iff {n : Nat} : AllFlip h n ↔ AllMeet h n := by
  constructor
  · intro p a b ha hb ea eb
    have A := legal_fill a 0; have B' := legal_fill b 0
    rw [ea,Nat.zero_add] at A
    rw [eb,Nat.zero_add] at B'
    have V := p _ _ A B' (by rw [←depth_ok,retrieve];exact ha)
                            (by rw [←depth_ok,retrieve];exact hb)
    simpa only [retrieve] using (flip_iff A B').mp V
  · intro p u v U V hu hv
    apply (flip_iff U V).mpr
    exact p _ _ (by rw [depth_ok]; exact hu) (by rw [depth_ok]; exact hv)
      (by simpa only [Nat.zero_add] using (endpoints U).symm)
      (by simpa only [Nat.zero_add] using (endpoints V).symm)

theorem polygon_threshold (k n : Nat) (v : n ≤ 2^(k+4)) :
    AllFlip (k+4) n ↔ n < threshold (k+4) ∨ n = 2^(k+4) := by
  rw [all_iff,connectivity k n v]
end Paren.Polygon

namespace Paren

theorem through_two (h n : Nat) (small : h ≤ 2) : AllMeet h n := by
  intro a b ha hb ea eb
  have eq := ea.trans eb.symm
  match h with
  | 0 => exact le_two ha hb (by have := bound ha;omega) eq
  | 1 => exact uni1 ha hb eq
  | 2 => exact uni2 ha hb eq
  | _+3 => omega

namespace Examples
def s6 : B := (o ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o))
def t6 : B := (o ◇ (o ◇ o)) ◇ (o ◇ (o ◇ o))
def s10 : B := ((o ◇ o ◇ o) ◇ (o ◇ o ◇ o)) ◇ ((o ◇ o) ◇ o ◇ o)
def t10 : B := (((o ◇ o) ◇ (o ◇ o)) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ o ◇ o)
theorem sharp_six : ht s6=3 ∧ ht t6=3 ∧ Minimum 4 s6 t6 := by
  have e : Algo.peak s6 t6 = 4 := by decide
  rw [←e]
  exact ⟨rfl,rfl,Algo.peak_correct rfl⟩

theorem same_root_ten : ht s10=4 ∧ ht t10=4 ∧ Minimum 5 s10 t10 := by
  have left : label 4 s10 = Tag.T 3 (Tag.F 3) 4 := by
    have m : ¬ Light 2 (o ◇ o ◇ o) := by
      intro h
      have t := Light.cap (h:=1) h
      exact (by decide : ¬ sz (o ◇ o ◇ o) ≤ 2^1) t
    unfold s10
    rw [label_node (k:=0) (by decide) (by decide),tri,if_neg m,if_pos (by decide)]
    rfl
  have right : label 4 t10 = Tag.U 4 2 4 := by
    unfold t10
    rw [label_node (k:=0) (by decide) (by decide),tri,if_pos (light_self (h:=1) (by decide))]
    rfl
  have p := minimum_iff (a:=s10) (b:=t10) rfl 4 rfl
  rw [left,right,if_neg (by decide)] at p
  exact ⟨rfl,rfl,p⟩
#eval ("six", Algo.linked 3 s6 t6, Algo.linked 4 s6 t6, Algo.peak s6 t6)
#eval ("ten", Algo.linked 4 s10 t10, Algo.linked 5 s10 t10, Algo.peak s10 t10)
end Examples

end Paren

/-! # Part II. Pairing and the uniform linear bound. -/

/-! ## 1. Paths, gap exposure and height -/

namespace Paren.Tight
open Length
abbrev W := Walk zeroW
variable {a b c d : B} {i j n h k x y z : Nat}

theorem turnW (ha : ht a ≤ h) (hb : ht b ≤ h) (hc : ht c ≤ h) :
    W (h+2) 1 ((a ◇ b) ◇ c) (a ◇ b ◇ c) := Length.rot ha hb hc
theorem stay (ha : ht a ≤ h) : W h i a a := .refl ha
theorem start (p : W h i a b) : ht a ≤ h := st p.erase
theorem finish (p : W h i a b) : ht b ≤ h := en p.erase
theorem same (p : W h i a b) : sz a=sz b := r_size p.erase
theorem leftW (p : W h i a b) (hc : ht c ≤ h) : W (h+1) i (a ◇ c) (b ◇ c) := p.liftL hc
theorem rightW (p : W h i a b) (hc : ht c ≤ h) : W (h+1) i (c ◇ a) (c ◇ b) := p.liftR hc

theorem both (p : W h i a b) (q : W h j c d) :
    W (h+1) (i+j) (a ◇ c) (b ◇ d) :=
  (p.liftL q.erase.start).thenP (q.liftR p.erase.stop)

/-- Raise any chosen gap. The two restrictions still fit the original cap. -/
theorem expose (ha : ht a ≤ h) (xp : 0 < x) (yp : 0 < y) (e : sz a = x+y) :
    ∃ l r, sz l=x ∧ sz r=y ∧ ht l ≤ h ∧ ht r ≤ h ∧ W (h+1) h a (l ◇ r) := by
  induction h generalizing a x y with
  | zero => have := bound ha;omega
  | succ h ih =>
    obtain ⟨u,v,rfl⟩ := forked a (by omega)
    rw [ht_node] at ha
    rw [sz_node] at e
    have pu := pos u;have pv := pos v
    by_cases eq : sz u=x
    · exact ⟨u,v,eq,by omega,by omega,by omega,.refl (Nat.le.step ha)⟩
    by_cases left : x < sz u
    · obtain ⟨l,r,el,er,hl,hr,p⟩ := ih (a:=u) (x:=x) (y:=sz u-x)
        (by omega) xp (by omega) (by omega)
      exact ⟨l,r ◇ v,el,by rw [sz_node];omega,by omega,by rw [ht_node];omega,
        (p.liftL (c:=v) (by change ht _ ≤ _;omega)).thenP (turnW hl hr (by omega))⟩
    · obtain ⟨l,r,el,er,hl,hr,p⟩ := ih (a:=v) (x:=x-sz u) (y:=y)
        (by omega) (by omega) yp (by omega)
      exact ⟨u ◇ l,r,by rw [sz_node];omega,er,by rw [ht_node];omega,by omega,
        (p.liftR (c:=u) (by change ht _ ≤ _;omega)).thenP (turnW (by omega) hl hr).sym⟩

theorem htsz (a : B) : ht a < sz a := by
  induction a with
  | tip u => cases u;exact Nat.zero_lt_one
  | fork l r p q => rw [ht_node,sz_node];omega

end Paren.Tight

/-! ## 2. Popping the first leaf and charging the two extreme spines -/

namespace Paren.Tight

/-- Numbers of edges on the paths to the extreme leaves. -/
def ls : B → Nat
  | .tip _ => 0
  | .fork a _ => ls a + 1

def rs : B → Nat
  | .tip _ => 0
  | .fork _ b => rs b + 1

theorem spines (t : B) : ls t + rs t ≤ 2*(sz t - 1) := by
  have p : ls t ≤ sz t - 1 ∧ rs t ≤ sz t - 1 := by
    induction t with
    | tip u => cases u; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | fork a b i j =>
      have := pos a
      have := pos b
      rw [ls,rs,sz_node]
      omega
  omega

/-- Expose the first leaf. Pruning it suppresses just one fork, hence
neither surviving extreme path loses more than one edge. -/
theorem popFirst {t : B} (big : 1 < sz t) :
    ∃ r, sz t = sz r + 1 ∧ ht r ≤ ht t ∧ ls t ≤ ls r + 1 ∧ rs r ≤ rs t ∧
      rs t ≤ rs r + 1 ∧ W (ht t + 1) (ls t - 1) t (o ◇ r) := by
  induction t with
  | tip u => cases u; exact False.elim ((Nat.lt_irrefl 1) big)
  | fork a b ih _ =>
    by_cases one : sz a = 1
    · rw [unit_size one]
      refine ⟨b, by rw [sz_node,sz_o]; omega, by rw [ht_node]; omega, ?_,
        by rw [rs]; omega, by rw [rs]; omega, stay (Nat.le_succ _)⟩
      rw [ls,ls]
      omega
    have : 1 < sz a := by have := pos a; omega
    obtain ⟨c,ec,hc,lc,_,_,p⟩ := ih this
    have al : 0 < ls a := by
      obtain ⟨x,y,rfl⟩ := forked a this
      rw [ls]
      omega
    refine ⟨c ◇ b, by rw [sz_node,sz_node]; omega,
      by rw [ht_node,ht_node]; omega, by rw [ls,ls]; omega, by rw [rs,rs]; omega,
      by rw [rs,rs]; omega, ?_⟩
    rw [ht_node,ls]
    have move := leftW (p.up (k:=max (ht a) (ht b)+1) (by omega)) (c:=b) (by omega)
    exact (move.thenP (turnW (Nat.zero_le _) (by omega) (by omega))).pad (by omega)

end Paren.Tight

/-! ## 3. Replacing leaves by pairs in a path -/

namespace Paren.Tight
open Tree
variable {a b : B} {i h : Nat}

/-- Double each leaf, except that the last is left single when `odd` is true. -/
def expand : B → Bool → B
  | .tip _, odd => if odd then o else o ◇ o
  | .fork l r, odd => expand l false ◇ expand r odd

theorem szExpand (t : B) (odd : Bool) :
    sz (expand t odd) + (if odd then 1 else 0) = 2 * sz t := by
  induction t generalizing odd with
  | tip u => cases u; cases odd <;> rfl
  | fork l r il ir =>
    have hl := il false
    have hr := ir odd
    simp only [expand,sz_node]
    simp at hl
    omega

theorem htExpand (t : B) (odd : Bool) : ht (expand t odd) ≤ ht t + 1 := by
  induction t generalizing odd with
  | tip u => cases u; cases odd <;> decide
  | fork l r il ir =>
    have hl := il false
    have hr := ir odd
    rw [expand,ht_node,ht_node]
    omega

theorem stepExpand (e : Step a b) (odd : Bool) : Step (expand a odd) (expand b odd) := by
  induction e generalizing odd with
  | right => exact .right ..
  | left => exact .left ..
  | underL t _ ih => exact .underL _ (ih false)
  | underR s _ ih => exact .underR _ (ih odd)

/-- Fixed expansions of a path do not increase its length. -/
theorem liftExpand (w : W h i a b) (odd : Bool) :
    W (h+1) i (expand a odd) (expand b odd) := by
  induction w with
  | refl hc => exact .refl (Nat.le_trans (htExpand _ _) (Nat.succ_le_succ hc))
  | cons hc e _ ih =>
    exact .cons (Nat.le_trans (htExpand _ _) (Nat.succ_le_succ hc)) (stepExpand e odd) ih

end Paren.Tight

/-! ## 4. Halving a tree and proving the linear bridge -/

namespace Paren.Tight
variable {a b : B} {h i : Nat}

/-- Insert a new leaf next to the sole final singleton. -/
theorem closePair (t : B) :
    W (ht t + 2) (rs t) (expand t true ◇ o) (expand t false) := by
  induction t with
  | tip u => cases u; exact stay (by decide)
  | fork l r _ ih =>
    rw [rs,ht_node,expand,expand]
    have e := htExpand l false
    have f := htExpand r true
    have g := turnW (h:=max (ht l) (ht r)+1) (a:=expand l false)
      (b:=expand r true) (c:=o) (by omega) (by omega) (Nat.zero_le _)
    exact (g.thenP (rightW (ih.up (by omega)) (by omega))).pad (by omega)

/-- Pair from the left. The recursive call on a pruned right child is
strictly smaller. The two outer spines pay for all transfers at splits. -/
def Halved (t : B) : Prop :=
  ∃ (p : B) (odd : Bool) (i : Nat),
    W (ht t + 1) i t (expand p odd) ∧
    sz t + (if odd then 1 else 0) = 2*sz p ∧
    ht p + 1 ≤ max 1 (ht t) ∧ (odd = true → rs p ≤ rs t) ∧
    i + ls t + rs t ≤ 2*(sz t - 1)

theorem halve (t : B) : Halved t := by
  suffices ∀ n, ∀ t : B, ht t ≤ n → Halved t from this (ht t) t (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn
    cases t with
    | tip u => cases u; exact ⟨o,true,0,stay (by decide),by decide,by decide,by decide,by decide⟩
    | fork l r =>
      rw [ht_node] at hn
      have pl := pos l
      have pr := pos r
      let H := max (ht l) (ht r)
      have hl : ht l ≤ H := Nat.le_max_left _ _
      have hr : ht r ≤ H := Nat.le_max_right _ _
      obtain ⟨u,d,i,wl,el,hu,ru,cl⟩ := ih (ht l) (by omega) l (Nat.le_refl _)
      have left := wl.up (k:=H+1) (by omega)
      unfold Halved
      rw [ht_node,sz_node,ls,rs]
      cases d with
      | false =>
        obtain ⟨v,e,j,wr,er,hv,rv,cr⟩ := ih (ht r) (by omega) r (Nat.le_refl _)
        have h : 1 ≤ H := by
          have c := bound (a:=l) (h:=ht l) (Nat.le_refl _)
          have := pos u
          simp only [Bool.false_eq_true, ↓reduceIte] at el
          apply Classical.byContradiction; intro z
          rw [show ht l = 0 by omega] at c
          omega
        refine ⟨u ◇ v,e,_,both left (wr.up (by omega)),?_,?_,?_,?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at el
          rw [sz_node]; omega
        · rw [ht_node]; unfold H at h; omega
        · intro e1; specialize rv e1; rw [rs]; omega
        · omega
      | true =>
        simp only [↓reduceIte] at el
        specialize ru rfl
        have first := leftW left (c:=r) (by omega)
        by_cases one : sz r = 1
        · have eq := unit_size one
          subst r
          have p := first.thenP ((closePair u).up (by omega))
          refine ⟨u,false,_,p,by simp only [Bool.false_eq_true, ↓reduceIte,sz_o];omega,
            by omega,?_,?_⟩
          · simp
          · rw [rs,sz_o];omega
        have big : 1 < sz r := by omega
        obtain ⟨s,es,hs,sl,sr,sr',p⟩ := popFirst big
        have h : 1 ≤ ht r ∧ 1 ≤ ls r := by
          obtain ⟨x,y,eq⟩ := forked r big
          rw [eq,ls,ht_node]; omega
        obtain ⟨v,e,j,wr,er,hv,rv,cr⟩ := ih (ht s) (by omega) s (Nat.le_refl _)
        have a := htExpand u true
        have ext := rightW (p.up (k:=H+1) (by omega)) (c:=expand u true) (by omega)
        have g := (turnW (h:=H) (a:=expand u true) (b:=o) (c:=s)
          (by omega) (Nat.zero_le _) (by omega)).sym
        have tail := both ((closePair u).up (k:=H+1) (by omega)) (wr.up (by omega))
        refine ⟨u ◇ v,e,_,first.thenP (ext.thenP (g.thenP tail)),?_,?_,?_,?_⟩
        · rw [sz_node]; omega
        · rw [ht_node]; omega
        · intro e1; specialize rv e1; rw [rs]; omega
        · have := pos s
          omega

end Paren.Tight

namespace Paren.Tight
variable {a b : B} {h : Nat}

theorem shortenLayer (t : B) :
    ∃ (p : B) (d : Bool), W (ht t+1) (2*(sz t-2)) t (expand p d) ∧
      sz t + (if d then 1 else 0) = 2*sz p ∧ ht p + 1 ≤ max 1 (ht t) := by
  obtain ⟨p,d,i,w,e,hp,_,fee⟩ := halve t
  refine ⟨p,d,w.pad ?_,e,hp⟩
  cases t with
  | tip u => cases u; rw [sz_o] at fee;omega
  | fork l r => rw [ls,rs] at fee;omega

/-- A single extra level suffices for a path of linear length. -/
theorem linearBridge (ha : ht a ≤ h) (hb : ht b ≤ h) (e : sz a = sz b) :
    W (h+1) (8*(sz a-2)) a b := by
  induction h generalizing a b with
  | zero =>
    have := bound ha; have := pos a
    rw [unit_size (a:=a) (by omega), unit_size (a:=b) (by omega)]
    exact stay (Nat.zero_le _)
  | succ h ih =>
    obtain ⟨u,d,p,eu,hu⟩ := shortenLayer a
    obtain ⟨v,f,q,ev,hv⟩ := shortenLayer b
    have eq : d=f := by
      cases d <;> cases f <;> simp at eu ev ⊢ <;> omega
    subst f
    have z : sz u = sz v := by omega
    have path := liftExpand (ih (a:=u) (b:=v) (by omega) (by omega) z) d
    apply ((p.up (Nat.succ_le_succ ha)).thenP
      (path.thenP (q.sym.up (Nat.succ_le_succ hb)))).pad
    split at eu <;> omega

end Paren.Tight

/-! ## 5. Changing the shapes of three blocks -/

namespace Paren.Tight
open Length
variable {a b c u v t : B} {h i j k n : Nat}
variable {x y z l m r : Nat}
def V (k : Nat) := 4*2^k
def P (h : Nat) := 4*2^h

theorem vlow (k : Nat) : k+4 ≤ V k := by
  unfold V
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega
theorem p4 (k : Nat) : P (k+4)=16*V k := by
  rw [P,V,cap4,Nat.mul_left_comm]
theorem p3 (k : Nat) : P (k+3) ≤ 8*V k := by
  rw [P,V,cap3,Nat.mul_left_comm]; omega
theorem p2 (k : Nat) : P (k+2) ≤ 4*V k := by
  rw [P,V,cap2,Nat.mul_left_comm]; omega
theorem p1 (k : Nat) : P (k+1) ≤ 2*V k := by
  rw [P,V,cap1,Nat.mul_left_comm]; omega

theorem compact (ha : ht a ≤ h) (hb : ht b ≤ h) (e : sz a=sz b) :
    W (h+1) (2*P h) a b := by
  apply (linearBridge ha hb e).pad
  have := bound ha
  unfold P;omega

theorem packed (u : 0 < i) (v : 0 < j) (s : i+j ≤ 2^(h+1)) (y : j ≤ 2^h) :
    ∃ a b t : B, sz a=i ∧ sz b=j ∧ ht a ≤ h+1 ∧ ht b ≤ h ∧ ht t ≤ h+1 ∧
                   W (h+2) (h+1) (a ◇ b) t := by
  by_cases hi : i ≤ 2^h
  · obtain ⟨a,ea,ha⟩ := make u hi
    obtain ⟨b,eb,hb⟩ := make v y
    exact ⟨a,b,a ◇ b,ea,eb,by omega,hb,by rw [ht_node];omega,
      stay (by rw [ht_node];omega)⟩
  obtain ⟨m,em,hm⟩ := make (Nat.two_pow_pos h) (Nat.le_refl _)
  rw [Nat.pow_succ] at s
  obtain ⟨t,et,ht'⟩ := make (n:=i-2^h+j) (h:=h) (by omega) (by omega)
  obtain ⟨a,b,ea,eb,ha,hb,p⟩ := expose ht' (x:=i-2^h) (by omega) v et
  exact ⟨m ◇ a,b,m ◇ t,by rw [sz_node];omega,eb,by rw [ht_node];omega,hb,
    by rw [ht_node];omega,((turnW hm ha hb).thenP (rightW p.sym (Nat.le.step hm))).pad (by omega)⟩

theorem freeW {a' b' c' : B}
    (ha : ht a ≤ k+2) (hb : ht b ≤ k+2) (hc : ht c ≤ k+2)
    (ha' : ht a' ≤ k+2) (hc' : ht c' ≤ k+2)
    (ea : sz a = sz a') (p : W (k+2) i b b') (ec : sz c=sz c') :
    W (k+4) (16*V k+i) ((a ◇ b) ◇ c) ((a' ◇ b') ◇ c') := by
  have hb' := finish p
  apply ((turnW ha hb hc).thenP
    ((both (linearBridge ha ha' ea) (leftW p hc)).thenP
      ((turnW ha' hb' hc).sym.thenP (rightW (linearBridge hc hc' ec) (by rw [ht_node]; omega))))).pad
  have e := bound ha;have f := bound hc
  rw [cap2] at e f
  have := Nat.two_pow_pos k
  unfold V; omega

theorem fit (ha : ht a ≤ k+2) (hb : ht b ≤ k+1) (hc : ht c ≤ k+2)
    (ea : sz a=x) (eb : sz b=y) (ec : sz c=z) :
    W (k+4) (20*V k) ((a ◇ b) ◇ c) (triple k x y z) := by
  subst x;subst y;subst z
  obtain ⟨sa,ca⟩ := spec (pos a) (bound ha)
  obtain ⟨sb,cb⟩ := spec (pos b) (bound hb)
  obtain ⟨sc,cc⟩ := spec (pos c) (bound hc)
  apply (freeW ha (by omega) hc ca cc sa.symm (compact hb cb sb.symm) sc.symm).pad
  have := p1 k;omega

end Paren.Tight

/-! ## 6. Filling an outside block -/

namespace Paren.Tight
variable {k x y z l m r : Nat}

theorem shuttleW {A B' C E : B} (a1 : ht A ≤ k+1) (b1 : ht B' ≤ k)
    (c1 : ht C ≤ k) (e1 : ht E ≤ k) :
    W (k+3) 3 ((A ◇ B' ◇ C) ◇ E) ((A ◇ B') ◇ C ◇ E) := by
  have bc : ht (B' ◇ C) ≤ k+1 := by rw [ht_node]; omega
  have ce : ht (C ◇ E) ≤ k+1 := by rw [ht_node]; omega
  exact (turnW a1 bc (Nat.le.step e1)).thenP
    ((rightW (turnW b1 c1 e1) (Nat.le.step a1)).thenP (turnW a1 (Nat.le.step b1) ce).sym)

variable {a b c u v : B}

/-- Only the two active shapes need to change. -/
theorem adapt (ha : ht a ≤ k+2) (hb : ht b ≤ k+1) (hc : ht c ≤ k+2)
    (hu : ht u ≤ k+2) (hv : ht v ≤ k+1) (eu : sz a=sz u) (ev : sz b=sz v) :
    W (k+4) (8*(sz a-2)+8*(sz b-2)+2) ((a ◇ b) ◇ c) ((u ◇ v) ◇ c) := by
  apply ((turnW ha (Nat.le.step hb) hc).thenP
    ((both (linearBridge ha hu eu) (leftW (linearBridge hb hv ev) hc)).thenP
      (turnW hu (Nat.le.step hv) hc).sym)).pad
  omega

theorem mergePair (ha : ht a ≤ k+2) (hb : ht b ≤ k+1) (hc : ht c ≤ k+2)
    (s : sz a+sz b ≤ 4*2^k) :
    ∃ t, W (k+4) (9*V k-2) ((a ◇ b) ◇ c) t ∧ ht t ≤ k+3 := by
  obtain ⟨u,v,t,eu,ev,hu,hv,h,w⟩ := packed (h:=k+1) (pos a) (pos b)
    (by rw [cap2]; exact s) (bound hb)
  refine ⟨_,((adapt ha hb hc hu hv eu.symm ev.symm).thenP
    (leftW w (Nat.le.step hc))).pad ?_,by rw [ht_node];omega⟩
  have := vlow k
  have := pos a
  have := pos b
  unfold V at *
  omega

/-- Expose a perfect prefix of size 2q, leaving a remainder and a short middle. -/
theorem preparePair (ha : ht a ≤ k+2) (hb : ht b ≤ k+1) (hc : ht c ≤ k+2)
    (mv : Move k (sz a) (sz b)) (s : 4*2^k < sz a+sz b) :
    ∃ A D E, sz A=2*2^k ∧ ht A ≤ k+1 ∧ ht D ≤ k+1 ∧ ht E ≤ k ∧
      W (k+4) (10*V k) ((a ◇ b) ◇ c) (((A ◇ D) ◇ E) ◇ c) := by
  have xa := bound ha; have xb := bound hb
  rw [cap2] at xa; rw [cap1] at xb
  have q := Nat.two_pow_pos k
  unfold Move at mv
  obtain ⟨A,ea,aa⟩ := make (Nat.two_pow_pos (k+1)) (Nat.le_refl _)
  rw [cap1] at ea
  by_cases small : sz b ≤ 2^k
  · obtain ⟨D,ed,dd⟩ := make (n:=sz a-2*2^k) (h:=k+1) (by omega) (by rw [cap1];omega)
    obtain ⟨E,ee,ee'⟩ := make (pos b) small
    refine ⟨A,D,E,ea,aa,dd,ee',(adapt ha hb hc (u:=A ◇ D) (v:=E)
      (by rw [ht_node]; omega) (Nat.le.step ee') (by rw [sz_node];omega) ee.symm).pad ?_⟩
    have := pos b;unfold V;omega
  obtain ⟨B',eb,bb⟩ := make (n:=sz a-2*2^k) (h:=k) (by omega) (by omega)
  obtain ⟨C,ec,cc⟩ := make (n:=sz b-2^k) (h:=k) (by omega) (by omega)
  obtain ⟨E,ee,ee'⟩ := make q (Nat.le_refl _)
  refine ⟨A,B' ◇ C,E,ea,aa,by rw [ht_node];omega,ee',?_⟩
  apply ((adapt ha hb hc (u:=A ◇ B') (v:=C ◇ E)
    (by rw [ht_node];omega) (by rw [ht_node];omega) (by rw [sz_node];omega)
    (by rw [sz_node];omega)).thenP (leftW (shuttleW aa bb cc ee').sym (Nat.le.step hc))).pad
  unfold V;omega

/-- Fill the outside block, with no need to restore standard shapes. -/
theorem saturate (ha : ht a ≤ k+2) (hb : ht b ≤ k+1) (hc : ht c ≤ k+2)
    (mv : Move k (sz a) (sz b)) (s : 4*2^k < sz a+sz b) :
    ∃ X Y, sz X=4*2^k ∧ ht X ≤ k+2 ∧ ht Y ≤ k ∧
      W (k+4) (18*V k) ((a ◇ b) ◇ c) ((X ◇ Y) ◇ c) := by
  obtain ⟨A,D,E,ea,aa,dd,ee,w⟩ := preparePair ha hb hc mv s
  have es := same w
  simp only [sz_node] at es
  have bd := bound dd; rw [cap1] at bd
  have be := bound ee
  have q := Nat.two_pow_pos k
  obtain ⟨B',eb,bb⟩ := make q (Nat.le_refl _)
  obtain ⟨C,ec,cc⟩ := make (n:=sz D-2^k) (h:=k) (by omega) (by omega)
  obtain ⟨G,eg,gg⟩ := make (n:=sz C+sz E-2^k) (h:=k) (by omega) (by omega)
  have bc : ht (B' ◇ C) ≤ k+1 := by rw [ht_node];omega
  have ce : ht (C ◇ E) ≤ k+1 := by rw [ht_node];omega
  have bg : ht (B' ◇ G) ≤ k+1 := by rw [ht_node];omega
  have d := linearBridge dd bc (by rw [sz_node]; omega)
  have f := linearBridge ce bg (by simp only [sz_node];omega)
  have ad : ht (A ◇ D) ≤ k+2 := by rw [ht_node];omega
  have ab : ht (A ◇ B') ≤ k+2 := by rw [ht_node];omega
  have abc : ht (A ◇ B' ◇ C) ≤ k+2 := by rw [ht_node];omega
  have one := (turnW ad (Nat.le.step (Nat.le.step ee)) hc).thenP
    ((leftW (rightW d (Nat.le.step aa)) (by rw [ht_node];omega : ht (E ◇ c) ≤ k+3)).thenP
     (turnW abc (Nat.le.step (Nat.le.step ee)) hc).sym)
  have two := (shuttleW aa bb cc ee).thenP
    ((rightW f ab).thenP (shuttleW aa bb bb gg).sym)
  refine ⟨A ◇ B' ◇ B',G,by simp only [sz_node];omega,
    by simp only [ht_node];omega,gg,?_⟩
  apply (w.thenP (one.thenP (leftW two (Nat.le.step hc)))).pad
  rw [sz_node];unfold V;omega

/-! ## 7. At most two saturations per free triple -/

theorem lowerLeft (ha : ht a ≤ k+2) (hb : ht b ≤ k+1) (hc : ht c ≤ k+2)
    (mv : Move k (sz a) (sz b)) (s : sz a+sz b+sz c ≤ 8*2^k) :
    ∃ t, W (k+4) (27*V k-1) ((a ◇ b) ◇ c) t ∧ ht t ≤ k+3 := by
  have := vlow k
  by_cases small : sz a+sz b ≤ 4*2^k
  · obtain ⟨t,p,u⟩ := mergePair ha hb hc small
    exact ⟨_,p.pad (by omega),u⟩
  obtain ⟨X,Y,ex,hx,hy,w⟩ := saturate ha hb hc mv (by omega)
  have e := same w
  simp only [sz_node] at e
  obtain ⟨t,p,u⟩ := mergePair (a:=rev c) (b:=rev Y) (c:=rev X) (k:=k)
    (by simpa [ht] using hc) (by simpa [ht] using Nat.le.step hy)
    (by simpa [ht] using hx) (by simp only [sz_rev];omega)
  have f := p.mirror
  simp only [rev,rev_rev] at f
  exact ⟨_,(w.thenP ((turnW hx (by omega : ht Y ≤ k+2) hc).thenP f)).pad
    (by omega),by simpa [ht] using u⟩

def Filled (k : Nat) (t : B) : Prop :=
  ∃ A D E, t=(A ◇ D) ◇ E ∧ sz A=4*2^k ∧ sz E=4*2^k ∧
    ht A ≤ k+2 ∧ ht D ≤ k ∧ ht E ≤ k+2

theorem fillLeft (ha : ht a ≤ k+2) (hb : ht b ≤ k+1) (hc : ht c ≤ k+2)
    (mv : Move k (sz a) (sz b)) (s : 8*2^k < sz a+sz b+sz c) :
    ∃ t, W (k+4) (36*V k+2) ((a ◇ b) ◇ c) t ∧ Filled k t := by
  have cv := bound hc;rw [cap2] at cv
  obtain ⟨X,Y,ex,hx,hy,w⟩ := saturate ha hb hc mv (by omega)
  have e := same w
  simp only [sz_node] at e
  obtain ⟨Z,D,ez,hz,hd,p⟩ := saturate (a:=rev c) (b:=rev Y) (c:=rev X) (k:=k)
    (by simpa [ht] using hc) (by simpa [ht] using Nat.le.step hy)
    (by simpa [ht] using hx) (.inr (by simpa using bound hy))
    (by simp only [sz_rev];omega)
  have f := p.mirror
  simp only [rev,rev_rev] at f
  have hr : ht (rev D) ≤ k := by simpa [ht] using hd
  have ht' : ht (rev Z) ≤ k+2 := by simpa [ht] using hz
  have path := (turnW hx (by omega : ht Y ≤ k+2) hc).thenP
    (f.thenP (turnW hx (by omega : ht (rev D) ≤ k+2) ht').sym)
  exact ⟨_,(w.thenP path).pad (by omega),X,rev D,rev Z,rfl,ex,by simpa using ez,hx,hr,ht'⟩

theorem shrinkGrid (p : Box k x y z) (ok : Move k x y ∨ Move k z y) (s : x+y+z ≤ 8*2^k) :
    ∃ t, W (k+4) (27*V k) (triple k x y z) t ∧ ht t ≤ k+3 := by
  obtain ⟨ea,ha⟩ := outSpec p.xp p.xu
  obtain ⟨eb,hb⟩ := midSpec p.yp p.yu
  obtain ⟨ec,hc⟩ := outSpec p.zp p.zu
  have := vlow k
  cases ok with
  | inl o =>
    obtain ⟨t,d,ht'⟩ := lowerLeft ha hb hc (by rw [ea,eb];exact o) (by omega)
    exact ⟨_,d.pad (by omega),ht'⟩
  | inr o =>
    obtain ⟨t,d,ht'⟩ := lowerLeft (k:=k) (a:=rev (pick (k+2) z)) (b:=rev (pick (k+1) y))
      (c:=rev (pick (k+2) x)) (by simpa [ht] using hc) (by simpa [ht] using hb)
      (by simpa [ht] using ha) (by simp only [sz_rev,ec,eb];exact o)
      (by simp only [sz_rev];omega)
    have f := d.mirror
    simp only [rev,rev_rev] at f
    exact ⟨_,((turnW ha (Nat.le.step hb) hc).thenP f).pad (by omega),by simpa [ht] using ht'⟩

theorem fillGrid (p : Box k x y z) (ok : Move k x y ∨ Move k z y) (s : 8*2^k < x+y+z) :
    ∃ t, W (k+4) (37*V k) (triple k x y z) t ∧ Filled k t := by
  obtain ⟨ea,ha⟩ := outSpec p.xp p.xu
  obtain ⟨eb,hb⟩ := midSpec p.yp p.yu
  obtain ⟨ec,hc⟩ := outSpec p.zp p.zu
  have := vlow k
  cases ok with
  | inl o =>
    obtain ⟨t,d,ht'⟩ := fillLeft ha hb hc (by rw [ea,eb];exact o) (by omega)
    exact ⟨_,d.pad (by omega),ht'⟩
  | inr o =>
    obtain ⟨_,d,A,D,E,rfl,sa,se,aa,dd,ee⟩ := fillLeft (k:=k)
      (a:=rev (pick (k+2) z)) (b:=rev (pick (k+1) y))
      (c:=rev (pick (k+2) x)) (by simpa [ht] using hc) (by simpa [ht] using hb)
      (by simpa [ht] using ha) (by simp only [sz_rev,ec,eb];exact o)
      (by simp only [sz_rev];omega)
    have f := d.mirror
    simp only [rev,rev_rev] at f
    have u : ht (rev E) ≤ k+2 := by simpa [ht] using ee
    have v : ht (rev D) ≤ k := by simpa [ht] using dd
    have w : ht (rev A) ≤ k+2 := by simpa [ht] using aa
    have g := (turnW ha (Nat.le.step hb) hc).thenP
      (f.thenP (turnW u (by omega : ht (rev D) ≤ k+2) w).sym)
    exact ⟨_,g.pad (by omega),rev E,rev D,rev A,rfl,by simpa using se,by simpa using sa,u,v,w⟩

theorem joinFilled (p : Filled k a) (t : Filled k b) (e : sz a=sz b) :
    W (k+4) (2*V k) a b := by
  obtain ⟨A,D,E,rfl,sa,se,aa,dd,ee⟩ := p
  obtain ⟨U,J,L,rfl,su,sl,uu,jj,ll⟩ := t
  have := unique_full aa uu (by rw [cap2];exact sa) (by rw [cap2];exact su)
  subst U
  have := unique_full ee ll (by rw [cap2];exact se) (by rw [cap2];exact sl)
  subst L
  simp only [sz_node] at e
  have w := (linearBridge dd jj (by omega)).up (Nat.le.step (Nat.le_refl (k+1)))
  apply (leftW (rightW w aa) (Nat.le.step ee)).pad
  have := bound dd; unfold V;omega

theorem tripleSize (p : Box k x y z) : sz (triple k x y z) = x+y+z := by
  simp only [triple,sz_node,(outSpec p.xp p.xu).1,(midSpec p.yp p.yu).1,(outSpec p.zp p.zu).1]

theorem grid (p : Box k x y z) (t : Box k l m r)
    (ox : Move k x y ∨ Move k z y) (ol : Move k l m ∨ Move k r m)
    (e : x+y+z=l+m+r) :
    W (k+4) (76*V k) (triple k x y z) (triple k l m r) := by
  by_cases small : x+y+z ≤ 8*2^k
  · obtain ⟨a,g,u⟩ := shrinkGrid p ox small
    obtain ⟨b,f,v⟩ := shrinkGrid t ol (by omega)
    have h := same g;have j := same f
    rw [tripleSize p] at h;rw [tripleSize t] at j
    apply (g.thenP ((compact u v (by omega)).thenP f.sym)).pad
    have := p3 k; omega
  obtain ⟨a,g,u⟩ := fillGrid p ox (by omega)
  obtain ⟨b,f,v⟩ := fillGrid t ol (by omega)
  have h := same g;have j := same f
  rw [tripleSize p] at h;rw [tripleSize t] at j
  exact (g.thenP ((joinFilled u v (by omega)).thenP f.sym)).pad (by omega)

end Paren.Tight

/-! ## 8. The smallest height limits -/

namespace Paren.Tight
open Tag
variable {h i : Nat} {a b c u v w : B}
theorem mini (ha : ht a ≤ h) (_hb : ht b ≤ h) (p : sz a ≤ 2)
    (e : sz a=sz b) : W h i a b := by
  have := pos a
  by_cases ax : sz a = 1
  · have ab := (unit_size ax).trans (unit_size (a:=b) (by omega)).symm
    rw [←ab]; exact stay ha
  · have ab := (two (a:=a) (by omega)).trans (two (a:=b) (by omega)).symm
    rw [←ab]; exact stay ha

theorem mini1 : ∀ {a b : B}, ht a ≤ 1 → ht b ≤ 1 → sz a = sz b → W 1 0 a b := by
  intro a b ha hb e
  exact mini ha hb (bound ha) e

theorem mini2 : ∀ {a b : B}, ht a ≤ 2 → ht b ≤ 2 → sz a = sz b → W 2 1 a b := by
  intro a b ha hb e
  by_cases h : sz a≤2
  · exact mini ha hb h e
  obtain ⟨l,r,rfl⟩ := forked a (by omega)
  obtain ⟨u,v,rfl⟩ := forked b (by omega)
  rw [ht_node] at ha hb
  simp only [sz_node] at h e
  have hl : ht l ≤ 1 := by omega
  have hr : ht r ≤ 1 := by omega
  have hu : ht u ≤ 1 := by omega
  have hv : ht v ≤ 1 := by omega
  have ul : sz l ≤ 2 := bound hl
  have ur : sz r ≤ 2 := bound hr
  have uu : sz u ≤ 2 := bound hu
  have uv : sz v ≤ 2 := bound hv
  have := pos l; have := pos r; have := pos u; have := pos v
  by_cases a : sz l = sz u
  · exact (both (mini1 hl hu a) (mini1 hr hv (by omega))).pad (by decide)
  have change1 : ∀ s t : B, sz s=2 → sz t=1 → s ◇ t = (o ◇ o) ◇ o := by
    intro s t i j; rw [two i,unit_size j]
  have change2 : ∀ s t : B, sz s=1 → sz t=2 → s ◇ t = o ◇ o ◇ o := by
    intro s t i j; rw [two j,unit_size i]
  have m := turnW (a:=o) (b:=o) (c:=o) (h:=0) (by decide) (by decide) (by decide)
  by_cases eq : sz l=2
  · rw [change1 l r eq (by omega),change2 u v (by omega) (by omega)]; exact m
  · rw [change2 l r (by omega) (by omega),change1 u v (by omega) (by omega)]; exact m.sym

theorem same3 (ha : ht (a ◇ b) ≤ 3) (hb : ht (u ◇ v) ≤ 3)
    (e : sz a + sz b = sz u + sz v) (l : sz a=sz u ∨ sz b=sz v) :
    W 3 2 (a ◇ b) (u ◇ v) := by
  rw [ht_node] at ha hb
  exact both (mini2 (by omega) (by omega) (by omega))
    (mini2 (by omega) (by omega) (by omega))

theorem three3 (ha : ht a ≤ 1) (hb : ht b ≤ 1) (hc : ht c ≤ 1)
    (hu : ht u ≤ 1) (hv : ht v ≤ 1) (hw : ht w ≤ 1)
    (e : sz a+sz b+sz c=sz u+sz v+sz w) :
    W 3 6 ((a ◇ b) ◇ c) ((u ◇ v) ◇ w) := by
  have p := turnW ha hb hc
  have t := turnW hu hv hw
  by_cases ex : sz a=sz u
  · exact (p.thenP ((same3 (finish p) (finish t) (by simp only [sz_node]; omega) (.inl ex)).thenP t.sym)).pad (by decide)
  by_cases ez : sz c=sz w
  · exact (same3 (start p) (start t) (by simp only [sz_node]; omega) (.inr ez)).pad (by decide)
  have a1 : sz a ≤ 2 := bound ha
  have a2 : sz b ≤ 2 := bound hb
  have a3 : sz c ≤ 2 := bound hc
  have u1 : sz u ≤ 2 := bound hu
  have u2 : sz v ≤ 2 := bound hv
  have u3 : sz w ≤ 2 := bound hw
  have := pos a; have := pos b; have := pos c; have := pos u; have := pos v; have := pos w
  have inter : ∀ a b c u v w : B, ht a≤1 → ht b≤1 → ht c≤1 → ht u≤1 → ht v≤1 → ht w≤1 →
      sz a+sz b+sz c=sz u+sz v+sz w → 0 < sz b+sz c-sz w → sz b+sz c-sz w ≤ 2 →
      W 3 6 ((a ◇ b) ◇ c) ((u ◇ v) ◇ w) := by
    intro a b c u v w ha hb hc hu hv hw E lo hi
    obtain ⟨m,em,hm⟩ := make (h:=1) lo hi
    have A := turnW ha hb hc
    have M := turnW ha hm hw
    have B' := turnW hu hv hw
    exact A.thenP ((same3 (finish A) (finish M) (by simp only [sz_node]; omega) (.inl rfl)).thenP
      (M.sym.thenP (same3 (start M) (start B') (by simp only [sz_node]; omega) (.inr rfl))))
  by_cases valid : 0 < sz b+sz c-sz w ∧ sz b+sz c-sz w ≤ 2
  · exact inter _ _ _ _ _ _ ha hb hc hu hv hw e valid.1 valid.2
  · exact (inter _ _ _ _ _ _ hu hv hw ha hb hc e.symm (by omega) (by omega)).sym

theorem norm3 (ha : ht a≤2) (hb : ht b≤2) (e : sz a ≤ 2 ∨ sz b ≤ 2)
    (n : 2<sz a+sz b) :
    ∃ u v w, ht u≤1 ∧ ht v≤1 ∧ ht w≤1 ∧ W 3 2 (a ◇ b) ((u ◇ v) ◇ w) := by
  have pa := pos a; have pb := pos b
  by_cases z : sz b≤2 ∧ 1<sz a
  · obtain ⟨u,v,rfl⟩ := forked a z.2
    rw [ht_node] at ha
    obtain ⟨w,ew,hw⟩ := make (h:=1) pb z.1
    exact ⟨u,v,w,by omega,by omega,hw,(rightW (mini2 hb (by omega) ew.symm) (by rw [ht_node]; omega)).pad (by decide)⟩
  obtain ⟨v,w,rfl⟩ := forked b (by omega)
  rw [ht_node] at hb
  obtain ⟨u,eu,hu⟩ := make (h:=1) pa (by change sz a ≤ 2; omega)
  exact ⟨u,v,w,hu,by omega,by omega,
    (leftW (mini2 ha (by omega) eu.symm) (by rw [ht_node]; omega)).thenP
      (turnW hu (by omega) (by omega)).sym⟩

theorem capThree : ∀ {a b : B}, ht a ≤ 3 → ht b ≤ 3 → bar 1 a = bar 1 b → W 3 10 a b := by
  intro a b ha hb e
  have sz3 : ∀ t, match bar 1 t with
    | F n => sz t = n
    | D (F x) (F y) => sz t = x+y
    | _ => False := by
    intro t
    cases t with
    | tip z => cases z; rfl
    | fork s t =>
      by_cases u : 2^1 < sz s ∧ 2^1 < sz t
      · simp only [bar, if_pos u, sz_node]
      · simp only [bar, if_neg u, sz_node]
  have eq : sz a=sz b := by
    have ea := sz3 a; have eb := sz3 b
    rw [e] at ea
    generalize bar 1 b = q at ea eb
    split at ea <;> simp_all
  by_cases sm : sz a ≤ 2
  · exact mini ha hb sm eq
  obtain ⟨l,r,rfl⟩ := forked a (by omega)
  obtain ⟨s,t,rfl⟩ := forked b (by omega)
  rw [sz_node] at sm eq
  rw [sz_node] at eq
  simp only [bar, Nat.pow_one] at e
  by_cases h : 2 < sz l ∧ 2 < sz r
  · rw [if_pos h] at e
    split at e
    · simp only [Tag.D.injEq,Tag.F.injEq] at e
      exact (same3 ha hb eq (.inl e.1)).pad (by decide)
    · contradiction
  have h' : ¬(2 < sz s ∧ 2 < sz t) := by
    intro contra; rw [if_pos contra,if_neg h] at e; contradiction
  rw [ht_node] at ha hb
  obtain ⟨a,b,c,A,B',C,p⟩ := norm3 (a:=l) (b:=r) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u,v,w,U,V,W,q⟩ := norm3 (a:=s) (b:=t) (by omega) (by omega) (by omega) (by omega)
  have ep := same p; have eq' := same q
  simp only [sz_node] at ep eq'
  exact p.thenP ((three3 A B' C U V W (by omega)).thenP q.sym)
theorem shortCaps (ha : ht a ≤ h) (hb : ht b ≤ h) (e : label h a=label h b)
    (small : h≤3) : W h 10 a b := by
  have s := r_size ((sound h).2 ha hb e)
  match h with
  | 0 => exact mini ha hb (by have := bound ha;omega) s
  | 1 => exact mini ha hb (bound ha) s
  | 2 => exact (mini2 ha hb s).pad (by decide)
  | 3 => exact capThree ha hb e
  | _+4 => omega
end Paren.Tight

/-! ## 9. One-sided normalization and immovable roots -/

namespace Paren.Tight
open Tag
open Classical
variable {a b c t : B} {k h i j n : Nat} {v : Tag}

def Lower (h : Nat) := ∀ {a : B}, ht a ≤ h → Light h a →
    ∃ t, W h (12*P h) a t ∧ ht t < h

abbrev RepAt (k : Nat) := Rep k (label (k+3)) (label (k+2))

def fee (k : Nat) : Tag → Nat
  | D _ _ => 0
  | _ => 165*V k

def Out (k : Nat) (v : Tag) (a : B) : Prop :=
  ∃ b, W (k+4) (fee k v) a b ∧ RepAt k v b

def Near (k : Nat) (v : Tag) (a : B) (i : Nat) : Prop :=
  fee k v=165*V k ∧ ∃ b, W (k+4) i a b ∧ RepAt k v b

theorem Near.pre (m : Near k v b i) (g : W (k+4) j a b) {r : Nat} (p : j+i≤r) :
    Near k v a r := by
  obtain ⟨e,t,q,s⟩ := m
  exact ⟨e,t,(g.thenP q).pad p,s⟩

theorem Near.done (m : Near k v a i) (p : i≤165*V k) : Out k v a := by
  obtain ⟨e,t,q,s⟩ := m
  exact ⟨t,q.pad (by omega),s⟩

theorem midW (ha : ht a ≤ k+2) (hb : ht b ≤ k+1) (hc : ht c ≤ k+2) :
    Near k (tune k (sz a) (sz b) (sz c)) ((a ◇ b) ◇ c) (20*V k) := by
  have ax := bound ha; have by' := bound hb; have cz := bound hc
  rw [cap2] at ax cz; rw [cap1] at by'
  have p : Box k (sz a) (sz b) (sz c) := ⟨pos _,pos _,pos _,ax,by',cz⟩
  unfold tune
  split
  · exact ⟨rfl,_,fit ha hb hc rfl rfl rfl,.locked p⟩
  · exact ⟨rfl,_,fit ha hb hc rfl rfl rfl,.main (.grid p (by unfold Move;omega))⟩

theorem triW (ih : Lower (k+2)) (ha : ht a ≤ k+2) (hb : ht b ≤ k+2) (hc : ht c ≤ k+2) :
    Near k (tri k (label (k+2)) (sz a) b (sz c)) ((a ◇ b) ◇ c) (68*V k) := by
  have q := vlow k;have z := p2 k
  unfold tri
  split
  · rename_i e
    obtain ⟨t,p,w⟩ := ih hb e
    rw [same p]
    exact (midW ha (Nat.le_of_lt_succ w) hc).pre (leftW (rightW p ha) (Nat.le.step hc)) (by omega)
  rename_i neg
  split
  · exact ⟨rfl,_,stay (by simp only [ht_node];omega),.trapped ha hb hc⟩
  rename_i no
  cases b with
  | tip x => cases x;exact False.elim (neg (light_self (Nat.zero_le _)))
  | fork u v =>
    rw [ht_node] at hb
    rw [rescue]
    split
    · rename_i ub
      obtain ⟨a',e,h⟩ := make (pos a) (h:=k+1) (by rw [cap1];exact ub)
      have p := freeW ha (b:=u ◇ v) (by rw [ht_node];omega) hc (Nat.le.step h)
        hc e.symm (stay (i:=0) (by rw [ht_node];omega)) rfl
      have d := leftW (turnW h (b:=u) (c:=v) (by omega) (by omega)).sym (Nat.le.step hc)
      have m := midW (k:=k) (a:=a' ◇ u) (b:=v) (by rw [ht_node];omega) (by omega) hc
      rw [sz_node,e] at m
      exact m.pre (p.thenP d) (by omega)
    · obtain ⟨c',e,h⟩ := make (pos c) (h:=k+1) (by rw [cap1];omega)
      have p := freeW ha (b:=u ◇ v) (by rw [ht_node];omega) hc ha (Nat.le.step h)
        rfl (stay (i:=0) (by rw [ht_node];omega)) e.symm
      have d := rightW (turnW (a:=u) (b:=v) (by omega) (by omega) h) (Nat.le.step ha)
      have vu : ht (v ◇ c') ≤ k+2 := by rw [ht_node];omega
      have m := midW (k:=k) (b:=u) ha (by omega) vu
      rw [sz_node,e] at m
      exact m.pre (p.thenP ((turnW ha (b:=u ◇ v) (by rw [ht_node];omega)
        (Nat.le.step h)).thenP (d.thenP (turnW ha (b:=u) (by omega) vu).sym))) (by omega)

theorem outW (ig : Lower (k+2)) (jf : Lower (k+3)) (e : ht t ≤ k+4) :
    Out k (label (k+4) t) t := by
  have q := vlow k;have z := p3 k
  rw [label]
  cases t with
  | tip u => cases u;exact ⟨_,stay e,.main (.small (t:=o) (by decide) e)⟩
  | fork a b =>
    rw [ht_node] at e
    rw [big]
    by_cases n : sz a+sz b ≤ 2
    · have := pos a;have := pos b
      have ea := unit_size (a:=a) (by omega);have eb := unit_size (a:=b) (by omega)
      subst a b
      rw [byRight _ _ (light_self (a:=o) (h:=k+2) (Nat.zero_le _))]
      exact ⟨_,stay (by rw [ht_node];omega),.main (.small (t:=o ◇ o) (by decide) (by rw [ht_node];omega))⟩
    by_cases l : Light (k+3) b ∧ 1 < sz a
    · rw [byRight _ _ l.1]
      obtain ⟨u,v,rfl⟩ := forked a l.2
      obtain ⟨c,p,w⟩ := jf (by omega) l.1
      rw [same p,nearL]
      have h' : ht (u ◇ v) ≤ k+3 := by omega
      rw [ht_node] at e
      have m := triW ig (a:=u) (b:=v) (by omega) (by omega) (Nat.le_of_lt_succ w)
      exact (m.pre (rightW p h') (r:=165*V k) (by omega)).done (by omega)
    by_cases m : Light (k+3) a
    · have pb := pos b
      have nb : 1 < sz b := by
        apply Classical.byContradiction;intro fail
        have eb := unit_size (a:=b) (by omega)
        have lb : Light (k+3) b := by rw [eb];exact light_self (Nat.zero_le _)
        exact l ⟨lb,by omega⟩
      rw [byLeft _ (sound _).1 m]
      obtain ⟨v,u,rfl⟩ := forked b nb
      obtain ⟨d,p,w⟩ := jf (by omega) m
      rw [same p,nearR]
      have h' : ht (v ◇ u) ≤ k+3 := by omega
      rw [ht_node] at e
      have hv : ht v ≤ k+2 := by omega
      have hu : ht u ≤ k+2 := by omega
      have hd : ht d ≤ k+2 := Nat.le_of_lt_succ w
      exact ((triW ig hd hv hu).pre ((leftW p h').thenP (turnW hd hv hu).sym)
        (r:=165*V k) (by omega)).done (by omega)
    have pa := pos a
    have na : 1 < sz a := by
      apply Classical.byContradiction;intro fail
      have ea := unit_size (a:=a) (by omega)
      apply m; rw [ea];exact light_self (Nat.zero_le _)
    have mb : ¬ Light (k+3) b := fun j => l ⟨j,na⟩
    unfold combine; rw [if_neg m,if_neg mb]
    exact ⟨_,stay (by rw [ht_node];omega),.dead (by omega) (by omega)⟩

end Paren.Tight

/-! ## 10. Charging for capacity -/

namespace Paren.Tight
open Tag
variable {a b : B} {k h n m : Nat} {v w : Tag}

theorem coreW (p : Core k n a) (r : Core k m b) (e : n=m) :
    W (k+4) (76*V k) a b := by
  cases p with
  | small h u =>
    cases r with
    | small j v => exact mini u v h e
    | grid s _ =>
      have := s.xp; have := s.yp; have := s.zp
      omega
  | grid s ok =>
    cases r with
    | small j _ =>
      have := s.xp; have := s.yp; have := s.zp
      omega
    | grid p op => exact grid s p ok op e

theorem lowerCore (p : Core k n a) (s : n ≤ 8*2^k) :
    ∃ t, W (k+4) (27*V k) a t ∧ ht t < k+4 := by
  cases p with
  | small h u => exact ⟨_,stay u,by have := htsz a;omega⟩
  | grid bx ok =>
    obtain ⟨t,w,u⟩ := shrinkGrid bx ok s
    exact ⟨t,w,Nat.lt_succ_of_le u⟩

theorem lowerStep (ig : Lower (k+2)) (jf : Lower (k+3)) : Lower (k+4) := by
  intro a ha light
  by_cases tiny : sz a ≤ 2
  · exact ⟨a,stay ha,by have := htsz a;omega⟩
  obtain ⟨s,Flabel⟩ := (light_test ha).mp light
  rw [cap3] at s
  have out := outW ig jf ha
  rw [Flabel] at out
  obtain ⟨b,g,r⟩ := out
  cases r with
  | main p =>
    obtain ⟨v,x,y⟩ := lowerCore p s
    refine ⟨v,(g.thenP x).pad ?_,y⟩
    simp only [fee,p4];omega

theorem lower (h : Nat) : Lower h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    match h with
    | 0 =>
      intro a ha l
      obtain ⟨_,_,p⟩ := l
      omega
    | 1 | 2 | 3 =>
      all_goals
        intro a ha l
        obtain ⟨t,p,w⟩ := l
        exact ⟨t,(shortCaps ha (en p) ((sound _).1 p) (by decide)).pad (by decide),w⟩
    | k+4 => intro a ha la; exact lowerStep (ih (k+2) (by omega)) (ih (k+3) (by omega)) ha la

def Diam (h : Nat) := ∀ {a b : B}, ht a ≤ h → ht b ≤ h → label h a=label h b →
    W h (29*P h) a b

/-- Dead roots receive zero normalization cost. In all other cases,
only the trapped middle can demand an additional recursive comparison. -/
theorem repW (cf : Diam (k+3)) (cg : Diam (k+2))
    (p : RepAt k v a) (r : RepAt k w b) (e : v=w) :
    ∃ i, W (k+4) i a b ∧ fee k v + (i + fee k w) ≤ 29*P (k+4) := by
  have j := p2 k; have q := p3 k
  rw [p4]
  cases p <;> cases r <;> simp only [Tag.F.injEq,Tag.D.injEq,Tag.T.injEq,Tag.U.injEq,reduceCtorEq] at e
  · exact ⟨_,coreW ‹Core k _ a› ‹Core k _ b› e,by simp only [fee];omega⟩
  · rename_i x y z s l m n d
    obtain ⟨rfl,rfl,rfl⟩ := e
    have hx := (outSpec s.xp s.xu).2
    have hy := (midSpec s.yp s.yu).2
    have hz := (outSpec s.zp s.zu).2
    exact ⟨0,stay (by simp only [triple,ht_node];omega),by simp only [fee];omega⟩
  · rename_i ha hb hc _ _ _ ha' hb' hc'
    exact ⟨_,freeW ha hb hc ha' hc' e.1 (cg hb hb' e.2.1) e.2.2,by simp only [fee];omega⟩
  · rename_i ha hb _ _ ha' hb'
    exact ⟨_,both (cf ha ha' e.1) (cf hb hb' e.2),by simp only [fee];omega⟩

theorem diameter (h : Nat) : Diam h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro a b ha hb e
    match h with
    | 0 => exact mini ha hb (by have := bound ha;omega) (r_size ((sound _).2 ha hb e))
    | 1 | 2 | 3 => exact (shortCaps ha hb e (by decide)).pad (by decide)
    | k+4 =>
      obtain ⟨u,p,q⟩ := outW (lower (k+2)) (lower (k+3)) ha
      obtain ⟨v,r,s⟩ := outW (lower (k+2)) (lower (k+3)) hb
      obtain ⟨_,a',b'⟩ := repW (ih (k+3) (by omega)) (ih (k+2) (by omega)) q s e
      exact (p.thenP (a'.thenP r.sym)).pad b'

end Paren.Tight

/-! ## 11. Charging only for actual leaves -/

namespace Paren.Tight

variable {a b : B} {h m i : Nat}

theorem isLight (ha : ht a ≤ h) (s : 3*sz a < 2^h) : Light h a := by
  have t := pos a
  have big : 2≤h := by
    match h with
    | 0 | 1 => omega
    | _+2 => omega
  apply below h big ha
  unfold threshold;omega

/-- Once a light child is short, only the middle and the merge remain. -/
theorem trimReady {k : Nat} {c : B}
    (ha : ht a ≤ k+2) (hb : ht b ≤ k+2) (hc : ht c ≤ k+2)
    (l : Light (k+4) ((a ◇ b) ◇ c)) :
    ∃ t, W (k+4) (95*V k) ((a ◇ b) ◇ c) t ∧ ht t < k+4 := by
  have ht' : ht ((a ◇ b) ◇ c) ≤ k+4 := by simp only [ht_node];omega
  obtain ⟨s,e⟩ := (light_test ht').mp l
  rw [cap3] at s
  rw [label_node ha hc b] at e
  have m := triW (lower _) ha hb hc
  rw [e] at m
  obtain ⟨_,u,p,r⟩ := m
  cases r with
  | main f =>
    obtain ⟨v,q,w⟩ := lowerCore f s
    exact ⟨_,(p.thenP q).pad (by omega),w⟩

/-- If only one child is light, the other contains at least a sixth of
the capacity of the whole tree. Charge the remaining work to that child. -/
theorem trim (ha : ht a ≤ h) (l : Light h a) :
    ∃ t, W h (143*sz a) a t ∧ ht t < h := by
  induction h generalizing a with
  | zero => obtain ⟨t,_,w⟩ := l;omega
  | succ h ih =>
    by_cases small : h ≤ 2
    · obtain ⟨t,p,w⟩ := l
      have := pos a
      exact ⟨t,(shortCaps ha (en p) ((sound _).1 p) (by omega)).pad (by omega),w⟩
    obtain ⟨k,rfl⟩ : ∃ k, h=k+3 := ⟨h-3,by omega⟩
    cases a with
    | tip x => cases x;exact ⟨o,stay ha,Nat.zero_lt_succ _⟩
    | fork u v =>
      have tag := ((light_test ha).mp l).2
      rw [label,big] at tag
      rw [sz_node]
      rw [ht_node] at ha
      have hu : ht u ≤ k+3 := by omega
      have hv : ht v ≤ k+3 := by omega
      have big : ∀ {x : B}, ht x ≤ k+3 → ¬ Light (k+3) x →
          1 < sz x ∧ 95*V k + 1 ≤ 143*sz x := by
        intro x hx nx
        have e : 2^(k+3) ≤ 3*sz x := by
          exact Nat.le_of_not_lt (fun g => nx (isLight hx g))
        rw [cap3] at e
        have := Nat.two_pow_pos k
        unfold V;omega
      by_cases lv : Light (k+3) v
      · obtain ⟨y,q,d⟩ := ih hv lv
        by_cases lu : Light (k+3) u
        · obtain ⟨x,p,c⟩ := ih hu lu
          exact ⟨_,(both p q).pad (by omega),by rw [ht_node];omega⟩
        obtain ⟨gt,cost⟩ := big hu lu
        obtain ⟨a,b,rfl⟩ := forked u gt
        have p := rightW q hu
        rw [ht_node] at hu
        obtain ⟨t,r,w⟩ := trimReady (a:=a) (b:=b) (by omega) (by omega)
          (Nat.le_of_lt_succ d) ((light_iff p.erase).mp l)
        exact ⟨t,(p.thenP r).pad (by omega),w⟩
      have lu : Light (k+3) u := by
        apply Classical.byContradiction; intro ne
        rw [combine,if_neg lv,if_neg ne] at tag
        contradiction
      obtain ⟨x,p,c⟩ := ih hu lu
      obtain ⟨gt,cost⟩ := big hv lv
      obtain ⟨a,b,rfl⟩ := forked v gt
      have q := leftW p hv
      rw [ht_node] at hv
      have hx := Nat.le_of_lt_succ c
      have r := q.thenP (turnW hx (a:=x) (b:=a) (c:=b) (by omega) (by omega)).sym
      obtain ⟨t,s,w⟩ := trimReady hx (a:=x) (b:=a) (c:=b) (by omega) (by omega)
        ((light_iff r.erase).mp l)
      exact ⟨t,(r.thenP s).pad (by omega),w⟩

end Paren.Tight

/-! ## 12. Charging the same path for leaves and vacant slots -/

namespace Paren.Tight
open Tag
variable {a b x y : B} {h k n : Nat}

/-- More than three quarters of all slots are occupied. Each child
is too large to descend one level in any legal rotation. -/
theorem frozen (ha : ht (a ◇ b) ≤ k+4)
    (dense : 3*2^(k+4) < 4*sz (a ◇ b)) :
    label (k+4) (a ◇ b) = Tag.D (label (k+3) a) (label (k+3) b) := by
  rw [ht_node] at ha
  rw [sz_node,cap4] at dense
  have la := bound (a:=a) (h:=k+3) (by omega)
  have lb := bound (a:=b) (h:=k+3) (by omega)
  rw [cap3] at la lb
  have u : ¬Light (k+3) a := by intro p; have := p.cap; rw [cap2] at this; omega
  have v : ¬Light (k+3) b := by intro p; have := p.cap; rw [cap2] at this; omega
  rw [label,big,combine,if_neg v,if_neg u]

/-- Trapped middles need no work until the two endpoints are joined. -/
def entryCost (k : Nat) (v : Tag) : Nat :=
  match v with
  | T _ _ _ => 97*V k
  | _ => fee k v

theorem trappedRep {c : B} {i j : Nat} {v : Tag}
    (ha : ht a ≤ k+2) (hb : ht b ≤ k+2) (hc : ht c ≤ k+2)
    (e : tri k (label (k+2)) (sz a) b (sz c) = T i v j) :
    RepAt k (T i v j) ((a ◇ b) ◇ c) := by
  have no : ∀ x y z, tune k x y z ≠ T i v j := by
    intro x y z
    unfold tune
    split <;> simp
  unfold tri at e
  split at e
  · exact False.elim (no _ _ _ e)
  split at e
  · rw [←e]
    exact .trapped ha hb hc
  cases b with
  | tip _ => rw [rescue] at e; contradiction
  | fork _ _ =>
    rw [rescue] at e
    split at e <;> exact False.elim (no _ _ _ e)

theorem enter (ha : ht a ≤ k+4) :
    ∃ t, W (k+4) (entryCost k (label (k+4) a)) a t ∧ RepAt k (label (k+4) a) t := by
  have g := outW (lower _) (lower _) ha
  cases e : label (k+4) a with
  | F _ | U _ _ _ | D _ _ => all_goals rw [e] at g;exact g
  | T i v j =>
    have cost := p3 k
    have := vlow k
    rw [label] at e
    cases a with
    | tip _ => rw [big] at e;contradiction
    | fork a b =>
      rw [ht_node] at ha
      rw [big,combine] at e
      split at e
      · rename_i l
        cases a with
        | tip _ => rw [nearL] at e; contradiction
        | fork u w =>
          obtain ⟨c,p,hc⟩ := lower _ (by omega) l
          rw [nearL,same p] at e
          have q := rightW p (c:=u ◇ w) (by omega)
          rw [ht_node] at ha
          exact ⟨_,q.pad (by rw [entryCost];omega),
            trappedRep (by omega) (by omega) (by omega) e⟩
      split at e
      · rename_i l
        cases b with
        | tip _ => rw [nearR] at e;contradiction
        | fork u w =>
          obtain ⟨c,p,hc⟩ := lower _ (by omega) l
          rw [nearR,same p] at e
          have q := leftW p (c:=u ◇ w) (by omega)
          rw [ht_node] at ha
          have r := q.thenP (turnW (h:=k+2) (a:=c) (b:=u) (c:=w)
            (by omega) (by omega) (by omega)).sym
          exact ⟨_,r.pad (by rw [entryCost];omega),
            trappedRep (by omega) (by omega) (by omega) e⟩
      contradiction

theorem coreMass (p : Core k n a) : sz a = n ∧ n ≤ 9*2^k := by
  cases p with
  | small h u => have := Nat.two_pow_pos k;exact ⟨rfl,by omega⟩
  | grid s ok =>
    have hx := (outSpec s.xp s.xu).1
    have hy := (midSpec s.yp s.yu).1
    have hz := (outSpec s.zp s.zu).1
    have a := s.xu;have b := s.yu;have c := s.zu
    unfold Move at ok
    exact ⟨by simp only [triple,sz_node,hx,hy,hz],by omega⟩

def allowance (h n : Nat) := min (294*n) (232*(2^h-n))

theorem cheaper {i j : Nat} (p : W h i a b) (q : W h j a b) : W h (min i j) a b := by
  rcases Nat.le_total i j with u|u
  · rw [Nat.min_eq_left u];exact p
  · rw [Nat.min_eq_right u];exact q

def Charged (h : Nat) : Prop := ∀ {a b : B}, R h a b → W h (allowance h (sz a)) a b

/-- For heavy endpoints, compare representatives. The middle of a trapped
triple inherits its own deficit. At a dead root the child deficits add. -/
theorem repCharge {v w : Tag} (cf : Charged (k+3)) (cg : Charged (k+2))
    (p : RepAt k v a) (r : RepAt k w b) (e : v=w)
    (big : 2^(k+4) ≤ 3*sz a) (high : v = F (sz a) → 2^(k+3) < sz a) :
    ∃ i, W (k+4) i a b ∧ entryCost k v + (i + entryCost k w) ≤ allowance (k+4) (sz a) := by
  rw [cap4] at big
  rw [cap3] at high
  cases p <;> cases r <;> simp only [Tag.F.injEq,Tag.D.injEq,Tag.T.injEq,Tag.U.injEq,reduceCtorEq] at e
  · have m := coreMass ‹Core k _ a›
    have t := high (congrArg F m.1.symm)
    refine ⟨_,coreW ‹Core k _ a› ‹Core k _ b› e,?_⟩
    simp only [entryCost,fee,allowance,cap4,V];omega
  · rename_i x y z s l m n d
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨ex,hx⟩ := outSpec s.xp s.xu
    obtain ⟨ey,hy⟩ := midSpec s.yp s.yu
    obtain ⟨ez,hz⟩ := outSpec s.zp s.zu
    have a := s.xu;have b := s.yu;have c := s.zu
    refine ⟨0,stay (by simp only [triple,ht_node];omega),?_⟩
    simp only [triple,sz_node,ex,ey,ez] at big
    simp only [entryCost,fee,allowance,cap4,V,triple,sz_node,ex,ey,ez];omega
  · rename_i ha hb hc _ _ _ ha' hb' hc'
    have u := cheaper (diameter _ hb hb' e.2.1) (cg ((sound _).2 hb hb' e.2.1))
    refine ⟨_,freeW ha hb hc ha' hc' e.1 u e.2.2,?_⟩
    have x := bound ha;have y := bound hb;have z := bound hc
    rw [cap2] at x y z
    simp only [sz_node] at big
    simp only [entryCost,allowance,cap4,cap2,P,V,sz_node];omega
  · rename_i ha hb _ _ ha' hb'
    have g := cf ((sound _).2 ha ha' e.1)
    have f := cf ((sound _).2 hb hb' e.2)
    have := bound ha;have := bound hb
    refine ⟨_,both g f,?_⟩
    simp only [entryCost,fee,allowance,sz_node,Nat.pow_succ 2 (k+3)];omega

/-- Light endpoints can be shortened independently before applying the
one-level bridge. Separate walks for each bound suffice. -/
theorem lightCharge (ha : ht a ≤ h+1) (hb : ht b ≤ h+1)
    (e : sz a = sz b) (l : Light (h+1) a) (m : Light (h+1) b) :
    W (h+1) (allowance (h+1) (sz a)) a b := by
  apply cheaper
  · obtain ⟨x,p,c⟩ := trim ha l
    obtain ⟨y,q,d⟩ := trim hb m
    have ex := same p;have ey := same q
    have f := linearBridge (h:=h) (a:=x) (b:=y) (by omega) (by omega) (by omega)
    exact (p.thenP (f.thenP q.sym)).pad (by omega)
  · have := l.cap
    apply (diameter _ ha hb ((sound _).1 (light_join l m e))).pad
    unfold P;rw [Nat.pow_succ];omega

theorem charged (h : Nat) : Charged h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro a b r
    have ha := st r;have hb := en r
    have e := r_size r;have lab := (sound _).1 r
    have cap := bound ha;have := pos a
    by_cases full : sz a = 2^h
    · have eq := unique_full ha hb full (e.symm.trans full)
      rw [←eq];exact stay ha
    by_cases small : h ≤ 3
    · exact (shortCaps ha hb lab small).pad (by unfold allowance;omega)
    obtain ⟨k,rfl⟩ : ∃ k, h=k+4 := ⟨h-4,by omega⟩
    by_cases l : Light (k+4) a
    · exact lightCharge ha hb e l ((light_iff r).mp l)
    have big := Nat.le_of_not_lt (fun g => l (isLight ha g))
    have high : label (k+4) a = F (sz a) → 2^(k+3) < sz a := by
      intro w
      exact Nat.lt_of_not_ge (fun s => l ((light_test ha).mpr ⟨s,w⟩))
    obtain ⟨u,p,f⟩ := enter ha
    obtain ⟨v,q,g⟩ := enter hb
    rw [same p] at big high
    obtain ⟨_,w,c⟩ := repCharge (ih (k+3) (by omega)) (ih (k+2) (by omega)) f g lab big high
    exact (p.thenP (w.thenP q.sym)).pad (by rw [same p];exact c)

theorem linear (r : R h a b) : W h (294*sz a) a b :=
  (charged _ r).pad (Nat.min_le_left _ _)

theorem vacancies (r : R h a b) : W h (232*(2^h-sz a)) a b :=
  (charged _ r).pad (Nat.min_le_right _ _)

def budget (n : Nat) := 294*n

theorem peak_walk (e : sz a=sz b) :
    let H := Algo.peak a b
    W H (budget (sz a)) a b ∧ ∀ k, R k a b → H≤k :=
  ⟨linear (Algo.peak_correct e).1,(Algo.peak_correct e).2⟩

theorem bounded_iff : Algo.linked h a b = true ↔ W h (budget (sz a)) a b := by
  rw [Algo.linked_iff]
  exact ⟨linear,fun p => p.erase⟩

theorem both_bounds (r : R h a b) :
    W h (min (294*sz a) (232*(2^h-sz a))) a b := by
  rcases Nat.le_total (294*sz a) (232*(2^h-sz a)) with p|p
  · rw [Nat.min_eq_left p];exact linear r
  · rw [Nat.min_eq_right p];exact vacancies r

theorem eventually_sq (r : R h a b) (lo : 294 ≤ sz a) :
    W h ((sz a)^2) a b := by
  apply (linear r).pad
  rw [Nat.pow_two]
  exact Nat.mul_le_mul_right _ lo

end Paren.Tight

/-! ## 13. Certificates with a binary move budget -/

namespace Paren.Tight
variable {a b c : B} {h n i : Nat}

theorem clip (h i : Nat) (a b : B) :
    W h i a b ↔ W h (min i (budget (sz a))) a b := by
  constructor
  · intro p
    by_cases l : i≤budget (sz a)
    · rw [Nat.min_eq_left l];exact p
    · rw [Nat.min_eq_right (by omega)];exact linear p.erase
  · intro p;exact p.pad (Nat.min_le_left _ _)

namespace Replay

def fromL (a b : B) : List B :=
  match a with
  | .tip _ => []
  | .fork x y => [x ◇ y ◇ b]

def fromR (a b : B) : List B :=
  match b with
  | .tip _ => []
  | .fork x y => [(a ◇ x) ◇ y]

/-- The order of candidates is part of the certificate format. -/
def options : B → List B
  | .tip _ => []
  | .fork a b => fromL a b ++ fromR a b ++
       (options a).map (fun x => x ◇ b) ++ (options b).map (fun y => a ◇ y)

theorem arity (a : B) : (options a).length = sz a - 2 := by
  induction a with
  | tip u => cases u;rfl
  | fork l r il ir =>
    simp only [options,List.length_append,List.length_map,il,ir,sz_node]
    have f : ∀ u v, (fromL u v).length + (sz u-2) +1 = sz u := by
      intro u v
      cases u with
      | tip x => cases x;rfl
      | fork a b =>
        have := pos a;have := pos b
        simp [fromL];omega
    have g : ∀ u v, (fromR u v).length + (sz v-2)+1 = sz v := by
      intro u v
      cases v with
      | tip x => cases x;rfl
      | fork a b =>
        have := pos a;have := pos b
        simp [fromR];omega
    have := f l r;have := g l r;omega

theorem option_ok : b ∈ options a ↔ Step a b := by
  constructor
  · induction a generalizing b with
    | tip x => simp [options]
    | fork l r il ir =>
      simp only [options,List.mem_append,List.mem_map]
      rintro (((m|m)|⟨v,s,rfl⟩)|⟨v,s,rfl⟩)
      · cases l <;> simp [fromL] at m
        rw [m];exact .right ..
      · cases r <;> simp [fromR] at m
        rw [m];exact .left ..
      · exact .underL _ (il s)
      · exact .underR _ (ir s)
  · intro e
    induction e with
    | right => simp [options,fromL]
    | left => simp [options,fromR]
    | underL t q ih => rw [options];exact List.mem_append.mpr (.inl
        (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))))
    | underR s q ih => rw [options];exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

def check (h : Nat) (b : B) : B → List Nat → Bool
  | a, [] => decide (ht a ≤ h ∧ a=b)
  | a, j::rest => decide (ht a ≤ h) &&
    match (options a)[j]? with
    | none => false
    | some c => check h b c rest

theorem accept {xs : List Nat} (p : check h b a xs=true) :
    W h xs.length a b ∧ ∀ j ∈ xs, j < sz a - 2 := by
  induction xs generalizing a with
  | nil =>
    simp only [check,decide_eq_true_eq] at p
    obtain ⟨e,rfl⟩ := p
    exact ⟨stay e,by simp⟩
  | cons j rest ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at p
    obtain ⟨ha,r⟩ := p
    split at r
    · contradiction
    · rename_i c eq
      have step := option_ok.mp (List.mem_of_getElem? eq)
      have hj := (List.getElem?_eq_some_iff.mp eq).choose
      rw [arity] at hj
      obtain ⟨path,l⟩ := ih r
      refine ⟨.cons ha step path,?_⟩
      rw [List.forall_mem_cons]
      exact ⟨hj,by rw [step_sz step];exact l⟩

theorem encode (p : W h i a b) :
    ∃ xs : List Nat, xs.length ≤ i ∧ check h b a xs=true := by
  induction p with
  | refl d => exact ⟨[],Nat.zero_le _,by simp [check,ht,d]⟩
  | cons h e _ ih =>
    obtain ⟨l,size,ok⟩ := ih
    obtain ⟨j,eq⟩ := List.mem_iff_getElem?.mp (option_ok.mpr e)
    exact ⟨j::l,Nat.succ_le_succ size,by simp [check,eq,ok,ht,h]⟩

theorem certificate (h i : Nat) (a b : B) :
    W h i a b ↔ ∃ xs : List Nat, xs.length ≤ min i (budget (sz a)) ∧
        check h b a xs = true ∧ ∀ j ∈ xs, j < sz a - 2 := by
  rw [clip h i a b]
  constructor
  · intro p
    obtain ⟨xs,s,r⟩ := encode p
    exact ⟨xs,s,r,(accept r).2⟩
  · rintro ⟨xs,s,r,_⟩
    exact (accept r).1.pad s

theorem optimum_cert (e : sz a=sz b) :
    ∃ xs : List Nat, xs.length ≤ budget (sz a) ∧ check (Algo.peak a b) b a xs=true ∧
      (∀ j ∈ xs, j < sz a - 2) ∧
      ∀ k ys, check k b a ys=true → Algo.peak a b≤k := by
  obtain ⟨xs,s,p⟩ := encode (peak_walk e).1
  exact ⟨xs,s,p,(accept p).2,fun _ _ r => (peak_walk e).2 _ (accept r).1.erase⟩

end Replay
end Paren.Tight

/-! ## 14. The comb reduction -/

namespace Paren.Tight.Padding
variable {a b c : B} {h i n : Nat}

/-- Delete the rightmost leaf and suppress its parent. The singleton
is left unchanged to make this a total operation. -/
def prune : B → B
  | .tip _ => o
  | .fork a (.tip _) => a
  | .fork a (.fork b c) => a ◇ prune (b ◇ c)

theorem down (a : B) : ht (prune a) ≤ ht a := by
  induction a with
  | tip u => cases u;exact Nat.le_refl _
  | fork l r _ ih =>
    cases r with
    | tip u => rw [prune,ht_node];omega
    | fork u v => rw [prune,ht_node,ht_node];omega

theorem nontrivial (p : Step a b) : 1 < sz a := by
  have e : ∀ {u v : B}, 1 < sz (u ◇ v) := by
    intro u v;have := pos u;have := pos v;rw [sz_node];omega
  cases p <;> exact e

theorem commute (p : Step a b) :
    prune a = prune b ∨ Step (prune a) (prune b) := by
  induction p with
  | right l m r =>
    cases r with
    | tip x => exact .inl rfl
    | fork u v => exact .inr (.right ..)
  | left l m r =>
    cases r with
    | tip x => exact .inl rfl
    | fork u v => exact .inr (.left ..)
  | underL t e _ =>
    cases t with
    | tip u => exact .inr e
    | fork u v => exact .inr (.underL _ e)
  | @underR t t' s e ih =>
    obtain ⟨x,y,rfl⟩ := forked t (nontrivial e)
    obtain ⟨z,w,rfl⟩ := forked t' (nontrivial e.sym)
    change (s ◇ prune (x ◇ y) = s ◇ prune (z ◇ w) ∨ Step (s ◇ prune (x ◇ y)) (s ◇ prune (z ◇ w)))
    exact ih.imp (congrArg (fun u => s ◇ u)) (Step.underR s)

theorem project (p : W h i a b) : W h i (prune a) (prune b) := by
  induction p with
  | refl ha => exact stay (Nat.le_trans (down _) ha)
  | cons ha e _ ih =>
    rcases commute e with m|m
    · rw [m];exact ih.pad (Nat.le_succ _)
    · exact .cons (Nat.le_trans (down _) ha) m ih

def comb : Nat → B
  | 0 => o
  | j+1 => o ◇ comb j
def attach (n : Nat) (a : B) := a ◇ comb n

theorem comb_info (n : Nat) : ht (comb n) = n ∧ sz (comb n) = n+1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp [comb,ih.1,ih.2,Nat.add_comm]

theorem info (u : sz a ≤ n) :
    ht (attach n a) = n+1 ∧ sz (attach n a)=sz a+n+1 := by
  have := htsz a
  rw [attach,ht_node,sz_node,(comb_info n).1,(comb_info n).2]
  omega

theorem cutComb (n : Nat) : prune (comb (n+1)) = comb n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change o ◇ prune (comb (k+1)) = o ◇ comb k
    rw [ih]

theorem remove (n : Nat) (p : W h i (attach n a) (attach n b)) : W h i a b := by
  induction n with
  | zero => exact project p
  | succ k ih =>
    have f := project p
    change W h i (a ◇ prune (comb (k+1))) (b ◇ prune (comb (k+1))) at f
    rw [cutComb] at f
    exact ih f

theorem recap (p : W h i a b) (small : sz a ≤ n+1) : W n i a b := by
  induction p with
  | @refl t j ha => exact stay (by have := htsz t;omega)
  | @cons s t u j ha e g ih =>
    exact .cons (by change ht _ ≤ _;have := htsz s;omega) e (ih (by rw [←step_sz e];exact small))

/-- No change in the permitted number of moves. The new cap is exactly
the common endpoint height. -/
theorem reduction (e : sz a=sz b) (k : Nat) :
    let n := sz a
    ht (attach n a) = n+1 ∧ ht (attach n b) = n+1 ∧
    ((∃ h, W h k a b) ↔ W (n+1) k (attach n a) (attach n b)) := by
  refine ⟨(info (a:=a) (Nat.le_refl _)).1,(info (a:=b) (Nat.le_of_eq e.symm)).1,?_⟩
  constructor
  · rintro ⟨h,p⟩
    exact leftW (recap (n:=sz a) p (by omega)) (Nat.le_of_eq (comb_info _).1)
  · intro p;exact ⟨_,remove _ p⟩
end Paren.Tight.Padding

/-! ## 15. A five-leaf detour -/

namespace Paren.Tight.Replay
variable {a b : B} {h i : Nat}

/-- Exponential search used only for proving the small lower bound. -/
def test (h : Nat) (b : B) : Nat → B → Bool
  | 0,a => decide (ht a ≤ h ∧ a=b)
  | k+1,a => decide (ht a ≤ h) &&
    (decide (a=b) || (options a).any (test h b k))

theorem test_iff : test h b i a = true ↔ W h i a b := by
  constructor
  · induction i generalizing a with
    | zero =>
      simp only [test,decide_eq_true_eq]
      rintro ⟨p,rfl⟩;exact stay p
    | succ i ih =>
      simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
      rintro ⟨u,e|⟨c,m,p⟩⟩
      · rw [←e];exact stay u
      · exact .cons u (option_ok.mp m) (ih p)
  · intro r
    induction r with
    | @refl t i p => cases i <;> simp [test,ht,p]
    | cons p e _ ih =>
      rw [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      exact ⟨p,.inr (List.any_eq_true.mpr ⟨_,option_ok.mpr e,ih⟩)⟩

def first : B := o ◇ ((o ◇ o) ◇ (o ◇ o))
def last : B := (o ◇ o) ◇ (o ◇ (o ◇ o))

theorem detour :
    ht first=3 ∧ ht last=3 ∧
    W 3 3 first last ∧ ¬ W 3 2 first last ∧
    W 4 2 first last ∧ (∀ h, ¬ W h 1 first last) ∧
    check 3 last first [0,2,0]=true ∧ check 3 last first [1,0]=false ∧
    check 4 last first [1,0]=true := by
  have p := (accept (h:=3) (b:=last) (a:=first) (xs:=[0,2,0]) (by decide)).1
  have q := (accept (h:=4) (b:=last) (a:=first) (xs:=[1,0]) (by decide)).1
  refine ⟨rfl,rfl,p,?_,q,?_,by decide,by decide,by decide⟩
  · rw [←test_iff];decide
  · intro h z
    have w := Padding.recap (n:=4) z (by decide)
    exact (by decide : ¬ (test 4 last 1 first=true)) (test_iff.mpr w)

#eval ("detour", check 3 last first [0,2,0], check 3 last first [1,0], check 4 last first [1,0])
end Paren.Tight.Replay

/-! # Part III. Matching witnesses and least uniform budgets. -/

/-! ## 16. Exact distances and the universal lower bound -/

/-! ## Lower bounds at minimum peak height, from combs to shallow trees -/
namespace Paren.Tight.Sharp
open Padding
variable {a b : B} {h i k : Nat}

def tipWeight : B → Nat
  | .tip _ => 1
  | .fork _ _ => 0

/-- Number of leaves which are left children. -/
def leftTips : B → Nat
  | .tip _ => 0
  | .fork s t => leftTips s + leftTips t + tipWeight s

theorem tipWeight_step (e : Step a b) : tipWeight a = tipWeight b := by
  cases e <;> rfl

theorem nodeWeight (s t : B) : tipWeight (s ◇ t) = 0 := rfl

theorem leftTips_step (e : Step a b) : leftTips b ≤ leftTips a + 1 := by
  induction e with
  | right s t u =>
    have : tipWeight t ≤ 1 := by cases t <;> simp [tipWeight]
    simp only [leftTips,nodeWeight]
    omega
  | left => simp only [leftTips,nodeWeight]; omega
  | underL _ g ih => simp only [leftTips,tipWeight_step g]; omega
  | underR _ _ ih => simp only [leftTips]; omega

theorem leftTips_walk (p : W h i a b) : leftTips b ≤ leftTips a + i := by
  induction p with
  | refl => omega
  | cons _ e _ ih => have := leftTips_step e; omega

theorem right_count (k : Nat) : leftTips (comb k) = k := by
  induction k with
  | zero => rfl
  | succ j ih => simp [comb, leftTips, ih, o, tipWeight]

theorem left_count (k : Nat) : leftTips (rev (comb (k+1))) = 1 := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [comb,rev,leftTips,ih]
    rfl

theorem sweep (k j : Nat) :
    W (k+j+1) k (rev (comb k) ◇ comb j) (o ◇ comb (j+k)) := by
  induction k generalizing j with
  | zero =>
    change W (0+j+1) 0 (o ◇ comb j) (o ◇ comb j)
    exact stay (by simp [(comb_info j).1])
  | succ k ih =>
    have p := ih (j+1)
    rw [show j+1+k = j+(k+1) by omega,show k+(j+1)+1=k+1+j+1 by omega] at p
    rw [comb,rev]
    change W (k+1+j+1) (k+1) ((rev (comb k) ◇ o) ◇ comb j) _
    refine .cons ?_ (.right ..) p
    change ht _ ≤ _
    rw [ht_node,ht_node,ht_o,show ht (rev (comb k)) = k from
      (rev_cost _).trans (comb_info k).1,(comb_info j).1]
    omega

theorem comb_exact (k : Nat) :
    let a := rev (comb (k+1))
    let b := comb (k+1)
    sz a = k+2 ∧ sz b = k+2 ∧ ht a = k+1 ∧ ht b = k+1 ∧
    Minimum (k+1) a b ∧ ∀ h i, W h i a b ↔ k+1 ≤ h ∧ k ≤ i := by
  have p : W (k+1) k (rev (comb (k+1))) (comb (k+1)) := by
    simpa only [Nat.zero_add, Nat.add_zero, comb, rev, o] using sweep k 0
  have f : ht (rev (comb (k+1))) = k+1 :=
    (rev_cost _).trans (comb_info (k+1)).1
  have req : ∀ h, R h (rev (comb (k+1))) (comb (k+1)) → k+1 ≤ h := by
    intro h w
    rw [←f]
    exact st w
  refine ⟨(sz_rev _).trans (comb_info _).2,(comb_info _).2,f,(comb_info _).1,
    ⟨p.erase,req⟩,?_⟩
  intro h i
  constructor
  · intro q
    have z := leftTips_walk q
    rw [right_count,left_count] at z
    exact ⟨req h q.erase,by omega⟩
  · rintro ⟨h',i'⟩
    exact (p.up h').pad i'

/-- Duplicate a three-leaf gadget under a perfect skeleton. -/
def copies (t : B) : Nat → B
  | 0 => t
  | j+1 => copies t j ◇ copies t j

def src := copies ((o ◇ o) ◇ o)
def dst := copies (o ◇ o ◇ o)

theorem shallow_shape (k : Nat) :
    sz (src k) = 3*2^k ∧ sz (dst k) = 3*2^k ∧
    ht (src k) = k+2 ∧ ht (dst k) = k+2 ∧
    tipWeight (src k) = 0 ∧ tipWeight (dst k) = 0 ∧
    leftTips (dst k) = leftTips (src k) + 2^k := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [show src (j+1) = src j ◇ src j from rfl,
        show dst (j+1) = dst j ◇ dst j from rfl]
    simp only [sz_node,ht_node,nodeWeight,leftTips,Nat.pow_succ]
    obtain ⟨a,b,c,d,e,f,g⟩ := ih
    exact ⟨by omega,by omega,by omega,by omega,trivial,trivial,by omega⟩

theorem shallow_path (k : Nat) : W (k+2) (2^k) (src k) (dst k) := by
  induction k with
  | zero => exact turnW (h:=0) (a:=o) (b:=o) (c:=o) (by decide) (by decide) (by decide)
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    exact both ih ih

theorem shallow_height (e : sz a = 3*2^k) : k+2 ≤ ht a := by
  apply Nat.le_of_not_lt
  intro w
  have f := bound (a:=a) (h:=k+1) (by omega)
  have z := Nat.two_pow_pos k
  rw [Nat.pow_succ] at f
  omega

/-- Exact distance even if the cap is relaxed. The endpoints attain
the minimum possible height among all trees with this many leaves. -/
theorem shallow_exact (k : Nat) :
    sz (src k) = 3*2^k ∧ sz (dst k) = 3*2^k ∧
    ht (src k) = k+2 ∧ ht (dst k) = k+2 ∧
    (∀ t : B, sz t = 3*2^k → k+2 ≤ ht t) ∧
    Minimum (k+2) (src k) (dst k) ∧
    ∀ h i, W h i (src k) (dst k) ↔ k+2 ≤ h ∧ 2^k ≤ i := by
  obtain ⟨u,v,x,y,_,_,z⟩ := shallow_shape k
  have req : ∀ h, R h (src k) (dst k) → k+2 ≤ h := by
    intro h w
    rw [←x]
    exact st w
  refine ⟨u,v,x,y,fun _ e => shallow_height e,⟨(shallow_path k).erase,req⟩,?_⟩
  intro h i
  constructor
  · intro q
    have b := leftTips_walk q
    exact ⟨req h q.erase,by omega⟩
  · rintro ⟨h',i'⟩
    exact ((shallow_path k).up h').pad i'


/-! ### Every admissible height and leaf count -/

variable {n d : Nat}

/-- A simultaneous optimum. The distance is certified by the difference in
left leaves, and a shortest path stays at the common endpoint height. -/
def Realize (h n d : Nat) : Prop :=
  ∃ a b : B, sz a = n ∧ sz b = n ∧ ht a = ht b ∧ ht a ≤ h ∧
    tipWeight a = tipWeight b ∧ leftTips b = leftTips a + d ∧ W (ht a) d a b

theorem realize_zero (lo : 0 < n) (hi : n ≤ 2^h) : Realize h n 0 := by
  obtain ⟨t,u,v⟩ := make lo hi
  exact ⟨t,t,u,u,rfl,v,rfl,rfl,stay (Nat.le_refl _)⟩

theorem realize_up (p : Realize h n d) : Realize (h+1) n d := by
  obtain ⟨a,b,x,y,z,w,l,m,q⟩ := p
  exact ⟨a,b,x,y,z,Nat.le_succ_of_le w,l,m,q⟩

theorem realize_pair {m j : Nat} (p : Realize h n d) (q : Realize h m j) :
    Realize (h+1) (n+m) (d+j) := by
  obtain ⟨a,b,xa,xb,hb,ha,l,r,v⟩ := p
  obtain ⟨s,t,xs,xt,ht',hs,_,r',v'⟩ := q
  refine ⟨a ◇ s,b ◇ t,by rw [sz_node,xa,xs],by rw [sz_node,xb,xt],
    by rw [ht_node,ht_node,hb,ht'],by rw [ht_node];omega,rfl,?_,?_⟩
  · rw [leftTips,leftTips,r,r',l]
    omega
  · rw [ht_node]
    exact both (v.up (Nat.le_max_left _ _)) (v'.up (Nat.le_max_right _ _))

/-- A slot holds three leaves for one move, or one to four leaves for
zero moves. Divide both the slot count and required mass at each fork. -/
theorem realize_slots (k : Nat) (lo : 0 < n) (small : 3*d ≤ n)
    (large : n+d ≤ 4*2^k) : Realize (k+2) n d := by
  induction k generalizing n d with
  | zero =>
    rw [Nat.pow_zero] at large
    by_cases z : d = 0
    · subst d
      exact realize_zero lo (by change n ≤ 4; omega)
    have u : d=1 := by omega
    have v : n=3 := by omega
    subst n d
    exact ⟨src 0,dst 0,rfl,rfl,rfl,by decide,rfl,rfl,shallow_path 0⟩
  | succ k ih =>
    rw [Nat.pow_succ] at large
    have pos := Nat.two_pow_pos k
    let l := min d (2^k)
    let r := d - l
    have lr : l+r = d := by unfold r l; omega
    have ll : l ≤ 2^k := Nat.min_le_right _ _
    have rr : r ≤ 2^k := by unfold r l; omega
    let x := min (n-3*r) (4*2^k-l)
    let y := n-x
    have xy : x+y = n := by unfold y x; omega
    have xl : 3*l ≤ x := by unfold x; omega
    have xu : x+l ≤ 4*2^k := by unfold x; omega
    have yl : 3*r ≤ y := by unfold y x; omega
    have yu : y+r ≤ 4*2^k := by unfold y x; omega
    have xp : 0 < x := by
      by_cases z : l = 0
      · have : d = 0 := by unfold l at z; omega
        unfold x
        omega
      · omega
    have a := ih xp xl xu
    by_cases z : y=0
    · have ux : x=n := by omega
      have ul : l=d := by omega
      have pa := realize_up a
      rw [ux,ul] at pa
      exact pa
    have b := ih (by omega : 0 < y) yl yu
    have p := realize_pair a b
    rw [xy,lr] at p
    exact p

theorem realize (lo : 0 < n) (small : 3*d ≤ n) (large : n+d ≤ 2^h) :
    Realize h n d := by
  cases h with
  | zero =>
    rw [Nat.pow_zero] at large
    have : d=0 := by omega
    subst d
    exact realize_zero lo (by rw [Nat.pow_zero];omega)
  | succ j =>
    cases j with
    | zero =>
      rw [Nat.pow_one] at large
      have : d=0 := by omega
      subst d
      exact realize_zero lo (by rw [Nat.pow_one];omega)
    | succ k =>
      rw [Nat.pow_succ,Nat.pow_succ] at large
      exact realize_slots k lo small (by omega)

theorem all_caps_lower (lo : 0 < n) (hi : n ≤ 2^h) :
    let d := min (n/3) (2^h-n)
    3*d ≥ min (n-2) (2^h-n) ∧
    ∃ a b : B, sz a=n ∧ sz b=n ∧ ht a=ht b ∧ ht a ≤ h ∧
      Minimum (ht a) a b ∧ (∀ g i, W g i a b ↔ ht a ≤ g ∧ d ≤ i) := by
  let m := min (n/3) (2^h-n)
  obtain ⟨a,b,u,v,x,y,_,z,p⟩ :=
    realize (h:=h) (d:=m) lo (by unfold m;omega) (by unfold m;omega)
  refine ⟨by omega,a,b,u,v,x,y,⟨p.erase,fun _ q => st q⟩,?_⟩
  intro g i
  constructor
  · intro q
    have b := leftTips_walk q
    exact ⟨start q,by change m ≤ i;omega⟩
  · rintro ⟨g',i'⟩
    exact (p.up g').pad i'

end Paren.Tight.Sharp

/-! ## 17. The sharp two-parameter order -/

namespace Paren.Tight

/-- All finite distances at this cap are bounded by k. -/
def Covers (h n k : Nat) : Prop :=
  ∀ a b : B, sz a = n → R h a b → W h k a b

/-- Least such k, i.e. maximum of the diameters of all components. -/
def Worst (h n k : Nat) : Prop :=
  Covers h n k ∧ ∀ j, Covers h n j → k ≤ j

theorem least_budget {A : Nat → Prop} (k : Nat) (p : A k) :
    ∃ j, A j ∧ ∀ i, A i → j ≤ i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases u : ∃ i, i < k ∧ A i
    · obtain ⟨i,b,v⟩ := u
      exact ih i b v
    exact ⟨k,p,fun i f => Nat.le_of_not_lt (fun q => u ⟨i,q,f⟩)⟩

theorem minpeak_bounds {a b : B} {h : Nat} (r : R h a b) :
    W (Algo.peak a b) (min (294*sz a) (232*(2^h-sz a))) a b := by
  have w := Algo.peak_correct (r_size r)
  have t := Nat.pow_le_pow_right (n:=2) (by decide) (w.2 h r)
  apply (both_bounds w.1).pad
  omega

/-- The two-parameter estimate, including zero diameter cases.
Subtraction of naturals is truncated. -/
theorem sharp_order {h n : Nat} (lo : 0 < n) (hi : n ≤ 2^h) :
    ∃ D, Worst h n D ∧
      min (n/3) (2^h-n) ≤ D ∧ D ≤ min (294*n) (232*(2^h-n)) ∧
      min (n-2) (2^h-n) ≤ 3*D ∧ D ≤ 882*min (n-2) (2^h-n) := by
  have cover : Covers h n (min (294*n) (232*(2^h-n))) := by
    intro a b e r
    rw [←e]
    exact both_bounds r
  obtain ⟨D,allD,least⟩ := least_budget _ cover
  have dd := least _ cover
  obtain ⟨f,a,b,s,_,_,c,_,exactly⟩ := Sharp.all_caps_lower lo hi
  have t := ((exactly h D).mp (allD a b s ((exactly h _).mpr ⟨c,Nat.le_refl _⟩).erase)).2
  refine ⟨D,⟨allD,least⟩,t,dd,by omega,?_⟩
  by_cases small : n ≤ 2
  · have v : Covers h n 0 := by
      intro x y ex r
      exact mini (st r) (en r) (by omega) (r_size r)
    have := least _ v
    omega
  omega

/-- For unrestricted shapes the comb lower bound holds at every size. -/
theorem all_sizes (k : Nat) :
    ∃ a b : B, sz a=k+2 ∧ sz b=k+2 ∧ ht a=ht b ∧ Minimum (ht a) a b ∧
      ∀ h i, W h i a b ↔ ht a ≤ h ∧ k ≤ i := by
  obtain ⟨x,y,ha,hb,m,p⟩ := Sharp.comb_exact k
  exact ⟨_,_,x,y,ha.trans hb.symm,by rw [ha]; exact m,by rw [ha]; exact p⟩
end Paren.Tight

namespace Paren
/-! ## Public theorem audit -/
#print axioms Length.bounded
#print axioms oneExtra
#print axioms per_leaf
#print axioms four_sharp
#print axioms classify
#print axioms minimum_iff
#print axioms Algo.scan_correct
#print axioms Algo.linked_iff
#print axioms Algo.peak_correct
#print axioms through_two
#print axioms height_three
#print axioms connectivity
#print axioms heavy_first
#print axioms census_iff
#print axioms size_unique
#print axioms count_light
#print axioms boundary_count
#print axioms six_count
#print axioms Poly.correct
#print axioms Poly.coefficient
#print axioms Poly.heavy_coefficient
#print axioms Poly.seeds
#print axioms Poly.decompose
#print axioms Poly.recurrence
#print axioms Polygon.restore
#print axioms Polygon.retrieve
#print axioms Polygon.to_flip
#print axioms Polygon.to_step
#print axioms Polygon.flip_iff
#print axioms Polygon.decide_flip
#print axioms Polygon.peak_flip
#print axioms Polygon.polygon_threshold
#print axioms Examples.sharp_six
#print axioms Examples.same_root_ten
#print axioms Tight.expose
#print axioms Tight.spines
#print axioms Tight.popFirst
#print axioms Tight.szExpand
#print axioms Tight.htExpand
#print axioms Tight.stepExpand
#print axioms Tight.liftExpand
#print axioms Tight.closePair
#print axioms Tight.halve
#print axioms Tight.shortenLayer
#print axioms Tight.linearBridge
#print axioms Tight.adapt
#print axioms Tight.mergePair
#print axioms Tight.preparePair
#print axioms Tight.saturate
#print axioms Tight.shrinkGrid
#print axioms Tight.fillGrid
#print axioms Tight.joinFilled
#print axioms Tight.lowerCore
#print axioms Tight.trimReady
#print axioms Tight.enter
#print axioms Tight.repCharge
#print axioms Tight.charged
#print axioms Tight.grid
#print axioms Tight.outW
#print axioms Tight.lower
#print axioms Tight.diameter
#print axioms Tight.trim
#print axioms Tight.linear
#print axioms Tight.frozen
#print axioms Tight.vacancies
#print axioms Tight.both_bounds
#print axioms Tight.peak_walk
#print axioms Tight.bounded_iff
#print axioms Tight.eventually_sq
#print axioms Tight.clip
#print axioms Tight.Replay.arity
#print axioms Tight.Replay.option_ok
#print axioms Tight.Replay.accept
#print axioms Tight.Replay.encode
#print axioms Tight.Replay.certificate
#print axioms Tight.Replay.optimum_cert
#print axioms Tight.Padding.commute
#print axioms Tight.Padding.reduction
#print axioms Tight.Replay.test_iff
#print axioms Tight.Replay.detour
#print axioms Tight.Sharp.leftTips_step
#print axioms Tight.Sharp.leftTips_walk
#print axioms Tight.Sharp.comb_exact
#print axioms Tight.Sharp.shallow_exact
#print axioms Tight.Sharp.realize
#print axioms Tight.Sharp.all_caps_lower
#print axioms Tight.minpeak_bounds
#print axioms Tight.sharp_order
#print axioms Tight.all_sizes
end Paren
