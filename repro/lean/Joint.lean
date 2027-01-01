import Forced
/-! A nine-sided example distinguishing individual and joint constraints. -/
namespace Paren.Joint
open Tight Tight.Replay Tight.Stable Forced
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def keepAC (s : B) : Bool := has 0 2 s && has 5 7 s
def keepAB (s : B) : Bool := has 0 2 s && has 0 3 s
def keepBC (s : B) : Bool := has 0 3 s && has 5 7 s
def src : B := ((((o ◇ o) ◇ o) ◇ o) ◇ ((o ◇ (o ◇ o)) ◇ o))
def dst : B := ((((o ◇ o) ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ o))

theorem six : Route 4 keepAC 6 src dst := by
  refine .cons (v:=(((o ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ (o ◇ o)) ◇ o))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=(((o ◇ o) ◇ (o ◇ o)) ◇ (o ◇ ((o ◇ o) ◇ o)))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=((((o ◇ o) ◇ (o ◇ o)) ◇ o) ◇ ((o ◇ o) ◇ o))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=(((o ◇ o) ◇ ((o ◇ o) ◇ o)) ◇ ((o ◇ o) ◇ o))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=(((o ◇ o) ◇ (o ◇ (o ◇ o))) ◇ ((o ◇ o) ◇ o))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=((((o ◇ o) ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ o))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  exact .refl (by decide) (by decide)

theorem eight : Route 4 keepAB 8 src dst := by
  refine .cons (v:=((((o ◇ o) ◇ o) ◇ o) ◇ (((o ◇ o) ◇ o) ◇ o))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=((((o ◇ o) ◇ o) ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o)))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=(((o ◇ o) ◇ o) ◇ (o ◇ ((o ◇ o) ◇ (o ◇ o))))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=(((o ◇ o) ◇ o) ◇ ((o ◇ (o ◇ o)) ◇ (o ◇ o)))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=(((o ◇ o) ◇ o) ◇ (((o ◇ o) ◇ o) ◇ (o ◇ o)))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=(((o ◇ o) ◇ o) ◇ ((o ◇ o) ◇ (o ◇ (o ◇ o))))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=((((o ◇ o) ◇ o) ◇ (o ◇ o)) ◇ (o ◇ (o ◇ o)))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  refine .cons (v:=((((o ◇ o) ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ o))) (by decide) (by decide) (option_ok.mp (by decide)) ?_
  exact .refl (by decide) (by decide)

def cage : List B := [src,
  ((((o ◇ o) ◇ o) ◇ o) ◇ (o ◇ ((o ◇ o) ◇ o))),
  (((o ◇ (o ◇ o)) ◇ o) ◇ ((o ◇ (o ◇ o)) ◇ o)),
  (((o ◇ (o ◇ o)) ◇ o) ◇ (o ◇ ((o ◇ o) ◇ o)))]

def closed (s : B) : Bool :=
  (options s).all (fun u => decide (4 < ht u) || !(keepBC u) || decide (u ∈ cage))

theorem closed_cage : cage.all closed = true := by decide +kernel

theorem stays {n : Nat} {a b : B} (p : Route 4 keepBC n a b) (x : a ∈ cage) : b ∈ cage := by
  induction p with
  | refl => exact x
  | cons _ _ e r ih =>
    have edge := List.all_eq_true.mp closed_cage _ x
    have test := List.all_eq_true.mp edge _ (option_ok.mpr e)
    obtain ⟨d,w⟩ := route_start r
    apply ih
    simpa [Nat.not_lt.mpr d,w] using test

theorem impossible (n : Nat) : ¬ Route 4 keepBC n src dst := by
  intro p
  have out : dst ∉ cage := by decide
  exact out (stays p (by decide))

end Paren.Joint
namespace Paren
#print axioms Joint.six
#print axioms Joint.eight
#print axioms Joint.closed_cage
#print axioms Joint.stays
#print axioms Joint.impossible
end Paren
