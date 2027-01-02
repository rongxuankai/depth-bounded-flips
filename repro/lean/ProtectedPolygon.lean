import Fixed
import RealizeCells

/-!
Entry point with two interval triangulations and any set of shared edges.
The dissection itself is derived, and is not required as an input.
-/
namespace Paren.Polygon
open Protected Protected.CellBound
variable {u v : Cut} {C : Nat → Nat → Prop} {n : Nat}

theorem induce_cells (a : Legal 0 n u) (p : Keeps n C u) :
    ∃ c d q, Hierarchy (Marked n C) c d q := by
  have ma := marked_of_keeps a p
  obtain ⟨c,d,q,z⟩ := Realize.realize_marked C (tree u) ma.2
  rw [ma.1] at z
  exact ⟨c,d,q,z⟩

theorem protected_path (a : Legal 0 n u) (b : Legal 0 n v)
    (p : Keeps n C u) (q : Keeps n C v) :
    FixedWalk n (max (depth u) (depth v)+1) C
      (6*(2*(n-1)-max (depth u) (depth v))) u v ∧
    FixedWalk n (max (depth u) (depth v)+1) C (12*(n-2)) u v := by
  have ma := marked_of_keeps a p
  have mb := marked_of_keeps b q
  have valid : ∀ i j, C i j → i < j ∧ j ≤ n := fun i j l => (edge_range a (p i j l)).2
  obtain ⟨_,_,_,M⟩ := induce_cells a p
  have x := encode_fixed valid (protected_linear M ma mb)
  have y := encode_fixed valid (protected_uniform M ma mb)
  rw [restore a,restore b,depth_ok,depth_ok,ma.1] at x y
  exact ⟨x,y⟩

theorem all_shared (a : Legal 0 n u) (b : Legal 0 n v) :
    FixedWalk n (max (depth u) (depth v)+1)
      (fun i j => hasEdge 0 n u i j ∧ hasEdge 0 n v i j) (12*(n-2)) u v :=
  (protected_path a b (C:=fun i j => hasEdge 0 n u i j ∧ hasEdge 0 n v i j)
    (fun _ _ h => h.1) (fun _ _ h => h.2)).2

end Paren.Polygon
namespace Paren
#print axioms Polygon.induce_cells
#print axioms Polygon.protected_path
#print axioms Polygon.all_shared
end Paren
