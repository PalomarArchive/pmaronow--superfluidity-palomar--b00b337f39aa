module

public import SFLean.Proofs.Surgery.B7_L2

@[expose] public section

/-!
Lemmas 7.6(2),(3), 7.7 and Theorem 7.14, Step 1.
The normalized test identity is established before the real likelihood and L² estimate.
-/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- The complete B7 contract with its six specified dependencies. -/
theorem node_b7 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : NodeB7Statement G D F RM p := by
  intro hIdx hOut hM h1 hRev h4
  have h2 := B7.reverse_part2 G D F RM p hIdx hM hRev
  exact ⟨h2, B7.reverse_part3 G D F RM p hOut hM h1 h2,
    B7.easy G D F RM p hM h1 h2, B7.density_l2 G D F RM p hOut hM h1 h2 h4⟩

end SFLean.Surgery
