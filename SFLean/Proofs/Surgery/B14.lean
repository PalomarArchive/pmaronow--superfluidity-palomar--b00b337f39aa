module

public import SFLean.Proofs.Surgery.B14_Kernel
public import SFLean.Proofs.Surgery.B14_Bochner

@[expose] public section

/-!
# Definition 7.5 and Lemma 7.13: the kernel and signed-integral bridge

The coordinate-refresh reference kernels are weighted by the explicit check indicator,
selected rate and inverse conditional normalizer. The completion uses the actual
remaining mass on each ambient state. The signed identity retains all four finiteness
conclusions and absolute integrability under the named fiber law.
-/
noncomputable section
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

theorem node_b14 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : NodeB14Statement G D F RM p := by
  intro hRev hL2
  exact ⟨B14.kernel_realization G D F RM p, B14.signed_bochner G D F RM p hRev hL2⟩

end SFLean.Surgery
