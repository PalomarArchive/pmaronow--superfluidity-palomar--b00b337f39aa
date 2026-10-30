module

public import SFLean.Full.Contrib.CFD.Localization
public import SFLean.W.AFD28.Field
public import SFLean.W.RESID13.KernelPosition

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD32
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Exact bounded-field balance on the given two-color marginals. -/
theorem ColorFieldStatement_holds : SFLean.Full.Contrib.CFD.ColorFieldStatement := by
  intro p _hp J O m σ l hm hσ _hk hl hv W hW
  rw [← AFD28.sector_field_partition hm σ hσ hW]
  apply Finset.sum_congr rfl
  intro j _
  exact (AFD28.sector_field_balance_of_kernel_position
    RESID13.KernelPositionMarginalStatement_holds p σ l hm hσ hl hv j hW).symm

end SFLean.Full.W.CFD32
