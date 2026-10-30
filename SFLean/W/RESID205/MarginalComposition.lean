module

public import SFLean.Full.Contrib.ACAL21.Coordinates
public import SFLean.W.RESID205.KernelRestriction
public import SFLean.W.RESID205.NestedIntegrals

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID205
open Thermal.Energy

theorem MarginalCompositionStatement_holds :
    SFLean.Full.Contrib.ACAL21.MarginalCompositionStatement := by
  intro g i k j hi hk σ τ ρ hσ hτ _hρ hρm hτm
  have hint := ACAL20.retained_kernel_integrable hi hτ
  have hshared := marginal_shared_coordinates hi hk hσ hτ hτm
  have hnested := nested_kernel_integrals hi hk hσ
  filter_upwards [hρm, hint, hshared, hnested] with X hρX hiX hsX hnX
  filter_upwards [hρX, hiX, hsX, hnX] with Y hρY hiY hsY hnY
  refine ⟨hiY, hρY.2.trans (hnY.symm.trans ?_)⟩
  apply integral_congr_ae
  exact hsY.mono (fun W hW => hW.symm)

end SFLean.Full.W.RESID205
