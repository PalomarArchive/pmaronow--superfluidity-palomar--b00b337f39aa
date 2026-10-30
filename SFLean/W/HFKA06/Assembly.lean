module

public import SFLean.Full.Contrib.HFKA06.Residuals
public import SFLean.W.HFKA06.KernelIntegrability

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped Topology

namespace SFLean.Full.W.HFKA06

open Operators Contrib.BHYP Contrib.HFKA06

theorem PeriodicZeroStatement_of_residuals
    (hc : PeriodicCoreClosabilityStatement) (hk : PeriodicHeatKernelIdentityStatement) :
    Contrib.HFKA.PeriodicZeroStatement := by
  intro ι _ _ L κ hκ G hG
  refine ⟨formHeat ι L κ hκ G, ?_,
    formHeat_zero ι L κ hκ G, formHeat_add ι L κ hκ G,
    formHeat_clamped_continuous ι L κ hκ G,
    (fun t _ => formHeat_selfAdjoint ι L κ hκ G t), ?_, ?_, ?_⟩
  · intro t ht f g
    exact ⟨kernelPair_zero_integrable ι L κ hκ G hG ⟨t, ht⟩ f g,
      hk ι L κ hκ G hG t ht f g⟩
  · intro t _ g
    simpa only [zero_mul, Real.exp_zero, one_mul] using formHeat_contraction ι L κ hκ G t g
  · intro g
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using
      formHeat_energy_criterion ι L κ hκ G g
  · exact formHeat_energy_limit ι L κ hκ G
      (periodicCore_scalar_injective_of_univ ι L (hc ι L) G)

end SFLean.Full.W.HFKA06
