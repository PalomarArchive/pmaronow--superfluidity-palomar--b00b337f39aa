module

public import SFLean.Full.Contrib.RESID209.Correction
public import SFLean.W.RESID05.Mass

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID209

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem HalfKernelSectionsStatementV3_holds :
    SFLean.Full.Contrib.RESID209.HalfKernelSectionsStatementV3 := by
  intro g j r γ hγ _ hsum
  exact ⟨RESID05.rootColumn γ, RESID05.rootColumn_memLp hγ hsum,
    RESID05.rootColumn_ae_mem_formDomain hγ hsum,
    RESID05.rootColumn_scalar_ae hγ hsum,
    RESID05.rootColumn_weighted_mass hγ hsum⟩

end SFLean.Full.W.RESID209
