module

public import SFLean.W.RESID409.Geometry
public import SFLean.W.RESID409.Field

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RESID409
open SFLean.Full.Contrib SFLean.Full.Contrib.RESID319 SFLean.Full.Contrib.RESID409

theorem LabelledFieldRealizationStatement_of_residuals
    (hlocal : LabelledLocalChartStatement) (hdir : LabelledDirichletStatement) :
    RESID4.LabelledFieldRealizationStatement := by
  intro q hp J hJ hJN hn W hW
  obtain ⟨D, hD⟩ := hdir q hp J hJ hJN hn
  obtain ⟨L, hreg, hfield⟩ := field_spectrum q J W hW D hD
  exact ⟨D, L, labelled_geometric_realization hlocal q J, hD, hreg, hfield⟩

end SFLean.Full.W.RESID409
