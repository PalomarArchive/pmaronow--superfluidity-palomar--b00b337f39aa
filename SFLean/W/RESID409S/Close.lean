module

public import SFLean.W.RESID409S.Spectrum
public import SFLean.W.RESID409.Field

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RESID409S
open SFLean.Full.Contrib SFLean.Full.Contrib.RESID319

theorem LabelledDirichletStatement_holds : RESID409.LabelledDirichletStatement := by
  intro q hp J hJ _hJN hn
  exact labelled_dirichlet q hp J hJ hn

theorem LabelledFieldRealizationStatement_holds : RESID4.LabelledFieldRealizationStatement := by
  intro q hp J hJ _hJN hn W hW
  obtain ⟨D, hD⟩ := labelled_dirichlet q hp J hJ hn
  obtain ⟨L, hreg, hfield⟩ := RESID409.field_spectrum q J W hW D hD
  exact ⟨D, L, geometric_realization q J, hD, hreg, hfield⟩

end SFLean.Full.W.RESID409S
