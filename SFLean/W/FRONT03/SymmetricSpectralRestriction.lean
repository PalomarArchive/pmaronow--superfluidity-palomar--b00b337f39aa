module

public import SFLean.W.DEDUP01.Basis
public import SFLean.Full.Contrib.CCAL68.Rows

@[expose] public section

noncomputable section

namespace SFLean.Full.W.FRONT03
open SFLean.Full.Thermal.Energy

theorem SymmetricSpectralRestrictionStatement_holds :
    SFLean.Full.Contrib.CCAL68.SymmetricSpectralRestrictionStatement := by
  intro p h hp _ j hj hn W hW
  obtain ⟨e, he⟩ := SFLean.Full.W.DEDUP01.WeakBasisStatement_holds p hp.1
  obtain ⟨hmono, _, hon, hcomplete, heigen⟩ := he j hj hn W hW
  exact ⟨e.value j W, e.vector j W, hmono, hon, hcomplete, heigen⟩

end SFLean.Full.W.FRONT03
