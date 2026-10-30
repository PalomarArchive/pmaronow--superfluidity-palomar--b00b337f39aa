module

public import SFLean.Full.Contrib.RESID401.Residuals
public import SFLean.W.RESID401.Restriction

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.RESID401
open SFLean.Full.Contrib.RESID401

theorem SymmetricContainerTransportStatement_of_residuals
    (hfamily : NativeFamilyStatement) (hrow : NativeRowActionStatement) :
    SFLean.Full.Contrib.RESID4.SymmetricContainerTransportStatement := by
  intro hc q hp J hJ hJN hn W hW M hM hs
  obtain ⟨P, hP⟩ := hfamily hc q hp J hJ hJN hn W hW M hM hs
  exact ⟨P, hP, hrow hc q hp J hJ hJN hn W hW M hM hs P hP⟩

end SFLean.Full.W.RESID401
