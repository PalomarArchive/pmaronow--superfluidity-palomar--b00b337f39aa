module

public import SFLean.Full.Contrib.CFD.Localization
public import SFLean.W.DEDUP15.ColorSpectral

@[expose] public section

namespace SFLean.Full.W.CFD29

/-- The native marginal construction already applies to both geometries. -/
theorem ColorSpectralStatement_holds :
    SFLean.Full.Contrib.CFD.ColorSpectralStatement := by
  intro _ _ p hp
  exact SFLean.Full.W.DEDUP15.ColorSpectralizationStatement_holds p hp

end SFLean.Full.W.CFD29
