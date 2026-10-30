module

public import SFLean.W.ARM16.NormalizationGradient
public import SFLean.W.ARM16.RawGradient

@[expose] public section

namespace SFLean.Full.W.ARM16

theorem NormalizationGradientStatement_holds :
    SFLean.Full.Contrib.ARM.NormalizationGradientStatement :=
  NormalizationGradientStatement_of_rawGradient RawGradientEstimateStatement_holds

end SFLean.Full.W.ARM16
