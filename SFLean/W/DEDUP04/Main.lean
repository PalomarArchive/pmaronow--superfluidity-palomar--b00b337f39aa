module

public import SFLean.W.DEDUP04.Gradient
public import SFLean.W.DEDUP04.RawEstimate

@[expose] public section

namespace SFLean.Full.W.DEDUP04

theorem NormalizationGradientStatement_holds :
    SFLean.Full.Contrib.DEDUP.NormalizationGradientStatement :=
  NormalizationGradientStatement_of_rawEnergy RawCutoffEnergyStatement_holds

end SFLean.Full.W.DEDUP04
