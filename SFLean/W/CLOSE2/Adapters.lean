module

public import SFLean.Full.Contrib.CFD.Localization
public import SFLean.W.RESID2.Retention

@[expose] public section

namespace SFLean.Full.W.CLOSE2

 theorem CFD_ColorCellRetentionStatement_holds :
    SFLean.Full.Contrib.CFD.ColorCellRetentionStatement :=
  SFLean.Full.W.RESID2.ColorCellRetentionStatement_holds

 theorem CFD_ColorCloseRetentionStatement_holds :
    SFLean.Full.Contrib.CFD.ColorCloseRetentionStatement :=
  SFLean.Full.W.RESID2.ColorCloseRetentionStatement_holds

theorem OneParticleHeatStatementV2_of_acal
    (h : SFLean.Full.Contrib.ACAL.OneParticleHeatStatement) :
    SFLean.Full.Fix2.THM1.OneParticleHeatStatementV2 := h

end SFLean.Full.W.CLOSE2
