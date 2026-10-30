module

public import SFLean.W.ACAL35.Shortage
public import SFLean.W.ACAL35.OutsideSupport
public import SFLean.W.ACAL35.RemovalCost
public import SFLean.W.ACAL35.CellVolume

@[expose] public section

namespace SFLean.Full.W.ACAL35

theorem ShortageLocalizationStatement_of_deps
    (h : SFLean.Full.Contrib.ACAL.RemovalProfilesStatement) :
    SFLean.Full.Contrib.ACAL.ShortageLocalizationStatement :=
  ShortageLocalizationStatement_of_residuals CellVolumeStatement_holds
    (RemovalCostStatement_of_deps h) OutsideSupportStatement_holds

end SFLean.Full.W.ACAL35
