module

public import SFLean.W.RESID403S.Native
public import SFLean.W.RESID309.All

@[expose] public section

namespace SFLean.Full.W.RESID403S

theorem NativeFiniteCoordinateStatement_holds :
    SFLean.Full.Contrib.RESID309.NativeFiniteCoordinateStatement :=
  RESID309.NativeFiniteCoordinateStatement_of_smoothCells NativeCellEstimateStatement_holds

theorem NativeWeakHeatSummabilityStatement_holds :
    SFLean.Full.Contrib.CMM07.NativeWeakHeatSummabilityStatement :=
  RESID309.NativeWeakHeatSummabilityStatement_of_smoothCells NativeCellEstimateStatement_holds

end SFLean.Full.W.RESID403S
