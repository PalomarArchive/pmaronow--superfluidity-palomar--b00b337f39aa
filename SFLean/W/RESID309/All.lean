module

public import SFLean.W.RESID309.Closure
public import SFLean.W.RESID309.Heat

@[expose] public section

namespace SFLean.Full.W.RESID309

theorem NativeWeakHeatSummabilityStatement_of_smoothCells
    (h : SFLean.Full.Contrib.RESID309.NativeSmoothCellEstimateStatement) :
    SFLean.Full.Contrib.CMM07.NativeWeakHeatSummabilityStatement :=
  NativeWeakHeatSummabilityStatement_of_finiteCoordinates
    (NativeFiniteCoordinateStatement_of_smoothCells h)

end SFLean.Full.W.RESID309
