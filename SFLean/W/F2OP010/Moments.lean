module

public import SFLean.Full.Fix2.OP.PathSplits
public import SFLean.W.FOX004.WindingSquare
public import SFLean.W.FOX005.ContainerArea
public import SFLean.W.FOX006.Measurability
public import SFLean.W.FOX007.RadiusTime

@[expose] public section

namespace SFLean.Full.W.F2OP010

theorem TorusWindingMomentStatementV2_holds :
    SFLean.Full.Fix2.OP.TorusWindingMomentStatementV2 := by
  apply SFLean.Full.Fix2.OP.torusWindingMomentFromV2
  · exact SFLean.Full.W.FOX006.TorusWindingMeasurableStatementV2_holds
  · exact SFLean.Full.W.FOX004.TorusWindingSquareStatementV2_holds

theorem ContainerRotationMomentStatementV2_holds :
    SFLean.Full.Fix2.OP.ContainerRotationMomentStatementV2 := by
  apply SFLean.Full.Fix2.OP.containerRotationMomentFromV2
  · exact SFLean.Full.W.FOX006.ContainerAreaMeasurableStatementV2_holds
  · exact SFLean.Full.W.FOX005.ContainerAreaSquareStatementV2_holds
  · exact SFLean.Full.W.FOX007.ContainerRadiusTimeBoundStatementV2_holds

end SFLean.Full.W.F2OP010
