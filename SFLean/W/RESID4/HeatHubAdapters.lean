module

public import SFLean.W.RESID4.Rows
public import SFLean.W.RESID4.Permutation

@[expose] public section

namespace SFLean.Full.W.RESID4
open SFLean.Full.Contrib.RESID4

theorem LabelledColumnBalanceStatement_of_ContainerHeatTraceStatement
    (h : ContainerHeatTraceStatement) :
    SFLean.Full.Contrib.RESID326.LabelledColumnBalanceStatement :=
  RESID326_LabelledColumnBalanceStatement_of_heatHubs h
    (LabelledSpectralPermutationStatement_of_ContainerHeatTraceStatement h)

theorem LabelledHalfRowsStatement_of_ContainerHeatTraceStatement
    (h : ContainerHeatTraceStatement) :
    SFLean.Full.Contrib.RESID222.LabelledHalfRowsStatement :=
  LabelledHalfRowsStatement_of_heatHubs h
    (LabelledSpectralPermutationStatement_of_ContainerHeatTraceStatement h)

theorem PermutationHalfSquareStatement_of_ContainerHeatTraceStatement
    (h : ContainerHeatTraceStatement) :
    SFLean.Full.Contrib.RESID221.PermutationHalfSquareStatement :=
  PermutationHalfSquareStatement_of_heatHubs h
    (LabelledSpectralPermutationStatement_of_ContainerHeatTraceStatement h)

theorem SpectralPermutationStatement_of_ContainerHeatTraceStatement
    (h : ContainerHeatTraceStatement) : SpectralPermutationStatement :=
  LabelledSpectralPermutationStatement_of_ContainerHeatTraceStatement h

end SFLean.Full.W.RESID4
