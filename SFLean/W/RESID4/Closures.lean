module

public import SFLean.W.RESID4.Trace
public import SFLean.W.RESID330.PositiveHeat
public import SFLean.W.RESID4.HeatHubAdapters

@[expose] public section

namespace SFLean.Full.W.RESID4

theorem RESID324_LabelledRowL2Statement_holds :
    SFLean.Full.Contrib.RESID324.LabelledRowL2Statement :=
  RESID324_LabelledRowL2Statement_of_ContainerHeatTraceStatement ContainerHeatTraceStatement_holds

theorem RESID326_LabelledRowSquareStatement_holds :
    SFLean.Full.Contrib.RESID326.LabelledRowSquareStatement :=
  RESID326_LabelledRowSquareStatement_of_ContainerHeatTraceStatement ContainerHeatTraceStatement_holds

theorem RESID326_LabelledColumnBalanceStatement_holds :
    SFLean.Full.Contrib.RESID326.LabelledColumnBalanceStatement :=
  LabelledColumnBalanceStatement_of_ContainerHeatTraceStatement ContainerHeatTraceStatement_holds

theorem RESID327_LabelledKernelSquareStatement_holds :
    SFLean.Full.Contrib.RESID327.LabelledKernelSquareStatement :=
  RESID327_LabelledKernelSquareStatement_of_ContainerHeatTraceStatement ContainerHeatTraceStatement_holds

theorem RESID327_LabelledSpectralPermutationStatement_holds :
    SFLean.Full.Contrib.RESID327.LabelledSpectralPermutationStatement :=
  LabelledSpectralPermutationStatement_of_ContainerHeatTraceStatement ContainerHeatTraceStatement_holds

theorem RESID328_LabelledHalfRowMemLpStatement_holds :
    SFLean.Full.Contrib.RESID328.LabelledHalfRowMemLpStatement :=
  RESID328_LabelledHalfRowMemLpStatement_of_ContainerHeatTraceStatement ContainerHeatTraceStatement_holds

theorem SpectralPermutationStatement_holds :
    SFLean.Full.Contrib.RESID4.SpectralPermutationStatement :=
  RESID327_LabelledSpectralPermutationStatement_holds

theorem BoseRowRegularityStatement_holds :
    SFLean.Full.Contrib.RESID221.BoseRowRegularityStatement :=
  BoseRowRegularityStatement_of_ContainerHeatTraceStatement ContainerHeatTraceStatement_holds

theorem DistinguishedHalfRowActionStatement_holds :
    SFLean.Full.Contrib.RESID222.DistinguishedHalfRowActionStatement :=
  DistinguishedHalfRowActionStatement_of_ContainerHeatTraceStatement ContainerHeatTraceStatement_holds

theorem LabelledHalfRowsStatement_holds :
    SFLean.Full.Contrib.RESID222.LabelledHalfRowsStatement :=
  LabelledHalfRowsStatement_of_ContainerHeatTraceStatement ContainerHeatTraceStatement_holds

theorem PermutationHalfSquareStatement_holds :
    SFLean.Full.Contrib.RESID221.PermutationHalfSquareStatement :=
  PermutationHalfSquareStatement_of_ContainerHeatTraceStatement ContainerHeatTraceStatement_holds

theorem DistinguishedHalfConvolutionStatement_holds :
    SFLean.Full.Contrib.RESID222.DistinguishedHalfConvolutionStatement :=
  SFLean.Full.W.RESID222.DistinguishedHalfConvolutionStatement_of_labelled_rows
    LabelledHalfRowsStatement_holds

theorem PositiveHeatKernelStatement_of_SpectralKernelOrderStatement
    (h : SFLean.Full.Contrib.RESID4.SpectralKernelOrderStatement) :
    SFLean.Full.Contrib.RESID3.PositiveHeatKernelStatement :=
  SFLean.Full.W.RESID330.PositiveHeatKernelStatement_of_trace_and_order
    RESID330_LabelledHeatTraceSummabilityStatement_holds h

end SFLean.Full.W.RESID4
