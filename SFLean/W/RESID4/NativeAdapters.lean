module

public import SFLean.Full.Contrib.RESID4.Native
public import SFLean.W.RESID309.Closure
public import SFLean.W.RESID311.Close
public import SFLean.W.RESID321.RowSquare
public import SFLean.W.RESID330.TorusTrace

@[expose] public section

namespace SFLean.Full.W.RESID4

open SFLean.Full.Contrib.RESID4

theorem RESID301_NativeFieldFormTransportStatement_of_SymmetricContainerTransportStatement
    (h : SymmetricContainerTransportStatement) : SFLean.Full.Contrib.RESID301.NativeFieldFormTransportStatement := h

theorem RESID303_ProjectedEnergyTransportStatement_of_ProjectedContainerTransportStatement
    (h : ProjectedContainerTransportStatement) : SFLean.Full.Contrib.RESID303.ProjectedEnergyTransportStatement := h

theorem RESID309_NativeSmoothCellEstimateStatement_of_NativeCellEstimateStatement
    (h : NativeCellEstimateStatement) : SFLean.Full.Contrib.RESID309.NativeSmoothCellEstimateStatement := h

theorem RESID311_PeriodicSmoothCoreTransportStatement_of_PeriodicCoreChartStatement
    (h : PeriodicCoreChartStatement) : SFLean.Full.Contrib.RESID311.PeriodicSmoothCoreTransportStatement := h

theorem RESID311_SingleLiftBridgeMassStatement_of_PeriodicLiftMassStatement
    (h : PeriodicLiftMassStatement) : SFLean.Full.Contrib.RESID311.SingleLiftBridgeMassStatement := h

theorem RESID313_WeightedSectorEnergyTransportStatement_of_ColoredFieldEnergyStatement
    (h : ColoredFieldEnergyStatement) : SFLean.Full.Contrib.RESID313.WeightedSectorEnergyTransportStatement := h

theorem RESID316_LabelledTensorEigenmodesStatement_of_FreeTensorModesStatement
    (h : FreeTensorModesStatement) : SFLean.Full.Contrib.RESID316.LabelledTensorEigenmodesStatement := h

theorem RESID318_ScalarSeriesDisagreementMeasurabilityStatement_of_SelectedSeriesRegularityStatement
    (h : SelectedSeriesRegularityStatement) : SFLean.Full.Contrib.RESID318.ScalarSeriesDisagreementMeasurabilityStatement := h

theorem RESID319_NativeLabelledFieldRealizationStatement_of_LabelledFieldRealizationStatement
    (h : LabelledFieldRealizationStatement) : SFLean.Full.Contrib.RESID319.NativeLabelledFieldRealizationStatement := h

theorem RESID319_NativeWeakFieldExtensionStatement_of_LabelledWeakExtensionStatement
    (h : LabelledWeakExtensionStatement) : SFLean.Full.Contrib.RESID319.NativeWeakFieldExtensionStatement := h

theorem RESID319_NativeFieldPathTransportStatement_of_TorusPathPairingStatement
    (h : TorusPathPairingStatement) : SFLean.Full.Contrib.RESID319.NativeFieldPathTransportStatement := h

theorem RESID321_NativeBridgeHalfConvolutionStatement_of_LocalBridgeConvolutionStatement
    (h : LocalBridgeConvolutionStatement) : SFLean.Full.Contrib.RESID321.NativeBridgeHalfConvolutionStatement := h

theorem RESID321_NativeBridgeEigenvectorStatement_of_LocalBridgeWeakActionStatement
    (h : LocalBridgeWeakActionStatement) : SFLean.Full.Contrib.RESID321.NativeBridgeEigenvectorStatement := h

theorem RESID322_NativeSectorFieldFKStatement_of_TorusSectorFieldStatement
    (h : TorusSectorFieldStatement) : SFLean.Full.Contrib.RESID322.NativeSectorFieldFKStatement := h

theorem RESID327_LabelledSpectralPermutationStatement_of_SpectralPermutationStatement
    (h : SpectralPermutationStatement) : SFLean.Full.Contrib.RESID327.LabelledSpectralPermutationStatement := h

theorem RESID330_ContainerLabelledHeatTraceSummabilityStatement_of_ContainerHeatTraceStatement
    (h : ContainerHeatTraceStatement) : SFLean.Full.Contrib.RESID330.ContainerLabelledHeatTraceSummabilityStatement := h

theorem RESID330_SpectralHeatKernelOrderStatement_of_SpectralKernelOrderStatement
    (h : SpectralKernelOrderStatement) : SFLean.Full.Contrib.RESID330.SpectralHeatKernelOrderStatement := h

theorem NativeFiniteCoordinateStatement_of_NativeCellEstimateStatement
    (h : NativeCellEstimateStatement) :
    SFLean.Full.Contrib.RESID309.NativeFiniteCoordinateStatement :=
  SFLean.Full.W.RESID309.NativeFiniteCoordinateStatement_of_smoothCells h

theorem PeriodicBridgeMassStatement_of_PeriodicLiftMassStatement
    (h : PeriodicLiftMassStatement) :
    SFLean.Full.Contrib.RESID311.PeriodicBridgeMassStatement :=
  SFLean.Full.W.RESID311.PeriodicBridgeMassStatement_of_singleLift h

theorem NativeBridgeRowSquareStatement_of_LocalBridgeConvolutionStatement
    (h : LocalBridgeConvolutionStatement) :
    SFLean.Full.Contrib.RESID321.NativeBridgeRowSquareStatement :=
  SFLean.Full.W.RESID321.NativeBridgeRowSquareStatement_of_convolution h

theorem LabelledHeatTraceSummabilityStatement_of_ContainerHeatTraceStatement
    (h : ContainerHeatTraceStatement) :
    SFLean.Full.Contrib.RESID330.LabelledHeatTraceSummabilityStatement :=
  SFLean.Full.W.RESID330.LabelledHeatTraceSummabilityStatement_of_container h

end SFLean.Full.W.RESID4
