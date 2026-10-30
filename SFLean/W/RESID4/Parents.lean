module

public import SFLean.W.RESID4.NativeAdapters
public import SFLean.W.RESID301.All
public import SFLean.W.RESID303.Coefficients
public import SFLean.W.RESID309.All
public import SFLean.W.RESID311.Close
public import SFLean.W.RESID313.Close
public import SFLean.W.RESID316.Expansion
public import SFLean.W.RESID318.Columns
public import SFLean.W.RESID319.All
public import SFLean.W.RESID321.Diagonal
public import SFLean.W.RESID322.Close
public import SFLean.W.RESID330.PositiveHeat

@[expose] public section

namespace SFLean.Full.W.RESID4
open SFLean.Full.Contrib.RESID4

theorem WeakFieldHeatActionStatement_of_SymmetricContainerTransportStatement
    (h : SymmetricContainerTransportStatement) : SFLean.Full.Contrib.CFD08.WeakFieldHeatActionStatement :=
  SFLean.Full.W.RESID301.WeakFieldHeatActionStatement_of_residual h

theorem ProjectedCoefficientsStatement_of_ProjectedContainerTransportStatement
    (h : ProjectedContainerTransportStatement) : SFLean.Full.Contrib.CFD23.ProjectedCoefficientsStatement :=
  SFLean.Full.W.RESID303.ProjectedCoefficientsStatement_of_energyTransport h

theorem NativeWeakHeatSummabilityStatement_of_NativeCellEstimateStatement
    (h : NativeCellEstimateStatement) : SFLean.Full.Contrib.CMM07.NativeWeakHeatSummabilityStatement :=
  SFLean.Full.W.RESID309.NativeWeakHeatSummabilityStatement_of_smoothCells h

theorem PeriodicSectorEnergyTransportStatement_of_periodicHubs
    (hc : PeriodicCoreChartStatement) (hm : PeriodicLiftMassStatement) :
    SFLean.Full.Contrib.CMM08.PeriodicSectorEnergyTransportStatement :=
  SFLean.Full.W.RESID311.PeriodicSectorEnergyTransportStatement_of_residuals hc hm

theorem CMM_NativeTiltedHeatActionStatement_of_ColoredFieldEnergyStatement
    (h : ColoredFieldEnergyStatement) : SFLean.Full.Contrib.CMM24.NativeTiltedHeatActionStatement :=
  SFLean.Full.W.RESID313.NativeTiltedHeatActionStatement_of_residuals h

theorem BoseSpectralExpansionStatement_of_FreeTensorModesStatement
    (h : FreeTensorModesStatement) : SFLean.Full.Contrib.RESID01.BoseSpectralExpansionStatement :=
  SFLean.Full.W.RESID316.BoseSpectralExpansionStatement_of_labelledTensorEigenmodes h

theorem NormalizedColumnMeasurabilityStatement_of_SelectedSeriesRegularityStatement
    (h : SelectedSeriesRegularityStatement) : SFLean.Full.Contrib.RESID05.NormalizedColumnMeasurabilityStatement :=
  SFLean.Full.W.RESID318.NormalizedColumnMeasurabilityStatement_of_residual h

theorem NativeFieldHeatPairingStatement_of_nativeTorusHubs
    (hr : LabelledFieldRealizationStatement) (hw : LabelledWeakExtensionStatement)
    (hp : TorusPathPairingStatement) : SFLean.Full.Contrib.RESID06.NativeFieldHeatPairingStatement :=
  SFLean.Full.W.RESID319.NativeFieldHeatPairingStatement_of_residuals hr hw hp

theorem OneParticleModeDiagonalStatement_of_localBridgeHubs
    (hc : LocalBridgeConvolutionStatement) (ha : LocalBridgeWeakActionStatement) :
    SFLean.Full.Contrib.RESID202.OneParticleModeDiagonalStatement :=
  SFLean.Full.W.RESID321.OneParticleModeDiagonalStatement_of_convolution_and_action hc ha

theorem AMM_NativeTiltedHeatActionStatement_of_TorusSectorFieldStatement
    (h : TorusSectorFieldStatement) : SFLean.Full.Contrib.RESID21.NativeTiltedHeatActionStatement :=
  SFLean.Full.W.RESID322.NativeTiltedHeatActionStatement_of_sectorFK h

theorem PositiveHeatKernelStatement_of_spectralHubs
    (hc : ContainerHeatTraceStatement) (hp : SpectralKernelOrderStatement) :
    SFLean.Full.Contrib.RESID3.PositiveHeatKernelStatement :=
  SFLean.Full.W.RESID330.PositiveHeatKernelStatement_of_residuals hc hp

end SFLean.Full.W.RESID4
