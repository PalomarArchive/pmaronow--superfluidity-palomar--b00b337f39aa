module

public import SFLean.Full.Contrib.RESID301.Transport
public import SFLean.Full.Contrib.RESID303.Energy
public import SFLean.Full.Contrib.RESID309.Coordinates
public import SFLean.Full.Contrib.RESID311.Transport
public import SFLean.Full.Contrib.RESID313.Native
public import SFLean.Full.Contrib.RESID316.LabelledModes
public import SFLean.Full.Contrib.RESID318.Representatives
public import SFLean.Full.Contrib.RESID319.Residuals
public import SFLean.Full.Contrib.RESID321.Bridge
public import SFLean.Full.Contrib.RESID322.SectorFK
public import SFLean.Full.Contrib.RESID327.KernelNodes
public import SFLean.Full.Contrib.RESID330.SpectralNodes

@[expose] public section

namespace SFLean.Full.Contrib.RESID4

/-- Canonical obligation for RESID301.NativeFieldFormTransportStatement. -/
def SymmetricContainerTransportStatement : Prop :=
  SFLean.Full.Contrib.RESID301.NativeFieldFormTransportStatement

/-- Canonical obligation for RESID303.ProjectedEnergyTransportStatement. -/
def ProjectedContainerTransportStatement : Prop :=
  SFLean.Full.Contrib.RESID303.ProjectedEnergyTransportStatement

/-- Canonical obligation for RESID309.NativeSmoothCellEstimateStatement. -/
def NativeCellEstimateStatement : Prop :=
  SFLean.Full.Contrib.RESID309.NativeSmoothCellEstimateStatement

/-- Canonical obligation for RESID311.PeriodicSmoothCoreTransportStatement. -/
def PeriodicCoreChartStatement : Prop :=
  SFLean.Full.Contrib.RESID311.PeriodicSmoothCoreTransportStatement

/-- Canonical obligation for RESID311.SingleLiftBridgeMassStatement. -/
def PeriodicLiftMassStatement : Prop :=
  SFLean.Full.Contrib.RESID311.SingleLiftBridgeMassStatement

/-- Canonical obligation for RESID313.WeightedSectorEnergyTransportStatement. -/
def ColoredFieldEnergyStatement : Prop :=
  SFLean.Full.Contrib.RESID313.WeightedSectorEnergyTransportStatement

/-- Canonical obligation for RESID316.LabelledTensorEigenmodesStatement. -/
def FreeTensorModesStatement : Prop :=
  SFLean.Full.Contrib.RESID316.LabelledTensorEigenmodesStatement

/-- Canonical obligation for RESID318.ScalarSeriesDisagreementMeasurabilityStatement. -/
def SelectedSeriesRegularityStatement : Prop :=
  SFLean.Full.Contrib.RESID318.ScalarSeriesDisagreementMeasurabilityStatement

/-- Canonical obligation for RESID319.NativeLabelledFieldRealizationStatement. -/
def LabelledFieldRealizationStatement : Prop :=
  SFLean.Full.Contrib.RESID319.NativeLabelledFieldRealizationStatement

/-- Canonical obligation for RESID319.NativeWeakFieldExtensionStatement. -/
def LabelledWeakExtensionStatement : Prop :=
  SFLean.Full.Contrib.RESID319.NativeWeakFieldExtensionStatement

/-- Canonical obligation for RESID319.NativeFieldPathTransportStatement. -/
def TorusPathPairingStatement : Prop :=
  SFLean.Full.Contrib.RESID319.NativeFieldPathTransportStatement

/-- Canonical obligation for RESID321.NativeBridgeHalfConvolutionStatement. -/
def LocalBridgeConvolutionStatement : Prop :=
  SFLean.Full.Contrib.RESID321.NativeBridgeHalfConvolutionStatement

/-- Canonical obligation for RESID321.NativeBridgeEigenvectorStatement. -/
def LocalBridgeWeakActionStatement : Prop :=
  SFLean.Full.Contrib.RESID321.NativeBridgeEigenvectorStatement

/-- Canonical obligation for RESID322.NativeSectorFieldFKStatement. -/
def TorusSectorFieldStatement : Prop :=
  SFLean.Full.Contrib.RESID322.NativeSectorFieldFKStatement

/-- Canonical obligation for RESID327.LabelledSpectralPermutationStatement. -/
def SpectralPermutationStatement : Prop :=
  SFLean.Full.Contrib.RESID327.LabelledSpectralPermutationStatement

/-- Canonical obligation for RESID330.ContainerLabelledHeatTraceSummabilityStatement. -/
def ContainerHeatTraceStatement : Prop :=
  SFLean.Full.Contrib.RESID330.ContainerLabelledHeatTraceSummabilityStatement

/-- Canonical obligation for RESID330.SpectralHeatKernelOrderStatement. -/
def SpectralKernelOrderStatement : Prop :=
  SFLean.Full.Contrib.RESID330.SpectralHeatKernelOrderStatement

end SFLean.Full.Contrib.RESID4
