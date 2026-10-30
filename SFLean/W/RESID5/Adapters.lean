module

public import SFLean.W.RESID5.Closed
public import SFLean.W.RESID5.BridgeComposition
public import SFLean.W.RESID401.Close
public import SFLean.W.RESID402.Transport
public import SFLean.W.RESID403.Cells
public import SFLean.W.RESID406.Close
public import SFLean.W.RESID407.Assembly
public import SFLean.W.RESID408.Series
public import SFLean.W.RESID409.Close
public import SFLean.W.RESID410.Close
public import SFLean.W.RESID413.BridgeEnergy
public import SFLean.W.RESID414.Pairing
public import SFLean.W.RESID415.BridgeOrder

@[expose] public section

namespace SFLean.Full.W.RESID5

theorem RESID301_NativeFieldFormTransportStatement_of_NativeFamilyStatement_and_NativeRowActionStatement
    (h0 : SFLean.Full.Contrib.RESID401.NativeFamilyStatement)
    (h1 : SFLean.Full.Contrib.RESID401.NativeRowActionStatement) :
    SFLean.Full.Contrib.RESID301.NativeFieldFormTransportStatement :=
  SFLean.Full.W.RESID401.SymmetricContainerTransportStatement_of_residuals h0 h1

theorem RESID303_ProjectedEnergyTransportStatement_of_ProjectedFormConstructionStatement_and_ProjectedWeakKernelStatement
    (h0 : SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (h1 : SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement) :
    SFLean.Full.Contrib.RESID303.ProjectedEnergyTransportStatement :=
  SFLean.Full.W.RESID402.ProjectedContainerTransportStatement_of_residuals h0 h1

theorem RESID309_NativeFiniteCoordinateStatement_of_NativeEuclideanExtensionStatement
    (h0 : SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement) :
    SFLean.Full.Contrib.RESID309.NativeFiniteCoordinateStatement :=
  SFLean.Full.W.RESID309.NativeFiniteCoordinateStatement_of_smoothCells (SFLean.Full.W.RESID403.NativeCellEstimateStatement_of_extension h0)

theorem RESID309_NativeSmoothCellEstimateStatement_of_NativeEuclideanExtensionStatement
    (h0 : SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement) :
    SFLean.Full.Contrib.RESID309.NativeSmoothCellEstimateStatement :=
  SFLean.Full.W.RESID403.NativeCellEstimateStatement_of_extension h0

theorem RESID313_WeightedSectorEnergyTransportStatement_of_EuclideanWeightedKernelStatement_and_PeriodicWeightedKernelStatement
    (h0 : SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement)
    (h1 : SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement) :
    SFLean.Full.Contrib.RESID313.WeightedSectorEnergyTransportStatement :=
  SFLean.Full.W.RESID406.ColoredFieldEnergyStatement_of_residuals SFLean.Full.W.RESID404.PeriodicCoreChartStatement_holds SFLean.Full.W.RESID5.EuclideanWeightedFormStatement_holds h0 SFLean.Full.W.RESID5.PeriodicWeightedFormStatement_holds h1

theorem RESID316_LabelledTensorEigenmodesStatement_of_LocalTensorCoreTestingStatement_and_LocalTensorTotalStatement_and_ZeroLocalTensorCoreStatement
    (h0 : SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (h1 : SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (h2 : SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement) :
    SFLean.Full.Contrib.RESID316.LabelledTensorEigenmodesStatement :=
  SFLean.Full.W.RESID407.FreeTensorModesStatement_of_tensor_nodes h0 h1 h2

theorem RESID318_ScalarSeriesDisagreementMeasurabilityStatement_of_SelectedEvaluationStatement
    (h0 : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement) :
    SFLean.Full.Contrib.RESID318.ScalarSeriesDisagreementMeasurabilityStatement :=
  SFLean.Full.W.RESID408.SelectedSeriesRegularityStatement_of_selector h0

theorem RESID319_NativeLabelledFieldRealizationStatement_of_LabelledDirichletStatement
    (h0 : SFLean.Full.Contrib.RESID409.LabelledDirichletStatement) :
    SFLean.Full.Contrib.RESID319.NativeLabelledFieldRealizationStatement :=
  SFLean.Full.W.RESID409.LabelledFieldRealizationStatement_of_residuals SFLean.Full.W.RESID5.LabelledLocalChartStatement_holds h0

theorem RESID319_NativeWeakFieldExtensionStatement_of_LabelledDomainTransportStatement_and_LabelledKineticTransportStatement
    (h0 : SFLean.Full.Contrib.RESID410.LabelledDomainTransportStatement)
    (h1 : SFLean.Full.Contrib.RESID410.LabelledKineticTransportStatement) :
    SFLean.Full.Contrib.RESID319.NativeWeakFieldExtensionStatement :=
  SFLean.Full.W.RESID410.LabelledWeakExtensionStatement_of_residuals h0 h1

theorem RESID321_NativeBridgeHalfConvolutionStatement_of_KilledBridgeCompositionStatement
    (h0 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement) :
    SFLean.Full.Contrib.RESID321.NativeBridgeHalfConvolutionStatement :=
  LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement h0

theorem RESID321_NativeBridgeRowSquareStatement_of_KilledBridgeCompositionStatement
    (h0 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement) :
    SFLean.Full.Contrib.RESID321.NativeBridgeRowSquareStatement :=
  NativeBridgeRowSquareStatement_of_KilledBridgeCompositionStatement h0

theorem RESID321_NativeBridgeEigenvectorStatement_of_LocalBridgeEnergyRepresentationStatement
    (h0 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement) :
    SFLean.Full.Contrib.RESID321.NativeBridgeEigenvectorStatement :=
  SFLean.Full.W.RESID413.LocalBridgeWeakActionStatement_of_energy_representation h0

theorem RESID322_NativeSectorFieldFKStatement_of_SectorPairingStatement
    (h0 : SFLean.Full.Contrib.RESID414.SectorPairingStatement) :
    SFLean.Full.Contrib.RESID322.NativeSectorFieldFKStatement :=
  SFLean.Full.W.RESID414.TorusSectorFieldStatement_of_pairing h0

theorem RESID330_SpectralHeatKernelOrderStatement_of_NativeBridgeSpectralRepresentationStatement
    (h0 : SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement) :
    SFLean.Full.Contrib.RESID330.SpectralHeatKernelOrderStatement :=
  SFLean.Full.W.RESID415.SpectralKernelOrderStatement_of_bridge h0

theorem RESID4_SymmetricContainerTransportStatement_of_NativeFamilyStatement_and_NativeRowActionStatement
    (h0 : SFLean.Full.Contrib.RESID401.NativeFamilyStatement)
    (h1 : SFLean.Full.Contrib.RESID401.NativeRowActionStatement) :
    SFLean.Full.Contrib.RESID4.SymmetricContainerTransportStatement :=
  SFLean.Full.W.RESID401.SymmetricContainerTransportStatement_of_residuals h0 h1

theorem RESID4_ProjectedContainerTransportStatement_of_ProjectedFormConstructionStatement_and_ProjectedWeakKernelStatement
    (h0 : SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (h1 : SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement) :
    SFLean.Full.Contrib.RESID4.ProjectedContainerTransportStatement :=
  SFLean.Full.W.RESID402.ProjectedContainerTransportStatement_of_residuals h0 h1

theorem RESID4_NativeCellEstimateStatement_of_NativeEuclideanExtensionStatement
    (h0 : SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement) :
    SFLean.Full.Contrib.RESID4.NativeCellEstimateStatement :=
  SFLean.Full.W.RESID403.NativeCellEstimateStatement_of_extension h0

theorem RESID4_ColoredFieldEnergyStatement_of_EuclideanWeightedKernelStatement_and_PeriodicWeightedKernelStatement
    (h0 : SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement)
    (h1 : SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement) :
    SFLean.Full.Contrib.RESID4.ColoredFieldEnergyStatement :=
  SFLean.Full.W.RESID406.ColoredFieldEnergyStatement_of_residuals SFLean.Full.W.RESID404.PeriodicCoreChartStatement_holds SFLean.Full.W.RESID5.EuclideanWeightedFormStatement_holds h0 SFLean.Full.W.RESID5.PeriodicWeightedFormStatement_holds h1

theorem RESID4_FreeTensorModesStatement_of_LocalTensorCoreTestingStatement_and_LocalTensorTotalStatement_and_ZeroLocalTensorCoreStatement
    (h0 : SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (h1 : SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (h2 : SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement) :
    SFLean.Full.Contrib.RESID4.FreeTensorModesStatement :=
  SFLean.Full.W.RESID407.FreeTensorModesStatement_of_tensor_nodes h0 h1 h2

theorem RESID4_SelectedSeriesRegularityStatement_of_SelectedEvaluationStatement
    (h0 : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement) :
    SFLean.Full.Contrib.RESID4.SelectedSeriesRegularityStatement :=
  SFLean.Full.W.RESID408.SelectedSeriesRegularityStatement_of_selector h0

theorem RESID4_LabelledFieldRealizationStatement_of_LabelledDirichletStatement
    (h0 : SFLean.Full.Contrib.RESID409.LabelledDirichletStatement) :
    SFLean.Full.Contrib.RESID4.LabelledFieldRealizationStatement :=
  SFLean.Full.W.RESID409.LabelledFieldRealizationStatement_of_residuals SFLean.Full.W.RESID5.LabelledLocalChartStatement_holds h0

theorem RESID4_LabelledWeakExtensionStatement_of_LabelledDomainTransportStatement_and_LabelledKineticTransportStatement
    (h0 : SFLean.Full.Contrib.RESID410.LabelledDomainTransportStatement)
    (h1 : SFLean.Full.Contrib.RESID410.LabelledKineticTransportStatement) :
    SFLean.Full.Contrib.RESID4.LabelledWeakExtensionStatement :=
  SFLean.Full.W.RESID410.LabelledWeakExtensionStatement_of_residuals h0 h1

theorem RESID4_LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement
    (h0 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement) :
    SFLean.Full.Contrib.RESID4.LocalBridgeConvolutionStatement :=
  LocalBridgeConvolutionStatement_of_KilledBridgeCompositionStatement h0

theorem RESID4_LocalBridgeWeakActionStatement_of_LocalBridgeEnergyRepresentationStatement
    (h0 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement) :
    SFLean.Full.Contrib.RESID4.LocalBridgeWeakActionStatement :=
  SFLean.Full.W.RESID413.LocalBridgeWeakActionStatement_of_energy_representation h0

theorem RESID4_TorusSectorFieldStatement_of_SectorPairingStatement
    (h0 : SFLean.Full.Contrib.RESID414.SectorPairingStatement) :
    SFLean.Full.Contrib.RESID4.TorusSectorFieldStatement :=
  SFLean.Full.W.RESID414.TorusSectorFieldStatement_of_pairing h0

theorem RESID4_SpectralKernelOrderStatement_of_NativeBridgeSpectralRepresentationStatement
    (h0 : SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement) :
    SFLean.Full.Contrib.RESID4.SpectralKernelOrderStatement :=
  SFLean.Full.W.RESID415.SpectralKernelOrderStatement_of_bridge h0

theorem RESID401_NativeFamilyStatement_of_NativeFamilyStatement
    (h0 : SFLean.Full.Contrib.RESID401.NativeFamilyStatement) :
    SFLean.Full.Contrib.RESID401.NativeFamilyStatement :=
  h0

theorem RESID401_NativeRowActionStatement_of_NativeRowActionStatement
    (h0 : SFLean.Full.Contrib.RESID401.NativeRowActionStatement) :
    SFLean.Full.Contrib.RESID401.NativeRowActionStatement :=
  h0

theorem RESID402_ProjectedFormConstructionStatement_of_ProjectedFormConstructionStatement
    (h0 : SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement) :
    SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement :=
  h0

theorem RESID402_ProjectedWeakKernelStatement_of_ProjectedWeakKernelStatement
    (h0 : SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement) :
    SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement :=
  h0

theorem RESID403_NativeEuclideanExtensionStatement_of_NativeEuclideanExtensionStatement
    (h0 : SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement) :
    SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement :=
  h0

theorem RESID406_EuclideanWeightedKernelStatement_of_EuclideanWeightedKernelStatement
    (h0 : SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement) :
    SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement :=
  h0

theorem RESID406_PeriodicWeightedKernelStatement_of_PeriodicWeightedKernelStatement
    (h0 : SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement) :
    SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement :=
  h0

theorem RESID407_LocalTensorCoreTestingStatement_of_LocalTensorCoreTestingStatement
    (h0 : SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement) :
    SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement :=
  h0

theorem RESID407_LocalTensorTotalStatement_of_LocalTensorTotalStatement
    (h0 : SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement) :
    SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement :=
  h0

theorem RESID407_ZeroLocalTensorCoreStatement_of_ZeroLocalTensorCoreStatement
    (h0 : SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement) :
    SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement :=
  h0

theorem RESID408_SelectedEvaluationStatement_of_SelectedEvaluationStatement
    (h0 : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement) :
    SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement :=
  h0

theorem RESID409_LabelledDirichletStatement_of_LabelledDirichletStatement
    (h0 : SFLean.Full.Contrib.RESID409.LabelledDirichletStatement) :
    SFLean.Full.Contrib.RESID409.LabelledDirichletStatement :=
  h0

theorem RESID410_LabelledDomainTransportStatement_of_LabelledDomainTransportStatement
    (h0 : SFLean.Full.Contrib.RESID410.LabelledDomainTransportStatement) :
    SFLean.Full.Contrib.RESID410.LabelledDomainTransportStatement :=
  h0

theorem RESID410_LabelledKineticTransportStatement_of_LabelledKineticTransportStatement
    (h0 : SFLean.Full.Contrib.RESID410.LabelledKineticTransportStatement) :
    SFLean.Full.Contrib.RESID410.LabelledKineticTransportStatement :=
  h0

theorem RESID412_EuclideanBridgeCompositionStatement_of_KilledBridgeCompositionStatement
    (h0 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement) :
    SFLean.Full.Contrib.RESID412.EuclideanBridgeCompositionStatement :=
  EuclideanBridgeCompositionStatement_of_KilledBridgeCompositionStatement h0

theorem RESID412_PeriodicBridgeCompositionStatement_of_KilledBridgeCompositionStatement
    (h0 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement) :
    SFLean.Full.Contrib.RESID412.PeriodicBridgeCompositionStatement :=
  PeriodicBridgeCompositionStatement_of_KilledBridgeCompositionStatement h0

theorem RESID413_LocalBridgeEnergyRepresentationStatement_of_LocalBridgeEnergyRepresentationStatement
    (h0 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement) :
    SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement :=
  h0

theorem RESID414_SectorPairingStatement_of_SectorPairingStatement
    (h0 : SFLean.Full.Contrib.RESID414.SectorPairingStatement) :
    SFLean.Full.Contrib.RESID414.SectorPairingStatement :=
  h0

theorem RESID415_NativeBridgeSpectralRepresentationStatement_of_NativeBridgeSpectralRepresentationStatement
    (h0 : SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement) :
    SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement :=
  h0

end SFLean.Full.W.RESID5
