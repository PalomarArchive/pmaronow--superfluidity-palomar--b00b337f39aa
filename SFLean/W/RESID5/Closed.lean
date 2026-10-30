module

public import SFLean.W.RESID313.Covariance
public import SFLean.W.RESID318.Columns
public import SFLean.W.RESID323.All
public import SFLean.W.RESID323.TensorTesting
public import SFLean.W.RESID323.Total
public import SFLean.W.RESID329.PointApproximation
public import SFLean.W.RESID4.Closures
public import SFLean.W.RESID4.HeatCovariance
public import SFLean.W.RESID4.Trace
public import SFLean.W.RESID404.Close
public import SFLean.W.RESID404.Descent
public import SFLean.W.RESID404.Representative
public import SFLean.W.RESID405.Bridge
public import SFLean.W.RESID407.Permutation
public import SFLean.W.RESID410.Potential
public import SFLean.W.RESID5.Hubs
public import SFLean.W.RESID5.LocalChart
public import SFLean.W.RESID5.Path.Close
public import SFLean.W.RESID5.PotentialTransport

@[expose] public section

namespace SFLean.Full.W.RESID5

theorem RESID311_PeriodicSmoothCoreTransportStatement_holds :
    SFLean.Full.Contrib.RESID311.PeriodicSmoothCoreTransportStatement :=
  SFLean.Full.W.RESID404.PeriodicCoreChartStatement_holds

theorem RESID311_PeriodicBridgeMassStatement_holds :
    SFLean.Full.Contrib.RESID311.PeriodicBridgeMassStatement :=
  SFLean.Full.W.RESID311.PeriodicBridgeMassStatement_of_singleLift SFLean.Full.W.RESID405.PeriodicLiftMassStatement_holds

theorem RESID311_SingleLiftBridgeMassStatement_holds :
    SFLean.Full.Contrib.RESID311.SingleLiftBridgeMassStatement :=
  SFLean.Full.W.RESID405.PeriodicLiftMassStatement_holds

theorem RESID313_WeightedKernelCovarianceStatement_holds :
    SFLean.Full.Contrib.RESID313.WeightedKernelCovarianceStatement :=
  SFLean.Full.W.RESID313.WeightedKernelCovarianceStatement_holds

theorem RESID318_NormalizedColumnMeasurabilityStatementV3_holds :
    SFLean.Full.Contrib.RESID318.NormalizedColumnMeasurabilityStatementV3 :=
  SFLean.Full.W.RESID318.NormalizedColumnMeasurabilityStatementV3_holds

theorem RESID319_NativeFieldPathTransportStatement_holds :
    SFLean.Full.Contrib.RESID319.NativeFieldPathTransportStatement :=
  SFLean.Full.W.RESID5.Path.TorusPathPairingStatement_holds

theorem RESID323_SupportedTensorTotalStatement_holds :
    SFLean.Full.Contrib.RESID323.SupportedTensorTotalStatement :=
  SFLean.Full.W.RESID323.SupportedTensorTotalStatement_holds

theorem RESID323_TensorWeakActionStatement_holds :
    SFLean.Full.Contrib.RESID323.TensorWeakActionStatement :=
  SFLean.Full.W.RESID323.TensorWeakActionStatement_holds

theorem RESID323_CoreTensorTestingStatement_holds :
    SFLean.Full.Contrib.RESID323.CoreTensorTestingStatement :=
  SFLean.Full.W.RESID323.CoreTensorTestingStatement_holds

theorem RESID324_LabelledRowL2Statement_holds :
    SFLean.Full.Contrib.RESID324.LabelledRowL2Statement :=
  SFLean.Full.W.RESID4.RESID324_LabelledRowL2Statement_holds

theorem RESID326_LabelledRowSquareStatement_holds :
    SFLean.Full.Contrib.RESID326.LabelledRowSquareStatement :=
  SFLean.Full.W.RESID4.RESID326_LabelledRowSquareStatement_holds

theorem RESID326_LabelledColumnBalanceStatement_holds :
    SFLean.Full.Contrib.RESID326.LabelledColumnBalanceStatement :=
  SFLean.Full.W.RESID4.RESID326_LabelledColumnBalanceStatement_holds

theorem RESID327_LabelledKernelSquareStatement_holds :
    SFLean.Full.Contrib.RESID327.LabelledKernelSquareStatement :=
  SFLean.Full.W.RESID4.RESID327_LabelledKernelSquareStatement_holds

theorem RESID327_LabelledSpectralPermutationStatement_holds :
    SFLean.Full.Contrib.RESID327.LabelledSpectralPermutationStatement :=
  SFLean.Full.W.RESID4.RESID327_LabelledSpectralPermutationStatement_holds

theorem RESID328_LabelledHalfRowMemLpStatement_holds :
    SFLean.Full.Contrib.RESID328.LabelledHalfRowMemLpStatement :=
  SFLean.Full.W.RESID4.RESID328_LabelledHalfRowMemLpStatement_holds

theorem RESID329_PointSupportApproximationStatement_holds :
    SFLean.Full.Contrib.RESID329.PointSupportApproximationStatement :=
  SFLean.Full.W.RESID329.PointSupportApproximationStatement_holds

theorem RESID330_LabelledHeatTraceSummabilityStatement_holds :
    SFLean.Full.Contrib.RESID330.LabelledHeatTraceSummabilityStatement :=
  SFLean.Full.W.RESID4.RESID330_LabelledHeatTraceSummabilityStatement_holds

theorem RESID330_ContainerLabelledHeatTraceSummabilityStatement_holds :
    SFLean.Full.Contrib.RESID330.ContainerLabelledHeatTraceSummabilityStatement :=
  SFLean.Full.W.RESID4.RESID330_ContainerLabelledHeatTraceSummabilityStatement_holds

theorem RESID4_ScalarEnergyTransportStatement_holds :
    SFLean.Full.Contrib.RESID4.ScalarEnergyTransportStatement :=
  SFLean.Full.W.RESID5.ScalarEnergyTransportStatement_holds

theorem RESID4_WeakEnergyActionStatement_holds :
    SFLean.Full.Contrib.RESID4.WeakEnergyActionStatement :=
  SFLean.Full.W.RESID5.WeakHeatActionStatement_holds

theorem RESID4_UnitaryHeatPairingStatement_holds :
    SFLean.Full.Contrib.RESID4.UnitaryHeatPairingStatement :=
  SFLean.Full.W.RESID4.UnitaryHeatPairingStatement_holds

theorem RESID4_NuclearKernelStatement_holds :
    SFLean.Full.Contrib.RESID4.NuclearKernelStatement :=
  SFLean.Full.W.RESID5.NuclearKernelStatement_holds

theorem RESID4_PeriodicCoreChartStatement_holds :
    SFLean.Full.Contrib.RESID4.PeriodicCoreChartStatement :=
  SFLean.Full.W.RESID404.PeriodicCoreChartStatement_holds

theorem RESID4_PeriodicLiftMassStatement_holds :
    SFLean.Full.Contrib.RESID4.PeriodicLiftMassStatement :=
  SFLean.Full.W.RESID405.PeriodicLiftMassStatement_holds

theorem RESID4_TorusPathPairingStatement_holds :
    SFLean.Full.Contrib.RESID4.TorusPathPairingStatement :=
  SFLean.Full.W.RESID5.Path.TorusPathPairingStatement_holds

theorem RESID4_SpectralPermutationStatement_holds :
    SFLean.Full.Contrib.RESID4.SpectralPermutationStatement :=
  SFLean.Full.W.RESID4.SpectralPermutationStatement_holds

theorem RESID4_ContainerHeatTraceStatement_holds :
    SFLean.Full.Contrib.RESID4.ContainerHeatTraceStatement :=
  SFLean.Full.W.RESID4.ContainerHeatTraceStatement_holds

theorem RESID404_DescentStatement_holds :
    SFLean.Full.Contrib.RESID404.DescentStatement :=
  SFLean.Full.W.RESID404.DescentStatement_holds

theorem RESID404_RepresentativeStatement_holds :
    SFLean.Full.Contrib.RESID404.RepresentativeStatement :=
  SFLean.Full.W.RESID404.RepresentativeStatement_holds

theorem RESID406_EuclideanWeightedFormStatement_holds :
    SFLean.Full.Contrib.RESID406.EuclideanWeightedFormStatement :=
  SFLean.Full.W.RESID5.EuclideanWeightedFormStatement_holds

theorem RESID406_PeriodicWeightedFormStatement_holds :
    SFLean.Full.Contrib.RESID406.PeriodicWeightedFormStatement :=
  SFLean.Full.W.RESID5.PeriodicWeightedFormStatement_holds

theorem RESID407_TensorPermutationStatement_holds :
    SFLean.Full.Contrib.RESID407.TensorPermutationStatement :=
  SFLean.Full.W.RESID407.TensorPermutationStatement_holds

theorem RESID409_LabelledLocalChartStatement_holds :
    SFLean.Full.Contrib.RESID409.LabelledLocalChartStatement :=
  SFLean.Full.W.RESID5.LabelledLocalChartStatement_holds

theorem RESID409_LabelledDeckIsometryStatement_holds :
    SFLean.Full.Contrib.RESID409.LabelledDeckIsometryStatement :=
  SFLean.Full.W.RESID5.LabelledDeckIsometryStatement_holds

theorem RESID410_LabelledPotentialTransportStatement_holds :
    SFLean.Full.Contrib.RESID410.LabelledPotentialTransportStatement :=
  SFLean.Full.W.RESID410.LabelledPotentialTransportStatement_holds

end SFLean.Full.W.RESID5
