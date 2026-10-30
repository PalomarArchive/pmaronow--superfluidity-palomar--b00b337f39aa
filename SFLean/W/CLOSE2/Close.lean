module

public import SFLean.W.CLOSE2.SUPTScalarFK
public import SFLean.W.CLOSE2.SUPTProductTrace
public import SFLean.W.CLOSE2.SUPTEntropySSA
public import SFLean.W.CLOSE2.SUPTMixtureDPI
public import SFLean.W.CLOSE2.SUPTRemoval
public import SFLean.W.CLOSE2.SUPTFieldDensity
public import SFLean.W.CLOSE2.SUPTSpatialCalibration
public import SFLean.W.CLOSE2.SUPTSlabLaw
public import SFLean.W.CLOSE2.SUPTFreeCutoff
public import SFLean.W.CLOSE2.SUPTObservableMeasurability
public import SFLean.W.CLOSE2.SUPTGaussianEta
public import SFLean.W.CLOSE2.SUPTGaussianGap
public import SFLean.W.CLOSE2.SUPTMarkedMoment
public import SFLean.W.CLOSE2.SUPCRemoval
public import SFLean.W.CLOSE2.SUPCFieldDensity
public import SFLean.W.CLOSE2.SUPCSpatialCalibration
public import SFLean.W.CLOSE2.SUPCSlabLaw
public import SFLean.W.CLOSE2.SUPCMarkedMoment
public import SFLean.Full.Contrib.SUPC.Close
public import SFLean.Full.Contrib.SPECF.FinalAssembly

@[expose] public section

namespace SFLean.Full.W.CLOSE2

open SFLean.Full.Contrib
open SFLean.Full.Challenge.V2.Stiffness

theorem torusJointSupply_of_open
    (hFK : SFLean.Full.Contrib.BHYP.FeynmanKacStatement)
    (O11 : SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O14 : SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O17 : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement)
    (O18 : SFLean.Full.Contrib.RESID409.LabelledDirichletStatement)
    (O19 : SFLean.Full.Contrib.RESID410.LabelledDomainTransportStatement)
    (O20 : SFLean.Full.Contrib.RESID410.LabelledKineticTransportStatement)
    (O21 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O22 : SFLean.Full.Contrib.RESID414.SectorPairingStatement)
    (O23 : SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement)
    (O24 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : ∀ s, SUPT.GoodSpatial s → TorusJointSupply s := by
  have r0 : SFLean.Full.Contrib.SUPT.ScalarFKStatement := ScalarFKStatement_of_open hFK
  have r1 : SFLean.Full.Contrib.SUPT.ProductTraceStatement := ProductTraceStatement_holds
  have r2 : SFLean.Full.Contrib.SUPT.EntropySSAStatement := EntropySSAStatement_holds
  have r3 : SFLean.Full.Contrib.SUPT.MixtureDPIStatement := MixtureDPIStatement_holds
  have r4 : SFLean.Full.Contrib.SUPT.RemovalStatement := RemovalStatement_holds
  have r5 : SFLean.Full.Contrib.SUPT.FieldDensityStatement := FieldDensityStatement_of_open O14 O15 O16 O18 O19 O20 O21 O23 O24
  have r6 : SFLean.Full.Contrib.SUPT.SpatialCalibrationStatement := SpatialCalibrationStatement_of_open O14 O15 O16 O17 O21 O23 O24
  have r7 : SFLean.Full.Contrib.SUPT.SlabLawStatement := SlabLawStatement_holds
  have r8 : SFLean.Full.Contrib.SUPT.FreeCutoffStatement := FreeCutoffStatement_holds
  have r9 : SFLean.Full.Contrib.SUPT.ObservableMeasurabilityStatement := ObservableMeasurabilityStatement_holds
  have r10 : SFLean.Full.Contrib.SUPT.GaussianEtaStatement := GaussianEtaStatement_holds
  have r11 : SFLean.Full.Contrib.SUPT.GaussianGapStatement := GaussianGapStatement_holds
  have r12 : SFLean.Full.Contrib.SUPT.MarkedMomentStatement := MarkedMomentStatement_of_open hFK O11 O22
  exact SUPT.torusJointSupply_of_residuals r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12

theorem containerJointSupply_of_open
    (hFK : SFLean.Full.Contrib.BHYP.FeynmanKacStatement)
    (O01 : SFLean.Full.Contrib.CCAL68.LabelledHalfRowsStatement)
    (O02 : SFLean.Full.Contrib.CCAL68.ProjectedHalfRowActionStatement)
    (O03 : SFLean.Full.Contrib.CCAL68.SymmetricSpectralRestrictionStatement)
    (O04 : SFLean.Full.Contrib.CCAL69.HalfKernelRowsStatement)
    (O05 : SFLean.Full.Contrib.CCAL69.OldLabelSpectrumStatement)
    (O06 : SFLean.Full.Contrib.CCAL69.ProjectedRowActionStatement)
    (O07 : SFLean.Full.Contrib.RESID401.NativeFamilyStatement)
    (O08 : SFLean.Full.Contrib.RESID401.NativeRowActionStatement)
    (O09 : SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (O10 : SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement)
    (O11 : SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O12 : SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement)
    (O13 : SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement)
    (O14 : SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O17 : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement)
    (O21 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O24 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : ∀ s, SUPC.GoodSpatialC s → ContainerJointSupply s := by
  have r0 : SFLean.Full.Contrib.SUPC.RemovalStatement := ContainerRemovalStatement_of_open O21 O24
  have r1 : SFLean.Full.Contrib.SUPC.FieldDensityStatement := ContainerFieldDensityStatement_of_open O07 O08 O09 O10 O14 O15 O16 O21 O24
  have r2 : SFLean.Full.Contrib.SUPC.SpatialCalibrationStatement := ContainerSpatialCalibrationStatement_of_open O01 O02 O03 O04 O05 O06 O14 O15 O16 O17 O21 O24
  have r3 : SFLean.Full.Contrib.SUPC.SlabLawStatement := ContainerSlabLawStatement_holds
  have r4 : SFLean.Full.Contrib.SUPC.MarkedMomentStatement := ContainerMarkedMomentStatement_of_open O11 O12 O13
  exact SUPC.containerJointSupply_of_residuals hFK r0 r1 r2 r3 FreeCutoffStatement_holds GaussianEtaStatement_holds GaussianGapStatement_holds r4

theorem commonThermalSupply_of_open
    (hFK : SFLean.Full.Contrib.BHYP.FeynmanKacStatement)
    (O01 : SFLean.Full.Contrib.CCAL68.LabelledHalfRowsStatement)
    (O02 : SFLean.Full.Contrib.CCAL68.ProjectedHalfRowActionStatement)
    (O03 : SFLean.Full.Contrib.CCAL68.SymmetricSpectralRestrictionStatement)
    (O04 : SFLean.Full.Contrib.CCAL69.HalfKernelRowsStatement)
    (O05 : SFLean.Full.Contrib.CCAL69.OldLabelSpectrumStatement)
    (O06 : SFLean.Full.Contrib.CCAL69.ProjectedRowActionStatement)
    (O07 : SFLean.Full.Contrib.RESID401.NativeFamilyStatement)
    (O08 : SFLean.Full.Contrib.RESID401.NativeRowActionStatement)
    (O09 : SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (O10 : SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement)
    (O11 : SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O12 : SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement)
    (O13 : SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement)
    (O14 : SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O17 : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement)
    (O18 : SFLean.Full.Contrib.RESID409.LabelledDirichletStatement)
    (O19 : SFLean.Full.Contrib.RESID410.LabelledDomainTransportStatement)
    (O20 : SFLean.Full.Contrib.RESID410.LabelledKineticTransportStatement)
    (O21 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O22 : SFLean.Full.Contrib.RESID414.SectorPairingStatement)
    (O23 : SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement)
    (O24 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : CommonThermalSupplyStatement := by
  obtain ⟨s, hs⟩ := SUPC.goodSpatialC_exists
  exact ⟨s, SUPT.goodSpatial_numerical hs.1,
    torusJointSupply_of_open hFK O11 O14 O15 O16 O17 O18 O19 O20 O21 O22 O23 O24 s hs.1,
    containerJointSupply_of_open hFK O01 O02 O03 O04 O05 O06 O07 O08 O09 O10 O11 O12 O13 O14 O15 O16 O17 O21 O24 s hs⟩

theorem final_of_open
    (O01 : SFLean.Full.Contrib.CCAL68.LabelledHalfRowsStatement)
    (O02 : SFLean.Full.Contrib.CCAL68.ProjectedHalfRowActionStatement)
    (O03 : SFLean.Full.Contrib.CCAL68.SymmetricSpectralRestrictionStatement)
    (O04 : SFLean.Full.Contrib.CCAL69.HalfKernelRowsStatement)
    (O05 : SFLean.Full.Contrib.CCAL69.OldLabelSpectrumStatement)
    (O06 : SFLean.Full.Contrib.CCAL69.ProjectedRowActionStatement)
    (O07 : SFLean.Full.Contrib.RESID401.NativeFamilyStatement)
    (O08 : SFLean.Full.Contrib.RESID401.NativeRowActionStatement)
    (O09 : SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (O10 : SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement)
    (O11 : SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O12 : SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement)
    (O13 : SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement)
    (O14 : SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O17 : SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement)
    (O18 : SFLean.Full.Contrib.RESID409.LabelledDirichletStatement)
    (O19 : SFLean.Full.Contrib.RESID410.LabelledDomainTransportStatement)
    (O20 : SFLean.Full.Contrib.RESID410.LabelledKineticTransportStatement)
    (O21 : SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O22 : SFLean.Full.Contrib.RESID414.SectorPairingStatement)
    (O23 : SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement)
    (O24 : SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : SFLean.Full.Challenge.V3.Final.StiffnessFinalStatement ∧
      SFLean.Full.Challenge.V3.Final.NCRIFinalStatement := by
  exact SPECF.final_statements_of_supply_provider (fun hFK =>
    commonThermalSupply_of_open hFK O01 O02 O03 O04 O05 O06 O07 O08 O09 O10 O11 O12 O13 O14 O15 O16 O17 O18 O19 O20 O21 O22 O23 O24)

end SFLean.Full.W.CLOSE2
