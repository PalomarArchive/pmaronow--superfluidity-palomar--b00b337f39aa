module

public import SFLean.W.CLOSE2.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Close
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals
public import SFLean.W.UFK.Port.W_CLOSE2_SUPCFieldDensity
public import SFLean.W.UFK.Port.W_CLOSE2_SUPCMarkedMoment
public import SFLean.W.UFK.Port.W_CLOSE2_SUPCRemoval
public import SFLean.W.UFK.Port.W_CLOSE2_SUPCSlabLaw
public import SFLean.W.UFK.Port.W_CLOSE2_SUPCSpatialCalibration
public import SFLean.W.UFK.Port.W_CLOSE2_SUPTMarkedMoment
public import SFLean.W.UFK.Port.W_CLOSE2_SUPTScalarFK

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CLOSE2


open SFLean.Full.Contrib
open SFLean.Full.Challenge.V2.Stiffness

theorem P_W_CLOSE2_torusJointSupply_of_open
    (hFK : SFLean.Full.Contrib.UFK.BasisStatement)
    (O11 : _root_.SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O14 : _root_.SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : _root_.SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : _root_.SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O17 : _root_.SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement)
    (O18 : _root_.SFLean.Full.Contrib.RESID409.LabelledDirichletStatement)
    (O19 : _root_.SFLean.Full.Contrib.RESID410.LabelledDomainTransportStatement)
    (O20 : _root_.SFLean.Full.Contrib.RESID410.LabelledKineticTransportStatement)
    (O21 : _root_.SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O22 : _root_.SFLean.Full.Contrib.RESID414.SectorPairingStatement)
    (O23 : _root_.SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement)
    (O24 : _root_.SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : ∀ s, _root_.SFLean.Full.Contrib.SUPT.GoodSpatial s → _root_.SFLean.Full.Challenge.V2.Stiffness.TorusJointSupply s := by
  have r0 : _root_.SFLean.Full.Contrib.SUPT.ScalarFKStatement := SFLean.Full.W.UFK.P_W_CLOSE2_ScalarFKStatement_of_open hFK
  have r1 : _root_.SFLean.Full.Contrib.SUPT.ProductTraceStatement := _root_.SFLean.Full.W.CLOSE2.ProductTraceStatement_holds
  have r2 : _root_.SFLean.Full.Contrib.SUPT.EntropySSAStatement := _root_.SFLean.Full.W.CLOSE2.EntropySSAStatement_holds
  have r3 : _root_.SFLean.Full.Contrib.SUPT.MixtureDPIStatement := _root_.SFLean.Full.W.CLOSE2.MixtureDPIStatement_holds
  have r4 : _root_.SFLean.Full.Contrib.SUPT.RemovalStatement := _root_.SFLean.Full.W.CLOSE2.RemovalStatement_holds
  have r5 : _root_.SFLean.Full.Contrib.SUPT.FieldDensityStatement := _root_.SFLean.Full.W.CLOSE2.FieldDensityStatement_of_open O14 O15 O16 O18 O19 O20 O21 O23 O24
  have r6 : _root_.SFLean.Full.Contrib.SUPT.SpatialCalibrationStatement := _root_.SFLean.Full.W.CLOSE2.SpatialCalibrationStatement_of_open O14 O15 O16 O17 O21 O23 O24
  have r7 : _root_.SFLean.Full.Contrib.SUPT.SlabLawStatement := _root_.SFLean.Full.W.CLOSE2.SlabLawStatement_holds
  have r8 : _root_.SFLean.Full.Contrib.SUPT.FreeCutoffStatement := _root_.SFLean.Full.W.CLOSE2.FreeCutoffStatement_holds
  have r9 : _root_.SFLean.Full.Contrib.SUPT.ObservableMeasurabilityStatement := _root_.SFLean.Full.W.CLOSE2.ObservableMeasurabilityStatement_holds
  have r10 : _root_.SFLean.Full.Contrib.SUPT.GaussianEtaStatement := _root_.SFLean.Full.W.CLOSE2.GaussianEtaStatement_holds
  have r11 : _root_.SFLean.Full.Contrib.SUPT.GaussianGapStatement := _root_.SFLean.Full.W.CLOSE2.GaussianGapStatement_holds
  have r12 : _root_.SFLean.Full.Contrib.SUPT.MarkedMomentStatement := SFLean.Full.W.UFK.P_W_CLOSE2_MarkedMomentStatement_of_open hFK O11 O22
  exact _root_.SFLean.Full.Contrib.SUPT.torusJointSupply_of_residuals r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12

theorem P_W_CLOSE2_containerJointSupply_of_open
    (hFK : SFLean.Full.Contrib.UFK.BasisStatement)
    (O01 : _root_.SFLean.Full.Contrib.CCAL68.LabelledHalfRowsStatement)
    (O02 : _root_.SFLean.Full.Contrib.CCAL68.ProjectedHalfRowActionStatement)
    (O03 : _root_.SFLean.Full.Contrib.CCAL68.SymmetricSpectralRestrictionStatement)
    (O04 : _root_.SFLean.Full.Contrib.CCAL69.HalfKernelRowsStatement)
    (O05 : _root_.SFLean.Full.Contrib.CCAL69.OldLabelSpectrumStatement)
    (O06 : _root_.SFLean.Full.Contrib.CCAL69.ProjectedRowActionStatement)
    (O07 : _root_.SFLean.Full.Contrib.RESID401.NativeFamilyStatement)
    (O08 : _root_.SFLean.Full.Contrib.RESID401.NativeRowActionStatement)
    (O09 : _root_.SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (O10 : _root_.SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement)
    (O11 : _root_.SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O12 : _root_.SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement)
    (O13 : _root_.SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement)
    (O14 : _root_.SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : _root_.SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : _root_.SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O17 : _root_.SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement)
    (O21 : _root_.SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O24 : _root_.SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : ∀ s, _root_.SFLean.Full.Contrib.SUPC.GoodSpatialC s → _root_.SFLean.Full.Challenge.V2.Stiffness.ContainerJointSupply s := by
  have r0 : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_RemovalStatement := SFLean.Full.W.UFK.P_W_CLOSE2_ContainerRemovalStatement_of_open O21 O24
  have r1 : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_FieldDensityStatement := SFLean.Full.W.UFK.P_W_CLOSE2_ContainerFieldDensityStatement_of_open O07 O08 O09 O10 O14 O15 O16 O21 O24
  have r2 : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SpatialCalibrationStatement := SFLean.Full.W.UFK.P_W_CLOSE2_ContainerSpatialCalibrationStatement_of_open O01 O02 O03 O04 O05 O06 O14 O15 O16 O17 O21 O24
  have r3 : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SlabLawStatement := SFLean.Full.W.UFK.P_W_CLOSE2_ContainerSlabLawStatement_holds
  have r4 : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_MarkedMomentStatement := SFLean.Full.W.UFK.P_W_CLOSE2_ContainerMarkedMomentStatement_of_open O11 O12 O13
  exact SFLean.Full.Contrib.UFK.P_Contrib_SUPC_containerJointSupply_of_residuals hFK r0 r1 r2 r3 _root_.SFLean.Full.W.CLOSE2.FreeCutoffStatement_holds _root_.SFLean.Full.W.CLOSE2.GaussianEtaStatement_holds _root_.SFLean.Full.W.CLOSE2.GaussianGapStatement_holds r4

theorem P_W_CLOSE2_commonThermalSupply_of_open
    (hFK : SFLean.Full.Contrib.UFK.BasisStatement)
    (O01 : _root_.SFLean.Full.Contrib.CCAL68.LabelledHalfRowsStatement)
    (O02 : _root_.SFLean.Full.Contrib.CCAL68.ProjectedHalfRowActionStatement)
    (O03 : _root_.SFLean.Full.Contrib.CCAL68.SymmetricSpectralRestrictionStatement)
    (O04 : _root_.SFLean.Full.Contrib.CCAL69.HalfKernelRowsStatement)
    (O05 : _root_.SFLean.Full.Contrib.CCAL69.OldLabelSpectrumStatement)
    (O06 : _root_.SFLean.Full.Contrib.CCAL69.ProjectedRowActionStatement)
    (O07 : _root_.SFLean.Full.Contrib.RESID401.NativeFamilyStatement)
    (O08 : _root_.SFLean.Full.Contrib.RESID401.NativeRowActionStatement)
    (O09 : _root_.SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (O10 : _root_.SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement)
    (O11 : _root_.SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O12 : _root_.SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement)
    (O13 : _root_.SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement)
    (O14 : _root_.SFLean.Full.Contrib.RESID407.LocalTensorCoreTestingStatement)
    (O15 : _root_.SFLean.Full.Contrib.RESID407.LocalTensorTotalStatement)
    (O16 : _root_.SFLean.Full.Contrib.RESID407.ZeroLocalTensorCoreStatement)
    (O17 : _root_.SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement)
    (O18 : _root_.SFLean.Full.Contrib.RESID409.LabelledDirichletStatement)
    (O19 : _root_.SFLean.Full.Contrib.RESID410.LabelledDomainTransportStatement)
    (O20 : _root_.SFLean.Full.Contrib.RESID410.LabelledKineticTransportStatement)
    (O21 : _root_.SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O22 : _root_.SFLean.Full.Contrib.RESID414.SectorPairingStatement)
    (O23 : _root_.SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement)
    (O24 : _root_.SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement)
    : _root_.SFLean.Full.Challenge.V2.Stiffness.CommonThermalSupplyStatement := by
  obtain ⟨s, hs⟩ := _root_.SFLean.Full.Contrib.SUPC.goodSpatialC_exists
  exact ⟨s, _root_.SFLean.Full.Contrib.SUPT.goodSpatial_numerical hs.1,
    SFLean.Full.W.UFK.P_W_CLOSE2_torusJointSupply_of_open hFK O11 O14 O15 O16 O17 O18 O19 O20 O21 O22 O23 O24 s hs.1,
    SFLean.Full.W.UFK.P_W_CLOSE2_containerJointSupply_of_open hFK O01 O02 O03 O04 O05 O06 O07 O08 O09 O10 O11 O12 O13 O14 O15 O16 O17 O21 O24 s hs⟩

end SFLean.Full.W.UFK
