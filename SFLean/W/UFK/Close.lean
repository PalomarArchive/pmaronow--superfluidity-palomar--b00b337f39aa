module

public import SFLean.W.FRONT01.LabelledHalfRows
public import SFLean.W.FRONT02.ProjectedHalfRowAction
public import SFLean.W.FRONT03.SymmetricSpectralRestriction
public import SFLean.W.FRONT05.OldLabelSpectrum
public import SFLean.W.FRONT06.ProjectedRowAction
public import SFLean.W.FRONT09.BridgeComposition
public import SFLean.W.RESID406S.Euclidean
public import SFLean.W.RESID406S.Periodic
public import SFLean.W.RESID407S.Testing
public import SFLean.W.RESID407S.Total
public import SFLean.W.RESID407S.Zero
public import SFLean.W.RESID409S.Close
public import SFLean.W.RESID410S.Transport
public import SFLean.W.RESID414S.Pairing
public import SFLean.W.UFK.Port.W_CLOSE2_Close
public import SFLean.W.UFK.Instances

@[expose] public section

namespace SFLean.Full.W.UFK

theorem commonThermalSupply_of_UFK_with_frontier
    (hE : Contrib.UFK.EuclideanStatement)
    (hP : Contrib.UFK.PeriodicEnergyStatement)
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
  exact P_W_CLOSE2_commonThermalSupply_of_open
    ⟨hE, periodicStatement_of_energy hP⟩ O01 O02 O03 O04 O05 O06 O07 O08 O09 O10 O11 O12 O13 O14 O15 O16 O17 O18 O19 O20 O21 O22 O23 O24

theorem commonThermalSupply_of_UFK
    (hE : Contrib.UFK.EuclideanStatement)
    (hP : Contrib.UFK.PeriodicEnergyStatement)
    (O04 : _root_.SFLean.Full.Contrib.CCAL69.HalfKernelRowsStatement)
    (O07 : _root_.SFLean.Full.Contrib.RESID401.NativeFamilyStatement)
    (O08 : _root_.SFLean.Full.Contrib.RESID401.NativeRowActionStatement)
    (O09 : _root_.SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (O10 : _root_.SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement)
    (O11 : _root_.SFLean.Full.Contrib.RESID403.NativeEuclideanExtensionStatement)
    (O17 : _root_.SFLean.Full.Contrib.RESID408.SelectedEvaluationStatement)
    (O21 : _root_.SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement)
    (O23 : _root_.SFLean.Full.Contrib.RESID415.NativeBridgeSpectralRepresentationStatement)
    : _root_.SFLean.Full.Challenge.V2.Stiffness.CommonThermalSupplyStatement := by
  exact commonThermalSupply_of_UFK_with_frontier hE hP
    FRONT01.LabelledHalfRowsStatement_holds
    FRONT02.ProjectedHalfRowActionStatement_holds
    FRONT03.SymmetricSpectralRestrictionStatement_holds
    O04
    FRONT05.OldLabelSpectrumStatement_holds
    FRONT06.ProjectedRowActionStatement_holds
    O07
    O08
    O09
    O10
    O11
    RESID406S.EuclideanWeightedKernelStatement_holds
    RESID406S.PeriodicWeightedKernelStatement_holds
    RESID407S.LocalTensorCoreTestingStatement_holds
    RESID407S.LocalTensorTotalStatement_holds
    RESID407S.ZeroLocalTensorCoreStatement_holds
    O17
    RESID409S.LabelledDirichletStatement_holds
    RESID410S.LabelledDomainTransportStatement_holds
    RESID410S.LabelledKineticTransportStatement_holds
    O21
    RESID414S.SectorPairingStatement_holds
    O23
    FRONT09.KilledBridgeCompositionStatement_holds

end SFLean.Full.W.UFK
