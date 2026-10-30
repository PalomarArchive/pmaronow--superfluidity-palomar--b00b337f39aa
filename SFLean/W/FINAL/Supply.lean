module

public import SFLean.W.UFK.Decomposition
public import SFLean.W.ROUTE.UFKClose
public import SFLean.W.FRONT202O.Leaf
public import SFLean.W.UFK01S.Pairing
public import SFLean.W.UFK02S.EuclideanZeroComposition
public import SFLean.W.UFK03S.WienerPairing
public import SFLean.W.UFK04.EuclideanZeroSymmetry
public import SFLean.W.UFK05S.EuclideanZeroGrowth
public import SFLean.W.UFK06S.PeriodicZeroPairing
public import SFLean.W.UFK07S.Close
public import SFLean.W.UFK08O.Close
public import SFLean.W.UFK09.PeriodicZeroSymmetry
public import SFLean.W.UFK10S.PeriodicZeroGrowth
public import SFLean.W.UFK11S.Pairing
public import SFLean.W.UFK12O.Composition
public import SFLean.W.UFK13O.EuclideanFieldContinuity
public import SFLean.W.UFK14.EuclideanFieldSymmetry
public import SFLean.W.UFK15S.EuclideanFieldGrowth
public import SFLean.W.UFK16O.Insertion
public import SFLean.W.UFK17S.Pairing
public import SFLean.W.UFK18O.FieldClose
public import SFLean.W.UFK19O.PeriodicFieldContinuity
public import SFLean.W.UFK20.PeriodicFieldSymmetry
public import SFLean.W.UFK21S.PeriodicFieldGrowth
public import SFLean.W.UFK22O.Insertion
public import SFLean.W.UFK23S.Comparison
public import SFLean.W.UFK24S.InnerLaplace
public import SFLean.W.UFK25S.EuclideanFreeGenerator
public import SFLean.W.UFK26S.ExitGenerator
public import SFLean.W.UFK27O.Main
public import SFLean.W.UFK28O.PeriodicLaplaceWeak
public import SFLean.W.UFK29.PeriodicCoreClosabilityProof

@[expose] public section

namespace SFLean.Full.W.FINAL

theorem EuclideanStatement_holds : SFLean.Full.Contrib.UFK.EuclideanStatement :=
  UFK.EuclideanStatement_of_leaves
    UFK01S.EuclideanZeroPairingStatement_holds
    UFK02S.EuclideanZeroCompositionStatement_holds
    UFK03S.EuclideanZeroContinuityStatement_holds
    UFK04.EuclideanZeroSymmetryStatement_holds
    UFK05S.EuclideanZeroGrowthStatement_holds
    UFK23S.FreeIncrementComparisonStatement_holds
    UFK24S.InnerLaplaceConvergenceStatement_holds
    UFK25S.EuclideanFreeGeneratorStatement_holds
    UFK26S.EuclideanExitGeneratorErrorStatement_holds
    UFK11S.EuclideanFieldPairingStatement_holds
    UFK12O.EuclideanFieldCompositionStatement_holds
    UFK13O.EuclideanFieldContinuityStatement_holds
    UFK14.EuclideanFieldSymmetryStatement_holds
    UFK15S.EuclideanFieldGrowthStatement_holds
    UFK16O.EuclideanFieldInsertionStatement_holds

theorem PeriodicEnergyStatement_holds : SFLean.Full.Contrib.UFK.PeriodicEnergyStatement :=
  UFK.PeriodicEnergyStatement_of_leaves
    UFK06S.PeriodicZeroPairingStatement_holds
    UFK07S.PeriodicZeroCompositionStatement_holds
    UFK08O.PeriodicZeroContinuityStatement_holds
    UFK09.PeriodicZeroSymmetryStatement_holds
    UFK10S.PeriodicZeroGrowthStatement_holds
    UFK27O.PeriodicLaplaceLiftStatement_holds
    UFK28O.PeriodicLaplaceWeakStatement_holds
    UFK29.PeriodicCoreClosabilityStatement_holds
    UFK17S.PeriodicFieldPairingStatement_holds
    UFK18O.PeriodicFieldCompositionStatement_holds
    UFK19O.PeriodicFieldContinuityStatement_holds
    UFK20.PeriodicFieldSymmetryStatement_holds
    UFK21S.PeriodicFieldGrowthStatement_holds
    UFK22O.PeriodicFieldInsertionStatement_holds

theorem SmoothCoreBridgeActionStatement_holds :
    SFLean.Full.Contrib.FRONT08S.SmoothCoreBridgeActionStatement :=
  FRONT202O.SmoothCoreBridgeActionStatement_of_UFK
    UFK08O.PeriodicZeroContinuityStatement_holds
    UFK27O.PeriodicLaplaceLiftStatement_holds
    UFK28O.PeriodicLaplaceWeakStatement_holds

theorem commonThermalSupply_holds :
    SFLean.Full.Challenge.V2.Stiffness.CommonThermalSupplyStatement :=
  ROUTE.commonThermalSupply_of_UFK_routed
    EuclideanStatement_holds PeriodicEnergyStatement_holds SmoothCoreBridgeActionStatement_holds

end SFLean.Full.W.FINAL
