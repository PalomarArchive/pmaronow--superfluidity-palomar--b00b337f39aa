module

public import SFLean.W.UFK.Instances

@[expose] public section

namespace SFLean.Full.W.UFK
open Contrib.UFK

theorem EuclideanStatement_of_leaves
    (E01 : EuclideanZeroPairingStatement) (E02 : EuclideanZeroCompositionStatement)
    (E03 : EuclideanZeroContinuityStatement) (E04 : EuclideanZeroSymmetryStatement)
    (E05 : EuclideanZeroGrowthStatement)
    (E06 : Contrib.HFKA02.FreeIncrementComparisonStatement)
    (E07 : Contrib.HFKA02.InnerLaplaceConvergenceStatement)
    (E08 : EuclideanFreeGeneratorStatement) (E09 : EuclideanExitGeneratorErrorStatement)
    (E10 : EuclideanFieldPairingStatement) (E11 : EuclideanFieldCompositionStatement)
    (E12 : EuclideanFieldContinuityStatement) (E13 : EuclideanFieldSymmetryStatement)
    (E14 : EuclideanFieldGrowthStatement) (E15 : EuclideanFieldInsertionStatement) :
    EuclideanStatement :=
  EuclideanStatement_of_steps
    (EuclideanBoundedZeroStatement_of_leaves E01 E02 E03 E04 E05 E06 E07 E08 E09)
    (EuclideanPotentialPerturbationStatement_of_leaves E10 E11 E12 E13 E14 E15)

theorem PeriodicEnergyStatement_of_leaves
    (P01 : PeriodicZeroPairingStatement) (P02 : PeriodicZeroCompositionStatement)
    (P03 : PeriodicZeroContinuityStatement) (P04 : PeriodicZeroSymmetryStatement)
    (P05 : PeriodicZeroGrowthStatement) (P06 : PeriodicLaplaceLiftStatement)
    (P07 : PeriodicLaplaceWeakStatement)
    (P08 : Contrib.HFKA06.PeriodicCoreClosabilityStatement)
    (P09 : PeriodicFieldPairingStatement) (P10 : PeriodicFieldCompositionStatement)
    (P11 : PeriodicFieldContinuityStatement) (P12 : PeriodicFieldSymmetryStatement)
    (P13 : PeriodicFieldGrowthStatement) (P14 : PeriodicFieldInsertionStatement) :
    PeriodicEnergyStatement :=
  PeriodicEnergyStatement_of_steps
    (PeriodicZeroStatement_of_leaves P01 P02 P03 P04 P05 P06 P07 P08)
    (PeriodicPotentialPerturbationStatement_of_leaves P09 P10 P11 P12 P13 P14)

end SFLean.Full.W.UFK
