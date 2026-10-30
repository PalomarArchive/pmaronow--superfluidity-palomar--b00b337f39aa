module

public import SFLean.W.SLW031.Cyclic
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH011.KilledSymmetry
public import SFLean.W.PATH012.Kernel
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH024.Split
public import SFLean.W.PATH024.Diagonal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW031
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem euclideanBridgeSplit : EuclideanBridgeSplitStatement :=
  SFLean.Full.W.PATH018.euclidean_split

theorem torus_composition (N : ℕ) (L : Length) (a : ℝ) (s t : Duration)
    (Y Z : Configuration N L) (hY : Y ∈ allowed N L a) (hZ : Z ∈ allowed N L a) :
    (∫⁻ U, kernelMass (torusGas N L a) s (Y,U) * kernelMass (torusGas N L a) t (U,Z)
      ∂cutMeasure (torusGas N L a)) = kernelMass (torusGas N L a) (addDuration s t) (Y,Z) := by
  simp_rw [torus_kernelMass]
  exact SFLean.Full.W.PATH024.SymmetrizedKernelSplitStatement_holds
    SFLean.Full.W.PATH024.measurable_euclideanBridge
    SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds euclideanBridgeSplit
    SFLean.Full.W.PATH012.TorusKilledSplitStatement_holds
    SFLean.Full.W.PATH011.TorusKilledSymmetryStatement_holds N L a s t Y Z hY hZ

theorem torus_trace (N : ℕ) (L : Length) (a : ℝ) (s : Duration) :
    (∫⁻ Y, kernelMass (torusGas N L a) s (Y,Y) ∂cutMeasure (torusGas N L a)) =
      (torusGas N L a).Z s := by
  simp_rw [torus_kernelMass]
  exact (SFLean.Full.W.PATH024.PartitionDiagonalStatement_holds
    SFLean.Full.W.PATH024.measurable_euclideanBridge
    SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds N L a s).symm

end SFLean.Full.W.SLW031
