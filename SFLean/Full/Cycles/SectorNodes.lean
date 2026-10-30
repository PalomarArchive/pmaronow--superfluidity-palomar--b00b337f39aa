module

public import SFLean.Full.Cycles.Measurability

@[expose] public section

/-! Sector support and mass are separated from summation of the sector laws. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

def LoopSectorSumStatement : Prop :=
  EuclideanKernelMeasurableStatement → ∀ (L : Length) (t : Duration),
    loopBridge L t = Measure.sum (fun k : Z3 => loopSector L t k)

def LoopSectorSupportStatement : Prop :=
  EuclideanEndpointStatement → LiftExistsStatement → LiftDisplacementUniqueStatement →
  ∀ (L : Length) (t : Duration) (k : Z3),
    ∀ᵐ γ ∂loopSector L t k, loopWinding L γ = integerVector k

def StartMassStatement : Prop :=
  ∀ L : Length, startLaw 1 L univ = ENNReal.ofReal (L.val ^ 3)

def LoopSectorFiberMassStatement : Prop :=
  EuclideanEndpointStatement → ∀ (L : Length) (t : Duration) (k : Z3) (X : Start 1),
    ((euclideanBridge 1 t X (liftedEndpoint 1 L X (fun _ => k))).map
      (fun x => particlePath 1 L (projectedPath 1 L x) 0)) univ =
        ENNReal.ofReal (heatDensity t (L.val • integerVector k))

def LoopSectorMassStatement : Prop :=
  StartMassStatement → LoopSectorFiberMassStatement → EuclideanEndpointStatement →
  EuclideanKernelMeasurableStatement → ∀ (L : Length) (t : Duration) (k : Z3),
    loopSector L t k univ = ENNReal.ofReal (L.val ^ 3 * heatDensity t (L.val • integerVector k))

end SFLean.Full.Cycles
