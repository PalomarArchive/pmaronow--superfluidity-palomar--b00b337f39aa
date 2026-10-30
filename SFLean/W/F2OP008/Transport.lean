module

public import SFLean.W.F2OP008.Geometry
public import SFLean.W.FOX014.Integration

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
open SFLean.Full.Operators SFLean.Full.Fix2.OP SFLean.Full.Defs

namespace SFLean.Full.W.F2OP008

theorem configurationStart_measurePreserving (N : ℕ) :
    MeasurePreserving (@configurationStart N) (ambientLaw N)
      (Paths.configurationLebesgue N) := by
  rw [show (@configurationStart N) = @SFLean.Full.Operators.Fix.configurationStart N from rfl]
  exact SFLean.Full.W.FOX014.configurationStart_preserving N

theorem containerAllowed_measure_eq (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U) :
    ambientLaw N (containerAllowed N U a) =
      Paths.configurationLebesgue N (Paths.containerAllowed N unitLength a U) := by
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
    N unitLength a U hU).1.measurableSet
  rw [← (configurationStart_measurePreserving N).map_eq,
    Measure.map_apply (configurationStart_measurePreserving N).measurable hs]
  congr 1
  ext X
  exact (configurationStart_allowed N U a X).symm

end SFLean.Full.W.F2OP008
