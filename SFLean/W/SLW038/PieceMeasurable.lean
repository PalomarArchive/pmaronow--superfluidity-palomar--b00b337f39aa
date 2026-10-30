module

public import SFLean.Full.Slabs.Observables
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.W.PATH013.Winding
public import SFLean.W.PATH007.AreaBorel

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.SLW038

open SFLean.Full.Defs.Paths

theorem PieceMeasurableStatement_holds : SFLean.Full.Slabs.PieceMeasurableStatement := by
  constructor
  · intro N L a _
    exact SFLean.Full.W.PATH013.measurable_winding
      lift_exists lift_displacement_unique N L
  · intro N L a Ω x₀ _
    change Measurable (area N x₀)
    unfold area
    apply Finset.measurable_sum
    intro i _
    apply ((SFLean.Full.W.PATH007.AreaBorelStatement_holds x₀).1).comp
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerSample N × Time => p.1.2 p.2 i)
    fun_prop

end SFLean.Full.W.SLW038
