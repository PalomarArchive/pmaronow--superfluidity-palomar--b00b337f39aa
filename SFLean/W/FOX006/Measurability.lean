module

public import SFLean.Full.Operators.Fix.PathSplits
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.W.PATH013.Winding
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH006.AreaGeometry

@[expose] public section

noncomputable section
open MeasureTheory

namespace SFLean.Full.W.FOX006
open SFLean.Full.Operators SFLean.Full.Operators.Fix

theorem measurable_firstWinding (N : ℕ) (L : Length) :
    Measurable (firstWinding N L) := by
  exact (show Continuous (fun v : R3 => v 0) by fun_prop).measurable.comp
    (PATH013.measurable_winding Defs.Paths.lift_exists Defs.Paths.lift_displacement_unique N L)

theorem TorusWindingMeasurableStatementV2_holds :
    SFLean.Full.Operators.Fix.TorusWindingMeasurableStatementV2 := by
  intro N _ L a T _ _
  exact (measurable_firstWinding N L).aestronglyMeasurable

theorem measurable_projectedArea (N : ℕ) (n center : R3) :
    Measurable (projectedArea N n center) := by
  exact (show Continuous (fun v : R3 => inner ℝ n v) by fun_prop).measurable.comp
    (PATH006.measurable_area PATH007.AreaBorelStatement_holds N center)

theorem ContainerAreaMeasurableStatementV2_holds :
    SFLean.Full.Operators.Fix.ContainerAreaMeasurableStatementV2 := by
  intro N _ U a T _ _ _ _ n center _
  exact (measurable_projectedArea N n center).aestronglyMeasurable

end SFLean.Full.W.FOX006
