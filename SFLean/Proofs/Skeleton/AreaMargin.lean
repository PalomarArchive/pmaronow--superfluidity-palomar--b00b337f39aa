module

public import SFLean.Statements.Skeleton.Nodes

@[expose] public section

noncomputable section
open MeasureTheory Filter Real
namespace SFLean.Skeleton

/-- Cor. 11.8, the area margin: `n²/250 - 124 C n ≥ n²/500` once `n ≥ 62000 C`. -/
theorem area_margin {n C : ℝ} (hC : 0 ≤ C) (hn : 62000 * C ≤ n) :
    n ^ 2 / 500 ≤ n ^ 2 / 250 - 124 * C * n := by
  have hn0 : 0 ≤ n := le_trans (by positivity) hn
  nlinarith


/-- The route area margin node. -/
theorem node_area_margin : NodeAreaMarginStatement := @area_margin

end SFLean.Skeleton
