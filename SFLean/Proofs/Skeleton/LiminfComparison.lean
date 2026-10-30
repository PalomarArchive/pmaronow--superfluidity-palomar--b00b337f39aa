module

public import SFLean.Statements.Skeleton.Nodes

@[expose] public section

noncomputable section
open MeasureTheory Filter Real
namespace SFLean.Skeleton

/-- The eventual lower bound and a finite upper bound give the real lower limit. -/
theorem node_liminf_comparison : NodeLiminfComparisonStatement := by
  intro u g c bound hg hle hub
  constructor
  · intro c' hc'
    exact ((hg.eventually_const_lt hc').and hle).mono fun _ hk => hk.1.trans_le hk.2
  · rw [← hg.liminf_eq]
    exact liminf_le_liminf hle hg.isBoundedUnder_ge (isCoboundedUnder_ge_of_eventually_le _ hub)

end SFLean.Skeleton
