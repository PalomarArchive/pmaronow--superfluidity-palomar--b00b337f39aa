module

public import SFLean.W.AMM29.Grouping
public import SFLean.W.AMM29.Measurable

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace SFLean.Full.W.AMM29
open SFLean.Full.Contrib.AMM

theorem OccupationEnumerationStatement_holds :
    SFLean.Full.Contrib.AMM.OccupationEnumerationStatement := by
  intro a ha W hW
  rw [coloredLoop_eq_sum a ha W hW]
  simpa only [occupationDenominator, Nat.cast_mul, Nat.cast_prod,
    occupationLoop, assignmentLoop, assignmentIntegrand] using
      sum_assignments a (assignmentLoop a W) (assignmentLoop_relabel a W)

end SFLean.Full.W.AMM29
