module

public import SFLean.Statements.Variance.Nodes

@[expose] public section

/-! Port of the complete mixture evaluation lemma in L2 Probe 2. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- N0e: the parameter is averaged out, leaving a kernel on the original state. -/
theorem node_mixture_apply : NodeMixtureApplyStatement := by
  intro X G _ _ p _ Q _ x s hs
  rw [mixture, Kernel.comp_apply' _ _ _ hs, Kernel.prod_apply, Kernel.const_apply,
    Kernel.id_apply, Measure.prod_dirac, lintegral_map (Q.measurable_coe hs) (by fun_prop)]

end SFLean.Variance
