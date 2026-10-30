module

public import SFLean.Statements.Variance.Nodes

@[expose] public section

/-! Port of the complete density formula in L2 Probe 1 and Probe 3. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- The divergence is infinite when absolute continuity fails. -/
lemma chiSq_of_not_ac {X : Type} [MeasurableSpace X] {ν μ : Measure X}
    (h : ¬ν ≪ μ) : chiSq ν μ = ∞ := by
  simp only [chiSq, h, if_false]

/-- N0b: compute chi-square from any measurable version of the density. -/
theorem node_density_formula : NodeDensityFormulaStatement := by
  intro X _ ν μ _ L hL hν
  subst hν
  simp only [chiSq, withDensity_absolutelyContinuous μ L, ↓reduceIte]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity μ hL] with x hx
  rw [hx]

end SFLean.Variance
