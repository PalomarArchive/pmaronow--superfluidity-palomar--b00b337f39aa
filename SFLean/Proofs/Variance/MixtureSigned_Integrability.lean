module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Product-law integrability for the signed mixture formula
Source: Lemma 5.3, `eq:var-mixture-signed`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

variable {X G : Type} [MeasurableSpace X] [MeasurableSpace G]
variable (μ : Measure X) [IsProbabilityMeasure μ] (p : Measure G) [IsProbabilityMeasure p]

/-- A jointly integrable function remains integrable after adding an independent parameter. -/
lemma mixture_pair_integrable {f : G × X → ℝ} (hm : Measurable f)
    (hf : Integrable f (p.prod μ)) :
    Integrable (fun y : (G × G) × X => f (y.1.1, y.2)) ((p.prod p).prod μ) ∧
    Integrable (fun y : (G × G) × X => f (y.1.2, y.2)) ((p.prod p).prod μ) := by
  constructor
  · apply (integrable_prod_iff
      (hm.comp ((measurable_fst.fst).prodMk measurable_snd)).aestronglyMeasurable).2
    exact ⟨Measure.quasiMeasurePreserving_fst.ae hf.prod_right_ae,
      hf.integral_norm_prod_left.comp_fst p⟩
  · apply (integrable_prod_iff
      (hm.comp ((measurable_fst.snd).prodMk measurable_snd)).aestronglyMeasurable).2
    exact ⟨Measure.quasiMeasurePreserving_snd.ae hf.prod_right_ae,
      hf.integral_norm_prod_left.comp_snd p⟩

omit [IsProbabilityMeasure p] in
/-- The finite averaged extended second moment gives square integrability of the real density. -/
lemma mixture_density_square_integrable (L : G → X → ℝ≥0∞)
    (hm : Measurable (Function.uncurry L))
    (h2 : (∫⁻ a, ∫⁻ x, L a x ^ 2 ∂μ ∂p) < ∞) :
    Integrable (fun y : G × X => (L y.1 y.2).toReal ^ 2) (p.prod μ) := by
  have hm' : Measurable (fun y : G × X => L y.1 y.2 ^ 2) := by
    simpa only [Function.uncurry] using hm.pow_const 2
  have hfin : (∫⁻ y : G × X, L y.1 y.2 ^ 2 ∂(p.prod μ)) ≠ ∞ := by
    rw [lintegral_prod _ hm'.aemeasurable]
    exact h2.ne
  simpa only [ENNReal.toReal_pow] using
    integrable_toReal_of_lintegral_ne_top hm'.aemeasurable hfin

omit [IsProbabilityMeasure p] in
/-- A supplied probability density has real integral one and is finite almost everywhere. -/
lemma mixture_density_normalized (Q : Kernel (G × X) X) [IsMarkovKernel Q]
    (L : G → X → ℝ≥0∞) (hm : Measurable (Function.uncurry L))
    (hL : ∀ᵐ a ∂p, Q.sectR a ∘ₘ μ = μ.withDensity (L a)) :
    ∀ᵐ a ∂p, (∀ᵐ x ∂μ, L a x < ∞) ∧
      Integrable (fun x => (L a x).toReal) μ ∧ (∫ x, (L a x).toReal ∂μ) = 1 := by
  filter_upwards [hL] with a ha
  have hma : Measurable (L a) := hm.comp measurable_prodMk_left
  have hn : (∫⁻ x, L a x ∂μ) = 1 := by
    have he := congrArg (fun ν : Measure X => ν Set.univ) ha
    simpa only [measure_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using he.symm
  have ht : ∀ᵐ x ∂μ, L a x < ∞ := ae_lt_top hma (by rw [hn]; exact ENNReal.one_ne_top)
  refine ⟨ht, integrable_toReal_of_lintegral_ne_top hma.aemeasurable
    (by rw [hn]; exact ENNReal.one_ne_top), ?_⟩
  rw [integral_toReal hma.aemeasurable ht, hn, ENNReal.toReal_one]

end SFLean.Variance
