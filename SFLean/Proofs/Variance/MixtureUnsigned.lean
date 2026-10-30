module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-!
# Unsigned mixture identity

Source: Aronow–Lopatto, `edaf382`, `04-variance.tex:62–66`, Lemma 5.3
(`eq:var-mixture`). The nonnegative integrals may be infinite.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

variable {X G : Type} [MeasurableSpace X] [MeasurableSpace G]

/-- Averaging the parameter laws averages their supplied densities. -/
theorem mixture_comp_withDensity (hApply : NodeMixtureApplyStatement)
    (μ : Measure X) [IsProbabilityMeasure μ] (p : Measure G) [IsProbabilityMeasure p]
    (Q : Kernel (G × X) X) [IsMarkovKernel Q] (L : G → X → ℝ≥0∞)
    (hm : Measurable (Function.uncurry L))
    (hL : ∀ᵐ a ∂p, Q.sectR a ∘ₘ μ = μ.withDensity (L a)) :
    mixture p Q ∘ₘ μ = μ.withDensity (fun x => ∫⁻ a, L a x ∂p) := by
  ext s hs
  calc
    (mixture p Q ∘ₘ μ) s = ∫⁻ x, ∫⁻ a, Q (a, x) s ∂p ∂μ := by
      rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
      simp_rw [hApply p Q _ s hs]
    _ = ∫⁻ a, ∫⁻ x, Q (a, x) s ∂μ ∂p :=
      (lintegral_lintegral_swap (Q.measurable_coe hs).aemeasurable).symm
    _ = ∫⁻ a, (μ.withDensity (L a)) s ∂p := by
      apply lintegral_congr_ae
      filter_upwards [hL] with a ha
      rw [← ha, Measure.bind_apply hs (Kernel.aemeasurable _)]
      rfl
    _ = ∫⁻ a, ∫⁻ x in s, L a x ∂μ ∂p := by
      simp_rw [withDensity_apply _ hs]
    _ = ∫⁻ x in s, ∫⁻ a, L a x ∂p ∂μ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = (μ.withDensity (fun x => ∫⁻ a, L a x ∂p)) s :=
      (withDensity_apply _ hs).symm

/-- The square of the averaged density expands using two independent parameters. -/
theorem mixture_density_second_moment (μ : Measure X) [IsProbabilityMeasure μ]
    (p : Measure G) [IsProbabilityMeasure p] (L : G → X → ℝ≥0∞)
    (hm : Measurable (Function.uncurry L)) :
    (∫⁻ x, (∫⁻ a, L a x ∂p) ^ 2 ∂μ) =
      ∫⁻ a, ∫⁻ b, ∫⁻ x, L a x * L b x ∂μ ∂p ∂p := by
  have hx (x : X) : Measurable (fun a => L a x) :=
    hm.comp measurable_prodMk_right
  have ha (a : G) : Measurable (L a) := hm.comp measurable_prodMk_left
  calc
    (∫⁻ x, (∫⁻ a, L a x ∂p) ^ 2 ∂μ) =
        ∫⁻ x, ∫⁻ a, L a x * (∫⁻ b, L b x ∂p) ∂p ∂μ := by
      apply lintegral_congr
      intro x
      rw [lintegral_mul_const _ (hx x), pow_two]
    _ = ∫⁻ a, ∫⁻ x, L a x * (∫⁻ b, L b x ∂p) ∂μ ∂p := by
      apply (lintegral_lintegral_swap _).symm
      exact (hm.mul (hm.lintegral_prod_left.comp measurable_snd)).aemeasurable
    _ = ∫⁻ a, ∫⁻ x, ∫⁻ b, L a x * L b x ∂p ∂μ ∂p := by
      apply lintegral_congr
      intro a
      apply lintegral_congr
      intro x
      exact (lintegral_const_mul _ (hx x)).symm
    _ = ∫⁻ a, ∫⁻ b, ∫⁻ x, L a x * L b x ∂μ ∂p ∂p := by
      apply lintegral_congr
      intro a
      apply (lintegral_lintegral_swap _).symm
      exact (((ha a).comp measurable_snd).mul hm).aemeasurable

/-- N5: mixture density, absolute continuity, and the unsigned independent-copy identity. -/
theorem node_mixture_unsigned : NodeMixtureUnsignedStatement := by
  intro hApply hChi X G _ _ μ _ p _ Q _ L hm hL
  have hd := mixture_comp_withDensity hApply μ p Q L hm hL
  have : IsMarkovKernel (mixture p Q) := by
    unfold mixture
    infer_instance
  refine ⟨?_, hd, ?_⟩
  · rw [hd]
    exact withDensity_absolutelyContinuous μ _
  · exact (hChi.2.2 (mixture p Q ∘ₘ μ) μ _ hm.lintegral_prod_left hd).2.2.1.trans
      (mixture_density_second_moment μ p L hm)

end SFLean.Variance
