module

public import SFLean.W.RESID227.Cancellation
public import SFLean.Full.Contrib.RESID2.ContainerDifferential

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal

namespace SFLean.Full.W.RESID227
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM1801

theorem multiplier_derivative_sq_integrable
    {U : Set Point} {r : ℝ} {w : Orbital} {j : ℕ} {K : ℝ≥0}
    (hg : geometryValid (.container U))
    (hK : LipschitzWith K (insertionMultiplier (j := j) (.container U) r w))
    (X : Config j) (p : Direction (j+1)) :
    Integrable (fun y => ‖derivative (j+1) (insertionMultiplier (.container U) r w) p
      (Fin.cons y X)‖^2) (euclideanLaw.restrict U) := by
  let := container_restrict_finite hg
  apply (integrable_const ((K : ℝ)^2)).mono'
  · exact (((measurable_fderiv_apply_const ℝ (insertionMultiplier (.container U) r w)
      (Pi.single p.1 (Pi.single p.2 1))).comp
        (continuous_id.finCons continuous_const).measurable).norm.pow_const 2).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb : ‖derivative (j+1) (insertionMultiplier (.container U) r w) p
        (Fin.cons y X)‖ ≤ K := by
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by
        simpa only [Pi.norm_single, norm_one, mul_one] using
          norm_fderiv_le_of_lipschitz ℝ hK)
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem ContainerNormalizationOrthogonalityStatement_holds :
    SFLean.Full.Contrib.RESID2.ContainerNormalizationOrthogonalityStatement := by
  intro U hg r w hr hw j
  obtain ⟨K, hK⟩ := normalized_multiplier_lipschitz hr U hg w hw j
  let : (configLaw (.container U) (j+1)).IsAddHaarMeasure := by
    unfold configLaw pointLaw euclideanLaw realLaw
    infer_instance
  have hd : ∀ᵐ Y ∂configLaw (.container U) (j+1),
      DifferentiableAt ℝ (insertionMultiplier (.container U) r w) Y :=
    hK.ae_differentiableAt
  filter_upwards [DEDUP06.ae_cons hd] with X hX
  intro hm q
  have hi := multiplier_derivative_sq_integrable hg hK X
  have hz (y : Point) (hy : y ∉ U) :
      (normalizedOrbital (.container U) r w X y : ℂ) *
        derivative (j+1) (insertionMultiplier (.container U) r w)
          (q.1.succ,q.2) (Fin.cons y X) = 0 := by
    simp [normalized_zero_outside hw r X hy]
  refine ⟨integrable_of_restrict_of_zero_outside hg.1.1.measurableSet hz
    (multiplier_cross_integrable hw X _ (hi _)), ?_⟩
  change (∫ y, (normalizedOrbital (.container U) r w X y : ℂ) *
    derivative (j+1) (insertionMultiplier (.container U) r w) (q.1.succ,q.2)
      (Fin.cons y X) ∂euclideanLaw) = 0
  rw [← integral_restrict_of_zero_outside hg.1.1.measurableSet hz]
  exact normalized_fiber_cancellation hg hw hK X hm (ae_restrict_of_ae hX) hi q

end SFLean.Full.W.RESID227
