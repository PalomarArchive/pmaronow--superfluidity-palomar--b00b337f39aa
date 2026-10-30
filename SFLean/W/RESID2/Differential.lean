module

public import SFLean.Full.Contrib.RESID2.ContainerDifferential
public import SFLean.W.ARM1801.GradientRule
public import SFLean.W.ARM1801.NormalizedRegularity
public import SFLean.W.ARM1801.Cancellation
public import SFLean.W.ARM16.Differentiability

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal

namespace SFLean.Full.W.RESID2
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID2

theorem InsertionProductRuleStatement_of_ContainerInsertionProductRuleStatement
    (h : ContainerInsertionProductRuleStatement) :
    SFLean.Full.Contrib.DEDUP06.InsertionProductRuleStatement := by
  intro g hg
  cases g with
  | torus L => exact ARM1801.InsertionGradientRuleStatement_holds L hg
  | container U => exact h U hg

theorem torus_multiplier_derivative_sq_integrable
    {L : OAI.HardSphere.Length} {r : ℝ} {w : Orbital} {j : ℕ} {K : ℝ≥0}
    (hK : LipschitzWith K (SFLean.Full.Contrib.ARM1801.insertionMultiplier
      (j := j) (.torus L) r w)) (X : Config j) (p : Direction (j+1)) :
    Integrable (fun y => ‖derivative (j+1)
      (SFLean.Full.Contrib.ARM1801.insertionMultiplier (.torus L) r w) p
        (Fin.cons y X)‖^2) (pointLaw (.torus L)) := by
  let := ARM16.torus_point_finite L
  apply (integrable_const ((K : ℝ)^2)).mono'
  · exact (((measurable_fderiv_apply_const ℝ
      (SFLean.Full.Contrib.ARM1801.insertionMultiplier (.torus L) r w)
      (Pi.single p.1 (Pi.single p.2 1))).comp
        (continuous_id.finCons continuous_const).measurable).norm.pow_const 2).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb : ‖derivative (j+1)
        (SFLean.Full.Contrib.ARM1801.insertionMultiplier (.torus L) r w) p
          (Fin.cons y X)‖ ≤ K := by
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by
        simpa only [Pi.norm_single, norm_one, mul_one] using
          norm_fderiv_le_of_lipschitz ℝ hK)
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem NormalizationOrthogonalityStatement_of_ContainerNormalizationOrthogonalityStatement
    (h : ContainerNormalizationOrthogonalityStatement) :
    SFLean.Full.Contrib.DEDUP06.NormalizationOrthogonalityStatement := by
  intro g hg
  cases g with
  | container U => exact h U hg
  | torus L =>
    intro r w hr hw j
    obtain ⟨K, hK⟩ := ARM1801.NormalizedMultiplierLipschitzStatement_holds L r w j hr hw
    let : (ARM16.ambientLaw (j+1)).IsAddHaarMeasure := by
      unfold ARM16.ambientLaw euclideanLaw realLaw
      infer_instance
    have hd : ∀ᵐ Y ∂configLaw (.torus L) (j+1), DifferentiableAt ℝ
        (SFLean.Full.Contrib.ARM1801.insertionMultiplier (.torus L) r w) Y :=
      (hK.ae_differentiableAt (μ := ARM16.ambientLaw (j+1))).filter_mono
        (ae_mono (ARM16.torus_config_le L (j+1)))
    filter_upwards [ARM16.ae_cons L hd] with X hX
    intro hm q
    have hi := torus_multiplier_derivative_sq_integrable hK X
    exact ⟨ARM1801.multiplier_cross_integrable hw X _ (hi _),
      ARM1801.normalized_fiber_cancellation hw hK X hm hX hi q⟩

end SFLean.Full.W.RESID2
