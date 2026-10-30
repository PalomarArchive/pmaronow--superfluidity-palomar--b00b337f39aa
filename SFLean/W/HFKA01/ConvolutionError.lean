module

public import SFLean.W.HFKA01.Translation

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01


theorem kernelConvolution_error_sq_integrable {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hn : ∀ Y, 0 ≤ φ Y)
    (g : EuclideanL2 ι) (X : Euclidean ι) :
    Integrable (fun Y => φ Y * ‖g (X - Y) - g X‖ ^ 2) (euclideanLaw ι) := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hφi : Integrable φ (euclideanLaw ι) := hφ.integrable_of_hasCompactSupport hc
  have hi := kernelConvolution_sq_integrable hφ hc (Lp.memLp g) X
  have hm : Measurable (fun Y => φ Y * ‖g (X - Y) - g X‖ ^ 2) := by
    exact hφ.measurable.mul (((((Lp.stronglyMeasurable g).measurable.comp
      (measurable_const.sub measurable_id)).sub measurable_const).norm).pow_const 2)
  apply ((hi.const_mul 2).add ((hφi.mul_const (‖g X‖ ^ 2)).const_mul 2)).mono'
    hm.aestronglyMeasurable
  filter_upwards [] with Y
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn Y) (sq_nonneg _))]
  have hb : ‖g (X - Y) - g X‖ ^ 2 ≤ 2 * ‖g (X - Y)‖ ^ 2 + 2 * ‖g X‖ ^ 2 := by
    have H := norm_sub_le (g (X - Y)) (g X)
    nlinarith [norm_nonneg (g (X - Y) - g X), norm_nonneg (g (X - Y)), norm_nonneg (g X),
      sq_nonneg (‖g (X - Y)‖ - ‖g X‖)]
  calc
    _ ≤ φ Y * (2 * ‖g (X - Y)‖ ^ 2 + 2 * ‖g X‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hb (hn Y)
    _ = _ := by simp only [Pi.add_apply]; ring

theorem kernelConvolution_error_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hn : ∀ Y, 0 ≤ φ Y)
    (h1 : (∫ Y, φ Y ∂euclideanLaw ι) = 1) (g : EuclideanL2 ι) (X : Euclidean ι) :
    ‖kernelConvolution ι φ g X - g X‖ ^ 2 ≤
      ∫ Y, φ Y * ‖g (X - Y) - g X‖ ^ 2 ∂euclideanLaw ι := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hφi : Integrable φ (euclideanLaw ι) := hφ.integrable_of_hasCompactSupport hc
  have hi : Integrable (fun Y => φ Y • (g (X - Y) - g X)) (euclideanLaw ι) := by
    apply ((kernelConvolution_integrable hφ hc (Lp.memLp g) X).sub
      (hφi.smul_const (g X))).congr
    filter_upwards [] with Y
    simp only [Pi.sub_apply, smul_sub]
  have he : (∫ Y, φ Y • (g (X - Y) - g X) ∂euclideanLaw ι) =
      kernelConvolution ι φ g X - g X := by
    simp_rw [smul_sub]
    rw [integral_sub (kernelConvolution_integrable hφ hc (Lp.memLp g) X)
      (hφi.smul_const (g X)), integral_smul_const, h1, one_smul]
    rfl
  rw [← he]
  exact SFLean.Full.W.FKW1.weighted_integral_norm_sq_le (euclideanLaw ι) φ hn hφi h1 _ hi
    (kernelConvolution_error_sq_integrable hφ hc hn g X)

/-- The L2 smoothing error is controlled by the mean squared translation error. -/
theorem kernelConvolution_L2_error_le {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hn : ∀ Y, 0 ≤ φ Y)
    (h1 : (∫ Y, φ Y ∂euclideanLaw ι) = 1) (g : EuclideanL2 ι) :
    ENNReal.ofReal
      (‖(kernelConvolution_memLp hφ hc hn h1 g).toLp (kernelConvolution ι φ g) - g‖ ^ 2) ≤
        ∫⁻ Y, ENNReal.ofReal (φ Y) * ENNReal.ofReal (‖translation ι Y g - g‖ ^ 2)
          ∂euclideanLaw ι := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  let hm := kernelConvolution_memLp hφ hc hn h1 g
  have hdiff : MemLp (fun X => kernelConvolution ι φ g X - g X) 2 (euclideanLaw ι) := by
    exact (memLp_congr_ae (Eventually.of_forall fun X =>
      show (kernelConvolution ι φ g - (g : Euclidean ι → ℂ)) X =
        kernelConvolution ι φ g X - g X from rfl)).mp (hm.sub (Lp.memLp g))
  have he : hm.toLp (kernelConvolution ι φ g) - g =
      hdiff.toLp (fun X => kernelConvolution ι φ g X - g X) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hm.toLp (kernelConvolution ι φ g)) g,
      hm.coeFn_toLp, hdiff.coeFn_toLp] with X hsub hh hd
    simp only [hsub, Pi.sub_apply, hh, hd]
  have hmeas : Measurable (fun P : Euclidean ι × Euclidean ι =>
      ENNReal.ofReal (φ P.2) * ENNReal.ofReal (‖g (P.1 - P.2) - g P.1‖ ^ 2)) := by
    exact (hφ.continuous.measurable.comp measurable_snd).ennreal_ofReal.mul
      (((((Lp.stronglyMeasurable g).measurable.comp measurable_sub).sub
        ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).norm.pow_const 2).ennreal_ofReal)
  have hi : Integrable (fun X => ‖kernelConvolution ι φ g X - g X‖ ^ 2) (euclideanLaw ι) := by
    exact (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  rw [he, OAI.HardSphere.norm_sq_toLp_eq_integral,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun X => sq_nonneg _)]
  calc
    _ ≤ ∫⁻ X, ∫⁻ Y, ENNReal.ofReal (φ Y) * ENNReal.ofReal (‖g (X - Y) - g X‖ ^ 2)
        ∂euclideanLaw ι ∂euclideanLaw ι := by
      apply lintegral_mono
      intro X
      calc
        _ ≤ ENNReal.ofReal (∫ Y, φ Y * ‖g (X - Y) - g X‖ ^ 2 ∂euclideanLaw ι) :=
          ENNReal.ofReal_le_ofReal (kernelConvolution_error_sq_le hφ.continuous hc hn h1 g X)
        _ = _ := by
          rw [ofReal_integral_eq_lintegral_ofReal
            (kernelConvolution_error_sq_integrable hφ.continuous hc hn g X)
            (Eventually.of_forall fun Y => mul_nonneg (hn Y) (sq_nonneg _))]
          simp only [ENNReal.ofReal_mul (hn _)]
    _ = _ := by
      rw [lintegral_lintegral_swap hmeas.aemeasurable]
      apply lintegral_congr
      intro Y
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, translation_error_integral]


end SFLean.Full.W.HFKA01
