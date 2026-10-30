module

public import SFLean.W.HFKA01.IncrementRepresentative
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01


def kernelConvolution (ι : Type) [Fintype ι] [DecidableEq ι] (φ : Euclidean ι → ℝ) (f : Euclidean ι → ℂ) : Euclidean ι → ℂ :=
  fun X => ∫ Y, φ Y • f (X - Y) ∂euclideanLaw ι

theorem kernelConvolution_smooth {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {f : Euclidean ι → ℂ} (hf : MemLp f 2 (euclideanLaw ι)) :
    ContDiff ℝ ∞ (kernelConvolution ι φ f) := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  exact hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ
    (hf.locallyIntegrable (by norm_num))

theorem kernelConvolution_integrable {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {f : Euclidean ι → ℂ} (hf : MemLp f 2 (euclideanLaw ι)) (X : Euclidean ι) :
    Integrable (fun Y => φ Y • f (X - Y)) (euclideanLaw ι) := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  exact hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ
    (hf.locallyIntegrable (by norm_num)) X

theorem kernelConvolution_sq_integrable {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {f : Euclidean ι → ℂ} (hf : MemLp f 2 (euclideanLaw ι)) (X : Euclidean ι) :
    Integrable (fun Y => φ Y * ‖f (X - Y)‖ ^ 2) (euclideanLaw ι) := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hs := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  simpa only [smul_eq_mul] using
    (hs.comp_sub_left X).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ hc

/-- Jensen is applied before the outer integral, so the bound has constant one. -/
theorem kernelConvolution_norm_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hn : ∀ Y, 0 ≤ φ Y)
    (h1 : (∫ Y, φ Y ∂euclideanLaw ι) = 1)
    {f : Euclidean ι → ℂ} (hf : MemLp f 2 (euclideanLaw ι)) (X : Euclidean ι) :
    ‖kernelConvolution ι φ f X‖ ^ 2 ≤
      ∫ Y, φ Y * ‖f (X - Y)‖ ^ 2 ∂euclideanLaw ι := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  exact SFLean.Full.W.FKW1.weighted_integral_norm_sq_le (euclideanLaw ι) φ hn
    (hφ.integrable_of_hasCompactSupport hc) h1 (fun Y => f (X - Y))
    (kernelConvolution_integrable hφ hc hf X) (kernelConvolution_sq_integrable hφ hc hf X)

theorem kernelConvolution_lintegral_le {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hn : ∀ Y, 0 ≤ φ Y)
    (h1 : (∫ Y, φ Y ∂euclideanLaw ι) = 1) (g : EuclideanL2 ι) :
    (∫⁻ X, ENNReal.ofReal (‖kernelConvolution ι φ g X‖ ^ 2) ∂euclideanLaw ι) ≤
      ENNReal.ofReal (‖g‖ ^ 2) := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hm : Measurable (fun P : Euclidean ι × Euclidean ι =>
      ENNReal.ofReal (φ P.2) * ENNReal.ofReal (‖g (P.1 - P.2)‖ ^ 2)) := by
    exact (hφ.measurable.comp measurable_snd).ennreal_ofReal.mul
      ((((Lp.stronglyMeasurable g).measurable.comp measurable_sub).norm.pow_const 2).ennreal_ofReal)
  have hmass : (∫⁻ Y, ENNReal.ofReal (φ Y) ∂euclideanLaw ι) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hφ.integrable_of_hasCompactSupport hc)
      (Eventually.of_forall hn), h1, ENNReal.ofReal_one]
  have hshift (Y : Euclidean ι) :
      (∫⁻ X, ENNReal.ofReal (‖g (X - Y)‖ ^ 2) ∂euclideanLaw ι) =
        ENNReal.ofReal (‖g‖ ^ 2) := by
    rw [(measurePreserving_sub_right (euclideanLaw ι) Y).lintegral_comp_emb
      (Homeomorph.subRight Y).measurableEmbedding (fun X => ENNReal.ofReal (‖g X‖ ^ 2))]
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun X => sq_nonneg _)]
    congr 1
    simpa only [Lp.toLp_coeFn] using (OAI.HardSphere.norm_sq_toLp_eq_integral (Lp.memLp g)).symm
  calc
    _ ≤ ∫⁻ X, ∫⁻ Y, ENNReal.ofReal (φ Y) * ENNReal.ofReal (‖g (X - Y)‖ ^ 2)
        ∂euclideanLaw ι ∂euclideanLaw ι := by
      apply lintegral_mono
      intro X
      calc
        _ ≤ ENNReal.ofReal (∫ Y, φ Y * ‖g (X - Y)‖ ^ 2 ∂euclideanLaw ι) :=
          ENNReal.ofReal_le_ofReal (kernelConvolution_norm_sq_le hφ hc hn h1 (Lp.memLp g) X)
        _ = _ := by
          rw [ofReal_integral_eq_lintegral_ofReal
            (kernelConvolution_sq_integrable hφ hc (Lp.memLp g) X)
            (Eventually.of_forall fun Y => mul_nonneg (hn Y) (sq_nonneg _))]
          simp only [ENNReal.ofReal_mul (hn _)]
    _ = ∫⁻ Y, ENNReal.ofReal (φ Y) * ENNReal.ofReal (‖g‖ ^ 2) ∂euclideanLaw ι := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      apply lintegral_congr
      intro Y
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hshift]
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hmass, one_mul]

theorem kernelConvolution_memLp {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hn : ∀ Y, 0 ≤ φ Y)
    (h1 : (∫ Y, φ Y ∂euclideanLaw ι) = 1) (g : EuclideanL2 ι) :
    MemLp (kernelConvolution ι φ g) 2 (euclideanLaw ι) := by
  have hs := (kernelConvolution_smooth hφ hc (Lp.memLp g)).continuous
  apply (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable (hs.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun X => sq_nonneg _)).mp
  exact ne_of_lt ((kernelConvolution_lintegral_le hφ.continuous hc hn h1 g).trans_lt
    ENNReal.ofReal_lt_top)

theorem kernelConvolution_L2_norm_le {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hn : ∀ Y, 0 ≤ φ Y)
    (h1 : (∫ Y, φ Y ∂euclideanLaw ι) = 1) (g : EuclideanL2 ι) :
    ‖(kernelConvolution_memLp hφ hc hn h1 g).toLp (kernelConvolution ι φ g)‖ ≤ ‖g‖ := by
  let hm := kernelConvolution_memLp hφ hc hn h1 g
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [OAI.HardSphere.norm_sq_toLp_eq_integral]
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖g‖)).mp
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    (Eventually.of_forall fun X => sq_nonneg _)]
  exact kernelConvolution_lintegral_le hφ.continuous hc hn h1 g


end SFLean.Full.W.HFKA01
