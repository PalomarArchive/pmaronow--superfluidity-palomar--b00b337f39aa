module

public import SFLean.W.HFKA01.GaussianMoment
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01



theorem gaussian_difference_quotient_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] {f : Euclidean ι → ℂ}
    (hf : Differentiable ℝ f) (X Z : Euclidean ι) :
    Tendsto (fun n => (Real.sqrt (2 * bufferTime n))⁻¹ •
      (f (X + Real.sqrt (2 * bufferTime n) • Z) - f X)) atTop
        (𝓝 (fderiv ℝ f X Z)) := by
  let r (n : ℕ) := Real.sqrt (2 * bufferTime n)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (2 * 0)).comp (bufferTime_tendsto.const_mul 2)
  have hp (n : ℕ) : 0 < r n :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) (bufferTime_pos n))
  have hr' : Tendsto r atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun n => (hp n).ne'⟩
  have hd : HasDerivAt (fun s : ℝ => f (X + s • Z)) (fderiv ℝ f X Z) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def, id_eq, one_smul] using
      (hf (X + id (0 : ℝ) • Z)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).smul_const Z |>.const_add X)
  simpa only [Function.comp_def, add_zero, zero_add, zero_smul, r] using
    hd.tendsto_slope_zero.comp hr'

theorem gaussian_scaled_increment_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] {f : Euclidean ι → ℂ}
    (hf : Differentiable ℝ f) (X Z : Euclidean ι) :
    Tendsto (fun n => ENNReal.ofReal ((2 * bufferTime n)⁻¹ *
      ‖f (X + Real.sqrt (2 * bufferTime n) • Z) - f X‖ ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (‖fderiv ℝ f X Z‖ ^ 2))) := by
  have he (n : ℕ) :
      ‖(Real.sqrt (2 * bufferTime n))⁻¹ •
        (f (X + Real.sqrt (2 * bufferTime n) • Z) - f X)‖ ^ 2 =
      (2 * bufferTime n)⁻¹ *
        ‖f (X + Real.sqrt (2 * bufferTime n) • Z) - f X‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt (mul_nonneg (by norm_num) (bufferTime_pos n).le)]
  simpa only [Function.comp_def, he] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((gaussian_difference_quotient_tendsto hf X Z).norm.pow 2)

/-- Fatou yields the full gradient bound without presupposing L2 derivatives. -/
theorem smooth_gaussian_gradient_lintegral_le {ι : Type} [Fintype ι] [DecidableEq ι] {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (C : ℝ)
    (hb : ∀ n : ℕ, gaussianIncrementEnergy ι (bufferTime n) f ≤
      ENNReal.ofReal (2 * C * bufferTime n)) :
    (∫⁻ X, ENNReal.ofReal (∑ p : ι, ‖euclideanDerivative ι f p X‖ ^ 2)
      ∂euclideanLaw ι) ≤ ENNReal.ofReal C := by
  let F (n : ℕ) (P : Euclidean ι × Euclidean ι) : ℝ≥0∞ :=
    ENNReal.ofReal ((2 * bufferTime n)⁻¹ *
      ‖f (P.1 + Real.sqrt (2 * bufferTime n) • P.2) - f P.1‖ ^ 2)
  let G (P : Euclidean ι × Euclidean ι) : ℝ≥0∞ :=
    ENNReal.ofReal (‖fderiv ℝ f P.1 P.2‖ ^ 2)
  have hm (n : ℕ) : Measurable (F n) := by
    have hc : Continuous (fun P : Euclidean ι × Euclidean ι =>
        f (P.1 + Real.sqrt (2 * bufferTime n) • P.2) - f P.1) := by
      fun_prop
    exact (ENNReal.continuous_ofReal.comp (continuous_const.mul (hc.norm.pow 2))).measurable
  have hG : Measurable G := by
    apply Continuous.measurable
    dsimp only [G]
    exact ENNReal.continuous_ofReal.comp
      ((((hf.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
        continuous_snd).norm.pow 2)
  have hlim (P : Euclidean ι × Euclidean ι) :
      Tendsto (fun n => F n P) atTop (𝓝 (G P)) :=
    gaussian_scaled_increment_tendsto (hf.differentiable (by simp)) P.1 P.2
  have hbound (n : ℕ) :
      (∫⁻ P, F n P ∂(euclideanLaw ι).prod (stdGaussian (Euclidean ι))) ≤ ENNReal.ofReal C := by
    have hp : 0 ≤ (2 * bufferTime n)⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (by norm_num) (bufferTime_pos n).le)
    rw [lintegral_prod _ (hm n).aemeasurable]
    simp_rw [F, ENNReal.ofReal_mul hp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change ENNReal.ofReal ((2 * bufferTime n)⁻¹) *
      gaussianIncrementEnergy ι (bufferTime n) f ≤ _
    calc
      _ ≤ ENNReal.ofReal ((2 * bufferTime n)⁻¹) *
          ENNReal.ofReal (2 * C * bufferTime n) := by
        gcongr
        exact hb n
      _ = _ := by
        rw [← ENNReal.ofReal_mul hp]
        congr 1
        field_simp [(bufferTime_pos n).ne']
  have H : (∫⁻ P, G P ∂(euclideanLaw ι).prod (stdGaussian (Euclidean ι))) ≤
      ENNReal.ofReal C := by
    calc
      _ = ∫⁻ P, liminf (fun n => F n P) atTop
          ∂(euclideanLaw ι).prod (stdGaussian (Euclidean ι)) :=
        lintegral_congr fun P => (hlim P).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ P, F n P
          ∂(euclideanLaw ι).prod (stdGaussian (Euclidean ι))) atTop := lintegral_liminf_le hm
      _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently
  rw [lintegral_prod _ hG.aemeasurable] at H
  have he (X : Euclidean ι) : (∫⁻ Z, G (X, Z) ∂stdGaussian (Euclidean ι)) =
      ENNReal.ofReal (∑ p : ι, ‖euclideanDerivative ι f p X‖ ^ 2) :=
    gaussian_linear_norm_sq_lintegral ι (fderiv ℝ f X)
  simpa only [he] using H

theorem smooth_gaussian_derivative_memLp {ι : Type} [Fintype ι] [DecidableEq ι] {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (C : ℝ)
    (hb : ∀ n : ℕ, gaussianIncrementEnergy ι (bufferTime n) f ≤
      ENNReal.ofReal (2 * C * bufferTime n)) (p : ι) :
    MemLp (euclideanDerivative ι f p) 2 (euclideanLaw ι) := by
  have hc : Continuous (euclideanDerivative ι f p) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable
    (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun X => sq_nonneg _)).mp
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ X, ENNReal.ofReal (∑ q : ι,
        ‖euclideanDerivative ι f q X‖ ^ 2) ∂euclideanLaw ι := by
      apply lintegral_mono
      intro X
      apply ENNReal.ofReal_le_ofReal
      exact Finset.single_le_sum (fun q _ => sq_nonneg ‖euclideanDerivative ι f q X‖)
        (Finset.mem_univ p)
    _ ≤ ENNReal.ofReal C := smooth_gaussian_gradient_lintegral_le hf C hb
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem smooth_gaussian_gradient_norm_le {ι : Type} [Fintype ι] [DecidableEq ι] {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, gaussianIncrementEnergy ι (bufferTime n) f ≤
      ENNReal.ofReal (2 * C * bufferTime n))
    (hd : ∀ p, MemLp (euclideanDerivative ι f p) 2 (euclideanLaw ι)) :
    ∑ p : ι, ‖(hd p).toLp (euclideanDerivative ι f p)‖ ^ 2 ≤ C := by
  have hi (p : ι) : Integrable (fun X => ‖euclideanDerivative ι f p X‖ ^ 2)
      (euclideanLaw ι) :=
    (memLp_two_iff_integrable_sq_norm (hd p).aestronglyMeasurable).mp (hd p)
  have he : (∑ p : ι, ‖(hd p).toLp (euclideanDerivative ι f p)‖ ^ 2) =
      ∫ X, ∑ p : ι, ‖euclideanDerivative ι f p X‖ ^ 2 ∂euclideanLaw ι := by
    simp_rw [OAI.HardSphere.norm_sq_toLp_eq_integral]
    exact (integral_finsetSum _ (fun p _ => hi p)).symm
  rw [he]
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ fun p _ => hi p)
    (Eventually.of_forall fun X => Finset.sum_nonneg fun p _ => sq_nonneg _)]
  exact smooth_gaussian_gradient_lintegral_le hf C hb


end SFLean.Full.W.HFKA01
