module

public import SFLean.W.THW076.SmoothDomain
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section

noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology ContDiff Convolution

namespace SFLean.Full.W.ACAL40

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

def mollified (φ : ContDiffBump (0 : E)) (f : E → ℝ) : E → ℝ :=
  φ.normed μ ⋆[lsmul ℝ ℝ, μ] f

theorem mollified_smooth (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    (hf : Continuous f) : ContDiff ℝ ∞ (mollified μ φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed hf.locallyIntegrable

theorem mollified_integrable (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    (hf : Continuous f) (x : E) :
    Integrable (fun y => φ.normed μ y * f (x - y)) μ :=
  (φ.continuous_normed.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed.mul_right

theorem mollified_bound (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    (_hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x : E) :
    |mollified μ φ f x| ≤ M := by
  change ‖∫ y, φ.normed μ y * f (x - y) ∂μ‖ ≤ M
  calc
    _ ≤ ∫ y, φ.normed μ y * M ∂μ := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const M)
      exact Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hM _) (φ.nonneg_normed y)
    _ = M := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem mollified_lipschitz (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) : LipschitzWith K (mollified μ φ f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  change ‖(∫ z, φ.normed μ z * f (x - z) ∂μ) -
    ∫ z, φ.normed μ z * f (y - z) ∂μ‖ ≤ _
  rw [← integral_sub (mollified_integrable μ φ hf.continuous x)
    (mollified_integrable μ φ hf.continuous y)]
  calc
    _ ≤ ∫ z, φ.normed μ z * ((K : ℝ) * dist x y) ∂μ := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
      exact Eventually.of_forall fun z => by
        rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed z)]
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed z)
        have h := hf.dist_le_mul (x - z) (y - z)
        rw [dist_sub_right] at h
        simpa only [dist_eq_norm] using h
    _ = (K : ℝ) * dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem mollified_fderiv (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) (x : E) :
    fderiv ℝ (mollified μ φ f) x =
      ∫ y, φ.normed μ y • fderiv ℝ f (x - y) ∂μ := by
  have hm : AEStronglyMeasurable (fun y => φ.normed μ y • fderiv ℝ f (x - y)) μ :=
    φ.continuous_normed.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hd : ∀ᵐ y ∂μ, DifferentiableAt ℝ f (x - y) :=
    (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf.ae_differentiableAt
  have hh := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun x y => φ.normed μ y * f (x - y))
    (F' := fun y => φ.normed μ y • fderiv ℝ f (x - y))
    (s := univ) (bound := fun y => φ.normed μ y * (K : ℝ))
    (by simp) (fun z _ => (φ.continuous_normed.mul
      (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (mollified_integrable μ φ hf.continuous x) hm
    (Eventually.of_forall fun y z _ => by
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y)]
      calc
        _ ≤ φ.normed μ y * ((K : ℝ) * ‖z - x‖) := by
          apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed y)
          have h := hf.dist_le_mul (z - y) (x - y)
          rw [dist_sub_right] at h
          simpa only [dist_eq_norm] using h
        _ = _ := by ring)
    (φ.integrable_normed.mul_const K)
    (hd.mono fun y hy => by
      convert (hy.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).const_mul
        (φ.normed μ y) using 1 <;> simp)
  exact hh.2.fderiv

theorem locallyIntegrable_fderiv {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) : LocallyIntegrable (fderiv ℝ f) μ := by
  apply MemLp.locallyIntegrable (p := ∞) _ le_top
  exact memLp_top_of_bound (measurable_fderiv ℝ f).aestronglyMeasurable K
    (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hf)

theorem mollified_fderiv_tendsto {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {φ : ℕ → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    (hr : ∀ n, (φ n).rOut ≤ 2 * (φ n).rIn) :
    ∀ᵐ x ∂μ, Tendsto (fun n => fderiv ℝ (mollified μ (φ n) f) x)
      atTop (𝓝 (fderiv ℝ f x)) := by
  simpa only [mollified_fderiv μ _ hf, convolution, lsmul_apply] using
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ
      (Eventually.of_forall hr) (locallyIntegrable_fderiv μ hf)

end SFLean.Full.W.ACAL40
