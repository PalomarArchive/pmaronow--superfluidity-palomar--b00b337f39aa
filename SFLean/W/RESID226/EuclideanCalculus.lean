module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import SFLean.W.ARM1801.RawRegularity

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.RESID226

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem integral_fderiv_eq_zero {f : E → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hc : HasCompactSupport f) (v : E) :
    (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : E)
  let T := Metric.closedBall (0 : E) (R + ‖v‖ + 1)
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet
  have hTf : μ T ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have hzero (x : E) (hx : x ∉ T) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      f (x + t • v) - f x = 0 := by
    have hxR : R + ‖v‖ + 1 < ‖x‖ := by
      simpa [T, Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have hxs : x ∉ tsupport f := by
      intro hs
      have hh := hR hs
      simp only [Metric.mem_closedBall, dist_zero_right] at hh
      linarith [norm_nonneg v]
    have hxt : x + t • v ∉ tsupport f := by
      intro hs
      have hh := hR hs
      simp only [Metric.mem_closedBall, dist_zero_right] at hh
      have hn := norm_sub_le (x + t • v) (t • v)
      rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hn
      have hm := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg v)
      linarith
    rw [image_eq_zero_of_notMem_tsupport hxs, image_eq_zero_of_notMem_tsupport hxt, sub_self]
  have hb : Integrable (T.indicator (fun _ : E => (K : ℝ) * ‖v‖)) μ :=
    (integrable_indicator_iff hT).mpr (integrableOn_const hTf)
  have hd : Tendsto
      (fun t : ℝ => ∫ x, t⁻¹ • (f (x + t • v) - f x) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, fderiv ℝ f x v ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (T.indicator (fun _ : E => (K : ℝ) * ‖v‖))
    · filter_upwards with t
      exact ((hf.continuous.comp (continuous_id.add continuous_const)).sub
        hf.continuous).aestronglyMeasurable.const_smul t⁻¹
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ T
      · rw [indicator_of_mem hx, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht.1]
        have hh := hf.norm_sub_le (x + t • v) x
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hh
        calc
          t⁻¹ * ‖f (x + t • v) - f x‖ ≤ t⁻¹ * ((K : ℝ) * (t * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ht.1.le)
          _ = (K : ℝ) * ‖v‖ := by field_simp [ht.1.ne']
      · rw [indicator_of_notMem hx, hzero x hx t ht, smul_zero, norm_zero]
    · exact hb
    · filter_upwards [hf.ae_differentiableAt (μ := μ)] with x hx
      have he : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hx' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hx.hasFDerivAt
      have hh := hx'.comp_hasDerivAt 0 he
      simpa using hh.tendsto_slope_zero_right
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := μ) hc
  have hz (t : ℝ) : (∫ x, t⁻¹ • (f (x + t • v) - f x) ∂μ) = 0 := by
    have hi' : Integrable (fun x => f (x + t • v)) μ := by
      simpa only [Function.comp_def] using
        (measurePreserving_add_right μ (t • v)).integrable_comp_of_integrable hi
    rw [integral_smul, integral_sub hi' hi,
      (measurePreserving_add_right μ (t • v)).integral_comp
        (Homeomorph.addRight (t • v)).measurableEmbedding f, sub_self, smul_zero]
  simp only [hz] at hd
  exact tendsto_nhds_unique hd (tendsto_const_nhds (x := (0 : ℂ)))

omit [FiniteDimensional ℝ E] in
theorem fderiv_integrable {f : E → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hc : HasCompactSupport f) (v : E) :
    Integrable (fun x => fderiv ℝ f x v) μ := by
  have hS : μ (tsupport f) ≠ ⊤ := hc.measure_ne_top
  apply (integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr
    (show IntegrableOn (fun _ : E => (K : ℝ) * ‖v‖) (tsupport f) μ from integrableOn_const hS)
      |>.mono' (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ tsupport f
  · rw [indicator_of_mem hx]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))
  · rw [indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ hx, zero_apply,
      norm_zero]

theorem lipschitz_ibp {f : E → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hc : HasCompactSupport f)
    (φ : E → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (v : E) :
    (∫ x, φ x • fderiv ℝ f x v ∂μ) =
      -(∫ x, fderiv ℝ φ x v • f x ∂μ) := by
  obtain ⟨C, hC⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by simp)
  have hφl := (Complex.isometry_ofReal.lipschitzWith_iff _).mpr hC
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hp : ∃ D : ℝ≥0, LipschitzWith D (fun x => (φ x : ℂ) * f x) := by
    refine ⟨_, ARM1801.bounded_mul_lipschitz (A := Real.toNNReal B)
      (B := Real.toNNReal A) hφl hf ?_ ?_⟩
    · intro x
      simpa using (hB x).trans (Real.le_coe_toNNReal B)
    · intro x
      exact (hA x).trans (Real.le_coe_toNNReal A)
  obtain ⟨D, hD⟩ := hp
  have hpc : HasCompactSupport (fun x => (φ x : ℂ) * f x) :=
    (hφc.comp_left Complex.ofReal_zero).mul_right
  have he : (fun x => fderiv ℝ (fun y => (φ y : ℂ) * f y) x v) =ᵐ[μ]
      fun x => φ x • fderiv ℝ f x v + fderiv ℝ φ x v • f x := by
    filter_upwards [hf.ae_differentiableAt (μ := μ)] with x hx
    have hφx := (hφ.differentiable (by simp)) x
    have hφcx : DifferentiableAt ℝ (fun y => (φ y : ℂ)) x := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.differentiableAt.comp x hφx
    rw [fderiv_fun_mul hφcx hx]
    have hd := congrArg (fun L : E →L[ℝ] ℂ => L v)
      (Complex.ofRealCLM.hasFDerivAt.comp x hφx.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => (φ y : ℂ)) x v = (fderiv ℝ φ x v : ℂ) at hd
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hd]
    simp [Complex.real_smul, mul_comm]
  have hφd : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi := (fderiv_integrable (μ := μ) hf hc v).bdd_smul B hφ.continuous.aestronglyMeasurable
    (Eventually.of_forall hB)
  have hj := (hφd.smul hf.continuous).integrable_of_hasCompactSupport
    (μ := μ) (hφc.fderiv_apply ℝ v).smul_right
  change Integrable (fun x => φ x • fderiv ℝ f x v) μ at hi
  change Integrable (fun x => fderiv ℝ φ x v • f x) μ at hj
  have hz := integral_fderiv_eq_zero (μ := μ) hD hpc v
  rw [integral_congr_ae he, integral_add hi hj] at hz
  exact eq_neg_of_add_eq_zero_left hz

end SFLean.Full.W.RESID226
