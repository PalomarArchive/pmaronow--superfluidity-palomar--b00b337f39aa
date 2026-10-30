module

public import SFLean.W.THW001.Measures

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.THW001

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_smul_restrict (μ : Measure E) (S : Set E)
    (φ : E → ℝ) (hsub : tsupport φ ⊆ S) (v : E → ℂ) :
    (∫ x, φ x • v x ∂μ.restrict S) = ∫ x, φ x • v x ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h)), zero_smul]

theorem smooth_ibp (μ : Measure E) [μ.IsAddHaarMeasure] (S : Set E)
    {φ : E → ℝ} {f : E → ℂ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ S)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (w : E) :
    (∫ x, φ x • fderiv ℝ f x w ∂μ.restrict S) =
      - ∫ x, fderiv ℝ φ x w • f x ∂μ.restrict S := by
  rw [integral_smul_restrict μ S φ hsub,
    integral_smul_restrict μ S (fun x => fderiv ℝ φ x w)
      ((tsupport_fderiv_apply_subset ℝ w).trans hsub)]
  have hφd : Continuous (fun x => fderiv ℝ φ x w) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfd : Continuous (fun x => fderiv ℝ f x w) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    ((hφd.smul hf.continuous).integrable_of_hasCompactSupport
      (hφc.fderiv_apply ℝ w).smul_right)
    ((hφ.continuous.smul hfd).integrable_of_hasCompactSupport hφc.smul_right)
    ((hφ.continuous.smul hf.continuous).integrable_of_hasCompactSupport hφc.smul_right)
    (fun x _ => (hφ.differentiable (by simp)) x)
    (fun x _ => (hf.differentiable (by simp)) x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem inner_toLp_real {μ : Measure E} (φ : E → ℝ)
    (hφ : MemLp (fun x => (φ x : ℂ)) 2 μ) (v : Lp ℂ 2 μ) :
    inner ℂ (hφ.toLp (fun x => (φ x : ℂ))) v = ∫ x, φ x • v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with x hx
  simp only [hx, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem continuous_integral_smul {μ : Measure E} (φ : E → ℝ)
    (hφ : MemLp (fun x => (φ x : ℂ)) 2 μ) :
    Continuous (fun v : Lp ℂ 2 μ => ∫ x, φ x • v x ∂μ) := by
  simp_rw [← inner_toLp_real φ hφ]
  exact continuous_const.inner continuous_id

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_smul_toLp {μ : Measure E} (φ : E → ℝ) {f : E → ℂ}
    (hf : MemLp f 2 μ) :
    (∫ x, φ x • hf.toLp f x ∂μ) = ∫ x, φ x • f x ∂μ := by
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem derivative_limit_zero {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} (hS : IsOpen S) (w : E) (f : ℕ → E → ℂ)
    (hf : ∀ n, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (f n))
    (hfL : ∀ n, MemLp (f n) 2 (μ.restrict S))
    (hdL : ∀ n, MemLp (fun x => fderiv ℝ (f n) x w) 2 (μ.restrict S))
    (v : Lp ℂ 2 (μ.restrict S))
    (h0 : Tendsto (fun n => (hfL n).toLp (f n)) atTop (𝓝 0))
    (h1 : Tendsto (fun n => (hdL n).toLp (fun x => fderiv ℝ (f n) x w))
      atTop (𝓝 v)) : v = 0 := by
  have hloc : LocallyIntegrableOn (fun x => v x) S μ :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp v).locallyIntegrable (by norm_num))
  have hz := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun φ hφ hφc hsub => ?_)
  · apply Lp.ext
    filter_upwards [(ae_restrict_iff' hS.measurableSet).2 hz, Lp.coeFn_zero ℂ 2
      (μ.restrict S)] with x hx hzero
    simp only [hx, hzero, Pi.zero_apply]
  · have hφL : MemLp (fun x => (φ x : ℂ)) 2 (μ.restrict S) :=
      (Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
        (hφc.comp_left (by simp))
    have hφd : Continuous (fun x => fderiv ℝ φ x w) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hφDL : MemLp (fun x => (fderiv ℝ φ x w : ℂ)) 2 (μ.restrict S) :=
      (Complex.continuous_ofReal.comp hφd).memLp_of_hasCompactSupport
        ((hφc.fderiv_apply ℝ w).comp_left (by simp))
    have hibp (n : ℕ) :
        inner ℂ (hφL.toLp (fun x => (φ x : ℂ)))
          ((hdL n).toLp (fun x => fderiv ℝ (f n) x w)) =
        - inner ℂ (hφDL.toLp (fun x => (fderiv ℝ φ x w : ℂ)))
          ((hfL n).toLp (f n)) := by
      rw [inner_toLp_real, inner_toLp_real, integral_smul_toLp, integral_smul_toLp]
      exact smooth_ibp μ S hφ hφc hsub (hf n) w
    have hleft : Tendsto
        (fun n => inner ℂ (hφL.toLp (fun x => (φ x : ℂ)))
          ((hdL n).toLp (fun x => fderiv ℝ (f n) x w))) atTop
        (𝓝 (inner ℂ (hφL.toLp (fun x => (φ x : ℂ))) v)) :=
      tendsto_const_nhds.inner h1
    have hright : Tendsto
        (fun n => - inner ℂ (hφDL.toLp (fun x => (fderiv ℝ φ x w : ℂ)))
          ((hfL n).toLp (f n))) atTop (𝓝 0) := by
      simpa only [inner_zero_right, neg_zero] using
        ((tendsto_const_nhds (x := hφDL.toLp (fun x => (fderiv ℝ φ x w : ℂ)))).inner
          (𝕜 := ℂ) h0).neg
    have heq := tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall
      (fun n => (hibp n).symm)))
    rw [← integral_smul_restrict μ S φ hsub]
    exact (inner_toLp_real φ hφL v).symm.trans heq

end SFLean.Full.W.THW001
