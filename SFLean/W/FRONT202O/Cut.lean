module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Complex.Basic
public import OAI.Analysis.HardSphere.Geometry.NormSqLpIntegral

@[expose] public section

/-! A smooth truncation of the complex plane near zero, with derivative bounds
uniform in the truncation scale, and an L² dominated limit. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.FRONT202O

/-- The bump used for truncation. -/
def cutBump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Smooth cut: zero on the closed unit disc, the identity outside radius two. -/
def cut (w : ℂ) : ℂ := ((1 - cutBump w : ℝ) : ℂ) * w

theorem cut_eq_zero {w : ℂ} (hw : ‖w‖ ≤ 1) : cut w = 0 := by
  have h : cutBump w = 1 :=
    cutBump.one_of_mem_closedBall (by simpa [cutBump, Metric.mem_closedBall] using hw)
  simp [cut, h]

theorem cut_eq_self {w : ℂ} (hw : 2 ≤ ‖w‖) : cut w = w := by
  have h : cutBump w = 0 :=
    cutBump.zero_of_le_dist (by simpa [cutBump, dist_zero_right] using hw)
  simp [cut, h]

theorem norm_cut_le (w : ℂ) : ‖cut w‖ ≤ ‖w‖ := by
  have h0 : 0 ≤ cutBump w := cutBump.nonneg
  have h1 : cutBump w ≤ 1 := cutBump.le_one
  rw [cut, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg w]

theorem contDiff_cut : ContDiff ℝ ∞ cut := by
  unfold cut
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub cutBump.contDiff)).mul contDiff_id

theorem fderiv_cut_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖fderiv ℝ cut w‖ ≤ C := by
  have hc : Continuous (fderiv ℝ cut) := contDiff_cut.continuous_fderiv (by simp)
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C1 1, le_max_of_le_right zero_le_one, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 2
  · exact (hC1 w (by simpa using hw)).trans (le_max_left _ _)
  · have hev : cut =ᶠ[𝓝 w] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (2 : ℝ) < ‖w‖ by linarith)] with z hz
      exact cut_eq_self hz.le
    rw [hev.fderiv_eq, fderiv_id]
    exact (ContinuousLinearMap.norm_id_le).trans (le_max_right _ _)

/-- The cut at scale `ε`. -/
def cutAt (ε : ℝ) (w : ℂ) : ℂ := ε • cut (ε⁻¹ • w)

theorem cutAt_eq_zero {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ‖w‖ ≤ ε) : cutAt ε w = 0 := by
  have h : ‖ε⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    calc ε⁻¹ * ‖w‖ ≤ ε⁻¹ * ε := mul_le_mul_of_nonneg_left hw (inv_pos.mpr hε).le
      _ = 1 := inv_mul_cancel₀ hε.ne'
  rw [cutAt, cut_eq_zero h, smul_zero]

theorem cutAt_eq_self {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : 2 * ε ≤ ‖w‖) : cutAt ε w = w := by
  have h : 2 ≤ ‖ε⁻¹ • w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    calc (2 : ℝ) = ε⁻¹ * (2 * ε) := by field_simp
      _ ≤ ε⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_left hw (inv_pos.mpr hε).le
  rw [cutAt, cut_eq_self h, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]

theorem norm_cutAt_le {ε : ℝ} (hε : 0 < ε) (w : ℂ) : ‖cutAt ε w‖ ≤ ‖w‖ := by
  rw [cutAt, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  calc ε * ‖cut (ε⁻¹ • w)‖ ≤ ε * ‖ε⁻¹ • w‖ :=
        mul_le_mul_of_nonneg_left (norm_cut_le _) hε.le
    _ = ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), ← mul_assoc,
          mul_inv_cancel₀ hε.ne', one_mul]

theorem contDiff_cutAt (ε : ℝ) : ContDiff ℝ ∞ (cutAt ε) := by
  unfold cutAt
  exact (contDiff_cut.comp (contDiff_const_smul ε⁻¹)).const_smul ε

theorem fderiv_cutAt_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ w,
    ‖fderiv ℝ (cutAt ε) w‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := fderiv_cut_bound
  refine ⟨C, hC0, fun ε hε w => ?_⟩
  have hd : HasFDerivAt (cutAt ε)
      (ε • ((fderiv ℝ cut (ε⁻¹ • w)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ))) w := by
    have h1 : HasFDerivAt (fun z : ℂ => ε⁻¹ • z) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id w).const_smul ε⁻¹
    have h2 := ((contDiff_cut.differentiable (by simp)) (ε⁻¹ • w)).hasFDerivAt.comp w h1
    exact h2.const_smul ε
  rw [hd.fderiv]
  calc ‖ε • ((fderiv ℝ cut (ε⁻¹ • w)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ))‖
      ≤ ‖ε‖ * (‖fderiv ℝ cut (ε⁻¹ • w)‖ * ‖ε⁻¹ • ContinuousLinearMap.id ℝ ℂ‖) := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _)
    _ ≤ ε * (C * ε⁻¹) := by
        rw [Real.norm_eq_abs, abs_of_pos hε]
        apply mul_le_mul_of_nonneg_left _ hε.le
        apply mul_le_mul (hC _) _ (norm_nonneg _) hC0
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
        exact (mul_le_of_le_one_right (inv_pos.mpr hε).le ContinuousLinearMap.norm_id_le)
    _ = C := by field_simp

/-- The truncation scales `1/(n+1)`. -/
def cutScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem cutScale_pos (n : ℕ) : 0 < cutScale n := by unfold cutScale; positivity

theorem cutAt_tendsto (w : ℂ) :
    Tendsto (fun n => cutAt (cutScale n) w) atTop (𝓝 w) := by
  by_cases hw : w = 0
  · subst hw
    have h : ∀ n, cutAt (cutScale n) 0 = 0 := fun n =>
      cutAt_eq_zero (cutScale_pos n) (by simpa using (cutScale_pos n).le)
    simp only [h]
    exact tendsto_const_nhds
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hlim : Tendsto (fun n : ℕ => 2 * cutScale n) atTop (𝓝 (2 * 0)) := by
      unfold cutScale
      exact (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul 2
    rw [mul_zero] at hlim
    have hev : ∀ᶠ n in atTop, 2 * cutScale n ≤ ‖w‖ :=
      (hlim.eventually (gt_mem_nhds hpos)).mono fun n hn => hn.le
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    exact (cutAt_eq_self (cutScale_pos n) hn).symm

/-- L² convergence of a sequence dominated by the limit. -/
theorem toLp_tendsto_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℂ} {f : α → ℂ} (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    (hb : ∀ n x, ‖F n x‖ ≤ ‖f x‖)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  let b : α → ℝ := fun x => 4 * ‖f x‖ ^ 2
  have hb' : Integrable b μ :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).const_mul 4
  have H : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence b
      (l := atTop) (F := fun n x => ‖F n x - f x‖ ^ 2) (f := fun _ => (0 : ℝ))
      (Filter.Eventually.of_forall fun n => ((hF n).aestronglyMeasurable.sub
        hf.aestronglyMeasurable).norm.pow 2) ?_ hb' ?_
    · simpa only [integral_zero] using h
    · apply Filter.Eventually.of_forall
      intro n
      apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖F n x - f x‖ ≤ 2 * ‖f x‖ :=
        (norm_sub_le _ _).trans (by linarith [hb n x])
      calc ‖F n x - f x‖ ^ 2 ≤ (2 * ‖f x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = b x := by simp only [b]; ring
    · filter_upwards [ht] with x hx
      simpa using ((hx.sub (tendsto_const_nhds (x := f x))).norm.pow 2)
  rw [tendsto_iff_dist_tendsto_zero]
  have hsq (n : ℕ) : dist ((hF n).toLp (F n)) (hf.toLp f) ^ 2 =
      ∫ x, ‖F n x - f x‖ ^ 2 ∂μ := by
    rw [dist_eq_norm, ← MemLp.toLp_sub (hF n) hf]
    exact OAI.HardSphere.norm_sq_toLp_eq_integral _
  simpa only [Function.comp_def, ← hsq, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp H

end SFLean.Full.W.FRONT202O
