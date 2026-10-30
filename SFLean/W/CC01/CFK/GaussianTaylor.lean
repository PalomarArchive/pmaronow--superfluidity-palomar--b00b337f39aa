module

public import SFLean.W.CC01.CFK.TaylorTwo
public import SFLean.W.CC01.CFK.GaussianMoments

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CC01.CFK

def generatorTime (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem generatorTime_pos (n : ℕ) : 0 < generatorTime n := by unfold generatorTime; positivity

theorem generatorTime_le_one (n : ℕ) : generatorTime n ≤ 1 := by
  unfold generatorTime
  apply (div_le_one (by positivity)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem generatorTime_tendsto : Tendsto generatorTime atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def gaussianCentered (N : ℕ) (f : Ambient N → ℂ) (X : Ambient N) (t : ℝ)
    (Z : Ambient N) : ℂ :=
  t⁻¹ • (f (X + Real.sqrt (2 * t) • Z) - f X - Real.sqrt (2 * t) • fderiv ℝ f X Z)

theorem gaussian_shift_integrable {N : ℕ} {f : Ambient N → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (X : Ambient N) (r : ℝ) :
    Integrable (fun Z => f (X + r • Z)) (stdGaussian (Ambient N)) := by
  obtain ⟨C, _, hb⟩ := (hc.isCompact_range hf.continuous).isBounded.exists_pos_norm_le
  have hshift : Continuous (fun Z : Ambient N => X + r • Z) := by fun_prop
  have hfun : Continuous (fun Z : Ambient N => f (X + r • Z)) := hf.continuous.comp hshift
  exact Integrable.of_bound hfun.aestronglyMeasurable C
    (Eventually.of_forall fun Z => hb _ ⟨X + r • Z, rfl⟩)

theorem gaussianCentered_integral {N : ℕ} {f : Ambient N → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (X : Ambient N) (t : ℝ) :
    (∫ Z, gaussianCentered N f X t Z ∂stdGaussian (Ambient N)) =
      t⁻¹ • (freeAverage N t f X - f X) := by
  have hi := gaussian_shift_integrable hf hc X (Real.sqrt (2 * t))
  have hlin : Integrable (fun Z => fderiv ℝ f X Z) (stdGaussian (Ambient N)) :=
    (fderiv ℝ f X).integrable_comp IsGaussian.integrable_id
  have hconst : Integrable (fun _ : Ambient N => f X) (stdGaussian (Ambient N)) := integrable_const _
  have hsub : Integrable (fun Z => f (X + Real.sqrt (2 * t) • Z) - f X)
      (stdGaussian (Ambient N)) := hi.sub hconst
  have hsmul : Integrable (fun Z => Real.sqrt (2 * t) • fderiv ℝ f X Z)
      (stdGaussian (Ambient N)) := Integrable.fun_smul (Real.sqrt (2 * t)) hlin
  simp only [gaussianCentered]
  rw [integral_smul, integral_sub hsub hsmul,
    integral_sub hi hconst, integral_smul, gaussian_linear_mean,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    smul_zero, sub_zero, ← freeAverage_eq_gaussian N t f hf.continuous.measurable X]

theorem gaussianCentered_bound {N : ℕ} {f : Ambient N → ℂ} (C : ℝ)
    (hb : ∀ X h : Ambient N, ‖f (X + h) - f X - fderiv ℝ f X h‖ ≤ C * ‖h‖^2)
    (X Z : Ambient N) (t : ℝ) (ht : 0 < t) :
    ‖gaussianCentered N f X t Z‖ ≤ 2 * C * ‖Z‖^2 := by
  have hs : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have H := hb X (Real.sqrt (2 * t) • Z)
  rw [map_smul] at H
  rw [gaussianCentered, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ t⁻¹ * (C * ‖Real.sqrt (2 * t) • Z‖^2) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp

theorem gaussianCentered_tendsto {N : ℕ} {f : Ambient N → ℂ}
    (hf : ContDiff ℝ ∞ f) (X Z : Ambient N) :
    Tendsto (fun n => gaussianCentered N f X (generatorTime n) Z) atTop
      (𝓝 (hessianDiagonal N f X Z)) := by
  let r (n : ℕ) := Real.sqrt (2 * generatorTime n)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (2 * 0)).comp (generatorTime_tendsto.const_mul 2)
  have hp (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (mul_pos (by norm_num) (generatorTime_pos n))
  have H := (tendsto_const_nhds (x := (2 : ℝ))).smul (line_second_quotient hf X Z r hr hp)
  have he (n : ℕ) : (2 : ℝ) • (((r n)^2)⁻¹ •
      (f (X + r n • Z) - f X - r n • fderiv ℝ f X Z)) =
      gaussianCentered N f X (generatorTime n) Z := by
    rw [smul_smul]
    have hsq : (r n)^2 = 2 * generatorTime n := Real.sq_sqrt (by
      exact mul_nonneg (by norm_num) (generatorTime_pos n).le)
    have hh : (2 : ℝ) * ((r n)^2)⁻¹ = (generatorTime n)⁻¹ := by rw [hsq]; field_simp
    rw [hh]
    rfl
  simpa only [he, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using H

theorem gaussian_hessian_mean {N : ℕ} {f : Ambient N → ℂ}
    (hf : ContDiff ℝ ∞ f) (X : Ambient N) :
    (∫ Z, hessianDiagonal N f X Z ∂stdGaussian (Ambient N)) = -negativeLaplacian N f X := by
  change (∫ Z, (fderiv ℝ (fderiv ℝ f) X) Z Z ∂stdGaussian (Ambient N)) = _
  rw [gaussian_bilinear_trace]
  simp only [negativeLaplacian, Pi.neg_apply, Finset.sum_apply, neg_neg]
  apply Finset.sum_congr rfl
  intro p _
  exact (derivative_twice_eq_hessian hf p X).symm

theorem free_generator_tendsto {N : ℕ} {f : Ambient N → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (X : Ambient N) :
    Tendsto (fun n => (generatorTime n)⁻¹ • (f X - freeAverage N (generatorTime n) f X))
      atTop (𝓝 (negativeLaplacian N f X)) := by
  obtain ⟨C, _, hb⟩ := compact_first_remainder_bound hf hc
  have H := tendsto_integral_filter_of_dominated_convergence
    (fun Z : Ambient N => 2 * C * ‖Z‖^2) (μ := stdGaussian (Ambient N))
    (F := fun n Z => gaussianCentered N f X (generatorTime n) Z)
    (f := hessianDiagonal N f X)
    (Eventually.of_forall fun n => (by
      apply Continuous.aestronglyMeasurable
      unfold gaussianCentered
      fun_prop))
    (Eventually.of_forall fun n => Eventually.of_forall fun Z =>
      gaussianCentered_bound C hb X Z _ (generatorTime_pos n))
    ((gaussian_norm_sq_integrable N).const_mul (2 * C))
    (Eventually.of_forall fun Z => gaussianCentered_tendsto hf X Z)
  rw [gaussian_hessian_mean hf X] at H
  have Hn := H.neg
  simp only [gaussianCentered_integral hf hc, ← smul_neg, neg_sub, neg_neg] at Hn
  exact Hn

theorem free_generator_bound {N : ℕ} {f : Ambient N → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → ∀ X : Ambient N,
      ‖t⁻¹ • (f X - freeAverage N t f X)‖ ≤ M := by
  obtain ⟨C, hC, hb⟩ := compact_first_remainder_bound hf hc
  refine ⟨2 * C * ∫ Z : Ambient N, ‖Z‖^2 ∂stdGaussian (Ambient N),
    mul_nonneg (by positivity) (integral_nonneg fun Z => sq_nonneg _), ?_⟩
  intro t ht X
  have H := norm_integral_le_of_norm_le ((gaussian_norm_sq_integrable N).const_mul (2 * C))
    (Eventually.of_forall fun Z => gaussianCentered_bound C hb X Z t ht)
  rw [gaussianCentered_integral hf hc, integral_const_mul] at H
  simpa only [norm_smul, norm_sub_rev] using H

end SFLean.Full.W.CC01.CFK
