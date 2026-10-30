module

public import SFLean.W.UFK25S.GaussianTaylor

@[expose] public section

/-! Second-order Gaussian Taylor limits for smooth functions with a bounded second
derivative on an arbitrary real normed space, along an arbitrary continuous linear image
of the named standard Gaussian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK28O

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA SFLean.Full.W.HFKA

section Line

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The diagonal second derivative of `F` at `X` in direction `Z`. -/
def hess (F : E → ℂ) (X Z : E) : ℂ := fderiv ℝ (fderiv ℝ F) X Z Z

theorem line_deriv {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (X Z : E) (r : ℝ) :
    deriv (fun s : ℝ => F (X + s • Z)) r = fderiv ℝ F (X + r • Z) Z := by
  simpa only [Function.comp_def, id_eq, one_smul] using
    ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id r).smul_const Z |>.const_add X)).deriv

theorem line_second_deriv {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (X Z : E) (r : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => F (X + s • Z)) r = hess F (X + r • Z) Z := by
  have hd := hF.fderiv_right (m := ∞) (by simp)
  have he : deriv (fun s : ℝ => F (X + s • Z)) =
      fun s => fderiv ℝ F (X + s • Z) Z := funext (line_deriv hF X Z)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he]
  have h := (((hd.differentiable (by simp) (X + r • Z)).hasFDerivAt.clm_apply
    (hasFDerivAt_const Z (X + r • Z))).comp_hasDerivAt r
    ((hasDerivAt_id r).smul_const Z |>.const_add X)).deriv
  simpa [hess, Function.comp_def] using h

theorem line_taylor_two {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (X Z : E) (r : ℝ) :
    taylorWithinEval (fun s : ℝ => F (X + s • Z)) 2 univ 0 r =
      F X + r • fderiv ℝ F X Z + (r ^ 2 / 2) • hess F X Z := by
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_one,
    line_deriv hF X Z, line_second_deriv hF X Z, sub_zero, zero_smul, zero_add,
    pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, one_smul, add_zero,
    div_eq_inv_mul]

theorem line_second_quotient {F : E → ℂ} (hF : ContDiff ℝ ∞ F)
    (X Z : E) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hrpos : ∀ n, 0 < r n) :
    Tendsto (fun n => ((r n) ^ 2)⁻¹ •
      (F (X + r n • Z) - F X - r n • fderiv ℝ F X Z)) atTop
      (𝓝 ((1 / 2 : ℝ) • hess F X Z)) := by
  have hs : ContDiff ℝ 2 (fun s : ℝ => F (X + s • Z)) :=
    (hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).of_le (by simp)
  have h := taylor_tendsto (f := fun s : ℝ => F (X + s • Z)) (n := 2) convex_univ
    (mem_univ (0 : ℝ)) hs.contDiffOn
  have hr' : Tendsto r atTop (𝓝[univ] 0) := by simpa only [nhdsWithin_univ] using hr
  have hl := (h.comp hr').add (tendsto_const_nhds (x :=
    (1 / 2 : ℝ) • hess F X Z))
  have he (n : ℕ) :
      ((r n)^2)⁻¹ • (F (X + r n • Z) -
        taylorWithinEval (fun s : ℝ => F (X + s • Z)) 2 univ 0 (r n)) +
          (1 / 2 : ℝ) • hess F X Z =
      ((r n)^2)⁻¹ • (F (X + r n • Z) - F X - r n • fderiv ℝ F X Z) := by
      have hc : ((r n)^2)⁻¹ * ((r n)^2 / 2) = (1 / 2 : ℝ) := by
        field_simp [(hrpos n).ne']
      rw [line_taylor_two hF X Z]
      rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub, smul_sub, smul_sub, smul_sub]
      simp only [smul_smul, hc]
      module
  simpa only [Function.comp_def, sub_zero, zero_add, he] using hl

theorem first_remainder_bound {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (C : ℝ) (hC : 0 ≤ C)
    (hdd : ∀ X, ‖fderiv ℝ (fderiv ℝ F) X‖ ≤ C) (X h : E) :
    ‖F (X + h) - F X - fderiv ℝ F X h‖ ≤ C * ‖h‖ ^ 2 := by
  have hdf := hF.fderiv_right (m := ∞) (by simp)
  have hLip (X Y : E) : ‖fderiv ℝ F Y - fderiv ℝ F X‖ ≤ C * ‖Y - X‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun X _ => hdf.differentiable (by simp) X) (fun X _ => hdd X)
      (mem_univ X) (mem_univ Y)
  let R : E → ℂ := fun Y => F Y - F X - fderiv ℝ F X (Y - X)
  have hR (Y : E) : HasFDerivAt R (fderiv ℝ F Y - fderiv ℝ F X) Y := by
    convert
      (((hF.differentiable (by simp) Y).hasFDerivAt.sub_const (F X)).sub
        ((fderiv ℝ F X).hasFDerivAt.comp Y ((hasFDerivAt_id Y).sub_const X)))
      using 1 <;> simp only [R, Function.comp_def, id_eq,
        ContinuousLinearMap.comp_id]
    funext Z
    rfl
  have H := (convex_segment X (X + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun Y _ => (hR Y).hasFDerivWithinAt)
    (fun Y hY => (hLip X Y).trans (mul_le_mul_of_nonneg_left
      (norm_sub_le_of_mem_segment hY) hC))
    (left_mem_segment ℝ X (X + h)) (right_mem_segment ℝ X (X + h))
  simpa only [R, add_sub_cancel_left, sub_self, map_zero, sub_zero, mul_pow,
    sq, mul_assoc] using H

end Line

section Gaussian

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Gaussian average along `X + sqrt (2t) D Z`, with `Z` the named standard Gaussian. -/
def gaussAverage (D : Euclidean ι →L[ℝ] E) (F : E → ℂ) (X : E) (t : ℝ) : ℂ :=
  ∫ Z, F (X + Real.sqrt (2 * t) • D Z) ∂stdGaussian (Euclidean ι)

def centered (D : Euclidean ι →L[ℝ] E) (F : E → ℂ) (X : E) (t : ℝ) (Z : Euclidean ι) : ℂ :=
  t⁻¹ • (F (X + Real.sqrt (2 * t) • D Z) - F X - Real.sqrt (2 * t) • fderiv ℝ F X (D Z))

theorem shift_integrable {F : E → ℂ} (hF : Continuous F) (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (D : Euclidean ι →L[ℝ] E) (X : E) (r : ℝ) :
    Integrable (fun Z => F (X + r • D Z)) (stdGaussian (Euclidean ι)) :=
  Integrable.of_bound (hF.comp (by fun_prop : Continuous (fun Z => X + r • D Z))).aestronglyMeasurable
    B (Eventually.of_forall fun Z => hB _)

theorem centered_integral {F : E → ℂ} (hF : Continuous F) (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (D : Euclidean ι →L[ℝ] E) (X : E) (t : ℝ) :
    (∫ Z, centered D F X t Z ∂stdGaussian (Euclidean ι)) =
      t⁻¹ • (gaussAverage D F X t - F X) := by
  have hi := shift_integrable hF B hB D X (Real.sqrt (2 * t))
  have hlin : Integrable (fun Z => fderiv ℝ F X (D Z)) (stdGaussian (Euclidean ι)) :=
    ((fderiv ℝ F X).comp D).integrable_comp IsGaussian.integrable_id
  have hconst : Integrable (fun _ : Euclidean ι => F X) (stdGaussian (Euclidean ι)) :=
    integrable_const _
  have hsub : Integrable (fun Z => F (X + Real.sqrt (2 * t) • D Z) - F X)
      (stdGaussian (Euclidean ι)) := hi.sub hconst
  have hsmul : Integrable (fun Z => Real.sqrt (2 * t) • fderiv ℝ F X (D Z))
      (stdGaussian (Euclidean ι)) := Integrable.fun_smul (Real.sqrt (2 * t)) hlin
  have hmean : (∫ Z, fderiv ℝ F X (D Z) ∂stdGaussian (Euclidean ι)) = 0 :=
    UFK25S.gaussian_linear_mean ((fderiv ℝ F X).comp D)
  simp only [centered]
  rw [integral_smul, integral_sub hsub hsmul,
    integral_sub hi hconst, integral_smul, hmean,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    smul_zero, sub_zero]
  rfl

theorem centered_bound {F : E → ℂ} (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ X h : E, ‖F (X + h) - F X - fderiv ℝ F X h‖ ≤ C * ‖h‖^2)
    (D : Euclidean ι →L[ℝ] E) (X : E) (Z : Euclidean ι) (t : ℝ) (ht : 0 < t) :
    ‖centered D F X t Z‖ ≤ 2 * C * ‖D‖^2 * ‖Z‖^2 := by
  have hs : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have H := hb X (Real.sqrt (2 * t) • D Z)
  rw [map_smul] at H
  rw [centered, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have hDZ : ‖D Z‖^2 ≤ ‖D‖^2 * ‖Z‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm Z) 2
  calc
    _ ≤ t⁻¹ * (C * ‖Real.sqrt (2 * t) • D Z‖^2) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = 2 * C * ‖D Z‖^2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    _ ≤ 2 * C * (‖D‖^2 * ‖Z‖^2) := mul_le_mul_of_nonneg_left hDZ (by positivity)
    _ = _ := by ring

theorem centered_tendsto {F : E → ℂ} (hF : ContDiff ℝ ∞ F)
    (D : Euclidean ι →L[ℝ] E) (X : E) (Z : Euclidean ι) :
    Tendsto (fun n => centered D F X (bufferTime n) Z) atTop (𝓝 (hess F X (D Z))) := by
  let r (n : ℕ) := Real.sqrt (2 * bufferTime n)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (2 * 0)).comp (bufferTime_tendsto.const_mul 2)
  have hp (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (mul_pos (by norm_num) (bufferTime_pos n))
  have H := (tendsto_const_nhds (x := (2 : ℝ))).smul
    (line_second_quotient hF X (D Z) r hr hp)
  have he (n : ℕ) : (2 : ℝ) • (((r n)^2)⁻¹ •
      (F (X + r n • D Z) - F X - r n • fderiv ℝ F X (D Z))) =
      centered D F X (bufferTime n) Z := by
    rw [smul_smul]
    have hsq : (r n)^2 = 2 * bufferTime n := Real.sq_sqrt (by
      exact mul_nonneg (by norm_num) (bufferTime_pos n).le)
    have hh : (2 : ℝ) * ((r n)^2)⁻¹ = (bufferTime n)⁻¹ := by rw [hsq]; field_simp
    rw [hh]
    rfl
  simpa only [he, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using H

theorem hess_mean (F : E → ℂ) (D : Euclidean ι →L[ℝ] E) (X : E) :
    (∫ Z, hess F X (D Z) ∂stdGaussian (Euclidean ι)) =
      ∑ p : ι, hess F X (D (EuclideanSpace.basisFun ι ℝ p)) := by
  have h := UFK25S.gaussian_bilinear_trace ι
    ((fderiv ℝ (fderiv ℝ F) X).bilinearComp D D)
  simpa only [ContinuousLinearMap.bilinearComp_apply, hess] using h

theorem generator_tendsto {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (C : ℝ) (hC : 0 ≤ C) (hdd : ∀ X, ‖fderiv ℝ (fderiv ℝ F) X‖ ≤ C)
    (D : Euclidean ι →L[ℝ] E) (X : E) :
    Tendsto (fun n => (bufferTime n)⁻¹ • (F X - gaussAverage D F X (bufferTime n)))
      atTop (𝓝 (-∑ p : ι, hess F X (D (EuclideanSpace.basisFun ι ℝ p)))) := by
  have hb := first_remainder_bound hF C hC hdd
  have H := tendsto_integral_filter_of_dominated_convergence
    (fun Z : Euclidean ι => 2 * C * ‖D‖^2 * ‖Z‖^2) (μ := stdGaussian (Euclidean ι))
    (F := fun n Z => centered D F X (bufferTime n) Z)
    (f := fun Z => hess F X (D Z))
    (Eventually.of_forall fun n => (by
      apply Continuous.aestronglyMeasurable
      unfold centered
      have hc := hF.continuous
      fun_prop))
    (Eventually.of_forall fun n => Eventually.of_forall fun Z =>
      centered_bound C hC hb D X Z _ (bufferTime_pos n))
    ((HFKA01.gaussian_norm_sq_integrable ι).const_mul (2 * C * ‖D‖^2))
    (Eventually.of_forall fun Z => centered_tendsto hF D X Z)
  rw [hess_mean F D X] at H
  have Hn := H.neg
  simp only [centered_integral hF.continuous B hB, ← smul_neg, neg_sub] at Hn
  exact Hn

theorem generator_bound {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (C : ℝ) (hC : 0 ≤ C) (hdd : ∀ X, ‖fderiv ℝ (fderiv ℝ F) X‖ ≤ C)
    (D : Euclidean ι →L[ℝ] E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → ∀ X : E,
      ‖t⁻¹ • (F X - gaussAverage D F X t)‖ ≤ M := by
  have hb := first_remainder_bound hF C hC hdd
  refine ⟨2 * C * ‖D‖^2 * ∫ Z : Euclidean ι, ‖Z‖^2 ∂stdGaussian (Euclidean ι),
    mul_nonneg (by positivity) (integral_nonneg fun Z => sq_nonneg _), ?_⟩
  intro t ht X
  have H := norm_integral_le_of_norm_le
    ((HFKA01.gaussian_norm_sq_integrable ι).const_mul (2 * C * ‖D‖^2))
    (Eventually.of_forall fun Z => centered_bound C hC hb D X Z t ht)
  rw [centered_integral hF.continuous B hB, integral_const_mul] at H
  simpa only [norm_smul, norm_sub_rev] using H

end Gaussian

end SFLean.Full.W.UFK28O
