module

public import SFLean.W.UFK25S.TaylorTwo
public import SFLean.W.HFKA01.GaussianMoment

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP
open SFLean.Full.W.HFKA01
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK25S

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def freeAverage (ι : Type) [Fintype ι] [DecidableEq ι]
    (t : ℝ) (f : Euclidean ι → ℂ) (X : Euclidean ι) : ℂ :=
  ∫ Z, f (X + Real.sqrt (2 * t) • Z) ∂stdGaussian (Euclidean ι)

theorem gaussian_linear_mean (A : Euclidean ι →L[ℝ] ℂ) :
    (∫ Z, A Z ∂stdGaussian (Euclidean ι)) = 0 := by
  rw [A.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]

theorem gaussian_bilinear_trace (ι : Type) [Fintype ι] [DecidableEq ι] (B : Euclidean ι →L[ℝ] Euclidean ι →L[ℝ] ℂ) :
    (∫ Z, B Z Z ∂stdGaussian (Euclidean ι)) =
      ∑ p : ι, B (EuclideanSpace.basisFun (ι) ℝ p)
        (EuclideanSpace.basisFun (ι) ℝ p) := by
  classical
  let e := EuclideanSpace.basisFun (ι) ℝ
  have he (Z : Euclidean ι) : B Z Z =
      ∑ p : ι, ∑ q : ι, (Z p * Z q) • B (e p) (e q) := by
    calc
      _ = B (∑ p : ι, Z p • e p) (∑ p : ι, Z p • e p) := by
        simpa only [e, EuclideanSpace.basisFun_repr] using
          congrArg (fun Z : Euclidean ι => B Z Z) (e.sum_repr Z).symm
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
  have hi (p q : ι) : Integrable
      (fun Z : Euclidean ι => (Z p * Z q) • B (e p) (e q)) (stdGaussian (Euclidean ι)) :=
    ((gaussian_coordinate_memLp ι p).integrable_mul (gaussian_coordinate_memLp ι q)).smul_const _
  conv_lhs => rw [show (fun Z : Euclidean ι => B Z Z) = _ from funext he]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  simp_rw [integral_finsetSum _ (fun q _ => hi _ q), integral_smul_const,
    gaussian_coordinate_product]
  simp [e]


def gaussianCentered (ι : Type) [Fintype ι] [DecidableEq ι] (f : Euclidean ι → ℂ) (X : Euclidean ι) (t : ℝ)
    (Z : Euclidean ι) : ℂ :=
  t⁻¹ • (f (X + Real.sqrt (2 * t) • Z) - f X - Real.sqrt (2 * t) • fderiv ℝ f X Z)

theorem gaussian_shift_integrable {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (X : Euclidean ι) (r : ℝ) :
    Integrable (fun Z => f (X + r • Z)) (stdGaussian (Euclidean ι)) := by
  obtain ⟨C, _, hb⟩ := (hc.isCompact_range hf.continuous).isBounded.exists_pos_norm_le
  have hshift : Continuous (fun Z : Euclidean ι => X + r • Z) := by fun_prop
  have hfun : Continuous (fun Z : Euclidean ι => f (X + r • Z)) := hf.continuous.comp hshift
  exact Integrable.of_bound hfun.aestronglyMeasurable C
    (Eventually.of_forall fun Z => hb _ ⟨X + r • Z, rfl⟩)

theorem gaussianCentered_integral {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (X : Euclidean ι) (t : ℝ) :
    (∫ Z, gaussianCentered ι f X t Z ∂stdGaussian (Euclidean ι)) =
      t⁻¹ • (freeAverage ι t f X - f X) := by
  have hi := gaussian_shift_integrable hf hc X (Real.sqrt (2 * t))
  have hlin : Integrable (fun Z => fderiv ℝ f X Z) (stdGaussian (Euclidean ι)) :=
    (fderiv ℝ f X).integrable_comp IsGaussian.integrable_id
  have hconst : Integrable (fun _ : Euclidean ι => f X) (stdGaussian (Euclidean ι)) := integrable_const _
  have hsub : Integrable (fun Z => f (X + Real.sqrt (2 * t) • Z) - f X)
      (stdGaussian (Euclidean ι)) := hi.sub hconst
  have hsmul : Integrable (fun Z => Real.sqrt (2 * t) • fderiv ℝ f X Z)
      (stdGaussian (Euclidean ι)) := Integrable.fun_smul (Real.sqrt (2 * t)) hlin
  simp only [gaussianCentered]
  rw [integral_smul, integral_sub hsub hsmul,
    integral_sub hi hconst, integral_smul, gaussian_linear_mean,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    smul_zero, sub_zero]
  rfl

theorem gaussianCentered_bound {f : Euclidean ι → ℂ} (C : ℝ)
    (hb : ∀ X h : Euclidean ι, ‖f (X + h) - f X - fderiv ℝ f X h‖ ≤ C * ‖h‖^2)
    (X Z : Euclidean ι) (t : ℝ) (ht : 0 < t) :
    ‖gaussianCentered ι f X t Z‖ ≤ 2 * C * ‖Z‖^2 := by
  have hs : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have H := hb X (Real.sqrt (2 * t) • Z)
  rw [map_smul] at H
  rw [gaussianCentered, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ t⁻¹ * (C * ‖Real.sqrt (2 * t) • Z‖^2) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp

theorem gaussianCentered_tendsto {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (X Z : Euclidean ι) :
    Tendsto (fun n => gaussianCentered ι f X (SFLean.Full.Contrib.HFKA.bufferTime n) Z) atTop
      (𝓝 (hessianDiagonal ι f X Z)) := by
  let r (n : ℕ) := Real.sqrt (2 * SFLean.Full.Contrib.HFKA.bufferTime n)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (2 * 0)).comp (bufferTime_tendsto.const_mul 2)
  have hp (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (mul_pos (by norm_num) (bufferTime_pos n))
  have H := (tendsto_const_nhds (x := (2 : ℝ))).smul (line_second_quotient hf X Z r hr hp)
  have he (n : ℕ) : (2 : ℝ) • (((r n)^2)⁻¹ •
      (f (X + r n • Z) - f X - r n • fderiv ℝ f X Z)) =
      gaussianCentered ι f X (SFLean.Full.Contrib.HFKA.bufferTime n) Z := by
    rw [smul_smul]
    have hsq : (r n)^2 = 2 * SFLean.Full.Contrib.HFKA.bufferTime n := Real.sq_sqrt (by
      exact mul_nonneg (by norm_num) (bufferTime_pos n).le)
    have hh : (2 : ℝ) * ((r n)^2)⁻¹ = (SFLean.Full.Contrib.HFKA.bufferTime n)⁻¹ := by rw [hsq]; field_simp
    rw [hh]
    rfl
  simpa only [he, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using H

theorem gaussian_hessian_mean {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (X : Euclidean ι) :
    (∫ Z, hessianDiagonal ι f X Z ∂stdGaussian (Euclidean ι)) = -negativeLaplacian ι f X := by
  change (∫ Z, (fderiv ℝ (fderiv ℝ f) X) Z Z ∂stdGaussian (Euclidean ι)) = _
  rw [gaussian_bilinear_trace]
  simp only [negativeLaplacian, Pi.neg_apply, Finset.sum_apply, neg_neg]
  apply Finset.sum_congr rfl
  intro p _
  exact (derivative_twice_eq_hessian hf p X).symm

theorem free_generator_tendsto {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (X : Euclidean ι) :
    Tendsto (fun n => (SFLean.Full.Contrib.HFKA.bufferTime n)⁻¹ • (f X - freeAverage ι (SFLean.Full.Contrib.HFKA.bufferTime n) f X))
      atTop (𝓝 (negativeLaplacian ι f X)) := by
  obtain ⟨C, _, hb⟩ := compact_first_remainder_bound hf hc
  have H := tendsto_integral_filter_of_dominated_convergence
    (fun Z : Euclidean ι => 2 * C * ‖Z‖^2) (μ := stdGaussian (Euclidean ι))
    (F := fun n Z => gaussianCentered ι f X (SFLean.Full.Contrib.HFKA.bufferTime n) Z)
    (f := hessianDiagonal ι f X)
    (Eventually.of_forall fun n => (by
      apply Continuous.aestronglyMeasurable
      unfold gaussianCentered
      fun_prop))
    (Eventually.of_forall fun n => Eventually.of_forall fun Z =>
      gaussianCentered_bound C hb X Z _ (bufferTime_pos n))
    ((gaussian_norm_sq_integrable ι).const_mul (2 * C))
    (Eventually.of_forall fun Z => gaussianCentered_tendsto hf X Z)
  rw [gaussian_hessian_mean hf X] at H
  have Hn := H.neg
  simp only [gaussianCentered_integral hf hc, ← smul_neg, neg_sub, neg_neg] at Hn
  exact Hn

theorem free_generator_bound {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → ∀ X : Euclidean ι,
      ‖t⁻¹ • (f X - freeAverage ι t f X)‖ ≤ M := by
  obtain ⟨C, hC, hb⟩ := compact_first_remainder_bound hf hc
  refine ⟨2 * C * ∫ Z : Euclidean ι, ‖Z‖^2 ∂stdGaussian (Euclidean ι),
    mul_nonneg (by positivity) (integral_nonneg fun Z => sq_nonneg _), ?_⟩
  intro t ht X
  have H := norm_integral_le_of_norm_le ((gaussian_norm_sq_integrable ι).const_mul (2 * C))
    (Eventually.of_forall fun Z => gaussianCentered_bound C hb X Z t ht)
  rw [gaussianCentered_integral hf hc, integral_const_mul] at H
  simpa only [norm_smul, norm_sub_rev] using H

end SFLean.Full.W.UFK25S
