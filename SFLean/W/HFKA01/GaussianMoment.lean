module

public import SFLean.W.HFKA01.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01

theorem gaussian_norm_sq_integrable (ι : Type) [Fintype ι] [DecidableEq ι] :
    Integrable (fun Z : Euclidean ι => ‖Z‖ ^ 2) (stdGaussian (Euclidean ι)) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id

theorem gaussian_coordinate_memLp (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι) :
    MemLp (fun Z : Euclidean ι => Z p) 2 (stdGaussian (Euclidean ι)) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (Euclidean ι))).mono
    (by fun_prop : Continuous (fun Z : Euclidean ι => Z p)).aestronglyMeasurable
    (Eventually.of_forall fun Z => PiLp.norm_apply_le (p := 2) Z p)

theorem gaussian_coordinate_product (ι : Type) [Fintype ι] [DecidableEq ι] (p q : ι) :
    (∫ Z : Euclidean ι, Z p * Z q ∂stdGaussian (Euclidean ι)) = if p = q then 1 else 0 := by
  have h := covarianceBilin_apply (μ := stdGaussian (Euclidean ι)) IsGaussian.memLp_two_id
    (EuclideanSpace.basisFun (ι) ℝ p) (EuclideanSpace.basisFun (ι) ℝ q)
  rw [covarianceBilin_stdGaussian] at h
  have hm : (∫ Z : Euclidean ι, id Z ∂stdGaussian (Euclidean ι)) = 0 := integral_id_stdGaussian
  rw [hm] at h
  have hcoord (p : ι) (Z : Euclidean ι) :
      inner ℝ (EuclideanSpace.basisFun (ι) ℝ p) Z = Z p :=
    EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := ι) Z p
  calc
    _ = ∫ Z : Euclidean ι, inner ℝ (EuclideanSpace.basisFun (ι) ℝ p) Z *
        inner ℝ (EuclideanSpace.basisFun (ι) ℝ q) Z ∂stdGaussian (Euclidean ι) := by
      simp only [hcoord]
    _ = (innerSL ℝ) (EuclideanSpace.basisFun (ι) ℝ p)
        (EuclideanSpace.basisFun (ι) ℝ q) := by
      simpa only [sub_zero] using h.symm
    _ = _ := by
      change inner ℝ (EuclideanSpace.basisFun (ι) ℝ p)
        (EuclideanSpace.basisFun (ι) ℝ q) = _
      rw [hcoord]
      simp [EuclideanSpace.basisFun_apply]



/-- The real bilinear covariance identity for the named standard Gaussian. -/
theorem gaussian_real_bilinear_trace (ι : Type) [Fintype ι] [DecidableEq ι]
    (B : Euclidean ι →L[ℝ] Euclidean ι →L[ℝ] ℝ) :
    (∫ Z, B Z Z ∂stdGaussian (Euclidean ι)) =
      ∑ p : ι, B (EuclideanSpace.basisFun (ι) ℝ p)
        (EuclideanSpace.basisFun (ι) ℝ p) := by
  classical
  let e := EuclideanSpace.basisFun (ι) ℝ
  have he (Z : Euclidean ι) : B Z Z =
      ∑ p : ι, ∑ q : ι, (Z p * Z q) * B (e p) (e q) := by
    calc
      _ = B (∑ p : ι, Z p • e p) (∑ p : ι, Z p • e p) := by
        simpa only [e, EuclideanSpace.basisFun_repr] using
          congrArg (fun Z : Euclidean ι => B Z Z) (e.sum_repr Z).symm
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm, mul_assoc]
  have hi (p q : ι) : Integrable
      (fun Z : Euclidean ι => (Z p * Z q) * B (e p) (e q)) (stdGaussian (Euclidean ι)) :=
    ((gaussian_coordinate_memLp ι p).integrable_mul
      (gaussian_coordinate_memLp ι q)).mul_const _
  conv_lhs => rw [show (fun Z : Euclidean ι => B Z Z) = _ from funext he]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  simp_rw [integral_finsetSum _ (fun q _ => hi _ q), integral_mul_const,
    gaussian_coordinate_product]
  simp [e]

/-- The Gaussian second moment of a real linear differential has the exact gradient constant. -/
theorem gaussian_linear_norm_sq (ι : Type) [Fintype ι] [DecidableEq ι] (A : Euclidean ι →L[ℝ] ℂ) :
    (∫ Z, ‖A Z‖ ^ 2 ∂stdGaussian (Euclidean ι)) =
      ∑ p : ι, ‖A (EuclideanSpace.basisFun (ι) ℝ p)‖ ^ 2 := by
  let B : Euclidean ι →L[ℝ] Euclidean ι →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp A A
  have h (Z : Euclidean ι) : B Z Z = ‖A Z‖ ^ 2 := by
    simpa only [B, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply] using
      real_inner_self_eq_norm_sq (A Z)
  simpa only [h] using gaussian_real_bilinear_trace ι B

theorem gaussian_linear_norm_sq_integrable (ι : Type) [Fintype ι] [DecidableEq ι] (A : Euclidean ι →L[ℝ] ℂ) :
    Integrable (fun Z => ‖A Z‖ ^ 2) (stdGaussian (Euclidean ι)) := by
  apply (gaussian_norm_sq_integrable ι).mul_const (‖A‖ ^ 2) |>.mono'
    (A.continuous.norm.pow 2).aestronglyMeasurable
  filter_upwards [] with Z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖A Z‖ ^ 2 ≤ (‖A‖ * ‖Z‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (A.le_opNorm Z)
    _ = ‖Z‖ ^ 2 * ‖A‖ ^ 2 := by ring

theorem gaussian_linear_norm_sq_lintegral (ι : Type) [Fintype ι] [DecidableEq ι] (A : Euclidean ι →L[ℝ] ℂ) :
    (∫⁻ Z, ENNReal.ofReal (‖A Z‖ ^ 2) ∂stdGaussian (Euclidean ι)) =
      ENNReal.ofReal (∑ p : ι,
        ‖A (EuclideanSpace.basisFun (ι) ℝ p)‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (gaussian_linear_norm_sq_integrable ι A) (Eventually.of_forall fun Z => sq_nonneg _),
    gaussian_linear_norm_sq]


end SFLean.Full.W.HFKA01
