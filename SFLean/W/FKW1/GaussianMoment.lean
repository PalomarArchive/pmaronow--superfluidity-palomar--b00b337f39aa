module

public import SFLean.Full.Contrib.FKW1.Approximation

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FKW1

open SFLean.Full.W.CC01.CFK

/-- The real bilinear covariance identity for the named standard Gaussian. -/
theorem gaussian_real_bilinear_trace (N : ℕ)
    (B : Ambient N →L[ℝ] Ambient N →L[ℝ] ℝ) :
    (∫ Z, B Z Z ∂stdGaussian (Ambient N)) =
      ∑ p : Direction N, B (EuclideanSpace.basisFun (Direction N) ℝ p)
        (EuclideanSpace.basisFun (Direction N) ℝ p) := by
  classical
  let e := EuclideanSpace.basisFun (Direction N) ℝ
  have he (Z : Ambient N) : B Z Z =
      ∑ p : Direction N, ∑ q : Direction N, (Z p * Z q) * B (e p) (e q) := by
    calc
      _ = B (∑ p : Direction N, Z p • e p) (∑ p : Direction N, Z p • e p) := by
        simpa only [e, EuclideanSpace.basisFun_repr] using
          congrArg (fun Z : Ambient N => B Z Z) (e.sum_repr Z).symm
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm, mul_assoc]
  have hi (p q : Direction N) : Integrable
      (fun Z : Ambient N => (Z p * Z q) * B (e p) (e q)) (stdGaussian (Ambient N)) :=
    ((gaussian_coordinate_memLp N p).integrable_mul
      (gaussian_coordinate_memLp N q)).mul_const _
  conv_lhs => rw [show (fun Z : Ambient N => B Z Z) = _ from funext he]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  simp_rw [integral_finsetSum _ (fun q _ => hi _ q), integral_mul_const,
    gaussian_coordinate_product]
  simp [e]

/-- The Gaussian second moment of a real linear differential has the exact gradient constant. -/
theorem gaussian_linear_norm_sq (N : ℕ) (A : Ambient N →L[ℝ] ℂ) :
    (∫ Z, ‖A Z‖ ^ 2 ∂stdGaussian (Ambient N)) =
      ∑ p : Direction N, ‖A (EuclideanSpace.basisFun (Direction N) ℝ p)‖ ^ 2 := by
  let B : Ambient N →L[ℝ] Ambient N →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp A A
  have h (Z : Ambient N) : B Z Z = ‖A Z‖ ^ 2 := by
    simpa only [B, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply] using
      real_inner_self_eq_norm_sq (A Z)
  simpa only [h] using gaussian_real_bilinear_trace N B

theorem gaussian_linear_norm_sq_integrable (N : ℕ) (A : Ambient N →L[ℝ] ℂ) :
    Integrable (fun Z => ‖A Z‖ ^ 2) (stdGaussian (Ambient N)) := by
  apply (gaussian_norm_sq_integrable N).mul_const (‖A‖ ^ 2) |>.mono'
    (A.continuous.norm.pow 2).aestronglyMeasurable
  filter_upwards [] with Z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖A Z‖ ^ 2 ≤ (‖A‖ * ‖Z‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (A.le_opNorm Z)
    _ = ‖Z‖ ^ 2 * ‖A‖ ^ 2 := by ring

theorem gaussian_linear_norm_sq_lintegral (N : ℕ) (A : Ambient N →L[ℝ] ℂ) :
    (∫⁻ Z, ENNReal.ofReal (‖A Z‖ ^ 2) ∂stdGaussian (Ambient N)) =
      ENNReal.ofReal (∑ p : Direction N,
        ‖A (EuclideanSpace.basisFun (Direction N) ℝ p)‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (gaussian_linear_norm_sq_integrable N A) (Eventually.of_forall fun Z => sq_nonneg _),
    gaussian_linear_norm_sq]

end SFLean.Full.W.FKW1
