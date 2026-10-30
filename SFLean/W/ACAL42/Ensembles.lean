module

public import SFLean.W.ACAL42.Weights

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.ACAL42
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem expOnScalar_norm_sq_ae {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Scalar g j) :
    ∀ᵐ X ∂configLaw g j,
      ‖THW076.expOnScalar hG u X‖^2 = Real.exp (2 * G X) * ‖u X‖^2 := by
  filter_upwards [THW076.expOnScalar_coe hG u] with X hX
  rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  norm_num

theorem tilted_ensemble_kernel {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (gamma : State g j) (v : ℕ → Jet g j) (M : ℝ)
    (hv : ∀ k, (v k).1 = THW076.expOnScalar hG (gamma.vector k).1) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel (⟨fun k => gamma.weight k / M, v⟩ : State g j) X Y =
        (Real.exp (G X) : ℂ) * stateKernel gamma X Y * (Real.exp (G Y) : ℂ) /
          (M : ℂ) := by
  have hval (k : ℕ) : (v k).1 =ᵐ[configLaw g j]
      fun X => (Real.exp (G X) : ℂ) * (gamma.vector k).1 X := by
    rw [hv k]
    exact THW076.expOnScalar_coe hG _
  filter_upwards [ae_all_iff.mpr hval] with X hX
  filter_upwards [ae_all_iff.mpr hval] with Y hY
  change (∑' k, ((gamma.weight k / M : ℝ) : ℂ) * (v k).1 X * star ((v k).1 Y)) = _
  calc
    _ = ∑' k, ((Real.exp (G X) : ℂ) *
        ((gamma.weight k : ℂ) * (gamma.vector k).1 X * star ((gamma.vector k).1 Y)) *
        (Real.exp (G Y) : ℂ)) / (M : ℂ) := by
      apply tsum_congr
      intro k
      rw [hX k, hY k]
      simp only [Complex.ofReal_div, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [tsum_div_const, tsum_mul_right, tsum_mul_left]
      rfl

theorem gradient_integral_eq {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u v : Scalar g j)
    (hv : v = THW076.expOnScalar hG u) :
    (∫ X, gradientSq G X * ‖v X‖^2 ∂configLaw g j) =
      ∫ X, gradientSq G X * Real.exp (2 * G X) * ‖u X‖^2 ∂configLaw g j := by
  rw [hv]
  apply integral_congr_ae
  filter_upwards [expOnScalar_norm_sq_ae hG u] with X hX
  rw [hX, mul_assoc]

theorem gradient_expect_of_ensemble {g : Geometry} {r : ℝ} {j : ℕ}
    {G : Config j → ℝ} (hG : multiplierValid g j G)
    {gamma sigma : State g j} (hsigma : stateValid r univ sigma)
    (v : ℕ → Jet g j) {M : ℝ} (hM : 0 < M)
    (ha : ∀ k, 0 ≤ gamma.weight k)
    (hv : ∀ k, (v k).1 = THW076.expOnScalar hG (gamma.vector k).1)
    (hlaw : positionLaw sigma =
      positionLaw (⟨fun k => gamma.weight k / M, v⟩ : State g j)) :
    expect sigma (gradientSq G) =
      (∑' k, gamma.weight k *
        ∫ X, gradientSq G X * Real.exp (2 * G X) * ‖(gamma.vector k).1 X‖^2
          ∂configLaw g j) / M := by
  let rho : State g j := ⟨fun k => gamma.weight k / M, v⟩
  obtain ⟨C, _, hC⟩ := gradient_bound hG
  have hi := ((THW023.StateLawStatement_holds _ _ _ _ _ hsigma).2
    (gradientSq G) (THW076.gradientSq_measurable G) ⟨C, hC⟩).1
  change positionLaw sigma = positionLaw rho at hlaw
  rw [hlaw, THW023.positionLaw_eq_sum] at hi
  unfold expect
  rw [hlaw, THW023.positionLaw_eq_sum, integral_sum_measure hi]
  calc
    _ = ∑' k, (gamma.weight k / M) *
        ∫ X, gradientSq G X * Real.exp (2 * G X) * ‖(gamma.vector k).1 X‖^2
          ∂configLaw g j := by
      apply tsum_congr
      intro k
      rw [THW023.componentLaw_integral rho k (div_nonneg (ha k) hM.le) _
        (THW076.bounded_weight_integrable (v k).1 (THW076.gradientSq_measurable G) hC)]
      change (gamma.weight k / M) * _ = _
      rw [gradient_integral_eq hG _ _ (hv k)]
    _ = _ := by
      simp_rw [div_mul_eq_mul_div]
      rw [tsum_div_const]

end SFLean.Full.W.ACAL42
