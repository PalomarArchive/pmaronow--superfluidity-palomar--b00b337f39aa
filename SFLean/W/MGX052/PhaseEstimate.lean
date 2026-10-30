module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

namespace SFLean.Full.W.MGX052

theorem norm_add_sq_le_two (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have ht := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

theorem damped_phase_energy (a b z : ℂ) (hz : ‖z‖ = 1) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖star z * a - b‖ ^ 2 ≤
      2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * r * (star a * z * b).re) := by
  have hc : |(star a * z * b).re| ≤ ‖a‖ * ‖b‖ := by
    simpa [norm_mul, hz] using Complex.abs_re_le_norm (star a * z * b)
  have hsq := sq_nonneg (‖a‖ - ‖b‖)
  have hid : ‖star z * a - b‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star a * z * b).re := by
    have hi : inner ℂ (star z * a) b = star a * z * b := by
      simp only [RCLike.inner_apply, starRingEnd_apply, star_mul, star_star]
      ring
    rw [norm_sub_sq (𝕜 := ℂ), norm_mul, norm_star, hz, one_mul, hi, RCLike.re_to_complex]
    ring
  rw [hid]
  rcases abs_le.mp hc with ⟨hlo, hhi⟩
  by_cases h : 0 ≤ (star a * z * b).re
  · have hm := mul_nonneg (sub_nonneg.mpr hr1) h
    nlinarith
  · have hm := mul_nonpos_of_nonneg_of_nonpos hr0 (le_of_not_ge h)
    nlinarith

theorem damped_phase_reflection (a b : ℂ) (θ r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖a - b‖ ^ 2 ≤
      4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 -
        2 * (star a * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * b).re) +
      2 * θ ^ 2 * ‖a‖ ^ 2 := by
  let z := Complex.exp (Complex.I * (θ : ℂ))
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
  have hchord : ‖1 - star z‖ ≤ |θ| := by
    calc
      ‖1 - star z‖ = ‖star z - 1‖ := norm_sub_rev _ _
      _ = ‖star (z - 1)‖ := by simp
      _ = ‖z - 1‖ := norm_star _
      _ ≤ |θ| := Real.norm_exp_I_mul_ofReal_sub_one_le
  have hchord2 : ‖1 - star z‖ ^ 2 ≤ θ ^ 2 := by
    have hs := (sq_le_sq₀ (norm_nonneg (1 - star z)) (abs_nonneg θ)).2 hchord
    simpa only [sq_abs] using hs
  have hs := norm_add_sq_le_two ((1 - star z) * a) (star z * a - b)
  have heq : (1 - star z) * a + (star z * a - b) = a - b := by ring
  rw [heq, norm_mul, mul_pow] at hs
  have he := damped_phase_energy a b z hz r hr0 hr1
  have hm := mul_le_mul_of_nonneg_right hchord2 (sq_nonneg ‖a‖)
  have hre : (star a * ((r : ℂ) * z) * b).re = r * (star a * z * b).re := by
    have h : star a * ((r : ℂ) * z) * b = (r : ℂ) * (star a * z * b) := by ring
    rw [h]
    simp
  change _ ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star a * ((r : ℂ) * z) * b).re) + _
  rw [hre]
  nlinarith only [hs, he, hm]

end SFLean.Full.W.MGX052
