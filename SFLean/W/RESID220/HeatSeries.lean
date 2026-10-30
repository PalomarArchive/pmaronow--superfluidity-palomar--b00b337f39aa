module

public import SFLean.W.RESID220.Spectral

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID220
open SFLean.Full.Thermal.Energy

theorem heat_pairing_summable {g : Geometry} {j : ℕ}
    {a : ℕ → ℝ} {v : ℕ → Jet g j}
    (ha : Monotone a) (hon : Orthonormal ℂ (fun k => (v k).1))
    (t : ℝ) (ht : 0 ≤ t) (u w : Scalar g j) :
    Summable (fun k => (Real.exp (-t*a k) : ℂ) *
      inner ℂ u (v k).1 * inner ℂ (v k).1 w) := by
  have hs := ((hon.inner_products_summable u).add
    (hon.inner_products_summable w)).mul_left (Real.exp (-t*a 0))
  apply hs.of_norm_bounded
  intro k
  have he : Real.exp (-t*a k) ≤ Real.exp (-t*a 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (ha (Nat.zero_le k)) (neg_nonpos.mpr ht))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_inner_symm u (v k).1]
  calc
    Real.exp (-t*a k) * ‖inner ℂ (v k).1 u‖ * ‖inner ℂ (v k).1 w‖ ≤
        Real.exp (-t*a 0) * (‖inner ℂ (v k).1 u‖ * ‖inner ℂ (v k).1 w‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right he (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ Real.exp (-t*a 0) * (‖inner ℂ (v k).1 u‖^2 + ‖inner ℂ (v k).1 w‖^2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      nlinarith [sq_nonneg (‖inner ℂ (v k).1 u‖ - ‖inner ℂ (v k).1 w‖)]

end SFLean.Full.W.RESID220
