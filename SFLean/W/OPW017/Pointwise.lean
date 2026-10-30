module

public import SFLean.Full.Operators.Foundation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW017

open SFLean.Full.Operators

theorem cross3_norm_sq (v w : R3) :
    ‖cross3 v w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - (∑ c, v c * w c) ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  simpa only [cross3, WithLp.ofLp_toLp, dotProduct, pow_two, mul_comm] using
    cross_dot_cross v w v w

theorem cross3_norm_sq_le (n y : R3) (hn : ‖n‖ = 1) :
    ‖cross3 n y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [cross3_norm_sq, hn]
  nlinarith [sq_nonneg (∑ c, n c * y c)]

theorem angular_coefficient_sum {N : ℕ} {U : Set R3} {a : ℝ}
    (n center : R3) (R : ℝ) (hR : 0 ≤ R) (hn : ‖n‖ = 1)
    (hU : ∀ x ∈ U, ‖x - center‖ ≤ R) {X : Ambient N}
    (hX : X ∈ containerAllowed N U a) :
    (∑ p : Direction N, (cross3 n (position X p.1 - center) p.2) ^ 2) ≤
      (N : ℝ) * R ^ 2 := by
  calc
    _ = ∑ j : Fin N, ‖cross3 n (position X j - center)‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      congr 1
      ext j
      simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _j : Fin N, R ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact (cross3_norm_sq_le n _ hn).trans (by
        nlinarith [hU (position X j) (hX.1 j), norm_nonneg (position X j - center)])
    _ = _ := by simp

theorem young_coefficient (ε b c d : ℝ) (hε : 0 < ε) :
    b * |c| * d ≤ ε * d ^ 2 + c ^ 2 / (4 * ε) * b ^ 2 := by
  apply (mul_le_mul_iff_right₀ (show 0 < 4 * ε by positivity)).mp
  have hs := sq_nonneg (2 * ε * d - b * |c|)
  have habs : |c| ^ 2 = c ^ 2 := sq_abs c
  field_simp
  nlinarith

theorem angularIntegrand_norm_le {N : ℕ} {U : Set R3} {a : ℝ}
    (n center : R3) (R : ℝ) (hR : 0 ≤ R) (hn : ‖n‖ = 1)
    (hU : ∀ x ∈ U, ‖x - center‖ ≤ R) (u : ContainerJet N)
    (ε : ℝ) (hε : 0 < ε) (X : Ambient N)
    (hz : X ∉ containerAllowed N U a → scalar u X = 0) :
    ‖angularIntegrand n center u u X‖ ≤
      ε * (∑ p : Direction N, ‖gradient u p X‖ ^ 2) +
        (N : ℝ) * R ^ 2 / (4 * ε) * ‖scalar u X‖ ^ 2 := by
  by_cases hX : X ∈ containerAllowed N U a
  · calc
      ‖angularIntegrand n center u u X‖ ≤
          ‖scalar u X‖ * ∑ p : Direction N,
            |cross3 n (position X p.1 - center) p.2| * ‖gradient u p X‖ := by
        unfold angularIntegrand
        rw [norm_mul, norm_star]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_sum_le _ _).trans_eq (by simp)
      _ = ∑ p : Direction N,
          ‖scalar u X‖ * |cross3 n (position X p.1 - center) p.2| *
            ‖gradient u p X‖ := by
        simp only [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ p : Direction N, (ε * ‖gradient u p X‖ ^ 2 +
          (cross3 n (position X p.1 - center) p.2) ^ 2 / (4 * ε) *
            ‖scalar u X‖ ^ 2) := by
        exact Finset.sum_le_sum fun p _ => young_coefficient ε _ _ _ hε
      _ = ε * (∑ p : Direction N, ‖gradient u p X‖ ^ 2) +
          (∑ p : Direction N, (cross3 n (position X p.1 - center) p.2) ^ 2) /
            (4 * ε) * ‖scalar u X‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.sum_div]
      _ ≤ _ := by
        gcongr
        exact angular_coefficient_sum n center R hR hn hU hX
  · simp only [angularIntegrand, hz hX, star_zero, zero_mul, norm_zero]
    positivity

end SFLean.Full.W.OPW017
