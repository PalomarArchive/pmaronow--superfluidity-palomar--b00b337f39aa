module

public import SFLean.W.AMM12.Events

@[expose] public section

noncomputable section
open scoped ENNReal

namespace SFLean.Full.W.AMM12

theorem halfThreshold_gaussian (c t : ℝ) (hc : 0 ≤ c) (ht : 0 < t) (n : ℕ) :
    Real.exp (-c*(halfThreshold n:ℝ)^2/(2*t)) ≤
      Real.exp (-(c/8)*(n:ℝ)^2/t) := by
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff₀ (by positivity : 0 < 2*t) ht).mpr
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (square_le_halfThreshold n) hc) ht.le
  nlinarith

theorem gaussianEnvelope_mono (C C' c c' t : ℝ) (n : ℕ)
    (hC : 0 ≤ C) (hCC : C ≤ C') (hcc : c' ≤ c) (ht : 0 < t) :
    C*t^(-3/2 : ℝ)*Real.exp (-c*(n:ℝ)^2/t) ≤
      C'*t^(-3/2 : ℝ)*Real.exp (-c'*(n:ℝ)^2/t) := by
  have he : Real.exp (-c*(n:ℝ)^2/t) ≤ Real.exp (-c'*(n:ℝ)^2/t) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ ht.le
    exact mul_le_mul_of_nonneg_right (neg_le_neg hcc) (sq_nonneg _)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg ht.le _)) he
    (Real.exp_pos _).le (mul_nonneg (hC.trans hCC) (Real.rpow_nonneg ht.le _))

end SFLean.Full.W.AMM12
