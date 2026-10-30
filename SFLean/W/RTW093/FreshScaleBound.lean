module

public import SFLean.Full.Routes.Splits
public import SFLean.Full.Routes.DonorProofs

@[expose] public section

namespace SFLean.Full.W.RTW093

open SFLean.Full.Routes

theorem FreshScaleBoundStatement_holds : SFLean.Full.Routes.FreshScaleBoundStatement := by
  intro k l hk hkl
  have hc : 0 < cvel := velocityBounds_proved.1
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl : 0 < (2 : ℝ) ^ l := by positivity
  have hkl' : (k : ℝ) ≤ 4 * (2 : ℝ) ^ l := by exact_mod_cast hkl
  have hpow : (k : ℝ) ^ ((3 : ℝ) / 2) ≤
      (4 : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ l) ^ ((3 : ℝ) / 2) := by
    calc
      _ ≤ (4 * (2 : ℝ) ^ l) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hk'.le hkl' (by norm_num)
      _ = _ := Real.mul_rpow (by norm_num) hl.le
  have hscale : ((2 : ℝ) ^ ((3 : ℝ) * l / 4)) ^ 2 =
      ((2 : ℝ) ^ l) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hfour : ((4 : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (4 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hden : 0 < (2 * cvel) ^ 2 := sq_pos_of_pos (mul_pos (by norm_num) hc)
  have hscale_pos : 0 < ((2 : ℝ) ^ l) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hl _
  have hkpow : 0 < (k : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hk' _
  rw [cdensity, div_pow, hfour, inv_pow,
    mul_pow (2 * cvel) ((2 : ℝ) ^ ((3 : ℝ) * l / 4)), hscale,
    show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hk'.le,
    ← div_eq_mul_inv]
  apply (le_div_iff₀ hkpow).mpr
  rw [mul_comm _ ((k : ℝ) ^ ((3 : ℝ) / 2)), ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (mul_pos hden hscale_pos) hden).mpr
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_right hpow hden.le

end SFLean.Full.W.RTW093
