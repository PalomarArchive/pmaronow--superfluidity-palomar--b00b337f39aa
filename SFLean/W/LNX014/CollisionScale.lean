module

public import SFLean.Full.NCRI.BridgeNodes
public import OAI.Analysis.HardSphere.Bridges.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.LNX014

theorem cubic_scale_bound {D : ℝ} (hD : 1 ≤ D) :
    (1+D ^ (1/12 : ℝ))^3 ≤ 8*D ^ (1/4 : ℝ) := by
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hpow : 1 ≤ D ^ (1/12 : ℝ) := Real.one_le_rpow hD (by norm_num)
  have hcube : (D ^ (1/12 : ℝ))^3 = D ^ (1/4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
    norm_num
  calc
    _ ≤ (2*D ^ (1/12 : ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = _ := by rw [mul_pow, hcube]; norm_num

theorem collision_power_identity {D α : ℝ} (hD : 0 < D) :
    (α/D)*D ^ (1/4 : ℝ)/Real.sqrt (D⁻¹/2) =
      Real.sqrt 2*α*D ^ (-(1/4) : ℝ) := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_inv]
  have hp : D ^ (1/4 : ℝ)*Real.sqrt D/D = D ^ (-(1/4) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD, OAI.HardSphere.Bridge.power_div_identity hD]
    norm_num
  calc
    _ = Real.sqrt 2*α*(D ^ (1/4 : ℝ)*Real.sqrt D/D) := by
      field_simp
    _ = _ := by rw [hp]

theorem collision_bound_simplify {D α t Creg K : ℝ}
    (hD : 1 ≤ D) (hα : 0 < α) (ht : 0 < t) (hCreg : 0 ≤ Creg) (hK : 0 ≤ K) :
    2*ENNReal.ofReal (K*(8*Creg*t*(α/D)*(1+1)+
        8*(α/D)*(1+D ^ (1/12 : ℝ))^3/Real.sqrt (D⁻¹/2))) ≤
      ENNReal.ofReal ((32*K*(Creg+8))*α*(t/D+D ^ (-(1/4) : ℝ))) := by
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hnonneg : 0 ≤ K*(8*Creg*t*(α/D)*(1+1)+
      8*(α/D)*(1+D ^ (1/12 : ℝ))^3/Real.sqrt (D⁻¹/2)) := by positivity
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  have htail : (α/D)*(1+D ^ (1/12 : ℝ))^3/Real.sqrt (D⁻¹/2) ≤
      16*α*D ^ (-(1/4) : ℝ) := by
    calc
      _ ≤ (α/D)*(8*D ^ (1/4 : ℝ))/Real.sqrt (D⁻¹/2) := by
        gcongr
        exact cubic_scale_bound hD
      _ = 8*(Real.sqrt 2*α*D ^ (-(1/4) : ℝ)) := by
        rw [show (α/D)*(8*D ^ (1/4 : ℝ))/Real.sqrt (D⁻¹/2) =
          8*((α/D)*D ^ (1/4 : ℝ)/Real.sqrt (D⁻¹/2)) by ring,
          collision_power_identity hDpos]
      _ ≤ _ := by
        have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        nlinarith [mul_nonneg (sub_nonneg.mpr hs)
          (show 0 ≤ α*D ^ (-(1/4) : ℝ) by positivity)]
  have hmul := mul_le_mul_of_nonneg_left htail (show 0 ≤ 16*K by positivity)
  have hmain : 0 ≤ 256*K*α*t/D := by positivity
  have hextra : 0 ≤ 32*K*Creg*α*D ^ (-(1/4) : ℝ) := by positivity
  simp only [div_eq_mul_inv] at hmul hmain ⊢
  nlinarith only [hmul, hmain, hextra]

end SFLean.Full.W.LNX014
