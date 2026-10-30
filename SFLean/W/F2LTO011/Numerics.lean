module

public import SFLean.W.F2LTO011.Geometry

@[expose] public section

noncomputable section

open scoped ENNReal BigOperators

namespace SFLean.Full.W.F2LTO011

def obstacleCoefficient (ell b C : ℝ) : ℝ :=
  16*OAI.HardSphere.Bridge.hitConstant*C*(2*b⁻¹^3/ell+1)+
    256*OAI.HardSphere.Bridge.hitConstant*Real.sqrt 2/ell

theorem obstacleCoefficient_pos {ell b C : ℝ} (hell : 0 < ell) (hb : 0 < b) (hC : 0 ≤ C) :
    0 < obstacleCoefficient ell b C := by
  have hk := OAI.HardSphere.Bridge.hitConstant_pos
  unfold obstacleCoefficient
  positivity

theorem scalar_obstacle_bound {ell b C D α t H m j : ℝ}
    (hell : 0 < ell) (hb : 0 < b) (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hH : 0 ≤ H) (hm : ell*D/2 ≤ m)
    (hj : j ≤ H*D) :
    j*(2*(OAI.HardSphere.Bridge.hitConstant*
      (8*C*t*(α/D)*((b*D^(-(1/3) : ℝ))⁻¹^3+m)+
        8*(α/D)*(1+D^(1/12 : ℝ))^3/Real.sqrt (D⁻¹/2)))) ≤
      obstacleCoefficient ell b C*H*α*(t+D^(-(1/4) : ℝ))*m := by
  let k := OAI.HardSphere.Bridge.hitConstant
  have hk : 0 < k := OAI.HardSphere.Bridge.hitConstant_pos
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hmp : 0 ≤ m := (by positivity : (0 : ℝ) ≤ ell*D/2).trans hm
  have hDle : D ≤ 2*m/ell := by
    apply (le_div_iff₀ hell).mpr
    nlinarith
  have hpack : b⁻¹^3*D+m ≤ (2*b⁻¹^3/ell+1)*m := by
    calc
      _ ≤ b⁻¹^3*(2*m/ell)+m := by gcongr
      _ = _ := by ring
  have hboundary := OAI.HardSphere.Bridge.boundary_ratio_le hD
  have hcoeff : 0 ≤ 16*k*H*α*C*t := by positivity
  have hfirst := mul_le_mul_of_nonneg_left hpack hcoeff
  have hsecond : (16*k*H*α)*D*(D⁻¹*(1+D^(1/12 : ℝ))^3/Real.sqrt (D⁻¹/2)) ≤
      (16*k*H*α)*(2*m/ell)*(8*Real.sqrt 2*D^(-(1/4) : ℝ)) := by
    gcongr
  let A := 16*k*C*(2*b⁻¹^3/ell+1)
  let B := 256*k*Real.sqrt 2/ell
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hd : 0 ≤ D^(-(1/4) : ℝ) := Real.rpow_nonneg hDp.le _
  have hbracket : A*t+B*D^(-(1/4) : ℝ) ≤ (A+B)*(t+D^(-(1/4) : ℝ)) := by
    nlinarith
  calc
    _ ≤ (H*D)*(2*(k*(8*C*t*(α/D)*((b*D^(-(1/3) : ℝ))⁻¹^3+m)+
        8*(α/D)*(1+D^(1/12 : ℝ))^3/Real.sqrt (D⁻¹/2)))) :=
      mul_le_mul_of_nonneg_right hj (by positivity)
    _ = 16*k*H*α*C*t*(b⁻¹^3*D+m)+
        (16*k*H*α)*D*(D⁻¹*(1+D^(1/12 : ℝ))^3/Real.sqrt (D⁻¹/2)) := by
      rw [OAI.HardSphere.Bridge.separation_inverse_cube hDp]
      field_simp
      ring
    _ ≤ 16*k*H*α*C*t*((2*b⁻¹^3/ell+1)*m)+
        (16*k*H*α)*(2*m/ell)*(8*Real.sqrt 2*D^(-(1/4) : ℝ)) := add_le_add hfirst hsecond
    _ = (A*t+B*D^(-(1/4) : ℝ))*(H*α*m) := by dsimp [A,B]; ring
    _ ≤ ((A+B)*(t+D^(-(1/4) : ℝ)))*(H*α*m) :=
      mul_le_mul_of_nonneg_right hbracket (by positivity)
    _ = _ := by unfold obstacleCoefficient; dsimp [A,B,k]; ring

end SFLean.Full.W.F2LTO011
