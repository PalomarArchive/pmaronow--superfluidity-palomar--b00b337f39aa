module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Port of L4 probe P7, manuscript edaf382. -/

open Real

namespace SFLean.Normal.Density

theorem lam_cube (β : ℝ) (hβ : 0 ≤ β) : lam β ^ 3 = (4 * Real.pi * β) ^ (3 / 2 : ℝ) := by
  rw [lam, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `ρ_L λ_β³ ≤ (1+ε)^{-1}`. -/
theorem rhoL_lam (ε ρ ρL T : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (hρL0 : 0 ≤ ρL)
    (hρL : ρL ≤ (1 + ε) ^ (1 / 2 : ℝ) * ρ) (hT : (1 + ε) * 4 * π * ρ ^ (2 / 3 : ℝ) ≤ T) :
    ρL * lam T⁻¹ ^ 3 ≤ (1 + ε)⁻¹ := by
  have hpi := Real.pi_pos
  have hThi : 0 < (1 + ε) * 4 * π * ρ ^ (2 / 3 : ℝ) := by positivity
  have hT0 : 0 < T := lt_of_lt_of_le hThi hT
  rw [lam_cube _ (inv_nonneg.mpr hT0.le)]
  have h1 : (4 * π * T⁻¹) ^ (3 / 2 : ℝ) ≤ (4 * π * ((1 + ε) * 4 * π * ρ ^ (2 / 3 : ℝ))⁻¹) ^ (3 / 2 : ℝ) := by
    gcongr
  have h2 : (4 * π * ((1 + ε) * 4 * π * ρ ^ (2 / 3 : ℝ))⁻¹) ^ (3 / 2 : ℝ) =
      (1 + ε) ^ (-(3 / 2) : ℝ) * ρ⁻¹ := by
    have : 4 * π * ((1 + ε) * 4 * π * ρ ^ (2 / 3 : ℝ))⁻¹ = (1 + ε)⁻¹ * (ρ ^ (2 / 3 : ℝ))⁻¹ := by
      field_simp
    rw [this, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_mul hρ.le, Real.rpow_neg (by positivity)]
    norm_num
  have h3 : (1 + ε) ^ (1 / 2 : ℝ) * (1 + ε) ^ (-(3 / 2) : ℝ) = (1 + ε)⁻¹ := by
    rw [← Real.rpow_add (by positivity)]; norm_num; exact Real.rpow_neg_one (1 + ε)
  calc ρL * (4 * π * T⁻¹) ^ (3 / 2 : ℝ)
      ≤ ((1 + ε) ^ (1 / 2 : ℝ) * ρ) * ((1 + ε) ^ (-(3 / 2) : ℝ) * ρ⁻¹) := by
        rw [← h2]; gcongr
    _ = (1 + ε)⁻¹ := by rw [← h3]; field_simp

/-- `36πρ_L a³ ≤ 1.6·10⁻⁴ ε³`. -/
theorem epsEx_le (ε ρ ρL a : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 < ρ) (ha : 0 < a)
    (hρL : ρL ≤ (1 + ε) ^ (1 / 2 : ℝ) * ρ) (hg : ρ * a ^ 3 ≤ (ε / 100) ^ 3) :
    36 * π * ρL * a ^ 3 ≤ 1.6e-4 * ε ^ 3 := by
  have hs : (1 + ε) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]; gcongr; linarith
  have hsq : Real.sqrt 2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have ha3 : 0 < a ^ 3 := by positivity
  have h1 : ρL * a ^ 3 ≤ Real.sqrt 2 * (ρ * a ^ 3) := by
    calc ρL * a ^ 3 ≤ (1 + ε) ^ (1 / 2 : ℝ) * ρ * a ^ 3 := by gcongr
      _ ≤ Real.sqrt 2 * ρ * a ^ 3 := by gcongr
      _ = _ := by ring
  have h2 : 36 * π * Real.sqrt 2 < 160 := by nlinarith [Real.sqrt_nonneg 2]
  have hg0 : 0 < ρ * a ^ 3 := by positivity
  calc 36 * π * ρL * a ^ 3 = 36 * π * (ρL * a ^ 3) := by ring
    _ ≤ 36 * π * (Real.sqrt 2 * (ρ * a ^ 3)) := by gcongr
    _ = (36 * π * Real.sqrt 2) * (ρ * a ^ 3) := by ring
    _ ≤ 160 * (ρ * a ^ 3) := by gcongr
    _ ≤ 160 * (ε / 100) ^ 3 := by gcongr
    _ = 1.6e-4 * ε ^ 3 := by ring

/-- `β ρ_L a = (ρ_L λ³)^{2/3} (ρ_L a³)^{1/3} / (4π)`. -/
theorem beta_rho_a (β ρL a : ℝ) (hβ : 0 < β) (hρL : 0 < ρL) (ha : 0 < a) :
    β * ρL * a = (ρL * lam β ^ 3) ^ (2 / 3 : ℝ) * (ρL * a ^ 3) ^ (1 / 3 : ℝ) / (4 * π) := by
  have hpi := Real.pi_pos
  rw [lam_cube β hβ.le, Real.mul_rpow hρL.le (by positivity), Real.mul_rpow hρL.le (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_natCast a 3, ← Real.rpow_mul ha.le]
  have e1 : ρL ^ (2 / 3 : ℝ) * ρL ^ (1 / 3 : ℝ) = ρL := by
    rw [← Real.rpow_add hρL]; norm_num
  norm_num
  field_simp
  exact e1.symm

end SFLean.Normal.Density

namespace SFLean.Normal
/-- P7 discharges the density arithmetic node. -/
theorem node_n9a : NodeN9aStatement :=
  ⟨Density.rhoL_lam, Density.epsEx_le, Density.beta_rho_a⟩
end SFLean.Normal
