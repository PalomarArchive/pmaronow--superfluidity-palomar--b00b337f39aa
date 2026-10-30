module

public import SFLean.Statements.Skeleton.Nodes

@[expose] public section

noncomputable section
open MeasureTheory Filter Real
namespace SFLean.Skeleton

/-- The last display of the proof of Thm 1.1: `D^{-3/4}/(16 C♯ δ) ≥ c₁ (ρ_L a³)^{3/8}` with
`c₁ = 1/(16 C♯ δ α₀^{9/8})`, from `0 < D ≤ D_ρ`. -/
theorem final_power {α0 a ρ D Cs δ : ℝ} (hα : 0 < α0) (ha : 0 < a) (hρ : 0 < ρ)
    (hD : 0 < D) (hDle : D ≤ Drho α0 a ρ) (hCs : 0 < Cs) (hδ : 0 < δ) :
    1 / (16 * Cs * δ * α0 ^ (9 / 8 : ℝ)) * (ρ * a ^ 3) ^ (3 / 8 : ℝ)
      ≤ D ^ (-(3 / 4) : ℝ) / (16 * Cs * δ) := by
  have hq : 0 < ρ * a ^ 3 := mul_pos hρ (pow_pos ha 3)
  have hpow : Drho α0 a ρ ^ (-(3 / 4) : ℝ) = (ρ * a ^ 3) ^ (3 / 8 : ℝ) / α0 ^ (9 / 8 : ℝ) := by
    unfold Drho
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hα.le,
      ← Real.rpow_mul hq.le]
    norm_num
    rw [Real.rpow_neg hα.le]; ring
  have hmono : Drho α0 a ρ ^ (-(3 / 4) : ℝ) ≤ D ^ (-(3 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hD hDle (by norm_num)
  rw [hpow] at hmono
  have h16 : 0 < 16 * Cs * δ := by positivity
  rw [le_div_iff₀ h16]
  calc 1 / (16 * Cs * δ * α0 ^ (9 / 8 : ℝ)) * (ρ * a ^ 3) ^ (3 / 8 : ℝ) * (16 * Cs * δ)
      = (ρ * a ^ 3) ^ (3 / 8 : ℝ) / α0 ^ (9 / 8 : ℝ) := by
        field_simp
    _ ≤ D ^ (-(3 / 4) : ℝ) := hmono


/-- The three eighths power node. -/
theorem node_final_power : NodeFinalPowerStatement := @final_power

end SFLean.Skeleton
