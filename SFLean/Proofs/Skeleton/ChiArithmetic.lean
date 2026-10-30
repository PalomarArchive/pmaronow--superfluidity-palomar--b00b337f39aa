module

public import SFLean.Statements.Skeleton.Nodes

@[expose] public section

noncomputable section
open MeasureTheory Filter Real
namespace SFLean.Skeleton

/-! ### Prop. 10.1: the χ² arithmetic and the temperature step -/

/-- `C_*/(mK) + (1-1/m) C_× η_loc / K ≤ C♯ D^{-1/4}/K` with `η_loc = 4 C_int C_t D^{-1/4}` and
`C♯ = 4 C_int C_t (M C_* + C_×)`, given `m ≥ D^{1/4}/(4 C_int M C_t)` and `m ≥ 1`. -/
theorem chi_bound {Cs Cx Cint Ct M D m K : ℝ} (hCs : 0 ≤ Cs) (hCx : 0 ≤ Cx) (hCint : 0 < Cint)
    (hCt : 0 < Ct) (hM : 0 < M) (hD : 0 < D) (hK : 0 < K) (hm1 : 1 ≤ m)
    (hm : D ^ (1 / 4 : ℝ) / (4 * Cint * M * Ct) ≤ m) :
    Cs / (m * K) + (1 - 1 / m) * (Cx * (4 * Cint * (Ct * D ^ (-(1 / 4) : ℝ)))) / K ≤
      4 * Cint * Ct * (M * Cs + Cx) * D ^ (-(1 / 4) : ℝ) / K := by
  have hq : 0 < D ^ (1 / 4 : ℝ) := rpow_pos_of_pos hD _
  have hneg : D ^ (-(1 / 4) : ℝ) = (D ^ (1 / 4 : ℝ))⁻¹ := rpow_neg hD.le _
  have hmpos : 0 < m := by linarith
  have h1 : Cs / m ≤ 4 * Cint * M * Ct * Cs * D ^ (-(1 / 4) : ℝ) := by
    rw [hneg, div_le_iff₀ hmpos]
    rw [div_le_iff₀ (by positivity)] at hm
    have : Cs * D ^ (1 / 4 : ℝ) ≤ Cs * (m * (4 * Cint * M * Ct)) := by gcongr
    calc Cs = Cs * D ^ (1 / 4 : ℝ) * (D ^ (1 / 4 : ℝ))⁻¹ := by field_simp
      _ ≤ Cs * (m * (4 * Cint * M * Ct)) * (D ^ (1 / 4 : ℝ))⁻¹ := by gcongr
      _ = 4 * Cint * M * Ct * Cs * (D ^ (1 / 4 : ℝ))⁻¹ * m := by ring
  have h2 : (1 - 1 / m) ≤ 1 := by have : 0 ≤ 1 / m := by positivity
                                  linarith
  have h2' : 0 ≤ 1 - 1 / m := by rw [sub_nonneg, div_le_one hmpos]; exact hm1
  have hX : 0 ≤ Cx * (4 * Cint * (Ct * D ^ (-(1 / 4) : ℝ))) := by positivity
  have h3 : (1 - 1 / m) * (Cx * (4 * Cint * (Ct * D ^ (-(1 / 4) : ℝ)))) ≤
      Cx * (4 * Cint * (Ct * D ^ (-(1 / 4) : ℝ))) := by nlinarith
  set X := Cx * (4 * Cint * (Ct * D ^ (-(1 / 4) : ℝ)))
  have hsum : Cs / m + (1 - 1 / m) * X ≤ 4 * Cint * Ct * (M * Cs + Cx) * D ^ (-(1 / 4) : ℝ) := by
    have hX' : X = 4 * Cint * Ct * Cx * D ^ (-(1 / 4) : ℝ) := by simp only [X]; ring
    rw [hX'] at h3
    nlinarith [h1, h3]
  have e : Cs / (m * K) + (1 - 1 / m) * X / K = (Cs / m + (1 - 1 / m) * X) / K := by
    field_simp
  rw [e]; gcongr


/-- The divergence comparison node. -/
theorem node_chi_arithmetic : NodeChiArithmeticStatement := @chi_bound

end SFLean.Skeleton
