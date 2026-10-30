module

public import SFLean.Statements.Skeleton.Nodes

@[expose] public section

noncomputable section
open MeasureTheory Filter Real
namespace SFLean.Skeleton

/-- Prop. 11.9's last line: with `n_β ≥ β/(2δ)` and `H ≥ R_in K`,
`n_β c_g² H⁵ D^{1/4}/C♯ ≥ c♯_Ω D^{1/4} β K⁵`, `c♯_Ω = c_g² R_in⁵/(2 C♯ δ)`. -/
theorem prop119_last {nβ cg H Rin K D β Cs δ : ℝ} (hcg : 0 < cg) (hRin : 0 < Rin) (hK : 0 < K)
    (hD : 0 < D) (hβ : 0 < β) (hCs : 0 < Cs) (hδ : 0 < δ) (hnβ : β / (2 * δ) ≤ nβ)
    (hH : Rin * K ≤ H) :
    cg ^ 2 * Rin ^ 5 / (2 * Cs * δ) * D ^ (1 / 4 : ℝ) * β * K ^ 5 ≤
      nβ * cg ^ 2 * H ^ 5 * D ^ (1 / 4 : ℝ) / Cs := by
  have hq : 0 < D ^ (1 / 4 : ℝ) := rpow_pos_of_pos hD _
  have h5 : (Rin * K) ^ 5 ≤ H ^ 5 := pow_le_pow_left₀ (by positivity) hH 5
  have e : cg ^ 2 * Rin ^ 5 / (2 * Cs * δ) * D ^ (1 / 4 : ℝ) * β * K ^ 5 =
      β / (2 * δ) * cg ^ 2 * (Rin * K) ^ 5 * D ^ (1 / 4 : ℝ) / Cs := by
    field_simp; try ring
  rw [e]
  have : β / (2 * δ) * cg ^ 2 * (Rin * K) ^ 5 * D ^ (1 / 4 : ℝ) ≤ nβ * cg ^ 2 * H ^ 5 * D ^ (1 / 4 : ℝ) := by
    have hb : 0 ≤ β / (2 * δ) := by positivity
    calc β / (2 * δ) * cg ^ 2 * (Rin * K) ^ 5 * D ^ (1 / 4 : ℝ)
        ≤ nβ * cg ^ 2 * (Rin * K) ^ 5 * D ^ (1 / 4 : ℝ) := by gcongr
      _ ≤ nβ * cg ^ 2 * H ^ 5 * D ^ (1 / 4 : ℝ) := by
          have : 0 ≤ nβ := le_trans hb hnβ
          gcongr
  exact div_le_div_of_nonneg_right this hCs.le


/-- The scaled variance comparison node. -/
theorem node_area_variance_arithmetic : NodeAreaVarianceArithmeticStatement := @prop119_last

end SFLean.Skeleton
