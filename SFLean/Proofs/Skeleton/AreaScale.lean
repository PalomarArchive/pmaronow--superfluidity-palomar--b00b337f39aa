module

public import SFLean.Statements.Skeleton.Nodes

@[expose] public section

noncomputable section
open MeasureTheory Filter Real
namespace SFLean.Skeleton

/-- Cor. 11.8, the last step: `H ≥ 128 → ⌊H/64⌋ ≥ H/128`, and `(H/128)²/1000 = c_g H²`. -/
theorem nH_bound {H : ℕ} (hH : 128 ≤ H) :
    (H : ℝ) / 128 ≤ ((H / 64 : ℕ) : ℝ) ∧ ((H : ℝ) / 128) ^ 2 / 1000 = 2⁻¹ ^ 14 * 10⁻¹ ^ 3 * H ^ 2 := by
  constructor
  · have h1 : ((H / 64 : ℕ) : ℝ) * 64 + 64 > H := by
      have := Nat.lt_div_mul_add (a := H) (b := 64) (by norm_num)
      exact_mod_cast (by omega : (H / 64) * 64 + 64 > H)
    have h2 : (128 : ℝ) ≤ H := by exact_mod_cast hH
    nlinarith
  · ring


/-- The polygon scale node. -/
theorem node_area_scale : NodeAreaScaleStatement := @nH_bound

end SFLean.Skeleton
