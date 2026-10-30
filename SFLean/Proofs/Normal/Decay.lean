module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Port of L4 probe P8, manuscript edaf382. -/

open Real Filter Topology

namespace SFLean.Normal.Decay

/-- If `s₁ ≥ c/b` (with `c, b > 0`) and `s₁ ≤ s₂`, then `s₂^c e^{-b s₂} ≤ s₁^c e^{-b s₁}`.
Both bounds of the paper are instances: `(c, b) = (3/2, b/2)` and `(3, b)`. -/
theorem rpow_mul_exp_antitone (c b s₁ s₂ : ℝ) (hc : 0 < c) (hb : 0 < b) (h1 : c / b ≤ s₁)
    (h12 : s₁ ≤ s₂) : s₂ ^ c * Real.exp (-b * s₂) ≤ s₁ ^ c * Real.exp (-b * s₁) := by
  have hs1 : 0 < s₁ := lt_of_lt_of_le (div_pos hc hb) h1
  have hs2 : 0 < s₂ := lt_of_lt_of_le hs1 h12
  -- compare logarithms: c log(s₂/s₁) ≤ c (s₂/s₁ - 1) ≤ b (s₂ - s₁)
  have hlog : Real.log (s₂ / s₁) ≤ s₂ / s₁ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hkey : c * Real.log (s₂ / s₁) ≤ b * (s₂ - s₁) := by
    have : c * (s₂ / s₁ - 1) ≤ b * (s₂ - s₁) := by
      have hcb : c ≤ b * s₁ := by rwa [div_le_iff₀ hb, mul_comm] at h1
      rw [show s₂ / s₁ - 1 = (s₂ - s₁) / s₁ by field_simp]
      rw [mul_div_assoc', div_le_iff₀ hs1]
      nlinarith
    nlinarith
  have hlhs : s₂ ^ c * Real.exp (-b * s₂) = Real.exp (c * Real.log s₂ - b * s₂) := by
    rw [Real.rpow_def_of_pos hs2, ← Real.exp_add]; ring_nf
  have hrhs : s₁ ^ c * Real.exp (-b * s₁) = Real.exp (c * Real.log s₁ - b * s₁) := by
    rw [Real.rpow_def_of_pos hs1, ← Real.exp_add]; ring_nf
  rw [hlhs, hrhs, Real.exp_le_exp]
  rw [Real.log_div hs2.ne' hs1.ne'] at hkey
  linarith

/-- and the bound tends to zero. -/
theorem rpow_mul_exp_tendsto (c b : ℝ) (hb : 0 < b) :
    Tendsto (fun s : ℝ => s ^ c * Real.exp (-b * s)) atTop (𝓝 0) :=
  tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c b hb

end SFLean.Normal.Decay

namespace SFLean.Normal
/-- P8 discharges the decay and antitonicity node. -/
theorem node_n11a : NodeN11aStatement :=
  ⟨Decay.rpow_mul_exp_antitone, Decay.rpow_mul_exp_tendsto⟩
end SFLean.Normal
