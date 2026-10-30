module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Port of L4 probe P1, manuscript edaf382. -/

open Real

namespace SFLean.Normal.Numerics

/-- `e^{0.143} ≤ 1.1538`, by the Taylor bound `Real.exp_bound'` with four terms. -/
theorem exp_0143_le : Real.exp 0.143 ≤ 1.1538 := by
  have h := Real.exp_bound' (x := 0.143) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  refine h.trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- Paper: `e^{0.143ε} ≤ 1 + 0.143 e^{0.143} ε ≤ 1 + 0.165 ε` for `ε ∈ [0,1]`. -/
theorem exp_small_first (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Real.exp (0.143 * ε) ≤ 1 + 0.143 * Real.exp 0.143 * ε := by
  set x := 0.143 * ε with hx
  have hx0 : 0 ≤ x := by positivity
  have h2 : Real.exp x ≤ 1 + x * Real.exp x := by
    have h := Real.add_one_le_exp (-x)
    have hpos := Real.exp_pos x
    have hmul : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have h3 : Real.exp x ≤ Real.exp 0.143 := Real.exp_le_exp.mpr (by rw [hx]; nlinarith)
  calc Real.exp x ≤ 1 + x * Real.exp x := h2
    _ ≤ 1 + x * Real.exp 0.143 := by gcongr
    _ = 1 + 0.143 * Real.exp 0.143 * ε := by rw [hx]; ring

theorem exp_small_second (ε : ℝ) (h0 : 0 ≤ ε) :
    1 + 0.143 * Real.exp 0.143 * ε ≤ 1 + 0.165 * ε := by
  have := exp_0143_le
  nlinarith

/-- `26 (1+e^{-1})/(1-e^{-1})^3 ≤ 140.9`. -/
theorem lattice_const : 26 * (1 + Real.exp (-1)) / (1 - Real.exp (-1)) ^ 3 ≤ 140.9 := by
  have he : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
  have h1 := Real.exp_one_gt_d9
  have hq0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hq : Real.exp (-1) ≤ 0.3679 := by
    rw [he]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hr : (0.6321 : ℝ) ≤ 1 - Real.exp (-1) := by linarith
  have hr3 : (0.6321 : ℝ) ^ 3 ≤ (1 - Real.exp (-1)) ^ 3 := pow_le_pow_left₀ (by norm_num) hr 3
  have hpos : 0 < (1 - Real.exp (-1)) ^ 3 := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith

theorem const_190 : (1.342 : ℝ) * 140.9 < 190 := by norm_num

/-- `36 π √2 < 160`. -/
theorem pi_sqrt2 : 36 * π * Real.sqrt 2 < 160 := by
  have hpi := Real.pi_lt_d4
  have hs : Real.sqrt 2 < 1.41422 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hpi0 : 0 < π := Real.pi_pos
  nlinarith

/-- `2^{1/6} ≤ 1.1225`. -/
theorem two_rpow_sixth : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 1.1225 := by
  have h0 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  rw [← pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num : (6 : ℕ) ≠ 0)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `(38/3) 2^{1/6} / (1 - 1.6·10⁻⁴) ≤ 14.3`. -/
theorem exponent_const :
    (38 / 3 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 6) / (1 - 1.6e-4) ≤ 14.3 := by
  have := two_rpow_sixth
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-- `4 √190 < 57`. -/
theorem four_sqrt_190 : 4 * Real.sqrt 190 < 57 := by
  have : Real.sqrt 190 < 14.25 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- `(1+ε)^{1/2} ≥ 1 + (√2 - 1) ε` on `[0,1]`. -/
theorem sqrt_one_add_ge (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    1 + (Real.sqrt 2 - 1) * ε ≤ (1 + ε) ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs15 : Real.sqrt 2 ≤ 1.5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  apply Real.le_sqrt_of_sq_le
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))
    (sub_nonneg.mpr hs15)]

/-- `(1-x)^{-1} ≤ 1 + 0.00017 ε` when `0 ≤ x ≤ 1.6·10⁻⁴ ε` and `ε ∈ [0,1]`. -/
theorem inv_one_sub_le (ε x : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hx0 : 0 ≤ x)
    (hx : x ≤ 1.6e-4 * ε) : (1 - x)⁻¹ ≤ 1 + 0.00017 * ε := by
  have hx1 : x < 1 := by nlinarith
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- The product step `(1+0.00017ε)(1+0.165ε) ≤ 1 + 0.17ε`. -/
theorem product_step (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 + 0.00017 * ε) * (1 + 0.165 * ε) ≤ 1 + 0.17 * ε := by nlinarith

end SFLean.Normal.Numerics

namespace SFLean.Normal
/-- P1 discharges the complete rational-constant node. -/
theorem node_n7a : NodeN7aStatement := by
  refine ⟨Numerics.lattice_const, Numerics.const_190, Numerics.pi_sqrt2,
    Numerics.exponent_const, Numerics.four_sqrt_190, ?_⟩
  intro ε h0 h1
  exact ⟨(Numerics.exp_small_first ε h0 h1).trans (Numerics.exp_small_second ε h0),
    Numerics.sqrt_one_add_ge ε h0 h1,
    fun x hx0 hx => Numerics.inv_one_sub_le ε x h0 h1 hx0 hx,
    Numerics.product_step ε h0 h1⟩
end SFLean.Normal
