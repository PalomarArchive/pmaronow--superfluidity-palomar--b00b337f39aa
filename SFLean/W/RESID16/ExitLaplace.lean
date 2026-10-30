module

public import SFLean.W.RESID16.ExitTransform
public import SFLean.W.AMM10.Tail
public import SFLean.W.AFC.Gaussian
public import SFLean.Full.Contrib.AMM12.FreeBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID16
open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM10
open SFLean.Full.W.AMM10

/-- The transform optimization with a duration cap of two. -/
theorem chernoff_optimization_two (A b u : ℝ) (k : ℕ)
    (hA : 0 < A) (hb : 0 < b) (hu : 0 < u) (hu2 : u ≤ 2) :
    Real.exp ((b*(k:ℝ)/u)^2*u/2) *
        (A*Real.exp (-b*Real.sqrt ((b*(k:ℝ)/u)^2)))^k ≤
      Real.exp (2*(Real.log A)^2/b^2)*Real.exp (-(b^2/4)*(k:ℝ)^2/u) := by
  have hbu : 0 ≤ b*(k:ℝ)/u := by positivity
  rw [Real.sqrt_sq hbu]
  have hpow : (A*Real.exp (-b*(b*(k:ℝ)/u)))^k =
      Real.exp ((k:ℝ)*(Real.log A-b*(b*(k:ℝ)/u))) := by
    nth_rw 1 [← Real.exp_log hA]
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hb2 : 0 < b^2 := sq_pos_of_pos hb
  have hsquare : 0 ≤ (b^2*(k:ℝ)-2*u*Real.log A)^2 := sq_nonneg _
  have hquad : (k:ℝ)*Real.log A ≤ b^2/4*(k:ℝ)^2/u+(Real.log A)^2/b^2*u := by
    have hnonneg := div_nonneg hsquare
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hu.le) hb2.le)
    have hid : (b^2*(k:ℝ)-2*u*Real.log A)^2/(4*u*b^2) =
        b^2/4*(k:ℝ)^2/u+(Real.log A)^2/b^2*u-(k:ℝ)*Real.log A := by
      field_simp
      ring
    rw [hid] at hnonneg
    linarith
  have hconstant : (Real.log A)^2/b^2*u ≤ 2*(Real.log A)^2/b^2 := by
    have h := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ (Real.log A)^2/b^2 by positivity)
    exact h.trans_eq (by ring)
  have heq : (b*(k:ℝ)/u)^2*u/2 +
      (k:ℝ)*(Real.log A-b*(b*(k:ℝ)/u)) =
      -(b^2/2)*(k:ℝ)^2/u+(k:ℝ)*Real.log A := by
    field_simp
    ring
  rw [heq]
  ring_nf at hquad hconstant ⊢
  linarith

theorem ExitLaplaceExtensionStatement_holds :
    SFLean.Full.Contrib.AMM12.ExitLaplaceExtensionStatement := by
  intro _
  obtain ⟨A, b, hA, hb, hsingle⟩ := single_exit_laplace AFC.GaussianMaximumStatement_holds
  refine ⟨Real.exp (2*(Real.log A)^2/b^2), b^2/4,
    Real.exp_pos _, by positivity, ?_⟩
  intro u k y hu hu2
  have : IsProbabilityMeasure (motion u y) := AFC.motion_probability u y
  by_cases hk : k = 0
  · subst k
    simp only [Nat.zero_le, Set.ofPred_true, measure_univ, Nat.cast_zero,
      zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero, zero_div, Real.exp_zero, mul_one]
    apply ENNReal.one_le_ofReal.mpr
    apply Real.one_le_exp_iff.mpr
    positivity
  · have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let s : ℝ := (b*(k:ℝ)/u)^2
    have hs : 0 < s := sq_pos_of_pos (div_pos (mul_pos hb hkpos) hu)
    have hiterate := exitLaplace_bound s (A*Real.exp (-b*Real.sqrt s))
      (by positivity) (fun v z hv => hsingle s v z hs hv) u k y hu
    calc
      _ ≤ ENNReal.ofReal (Real.exp (s*u/2))*exitLaplaceIntegral s u k y :=
        exit_count_chernoff s u k y hs.le hu.le
      _ ≤ ENNReal.ofReal (Real.exp (s*u/2))*
          ENNReal.ofReal ((A*Real.exp (-b*Real.sqrt s))^k) := by
        gcongr
      _ = ENNReal.ofReal (Real.exp (s*u/2)*(A*Real.exp (-b*Real.sqrt s))^k) := by
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (chernoff_optimization_two A b u k hA hb hu hu2)

end SFLean.Full.W.RESID16
