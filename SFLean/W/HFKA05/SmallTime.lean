module

public import SFLean.Full.Contrib.HFKA05.Nodes
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA05

/-- A finite right quotient limit and a bound away from zero give a linear bound
on the entire interval used by the finite-energy predicate. -/
theorem linear_bound_of_quotient_tendsto (f : ℝ → ℝ) (L K : ℝ) (hK : 0 ≤ K)
    (hf : Tendsto (fun t : ℝ => t⁻¹ * f t) (𝓝[>] 0) (𝓝 L))
    (hb : ∀ t : ℝ, 0 < t → t ≤ 1 → |f t| ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → |f t| ≤ C*t := by
  obtain ⟨δ, hδ, hlocal⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf 1 zero_lt_one
  have hdiv : 0 ≤ K / δ := div_nonneg hK hδ.le
  refine ⟨|L| + 1 + K / δ, by positivity, ?_⟩
  intro t ht ht1
  by_cases hsmall : t < δ
  · have h := hlocal (show t ∈ Ioi 0 from ht) (by simpa [Real.dist_eq, abs_of_pos ht])
    have hquot : |t⁻¹ * f t| ≤ |L| + 1 := by
      have htri := abs_add_le (t⁻¹ * f t - L) L
      rw [sub_add_cancel] at htri
      have hab : |t⁻¹ * f t - L| < 1 := by simpa [Real.dist_eq] using h
      linarith
    have hprod := mul_le_mul_of_nonneg_right hquot ht.le
    have heq : |t⁻¹ * f t| * t = |f t| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]
      field_simp
    rw [heq] at hprod
    nlinarith [mul_nonneg hdiv ht.le]
  · have hδt : δ ≤ t := le_of_not_gt hsmall
    have hfar : K ≤ (K / δ) * t := by
      calc
        K = (K / δ) * δ := by field_simp
        _ ≤ (K / δ) * t := mul_le_mul_of_nonneg_left hδt hdiv
    have hnon : 0 ≤ (|L| + 1) * t := by positivity
    nlinarith [hb t ht ht1]

/-- The finite-energy upper bound is stable under an error of order t. -/
theorem energy_bound_iff_of_linear_error (a b : ℝ → ℝ) (n C : ℝ) (hC : 0 ≤ C)
    (herror : ∀ t : ℝ, 0 < t → t ≤ 1 → |a t - b t| ≤ C*t) :
    (∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → n - a t ≤ A*t) ↔
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → n - b t ≤ B*t) := by
  constructor
  · rintro ⟨A, hA, ha⟩
    refine ⟨A+C, add_nonneg hA hC, ?_⟩
    intro t ht ht1
    have h := (abs_le.mp (herror t ht ht1)).2
    have hh := ha t ht ht1
    nlinarith
  · rintro ⟨B, hB, hb⟩
    refine ⟨B+C, add_nonneg hB hC, ?_⟩
    intro t ht ht1
    have h := (abs_le.mp (herror t ht ht1)).1
    have hh := hb t ht ht1
    nlinarith

/-- The derivative of the exact exponential shift in the frozen predicate. -/
theorem one_sub_exp_quotient_tendsto (M : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ * (1 - Real.exp (-M*t))) (𝓝[>] 0) (𝓝 M) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-M*t)) M 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((hasDerivAt_id (0 : ℝ)).const_mul (-M)).exp) using 1 <;> simp [Pi.sub_def]
  simpa using hd.tendsto_slope_zero_right

/-- Shifted and unshifted first variations differ by M times the time-zero mass. -/
theorem shifted_difference_tendsto (a b : ℝ → ℝ) (M L n : ℝ)
    (hd : Tendsto (fun t : ℝ => t⁻¹ * (a t - b t)) (𝓝[>] 0) (𝓝 L))
    (hb : Tendsto b (𝓝[>] 0) (𝓝 n)) :
    Tendsto (fun t : ℝ => t⁻¹ * (a t - Real.exp (-M*t) * b t))
      (𝓝[>] 0) (𝓝 (L + M*n)) := by
  convert hd.add ((one_sub_exp_quotient_tendsto M).mul hb) using 1
  ext t
  ring

end SFLean.Full.W.HFKA05
