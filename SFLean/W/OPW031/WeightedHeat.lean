module

public import SFLean.Full.Operators.Heat
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW031

open SFLean.Full.Operators

/-- An exponential series term bounds each nonnegative polynomial weight. -/
theorem polynomial_exponential_bound :
    SFLean.Full.Operators.PolynomialExponentialBoundStatement := by
  intro m t ht
  have ha : 0 < t / 2 := half_pos ht
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  let C : ℝ := (m.factorial : ℝ) / (t / 2) ^ m
  have hC : 0 < C := div_pos hf (pow_pos ha m)
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hp := Real.pow_div_factorial_le_exp ((t / 2) * x) (mul_nonneg ha.le hx) m
  have hpow : x ^ m ≤ C * Real.exp ((t / 2) * x) := by
    have hh := mul_le_mul_of_nonneg_left hp hC.le
    convert hh using 1
    dsimp [C]
    rw [mul_pow]
    field_simp
  calc
    _ ≤ (C * Real.exp ((t / 2) * x)) * Real.exp (-t * x) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = C * Real.exp (-(t / 2) * x) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- A lower bound also controls the absolute weights at negative real levels. -/
theorem absolute_polynomial_exponential_bound (m : ℕ) (c t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, c ≤ x →
      |x| ^ m * Real.exp (-t * x) ≤ C * Real.exp (-(t / 2) * x) := by
  obtain ⟨C, hC, hbound⟩ := polynomial_exponential_bound m t ht
  let B : ℝ := |c| ^ m * Real.exp (-(t / 2) * c)
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg (abs_nonneg c) m) (Real.exp_pos _).le
  refine ⟨C + B, add_pos_of_pos_of_nonneg hC hB, ?_⟩
  intro x hcx
  by_cases hx : 0 ≤ x
  · calc
      _ = x ^ m * Real.exp (-t * x) := by rw [abs_of_nonneg hx]
      _ ≤ C * Real.exp (-(t / 2) * x) := hbound x hx
      _ ≤ (C + B) * Real.exp (-(t / 2) * x) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (Real.exp_pos _).le
  · have habs : |x| ≤ |c| := by
      rw [abs_of_neg (lt_of_not_ge hx)]
      exact (neg_le_neg hcx).trans (neg_le_abs c)
    have hp : |x| ^ m ≤ |c| ^ m := pow_le_pow_left₀ (abs_nonneg x) habs m
    have he : Real.exp (-(t / 2) * x) ≤ Real.exp (-(t / 2) * c) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcx (neg_nonpos.mpr (half_pos ht).le))
    have hb : |x| ^ m * Real.exp (-(t / 2) * x) ≤ B :=
      mul_le_mul hp he (Real.exp_pos _).le (pow_nonneg (abs_nonneg c) m)
    calc
      _ = (|x| ^ m * Real.exp (-(t / 2) * x)) * Real.exp (-(t / 2) * x) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ B * Real.exp (-(t / 2) * x) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ ≤ (C + B) * Real.exp (-(t / 2) * x) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_pos _).le

/-- All absolute polynomial heat weights are finite at every positive time. -/
theorem WeightedHeatFinitenessStatement_holds {J H : Type*}
    [NormedAddCommGroup J] [NormedSpace ℂ J] [NormedAddCommGroup H] :
    SFLean.Full.Operators.WeightedHeatFinitenessStatement (J := J) (H := H) := by
  intro s D q hfinite hlower hheat m t ht
  obtain ⟨c, hc⟩ := hlower
  obtain ⟨C, hC, hbound⟩ := absolute_polynomial_exponential_bound m c t ht
  have hterm (k : ℕ) :
      weightedHeatWeight m t (minmax s D q k) ≤
        ENNReal.ofReal C * heatWeight (t / 2) (minmax s D q k) := by
    simp only [weightedHeatWeight, heatWeight,
      ite_eq_right (hfinite k).2, ite_eq_right (hfinite k).1]
    rw [← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (hbound _ (hc k))
  have hsum : weightedHeatSum s D q m t ≤
      ENNReal.ofReal C * heatSum s D q (t / 2) := by
    simpa only [weightedHeatSum, heatSum, ENNReal.tsum_mul_left] using
      ENNReal.tsum_le_tsum hterm
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hheat (t / 2) (half_pos ht))) hsum

end SFLean.Full.W.OPW031
