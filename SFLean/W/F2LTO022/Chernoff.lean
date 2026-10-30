module

public import SFLean.Full.Torus.SamplingNodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.F2LTO022
open SFLean.Full.Torus

/-- The Laplace estimate at log 2 implies the printed sampling tail. -/
theorem hypergeometric_chernoff : HypergeometricChernoffStatement := by
  intro hlaplace n M ms hms μ marks f hμ hM hf hmarks hcard huniform
  have : MeasurableSingletonClass (Finset (Fin n)) :=
    ⟨fun U => by rw [hms]; trivial⟩
  let X : Finset (Fin n) → ℝ := fun U => ((U ∩ marks).card : ℝ)
  let F : Finset (Fin n) → ℝ≥0∞ := fun U => ENNReal.ofReal (Real.exp (-Real.log 2 * X U))
  let c : ℝ := Real.exp (Real.log 2 * (f * M / 2))
  have hF : Measurable F := measurable_of_countable _
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hmoment := hlaplace n M hms μ marks f hμ hM hf hmarks hcard huniform
  have hmarkov : μ {U | X U < f * M / 2} ≤
      ENNReal.ofReal c * ∫⁻ U, F U ∂μ := by
    rw [← lintegral_const_mul _ hF]
    apply meas_le_lintegral₀ ((measurable_const.mul hF).aemeasurable)
    intro U hU
    change 1 ≤ ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-Real.log 2 * X U))
    rw [← ENNReal.ofReal_mul hc]
    apply ENNReal.one_le_ofReal.mpr
    change 1 ≤ Real.exp (Real.log 2 * (f * M / 2)) * Real.exp (-Real.log 2 * X U)
    rw [← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have := mul_nonneg hlog (sub_nonneg.mpr hU.le)
    linarith
  have hbase : 0 ≤ 1 - f / 2 := by linarith [hf.2]
  have hpower : (1 - f / 2) ^ M ≤ Real.exp (-(f * M / 2)) := by
    calc
      _ ≤ (Real.exp (-f / 2)) ^ M := by
        apply pow_le_pow_left₀ hbase
        linarith [Real.add_one_le_exp (-f / 2)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    μ {U | ((U ∩ marks).card : ℝ) < f * M / 2} ≤
        ENNReal.ofReal c * ∫⁻ U, F U ∂μ := hmarkov
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal ((1 - f / 2) ^ M) :=
      mul_le_mul_right hmoment _
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-(f * M / 2))) := by
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hpower) _
    _ = ENNReal.ofReal (Real.exp ((Real.log 2 - 1) * (f * M / 2))) := by
      rw [← ENNReal.ofReal_mul hc]
      dsimp [c]
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ ENNReal.ofReal (Real.exp (-f * M / 8)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hlog : Real.log 2 ≤ (3 / 4 : ℝ) := by linarith [Real.log_two_lt_d9]
      have hfm : 0 ≤ f * M := mul_nonneg hf.1.le (Nat.cast_nonneg M)
      nlinarith

end SFLean.Full.W.F2LTO022
