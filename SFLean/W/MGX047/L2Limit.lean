module

public import SFLean.W.MGX047.Measurability
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047
open SFLean.Full.Magnetic

theorem norm_toL2_eq_sqrt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℂ) (hf : MemLp f 2 μ) :
    ‖toL2 μ f‖ = Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by
  rw [toL2, dif_pos hf, Lp.norm_toLp]
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  trans (∫ x, ‖f x‖^2 ∂μ)^((2 : ℝ)⁻¹)
  · exact ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg (μ := μ) (fun x : α => sq_nonneg (‖f x‖))) _)
  · simpa only [one_div] using (Real.sqrt_eq_rpow (∫ x, ‖f x‖^2 ∂μ)).symm

theorem tendsto_toL2_zero_of_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (F : ι → α → ℂ) (hmem : ∀ᶠ t in l, MemLp (F t) 2 μ) (C : ℝ)
    (hbound : ∀ᶠ t in l, ∀ᵐ x ∂μ, ‖F t x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) l (𝓝 0)) :
    Tendsto (fun t => toL2 μ (F t)) l (𝓝 0) := by
  have hsq : Tendsto (fun t => ∫ x, ‖F t x‖^2 ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := l) (f := fun _ => (0 : ℝ)) (fun _ => C^2)
      (hmem.mono fun t ht => by
        simpa only [Pi.pow_apply] using ht.aestronglyMeasurable.norm.pow 2) ?_ (integrable_const _) ?_
    · simpa only [integral_zero, Pi.pow_apply] using h
    · filter_upwards [hbound] with t ht
      filter_upwards [ht] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [Pi.pow_apply] using pow_le_pow_left₀ (norm_nonneg (F t x)) hx 2
    · filter_upwards [hlim] with x hx
      simpa using hx.norm.pow 2
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply hsqrt.congr'
  filter_upwards [hmem] with t ht
  exact (norm_toL2_eq_sqrt μ (F t) ht).symm

end SFLean.Full.W.MGX047
