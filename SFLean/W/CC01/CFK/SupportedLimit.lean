module

public import SFLean.W.CC01.CFK.Continuity
public import OAI.Analysis.HardSphere.Geometry.NormSqLpIntegral

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.CC01.CFK

theorem supported_toLp_tendsto {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {S : Set α} (hS : MeasurableSet S)
    (hfin : μ S ≠ ⊤) {F : ι → α → ℂ} {f : α → ℂ}
    (hF : ∀ t, MemLp (F t) 2 μ) (hf : MemLp f 2 μ) (C : ℝ)
    (hFb : ∀ t x, ‖F t x‖ ≤ C) (hfb : ∀ x, ‖f x‖ ≤ C)
    (hFz : ∀ t x, x ∉ S → F t x = 0) (hfz : ∀ x, x ∉ S → f x = 0)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) l (𝓝 (f x))) :
    Tendsto (fun t => (hF t).toLp (F t)) l (𝓝 (hf.toLp f)) := by
  let b := S.indicator (fun _ : α => (2 * C) ^ 2)
  have hb : Integrable b μ := (integrable_indicator_iff hS).mpr (integrableOn_const hfin)
  have H : Tendsto (fun t => ∫ x, ‖F t x - f x‖ ^ 2 ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence b
      (l := l) (F := fun t x => ‖F t x - f x‖ ^ 2) (f := fun _ => (0 : ℝ))
      (Filter.Eventually.of_forall fun t => ((hF t).aestronglyMeasurable.sub
        hf.aestronglyMeasurable).norm.pow 2) ?_ hb ?_
    · simpa only [integral_zero] using h
    · apply Filter.Eventually.of_forall
      intro t
      apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ S
      · rw [show b x = (2 * C) ^ 2 from indicator_of_mem hx _]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by linarith [hFb t x, hfb x])
      · simp only [b, indicator_of_notMem hx, hFz t x hx, hfz x hx, sub_self,
          norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), le_refl]
    · filter_upwards [ht] with x hx
      simpa using ((hx.sub (tendsto_const_nhds (x := f x))).norm.pow 2)
  rw [tendsto_iff_dist_tendsto_zero]
  have hsq (t : ι) : dist ((hF t).toLp (F t)) (hf.toLp f) ^ 2 =
      ∫ x, ‖F t x - f x‖ ^ 2 ∂μ := by
    rw [dist_eq_norm, ← MemLp.toLp_sub (hF t) hf]
    exact OAI.HardSphere.norm_sq_toLp_eq_integral _
  simpa only [Function.comp_def, ← hsq, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp H

end SFLean.Full.W.CC01.CFK
