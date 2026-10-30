module

public import SFLean.W.UFK16S.Evolution

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.UFK16S
open Contrib.HFKA05

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem duhamelAverage_integral_tendsto {P₀ P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP₀ : HeatEvolutionStatement P₀ 0) (hP : HeatEvolutionStatement P M)
    (hM : 0 ≤ M) (B : H →L[ℂ] H) (g : H) :
    Tendsto (fun t : ℝ => ∫ s, HFKA05.duhamelAverage P₀ P B g t s
      ∂Fix2.OP.timeLaw) (𝓝[>] 0) (𝓝 (B g)) := by
  let : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨HFKA.timeLaw_mass⟩
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).mono
      fun _ h => h.le
  have hh := tendsto_integral_filter_of_dominated_convergence
    (μ := Fix2.OP.timeLaw) (l := 𝓝[>] (0 : ℝ))
    (F := HFKA05.duhamelAverage P₀ P B g) (f := fun _ => B g)
    (fun _ => ‖B‖ * Real.exp M * ‖g‖)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (UFK.duhamelAverage_integrable hP₀ hP B g t ht).1)
    (by
      filter_upwards [self_mem_nhdsWithin, ht1] with t ht htt
      exact Eventually.of_forall (HFKA05.duhamelAverage_norm_le hP₀ hP hM B g t ht htt))
    (integrable_const _) (Eventually.of_forall (HFKA05.duhamelAverage_tendsto hP₀ hP B g))
  simpa using hh

omit [CompleteSpace H] in
theorem local_limit_of_quadratic_error (F A : ℝ → H) (b : H) (C : ℝ)
    (hA : Tendsto A (𝓝[>] 0) (𝓝 b))
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖F t - t • A t‖ ≤ C*t^2) :
    Tendsto (fun t : ℝ => t⁻¹ • F t) (𝓝[>] 0) (𝓝 b) := by
  have hn : Tendsto (fun t : ℝ => ‖t⁻¹ • F t - A t‖) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (g := fun t : ℝ => C*t)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, he] with t ht herror
      have heq : t⁻¹ • F t - A t = t⁻¹ • (F t - t • A t) := by
        rw [smul_sub, inv_smul_smul₀ (ne_of_gt ht)]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      calc
        t⁻¹ * ‖F t - t • A t‖ ≤ t⁻¹ * (C*t^2) :=
          mul_le_mul_of_nonneg_left herror (inv_nonneg.mpr ht.le)
        _ = C*t := by field_simp
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht.const_mul C
  have hz : Tendsto (fun t : ℝ => t⁻¹ • F t - A t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hn
  simpa only [sub_add_cancel, zero_add] using hz.add hA

end SFLean.Full.W.UFK16S
