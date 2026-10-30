module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RTW014

variable {α : Type*} [MeasurableSpace α]

/-- Clip the Radon–Nikodym derivative to obtain a bound at every point. -/
theorem exists_bounded_density {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν]
    (C : ℝ≥0∞) (hle : μ ≤ C • ν) :
    ∃ f : α → ℝ≥0∞, Measurable f ∧ (∀ x, f x ≤ C) ∧ ν.withDensity f = μ := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  have hb : μ.rnDeriv ν ≤ᵐ[ν] fun _ => C := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν)
    intro s hs hfin
    calc
      ∫⁻ x in s, μ.rnDeriv ν x ∂ν ≤ μ s := Measure.setLIntegral_rnDeriv_le s
      _ ≤ C * ν s := hle s
      _ = ∫⁻ _ in s, C ∂ν := by simp
  refine ⟨fun x => min (μ.rnDeriv ν x) C,
    (μ.measurable_rnDeriv ν).min measurable_const, fun _ => min_le_right _ _, ?_⟩
  calc
    ν.withDensity (fun x => min (μ.rnDeriv ν x) C) = ν.withDensity (μ.rnDeriv ν) := by
      apply withDensity_congr_ae
      filter_upwards [hb] with x hx using min_eq_left hx
    _ = μ := Measure.withDensity_rnDeriv_eq _ _ hac

end SFLean.Full.W.RTW014
