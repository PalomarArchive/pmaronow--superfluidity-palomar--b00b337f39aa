module

public import SFLean.W.RESID04.Rows

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID04

open SFLean.Full.Thermal.Energy

theorem integrable_series_of_norm_integrals {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {F : ℕ → A → ℂ}
    (hi : ∀ n, Integrable (F n) μ)
    (hs : Summable (fun n => ∫ X, ‖F n X‖ ∂μ)) :
    Integrable (fun X => ∑' n, F n X) μ := by
  refine ⟨(AEMeasurable.tsum (fun n => (hi n).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ X, ‖∑' n, F n X‖ₑ ∂μ) ≤ ∫⁻ X, ∑' n, ‖F n X‖ₑ ∂μ :=
      lintegral_mono (fun X => enorm_tsum_le_tsum_enorm)
    _ = ∑' n, ENNReal.ofReal (∫ X, ‖F n X‖ ∂μ) := by
      rw [lintegral_tsum (fun n => (hi n).aestronglyMeasurable.enorm)]
      simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
    _ < ⊤ := hs.tsum_ofReal_lt_top

theorem state_kernel_test_integrable {g : Geometry} {j : ℕ} {τ : State g j}
    (hτ : spectralStateValid τ) (u w : Scalar g j) :
    Integrable (fun P : Config j × Config j => star (u P.1) * stateKernel τ P.1 P.2 * w P.2)
      ((configLaw g j).prod (configLaw g j)) := by
  simpa only [THX002.kernelPairTerm_tsum] using
    integrable_series_of_norm_integrals (THX002.kernelPairTerm_integrable τ u w)
      (THX002.kernelPairTerm_norm_summable hτ u w)

theorem indicator_tests_ae {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (s : Set A) (t : Set B) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμs : μ s ≠ ⊤) (hνt : ν t ≠ ⊤) (f : A × B → ℂ) :
    (fun P : A × B => star ((indicatorConstLp 2 hs hμs (1 : ℂ)) P.1) *
      f P * (indicatorConstLp 2 ht hνt (1 : ℂ)) P.2) =ᵐ[μ.prod ν]
        (s ×ˢ t).indicator f := by
  classical
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hμs) (c := (1 : ℂ))),
    Measure.quasiMeasurePreserving_snd.ae
    (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := ht) (hμs := hνt) (c := (1 : ℂ)))] with P hP hQ
  rw [hP, hQ]
  by_cases hx : P.1 ∈ s <;> by_cases hy : P.2 ∈ t <;> simp [hx, hy]

theorem state_kernel_rectangle {g : Geometry} {j : ℕ} {τ : State g j}
    (hτ : spectralStateValid τ) (s t : Set (Config j))
    (hs : MeasurableSet s) (hμs : configLaw g j s ≠ ⊤)
    (ht : MeasurableSet t) (hμt : configLaw g j t ≠ ⊤) :
    IntegrableOn (fun P : Config j × Config j => stateKernel τ P.1 P.2)
      (s ×ˢ t) ((configLaw g j).prod (configLaw g j)) ∧
    (∫ P in s ×ˢ t, stateKernel τ P.1 P.2 ∂(configLaw g j).prod (configLaw g j)) =
      statePair τ (indicatorConstLp 2 hs hμs (1 : ℂ))
        (indicatorConstLp 2 ht hμt (1 : ℂ)) := by
  have := THX002.configLaw_sigmaFinite g j
  have he := indicator_tests_ae (configLaw g j) (configLaw g j) s t hs ht hμs hμt
    (fun P : Config j × Config j => stateKernel τ P.1 P.2)
  have hi := (state_kernel_test_integrable hτ
    (indicatorConstLp 2 hs hμs (1 : ℂ))
    (indicatorConstLp 2 ht hμt (1 : ℂ))).congr he
  refine ⟨(integrable_indicator_iff (hs.prod ht)).mp hi, ?_⟩
  rw [THX002.statePair_kernel_integral hτ, integral_congr_ae he,
    integral_indicator (hs.prod ht)]

end SFLean.Full.W.RESID04
