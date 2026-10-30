module

public import SFLean.W.LNX040.NormalizerFinite
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.LNX040
open SFLean.Full.NCRI
open SFLean.Full.NCRI.Local

theorem exposedLaw_eq_withDensity (p : Parameters) (hexpose : Measurable (expose p))
    (ν : Measure (Exposed p))
    (hfactor : ∀ f : Exposed p × Marked p → ℝ≥0∞, Measurable f →
      (∫⁻ z, f (expose p z,z) ∂markedSlab p) =
        ∫⁻ E, ∫⁻ z, f (E,z) ∂matchingRaw p E ∂ν) :
    exposedLaw p = ν.withDensity (Xi p) := by
  apply Measure.ext
  intro A hA
  have h := hfactor (fun ez => A.indicator 1 ez.1)
    ((measurable_const.indicator hA).comp measurable_fst)
  have hleft : (∫⁻ z, A.indicator (1 : Exposed p → ℝ≥0∞) (expose p z) ∂markedSlab p) =
      markedSlab p ((expose p) ⁻¹' A) := by
    change (∫⁻ z, ((expose p) ⁻¹' A).indicator 1 z ∂markedSlab p) = _
    simpa only [Pi.one_def, one_mul] using lintegral_indicator_const (hA.preimage hexpose) (1 : ℝ≥0∞)
  have hinner : (fun E => ∫⁻ z : Marked p, A.indicator (1 : Exposed p → ℝ≥0∞) E
      ∂matchingRaw p E) = A.indicator (Xi p) := by
    funext E
    by_cases hE : E ∈ A <;> simp [hE, Xi]
  rw [hleft, hinner, lintegral_indicator hA] at h
  simpa only [exposedLaw, Measure.map_apply hexpose hA,
    withDensity_apply _ hA] using h

/-- A conditional reduction; the three input contracts remain explicit. -/
theorem normalizerPositive_of_factorization
    (hfactor : ReferenceFactorizationStatement) (hborel : MatchingBorelStatement)
    (hallocation : AllocationBorelStatement) : NormalizerPositiveStatement := by
  intro p hs _
  obtain ⟨ν, hν⟩ := hfactor p hs
  have hXi : Measurable (Xi p) := hborel p hs univ MeasurableSet.univ
  rw [exposedLaw_eq_withDensity p (hallocation p hs).2.2.2.1 ν hν]
  apply (ae_withDensity_iff hXi).2
  exact Filter.Eventually.of_forall fun E hE => ⟨pos_iff_ne_zero.mpr hE, Xi_lt_top p E⟩

end SFLean.Full.W.LNX040
