module

public import SFLean.W.ARM1801.NormalizedRegularity
public import SFLean.W.DEDUP06.Measure

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID227
open SFLean.Full.Thermal.Energy

theorem orbital_zero_outside {U : Set Point} {w : Orbital}
    (hw : orbitalValid (.container U) w) {y : Point} (hy : y ∉ U) : w.value y = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hy (hw.2.1.2 h)

theorem raw_zero_outside {U : Set Point} {w : Orbital}
    (hw : orbitalValid (.container U) w) {j : ℕ} (r : ℝ) (X : Config j)
    {y : Point} (hy : y ∉ U) : rawOrbital (.container U) r w X y = 0 := by
  simp [rawOrbital, orbital_zero_outside hw hy]

theorem normalized_zero_outside {U : Set Point} {w : Orbital}
    (hw : orbitalValid (.container U) w) {j : ℕ} (r : ℝ) (X : Config j)
    {y : Point} (hy : y ∉ U) : normalizedOrbital (.container U) r w X y = 0 := by
  simp [normalizedOrbital, raw_zero_outside hw r X hy]

theorem integral_restrict_of_zero_outside {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set Point} (hU : MeasurableSet U) {f : Point → E}
    (hf : ∀ y ∉ U, f y = 0) :
    (∫ y, f y ∂euclideanLaw.restrict U) = ∫ y, f y ∂euclideanLaw := by
  rw [← integral_indicator hU]
  congr 1
  exact indicator_eq_self.2 (by
    intro y hy
    by_contra hn
    exact hy (hf y hn))

theorem integrable_of_restrict_of_zero_outside {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set Point} (hU : MeasurableSet U) {f : Point → E}
    (hf : ∀ y ∉ U, f y = 0) (hi : Integrable f (euclideanLaw.restrict U)) :
    Integrable f euclideanLaw := by
  have he : U.indicator f = f := indicator_eq_self.2 (by
    intro y hy
    by_contra hn
    exact hy (hf y hn))
  rw [← he]
  exact (integrable_indicator_iff hU).2 hi

end SFLean.Full.W.RESID227
