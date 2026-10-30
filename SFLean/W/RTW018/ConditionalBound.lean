module

public import SFLean.W.RTW018.PastPeriodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW018

lemma condExp_indicator_le_of_measure {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : MeasurableSpace Ω) (hF : F ≤ m)
    (E : Set Ω) (hE : MeasurableSet[m] E) (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ A, MeasurableSet[F] A → μ (A ∩ E) ≤ ENNReal.ofReal c * μ A) :
    ∀ᵐ ω ∂μ, condExp F μ (E.indicator (fun _ => (1:ℝ))) ω ≤ c := by
  have hfi : Integrable (E.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const 1).indicator hE
  apply ae_le_of_ae_le_trim (hm := hF)
  apply ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hF stronglyMeasurable_condExp) (integrable_const c)
  intro A hA hAf
  rw [← setIntegral_trim hF stronglyMeasurable_condExp hA,
    setIntegral_condExp hF hfi hA]
  rw [integral_indicator hE, Measure.restrict_restrict hE,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
  simp only [Measure.real, trim_measurableSet_eq hF hA]
  have hb := ENNReal.toReal_mono (by finiteness) (hbound A hA)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hb
  simpa only [Measure.real, inter_comm, mul_comm] using hb

end SFLean.Full.W.RTW018
