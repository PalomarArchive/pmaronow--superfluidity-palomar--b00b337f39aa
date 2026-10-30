module

public import SFLean.W.PATH030.TorusBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.SLW011

theorem measurable_restrict_family {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (K : A → Measure B) (hK : Measurable K)
    (s : Set B) (hs : MeasurableSet s) :
    Measurable (fun x => (K x).restrict s) := by
  apply Measure.measurable_of_measurable_coe
  intro t ht
  simp only [Measure.restrict_apply ht]
  exact (Measure.measurable_coe (ht.inter hs)).comp hK

theorem restrict_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (K : A → Measure B) (hK : Measurable K)
    (s : Set B) (hs : MeasurableSet s) :
    (μ.bind K).restrict s = μ.bind (fun x => (K x).restrict s) := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.bind_apply (ht.inter hs) hK.aemeasurable,
    Measure.bind_apply ht (measurable_restrict_family K hK s hs).aemeasurable]
  simp only [Measure.restrict_apply ht]

theorem measurable_scale_family {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (c : ℝ≥0∞) (K : A → Measure B) (hK : Measurable K) :
    Measurable (fun x => c • K x) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ((Measure.measurable_coe hs).comp hK).const_mul c

theorem bind_scale_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (c : ℝ≥0∞) (K : A → Measure B) (hK : Measurable K) :
    μ.bind (fun x => c • K x) = c • μ.bind K := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_scale_family c K hK).aemeasurable,
    Measure.smul_apply, Measure.bind_apply hs hK.aemeasurable]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact lintegral_const_mul c ((Measure.measurable_coe hs).comp hK)

theorem bind_restrict_domain {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (K : A → Measure B) (hK : Measurable K)
    (D : Set A) (hD : MeasurableSet D) (hz : ∀ x ∉ D, K x = 0) :
    (μ.restrict D).bind K = μ.bind K := by
  ext s hs
  rw [Measure.bind_apply hs hK.aemeasurable, Measure.bind_apply hs hK.aemeasurable,
    ← lintegral_indicator hD]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ D
  · exact indicator_of_mem hx _
  · simp [indicator_of_notMem hx, hz x hx]

end SFLean.Full.W.SLW011
