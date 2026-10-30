module

public import SFLean.W.RTW063.WalkMeasurable

@[expose] public section

noncomputable section
open MeasureTheory

namespace SFLean.Full.W.RTW063

open SFLean.Full.Routes

theorem uniformFinite_probability {A : Type*} [MeasurableSpace A]
    [Fintype A] [Nonempty A] : IsProbabilityMeasure (uniformFinite : Measure A) := by
  constructor
  simp [uniformFinite, Measure.smul_apply, ENNReal.inv_mul_cancel,
    Fintype.card_ne_zero]

theorem windingLaw_probability (K : ℕ) (hK : 0 < K) :
    IsProbabilityMeasure (windingLaw K) := by
  let : NeZero K := ⟨Nat.ne_of_gt hK⟩
  have : IsProbabilityMeasure (uniformFinite : Measure (Fin K × Fin K)) :=
    uniformFinite_probability
  have : IsProbabilityMeasure noiseLaw := noiseLaw_proved.1
  unfold windingLaw
  infer_instance

theorem areaLaw_probability (H : ℕ) : IsProbabilityMeasure (areaLaw H) := by
  have : IsProbabilityMeasure
      (uniformFinite : Measure (Fin 3 → Fin (H/2-(H+2)/3+1))) :=
    uniformFinite_probability
  have : IsProbabilityMeasure noiseLaw := noiseLaw_proved.1
  unfold areaLaw
  infer_instance

theorem SeedLawsStatement_holds : SFLean.Full.Routes.SeedLawsStatement := by
  let : (K : ℕ) → MeasurableSpace (List (Cell K)) := fun _ => ⊤
  constructor
  · intro K hK
    exact ⟨windingLaw_probability K (by omega), inferInstance, measurable_winding K⟩
  · intro H _
    exact ⟨areaLaw_probability H, inferInstance, measurable_polygon H⟩

end SFLean.Full.W.RTW063
