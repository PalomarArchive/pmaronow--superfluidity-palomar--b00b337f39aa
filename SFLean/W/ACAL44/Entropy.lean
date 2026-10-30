module

public import SFLean.Full.Contrib.ACAL.Quantum

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.W.ACAL44

open SFLean.Full.Thermal.Energy

theorem physical_region_measure_ne_top (g : Geometry) (hg : geometryValid g) :
    pointLaw g (physicalRegion g ∩ univ) ≠ ⊤ := by
  cases g with
  | container U =>
    simpa only [pointLaw, physicalRegion, inter_univ] using hg.1.2.2.2.2
  | torus L =>
    have : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
    have : IsFiniteMeasure (realLaw.restrict (Ico 0 L.val)) :=
      isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
    have : IsFiniteMeasure (pointLaw (.torus L)) := by
      change IsFiniteMeasure (Measure.pi (fun _ : Fin 3 =>
        realLaw.restrict (Ico 0 L.val)))
      infer_instance
    exact measure_ne_top _ _

theorem finiteEntropy_of_finiteKinetic
    (he : SFLean.Full.Contrib.ACAL.KineticEntropyStatement)
    (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ) (τ : State g j)
    (hτ : stateValid r univ τ) (hk : finiteKinetic τ) : finiteEntropy τ := by
  obtain ⟨C, _, hC⟩ := he 1 zero_lt_one
  exact (hC zero_lt_one g hg r j univ τ isOpen_univ
    (physical_region_measure_ne_top g hg) hτ hk 1 zero_lt_one).1

end SFLean.Full.W.ACAL44
