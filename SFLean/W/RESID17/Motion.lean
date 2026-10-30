module

public import SFLean.W.RESID17.Events
public import SFLean.W.AMM13.MotionProduct

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID17
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM12 SFLean.Full.Contrib.AMM13

theorem motion_left_law (t : ℝ) (ht : 0 < t) (y : R3) :
    (motion (2*t) y).map left = motion t y := by
  let : IsProbabilityMeasure AFC.coordinateLaw := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin 3 => OAI.HardSphere.Wiener.wiener)
    infer_instance
  have hp := (measurePreserving_fst (μ := AFC.coordinateLaw) (ν := AFC.coordinateLaw)).comp
    AMM13.splitCoordinates_preserving
  rw [AFC.motion_coordinate, Measure.map_map AMM13.left_continuous.measurable
    (AFC.assemble_continuous (2*t) y).measurable, AFC.motion_coordinate]
  have h := congrArg (fun μ => μ.map (AFC.assemble t y)) hp.map_eq
  rw [Measure.map_map (AFC.assemble_continuous t y).measurable hp.measurable] at h
  calc
    _ = AFC.coordinateLaw.map (AFC.assemble t y ∘ (fun f => (AMM13.splitCoordinates f).1)) := by
      congr 1
      funext f
      exact AMM13.left_assemble t ht y f
    _ = _ := by simpa only [Function.comp_def] using h

theorem motion_stretchedEvent (t : ℝ) (ht : 0 < t) (y : R3)
    {B : Set SinglePath} (hB : FirstHalfEvent B) :
    motion t y (stretchedEvent B) = motion (2*t) y B := by
  rw [← motion_left_law t ht y,
    Measure.map_apply AMM13.left_continuous.measurable (stretchedEvent_measurable hB.1)]
  congr 1
  ext w
  exact stretch_left_mem hB w

end SFLean.Full.W.RESID17
