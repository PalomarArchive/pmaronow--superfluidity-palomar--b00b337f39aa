module

public import SFLean.Full.Contrib.ACAL.Dict
public import SFLean.Full.ThermalLocal.Easy

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SFLean.Full.W.ACAL
open SFLean.Full.Contrib.ACAL
open SFLean.Full.Challenge.V2.Stiffness

theorem SpatialEventMeasurabilityStatement_holds : SpatialEventMeasurabilityStatement := by
  intro s q A
  have hstart (v : Fin 3 → Fin q.K.val) :
      Measurable (fun X : Paths.Configuration q.N (SFLean.Full.Contrib.SUPT.length q) =>
        ((Thermal.starts (SFLean.Full.Contrib.SUPT.length q)
          (Thermal.cellCenter (SFLean.Full.Contrib.SUPT.length q) v) X).card : ℝ)) :=
    SFLean.Full.ThermalLocal.starts_count_measurable _ _
  have hclose (v : Fin 3 → Fin q.K.val) :
      Measurable (fun X : Paths.Configuration q.N (SFLean.Full.Contrib.SUPT.length q) =>
        ((Thermal.closeLabels (SFLean.Full.Contrib.SUPT.length q)
          (Thermal.closeScale (SFLean.Full.Contrib.SUPT.params s q 0))
          (Thermal.cellCenter (SFLean.Full.Contrib.SUPT.length q) v) X).card : ℝ)) :=
    SFLean.Full.ThermalLocal.close_count_measurable _ _ _ _
  constructor
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun v => MeasurableSet.iInter (fun _ =>
      measurableSet_lt (hstart v) measurable_const))
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun v => MeasurableSet.iInter (fun _ =>
      measurableSet_le measurable_const (hclose v)))

end SFLean.Full.W.ACAL
