module

public import SFLean.Full.Contrib.SUPT.Residuals
public import SFLean.Full.ThermalLocal.Easy
public import SFLean.W.WOBS.LiftObservables

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.W.WOBS
open SFLean.Full.Challenge.V2.Stiffness
open Paths
open SFLean.Full.Contrib.SUPT

/-- The frozen and donor parameter records have the same numerical fields. -/
def tlocParams (p : Thermal.Parameters) : SFLean.Full.ThermalLocal.Parameters :=
  ⟨p.D, p.α, p.t, p.b, p.Creg, p.ell, p.theta, p.H⟩

theorem frozen_regular_measurable (L : Length) (p : Thermal.Parameters) :
    MeasurableSet {x : C(Time, Torus L) | Thermal.regular L p x} := by
  exact regular_measurable_all L (tlocParams p)

theorem low_measurable (s : SpatialData) (q : Job) (v : Fin 3 → Fin q.K.val) :
    MeasurableSet {X | low s q v X} := by
  exact measurableSet_lt (SFLean.Full.ThermalLocal.starts_count_measurable
    (length q) (Thermal.cellCenter (length q) v)) measurable_const

theorem close_measurable (s : SpatialData) (q : Job) (v : Fin 3 → Fin q.K.val) :
    MeasurableSet {X | close s q v X} := by
  exact measurableSet_le measurable_const
    (SFLean.Full.ThermalLocal.close_count_measurable q.N (length q)
      (Thermal.closeScale (params s q 0)) (Thermal.cellCenter (length q) v))

theorem joint_endpoint_measurable (s : SpatialData) (q : Job)
    (A : Finset (Fin 3 → Fin q.K.val)) :
    MeasurableSet {X | ∀ v ∈ A, low s q v X} ∧
      MeasurableSet {X | ∀ v ∈ A, close s q v X} := by
  simp only [Set.ofPred_forall]
  exact ⟨MeasurableSet.iInter (fun v => MeasurableSet.iInter (fun _ => low_measurable s q v)),
    MeasurableSet.iInter (fun v => MeasurableSet.iInter (fun _ => close_measurable s q v))⟩

theorem pathEvent_measurable (s : SpatialData) (q : Job)
    (E : SFLean.Full.Thermal.Slab.Event) :
    MeasurableSet {z : C(Time, Torus (length q)) | pathEvent s q E z} := by
  cases E with
  | all => exact MeasurableSet.univ
  | diameter =>
    exact measurableSet_lt measurable_const
      (liftedDiameter_measurable (length q) zeroTime oneTime)
  | irregular => exact (frozen_regular_measurable (length q) (params s q 0)).compl

theorem markedCount_measurable (s : SpatialData) (q : Job)
    (E : SFLean.Full.Thermal.Slab.Event) (v : Fin 3 → Fin q.K.val) :
    Measurable (fun x => (markedCount s q E v x : ℝ)) := by
  unfold markedCount
  have hm := SFLean.Full.ThermalLocal.finiteCount_measurable
    (fun (i : Fin q.N) (x : ConfigurationPath q.N (length q)) =>
      Thermal.visits (length q) (Thermal.cellCenter (length q) v) i x ∧
        pathEvent s q E (particlePath q.N (length q) x i))
    (fun i => (SFLean.Full.ThermalLocal.visits_closed q.N (length q)
      (Thermal.cellCenter (length q) v) i).measurableSet.inter
      ((pathEvent_measurable s q E).preimage
        (SFLean.Full.ThermalLocal.particlePath_continuous (length q) i).measurable))
  convert hm using 1
  funext x
  congr

theorem statistic_measurable (s : SpatialData) (q : Job)
    (E : SFLean.Full.Thermal.Slab.Event) (A : Finset (Fin 3 → Fin q.K.val)) :
    Measurable (statistic s q E A) := by
  exact Finset.measurable_sum A (fun v _ => markedCount_measurable s q E v)

theorem ObservableMeasurabilityStatement_holds :
    SFLean.Full.Contrib.SUPT.ObservableMeasurabilityStatement := by
  intro s _ q _
  exact ⟨joint_endpoint_measurable s q, statistic_measurable s q⟩

end SFLean.Full.W.WOBS
