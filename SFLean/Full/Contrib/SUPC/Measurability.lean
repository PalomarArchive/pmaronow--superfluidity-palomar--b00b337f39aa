module

public import SFLean.Full.Contrib.SUPC.Residuals
public import SFLean.Full.ThermalLocal.ContainerMeasurable
public import SFLean.Full.Challenge.V2.CorrespondenceSCThermal

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SFLean.Full.Contrib.SUPC
open SFLean.Full.Challenge.V2.Stiffness
open Paths

theorem starts_measurable (q : Job) (v : Fin 3 → ℤ) :
    Measurable (fun X : Start q.N => ((containerStarts v X).card : ℝ)) :=
  SFLean.Full.ThermalLocal.container_starts_count_measurable (integerVector v)

theorem close_measurable (q : Job) (a : ℝ) (v : Fin 3 → ℤ) :
    Measurable (fun X : Start q.N => ((containerClose a v X).card : ℝ)) := by
  simpa only [containerClose, SFLean.Full.ThermalLocal.containerCloseLabels, dist_eq_norm]
    using SFLean.Full.ThermalLocal.container_close_count_measurable a (integerVector v)

theorem visits_measurable (q : Job) (v : Fin 3 → ℤ) (i : Fin q.N) :
    MeasurableSet {x : ContainerPath q.N | containerVisits v x i} := by
  simpa only [containerVisits, SFLean.Full.ThermalLocal.containerVisits, dist_eq_norm]
    using (SFLean.Full.ThermalLocal.container_visits_closed (integerVector v) i).measurableSet

theorem pathEvent_measurable (s : SpatialData) (q : Job)
    (E : SFLean.Full.Thermal.Slab.Event) (i : Fin q.N) :
    MeasurableSet {x : ContainerPath q.N | pathEvent s q E (containerParticlePath q.N x i)} := by
  cases E with
  | all => exact MeasurableSet.univ
  | diameter =>
      exact measurableSet_lt measurable_const
        ((SFLean.Full.ThermalLocal.euclideanDiameter_continuous zeroTime oneTime).comp
          (SFLean.Full.ThermalLocal.containerParticlePath_continuous i)).measurable
  | irregular =>
      have hr := SFLean.Full.ThermalLocal.regularLift_closed
        (SFLean.Full.Challenge.V2.CorrespondenceSCThermal.StiffnessCopy.parameters (params s q 0))
      exact (hr.preimage
        (SFLean.Full.ThermalLocal.containerParticlePath_continuous i)).measurableSet.compl

theorem statistic_measurable (s : SpatialData) (q : Job)
    (E : SFLean.Full.Thermal.Slab.Event) (A : Finset (Fin 3 → ℤ)) :
    Measurable (statistic s q E A) := by
  classical
  unfold statistic
  apply Finset.measurable_fun_sum
  intro v _
  unfold markedCount
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.ite
    ((visits_measurable q v i).inter (pathEvent_measurable s q E i)) measurable_const)

theorem observableMeasurability : ObservableMeasurabilityStatement := by
  intro s _hs q _hq
  constructor
  · intro A
    constructor
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
        measurableSet_lt (starts_measurable q v) measurable_const
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const (close_measurable q _ v)
  · exact statistic_measurable s q

end SFLean.Full.Contrib.SUPC
