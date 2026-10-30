module

public import SFLean.Full.Contrib.AMM.Dict
public import SFLean.W.WOBS.ObservableMeasurability
public import SFLean.W.AFC.Gaussian

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.DEDUP2
open SFLean.Full.Defs.Paths
open SFLean.Full.Contrib

theorem intervalTime_eq_interval (a b u : Time) :
    Thermal.Slab.intervalTime a.val b.val u = ThermalLocal.interval a b u := by
  apply Subtype.ext
  have h := (ThermalLocal.interval a b u).property
  change min 1 (max 0 ((1-u.val)*a.val+u.val*b.val)) =
    (1-u.val)*a.val+u.val*b.val
  exact (min_eq_right ((max_eq_right h.1).trans_le h.2)).trans (max_eq_right h.1)

theorem euclideanDiameter_eq_diameterOn (a b : Time) (z : Thermal.Slab.SinglePath) :
    ThermalLocal.euclideanDiameter a b z = Thermal.Slab.diameterOn a.val b.val z := by
  apply congrArg norm
  apply ContinuousMap.ext
  intro uv
  change Real.sqrt (∑ c : Fin 3,
      (z (ThermalLocal.interval a b uv.1) c-z (ThermalLocal.interval a b uv.2) c)^2) =
    ‖z (Thermal.Slab.intervalTime a.val b.val uv.1)-
      z (Thermal.Slab.intervalTime a.val b.val uv.2)‖
  simp only [intervalTime_eq_interval, EuclideanSpace.norm_eq, Real.norm_eq_abs,
    PiLp.sub_apply, sq_abs]

theorem DiameterDictionaryStatement_holds : AMM.DiameterDictionaryStatement := by
  intro q z
  exact (WOBS.liftedDiameter_eq_of_lift (SUPT.length q) _ z (fun _ _ => rfl)
    zeroTime oneTime).trans (euclideanDiameter_eq_diameterOn zeroTime oneTime z)

theorem FrozenStatisticMeasurabilityStatement_of_ObservableMeasurabilityStatement
    (h : SUPT.ObservableMeasurabilityStatement) :
    AMM.FrozenStatisticMeasurabilityStatement := by
  intro s hs q hq
  exact (h s hs q hq).2

theorem FrozenStatisticMeasurabilityStatement_holds :
    AMM.FrozenStatisticMeasurabilityStatement :=
  FrozenStatisticMeasurabilityStatement_of_ObservableMeasurabilityStatement
    WOBS.ObservableMeasurabilityStatement_holds

theorem GaussianMaximumStatement_holds : Thermal.Slab.GaussianMaximumStatement :=
  AFC.GaussianMaximumStatement_holds

end SFLean.Full.W.DEDUP2
