module

public import SFLean.Full.ThermalLocal.TrialFacts
public import SFLean.W.LTX011.Paths

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.W.WOBS
open SFLean.Full.Defs.Paths
open SFLean.Full.ThermalLocal

/-- Every diameter used by the local tests depends only on path increments. -/
theorem euclideanDiameter_congr {z z' : C(Time, R3)}
    (h : ∀ u v, z u - z v = z' u - z' v) (a b : Time) :
    euclideanDiameter a b z = euclideanDiameter a b z' := by
  apply congrArg norm
  apply ContinuousMap.ext
  intro uv
  change Real.sqrt (∑ c : Fin 3,
    (z (interval a b uv.1) c - z (interval a b uv.2) c)^2) =
    Real.sqrt (∑ c : Fin 3,
    (z' (interval a b uv.1) c - z' (interval a b uv.2) c)^2)
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  have hc := congrArg (fun v : R3 => v c) (h (interval a b uv.1) (interval a b uv.2))
  change z (interval a b uv.1) c - z (interval a b uv.2) c =
    z' (interval a b uv.1) c - z' (interval a b uv.2) c at hc
  rw [hc]

theorem regularLift_congr (p : Parameters) {z z' : C(Time, R3)}
    (h : ∀ u v, z u - z v = z' u - z' v) :
    regularLift p z ↔ regularLift p z' := by
  have hm (j : Fin (meshCount p)) :
      euclideanDiameter zeroTime oneTime (meshLift j z) =
        euclideanDiameter zeroTime oneTime (meshLift j z') :=
    euclideanDiameter_congr (fun u v => h (meshTime j u) (meshTime j v)) _ _
  simp only [regularLift, hm, euclideanDiameter_congr h]

/-- The selected lift gives the same diameters as any continuous lift. -/
theorem liftedDiameter_eq_of_lift (L : Length) (x : C(Time, Torus L))
    (z : C(Time, R3)) (hz : isLift L x z) (a b : Time) :
    liftedDiameter L a b x = euclideanDiameter a b z :=
  euclideanDiameter_congr (LTX011.lift_sub_eq L x z hz) a b

theorem regular_iff_of_lift (L : Length) (p : Parameters)
    (x : C(Time, Torus L)) (z : C(Time, R3)) (hz : isLift L x z) :
    regular L p x ↔ regularLift p z := by
  change regularLift p (liftedPath L x) ↔ regularLift p z
  exact regularLift_congr p (LTX011.lift_sub_eq L x z hz)

/-- Descent through the surjective Borel projection avoids restrictions on the scales. -/
theorem liftedDiameter_measurable (L : Length) (a b : Time) :
    Measurable (liftedDiameter L a b) := by
  apply ((LTX011.measurable_projectedCurve L).measurable_comp_iff_of_surjective
    (LTX011.projectedCurve_surjective L)).mp
  have he : liftedDiameter L a b ∘ LTX011.projectedCurve L =
      euclideanDiameter a b := by
    funext z
    exact liftedDiameter_eq_of_lift L _ z (fun _ _ => rfl) a b
  rw [he]
  exact (euclideanDiameter_continuous a b).measurable

theorem regular_measurable_all (L : Length) (p : Parameters) :
    MeasurableSet {x : C(Time, Torus L) | regular L p x} := by
  apply ((LTX011.measurable_projectedCurve L).measurableSet_preimage_iff_of_surjective
    (LTX011.projectedCurve_surjective L)).mp
  have he : LTX011.projectedCurve L ⁻¹' {x | regular L p x} =
      {z : C(Time, R3) | regularLift p z} := by
    ext z
    exact regular_iff_of_lift L p _ z (fun _ _ => rfl)
  rw [he]
  exact (regularLift_closed p).measurableSet

end SFLean.Full.W.WOBS
