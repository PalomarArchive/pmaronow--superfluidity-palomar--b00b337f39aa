module

public import SFLean.Full.Magnetic.AreaInputs
public import SFLean.W.MGX020.WienerCore
public import SFLean.W.ARW002.DyadicTransform
public import SFLean.W.ARW003.LimitTransforms
public import SFLean.W.ARW001.PolygonRotation

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX020

open SFLean.Full.Defs.Paths SFLean.Full.Area

def directionEquiv : Fin 3 ≃ Direction 1 where
  toFun c := (0, c)
  invFun d := d.2
  left_inv _ := rfl
  right_inv d := by
    rcases d with ⟨i, c⟩
    have h : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

def coordinateSeries (ξ : Noise3) : Direction 1 → C(Time, ℝ) :=
  fun d => wienerPath (ξ d.2)

theorem coordinateSeries_preserving :
    MeasurePreserving coordinateSeries noise3Law (Magnetic.coordinateWiener 1) := by
  have : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have : IsProbabilityMeasure wiener := by unfold wiener; infer_instance
  have hr : MeasurePreserving (fun ξ : Noise3 => fun d : Direction 1 => ξ d.2)
      noise3Law (independentNoise 1) := by
    convert measurePreserving_piCongrLeft (fun _ : Direction 1 => noiseLaw)
      directionEquiv using 1
    · funext ξ d
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, directionEquiv]
    · rfl
    · rfl
  have hp : MeasurePreserving (fun ω : Direction 1 → Noise => fun d => wienerPath (ω d))
      (independentNoise 1) (Magnetic.coordinateWiener 1) :=
    measurePreserving_pi _ _ (fun _ => ⟨measurable_wienerPath, rfl⟩)
  exact hp.comp hr

def packCoordinates (w : Direction 1 → C(Time, ℝ)) : Path :=
  ⟨fun s => WithLp.toLp 2 (fun c => w (0,c) s), by fun_prop⟩

theorem measurable_packCoordinates : Measurable packCoordinates := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun c => (ContinuousMap.measurable_eval s).comp
      (measurable_pi_apply (0,c)))

theorem packCoordinates_coordinateSeries (ξ : Noise3) :
    packCoordinates (coordinateSeries ξ) = seriesPath ξ := rfl

theorem packCoordinates_preserving :
    MeasurePreserving packCoordinates (Magnetic.coordinateWiener 1) wiener3 := by
  refine ⟨measurable_packCoordinates, ?_⟩
  rw [← coordinateSeries_preserving.map_eq,
    Measure.map_map measurable_packCoordinates coordinateSeries_preserving.measurable]
  rfl

theorem physical_area_scaling (t : ℝ) (ht : 0 < t) (X : R3)
    (w : Direction 1 → C(Time, ℝ)) :
    Magnetic.euclideanArea X (Magnetic.euclideanTrajectory 1 t (fun _ => X) w) =
      (2*t) • singleArea 0 (packCoordinates w) := by
  have hs := (ARW003.LimitTransformsStatement_holds ARW002.DyadicTransformStatement_holds
    ARW004.PolygonSimilarityStatement_holds ARW001.PolygonRotationStatement_holds
    ARW004.PolygonReversalStatement_holds dyadic_polygon).1
  have hparticle : containerParticlePath 1
      (Magnetic.euclideanTrajectory 1 t (fun _ => X) w) 0 =
      affinePath (Real.sqrt (2*t)) X (packCoordinates w) := by
    ext s c
    change X c + Real.sqrt (2*t) * w (0,c) s = Real.sqrt (2*t) * w (0,c) s + X c
    exact add_comm _ _
  simp only [Magnetic.euclideanArea, Fin.sum_univ_one, hparticle]
  simpa only [smul_zero, zero_add, Real.sq_sqrt (by positivity : 0 ≤ 2*t)] using
    hs 0 X (Real.sqrt (2*t)) (packCoordinates w)

end SFLean.Full.W.MGX020
