module

public import SFLean.W.RESID310.Coordinates
public import SFLean.W.F2SAN005.BridgeProducts
public import SFLean.W.WSFK.Gaussian
public import SFLean.W.WSFK.Weights

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID310
open SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.SUPT
open SFLean.Full.Thermal.Sandwich

def coordinateDuration {N C : ℕ} (σ : Assignment N C) (t : Duration) (i : Fin N) : Duration :=
  ⟨t.val * colorCoefficients σ i, mul_pos t.property (colorCoefficients_pos σ i)⟩

theorem split_mixed_normalized {N C : ℕ} (σ : Assignment N C) (t : Duration)
    (X Y : Start N) :
    ((independentNoise N).map (mixedPaths N t (colorCoefficients σ) X Y)).map
      (F2SAN005.splitPaths N) =
    Measure.pi (fun i => normalizedEuclideanBridge 1 (coordinateDuration σ t i)
      (fun _ => X i) (fun _ => Y i)) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise 1) := by unfold independentNoise; infer_instance
  unfold normalizedEuclideanBridge
  rw [Measure.map_map (F2SAN005.continuous_splitPaths N).measurable
    (WSFK.measurable_mixedPaths N t _ X Y)]
  rw [← Measure.pi_map_pi (fun i =>
    (measurable_euclideanPaths 1 (coordinateDuration σ t i) (fun _ => X i)
      (fun _ => Y i)).aemeasurable)]
  rw [← F2SAN005.splitNoise_law N, Measure.map_map]
  · congr 1
    funext w i
    ext s j c
    change X i c + s.val * (Y i c - X i c) +
      Real.sqrt (2 * t.val * colorCoefficients σ i) * bridge (w (i,c)) s =
      X i c + s.val * (Y i c - X i c) +
      Real.sqrt (2 * (t.val * colorCoefficients σ i)) *
        bridge (F2SAN005.splitNoise N w i (j,c)) s
    simp only [F2SAN005.splitNoise, mul_assoc]
  · exact Measurable.of_eval fun i =>
      (measurable_euclideanPaths 1 (coordinateDuration σ t i) (fun _ => X i)
        (fun _ => Y i)).comp (measurable_pi_apply i)
  · exact F2SAN005.measurable_splitNoise N

theorem split_mixed_bridge {N C : ℕ} (σ : Assignment N C) (t : Duration) (X Y : Start N) :
    (mixedEuclideanBridge N t (colorCoefficients σ) (colorCoefficients_pos σ) X Y).map
      (F2SAN005.splitPaths N) =
    Measure.pi (fun i => euclideanBridge 1 (coordinateDuration σ t i)
      (fun _ => X i) (fun _ => Y i)) := by
  have (i : Fin N) : IsProbabilityMeasure
      (normalizedEuclideanBridge 1 (coordinateDuration σ t i) (fun _ => X i) (fun _ => Y i)) :=
    PATH005.normalized_bridge_probability _ _ _ _
  unfold mixedEuclideanBridge euclideanBridge
  rw [Measure.map_smul]
  change (∏ i, ENNReal.ofReal (heatDensity (coordinateDuration σ t i) (Y i - X i))) •
    (((independentNoise N).map (mixedPaths N t (colorCoefficients σ) X Y)).map
      (F2SAN005.splitPaths N)) = _
  rw [split_mixed_normalized,
    F2SAN005.pi_smul_finite _ _ (fun i => PATH005.endpoint_weight_ne_top 1
      (coordinateDuration σ t i) (fun _ => X i) (fun _ => Y i))]
  congr 1
  simp [endpointWeight, coordinateDuration]
  exact (F2SAN005.continuous_splitPaths N).measurable.aemeasurable

theorem native_product_bridge (a : Contrib.CMM.Application) (U : Set R3)
    (hgeo : a.q.geometry = .container U) (σ : Assignment a.q.N (a.nstar + 1))
    (t : Duration) (X Y : Start a.q.N) :
    Measure.pi (fun i : Fin a.q.N => Thermal.Slab.freeBridge a.q.geometry 1
      (kineticCoefficient 3 σ i * t.val) (fun _ => X i) (fun _ => Y i)) =
    (mixedEuclideanBridge a.q.N t (colorCoefficients σ) (colorCoefficients_pos σ) X Y).map
      (F2SAN005.splitPaths a.q.N) := by
  rw [split_mixed_bridge]
  apply congrArg Measure.pi
  funext i
  rw [hgeo]
  change euclideanBridge 1 _ _ _ = euclideanBridge 1 _ _ _
  congr 1
  apply Subtype.ext
  have hp : 0 < kineticCoefficient 3 σ i * t.val :=
    mul_pos (colorCoefficients_pos σ i) t.property
  change (if 0 < kineticCoefficient 3 σ i * t.val then
    kineticCoefficient 3 σ i * t.val else 1) = t.val * colorCoefficients σ i
  simp only [hp, ite_true]
  exact mul_comm _ _

theorem bridgePoint_unflatten {N C : ℕ} (σ : Assignment N C) (t : Duration)
    (X Y : Start N) (w : Direction N → Noise) (s : Time) :
    unflatten N (Contrib.BHYP.bridgePoint (Direction N) (WSFK.flatRates σ) t
      (flatten N X) (flatten N Y) w s) = mixedPaths N t (colorCoefficients σ) X Y w s := by
  ext i c
  exact WSFK.mixed_bridgePoint σ t X Y w s i c

end SFLean.Full.W.RESID310
