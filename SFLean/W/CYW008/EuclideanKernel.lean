module

public import SFLean.Full.Defs.Paths.BridgeNodes

@[expose] public section

noncomputable section
open MeasureTheory
namespace SFLean.Full.W.CYW008
open SFLean.Full.Defs.Paths

theorem measurable_euclideanPaths_joint (N : ℕ) (β : Duration) :
    Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N β p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  change Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
    WithLp.toLp 2 (fun c => p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c) +
      Real.sqrt (2 * β.val) * bridge (p.2 (i, c)) t))
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  apply Measurable.of_eval
  intro c
  have hx : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      p.1.1 i c) := by fun_prop
  have hy : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      p.1.2 i c) := by fun_prop
  have hb : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      bridge (p.2 (i, c)) t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_bridge.comp
      ((measurable_pi_apply (i, c)).comp measurable_snd))
  exact (hx.add (measurable_const.mul (hy.sub hx))).add (measurable_const.mul hb)

theorem measurable_normalizedEuclideanBridge (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N =>
      normalizedEuclideanBridge N β p.1 p.2) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  have hm := (Measure.measurable_map _ (measurable_euclideanPaths_joint N β)).comp
    (Measurable.map_prodMk_left (ν := independentNoise N))
  convert hm using 1
  funext p
  dsimp only [Function.comp_apply]
  rw [Measure.map_map (measurable_euclideanPaths_joint N β) measurable_prodMk_left]
  rfl

theorem measurable_euclideanBridge (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => euclideanBridge N β p.1 p.2) := by
  have hw : Measurable (fun p : Start N × Start N => endpointWeight N β p.1 p.2) := by
    unfold endpointWeight heatDensity
    fun_prop
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun p : Start N × Start N =>
    endpointWeight N β p.1 p.2 * normalizedEuclideanBridge N β p.1 p.2 s)
  exact hw.mul ((Measure.measurable_coe hs).comp (measurable_normalizedEuclideanBridge N β))

end SFLean.Full.W.CYW008
