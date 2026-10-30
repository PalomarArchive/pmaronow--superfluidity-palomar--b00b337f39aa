module

public import SFLean.Full.Defs.Paths.BridgeNodes
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH008

open SFLean.Full.Defs.Paths

/-- The explicit bridge path is jointly measurable in endpoints and Gaussian input. -/
theorem measurable_euclideanPaths_joint (N : ℕ) (β : Duration) :
    Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N β p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  apply Measurable.of_eval
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
  apply Measurable.of_eval
  intro c
  change Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
    p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c) +
      Real.sqrt (2 * β.val) * bridge (p.2 (i,c)) t)
  have hb : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      bridge (p.2 (i,c)) t) :=
    (ContinuousMap.measurable_eval t).comp
      (measurable_bridge.comp ((measurable_pi_apply (i,c)).comp measurable_snd))
  fun_prop

/-- The normalized endpoint bridge is a measurable family of path measures. -/
theorem measurable_normalizedEuclideanBridge (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => normalizedEuclideanBridge N β p.1 p.2) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [normalizedEuclideanBridge,
    Measure.map_apply (measurable_euclideanPaths N β _ _) hs]
  exact measurable_measure_prodMk_left (ν := independentNoise N)
    (hs.preimage (measurable_euclideanPaths_joint N β))

/-- The product of the endpoint heat densities is jointly measurable. -/
theorem measurable_endpointWeight (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => endpointWeight N β p.1 p.2) := by
  unfold endpointWeight heatDensity
  fun_prop

/-- Joint Borel dependence of the unnormalized bridge on its two endpoints. -/
theorem EuclideanKernelMeasurableStatement_holds :
    SFLean.Full.Defs.Paths.EuclideanKernelMeasurableStatement := by
  intro N β
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [euclideanBridge, Measure.smul_apply, smul_eq_mul]
  exact (measurable_endpointWeight N β).mul
    ((Measure.measurable_coe hs).comp (measurable_normalizedEuclideanBridge N β))

end SFLean.Full.W.PATH008
