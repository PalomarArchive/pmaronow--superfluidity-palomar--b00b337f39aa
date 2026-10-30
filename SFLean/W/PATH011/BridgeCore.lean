module

public import SFLean.Full.Defs.Paths.OAIBridge
public import OAI.Analysis.HardSphere.Bridges.BridgeAssemble
public import OAI.Analysis.HardSphere.Geometry.ConfigurationPath

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH011

open SFLean.Full.Defs.Paths

abbrev BridgeCoordinates (N : ℕ) := Direction N → C(Time, ℝ)

def coordinateLaw (N : ℕ) : Measure (BridgeCoordinates N) :=
  Measure.pi (fun _ => OAI.HardSphere.Wiener.bridgeLaw)

def affinePaths (N : ℕ) (β : Duration) (X Y : Start N)
    (b : BridgeCoordinates N) : ContainerPath N :=
  ⟨fun t i => WithLp.toLp 2 (fun c =>
    X i c + t.val * (Y i c - X i c) + Real.sqrt (2 * β.val) * b (i, c) t),
    by fun_prop⟩

theorem continuous_affinePaths (N : ℕ) (β : Duration) (X Y : Start N) :
    Continuous (affinePaths N β X Y) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : BridgeCoordinates N × Time =>
    fun i => WithLp.toLp 2 (fun c =>
      X i c + p.2.val * (Y i c - X i c) + Real.sqrt (2 * β.val) * p.1 (i, c) p.2))
  fun_prop

theorem continuous_projectedPath (N : ℕ) (L : Length) :
    Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time =>
    fun i c => ((p.1 p.2 i c : ℝ) : AddCircle L.val))
  fun_prop

theorem survives_open (N : ℕ) (L : Length) (a : ℝ) : IsOpen (survives N L a) := by
  rw [(OAIBridge.configuration_path_correspondence N L a).2]
  exact OAI.HardSphere.staysAllowed_open N L a

theorem normalized_bridge_coordinates (N : ℕ) (β : Duration) (X Y : Start N) :
    normalizedEuclideanBridge N β X Y = (coordinateLaw N).map (affinePaths N β X Y) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have h : (independentNoise N).map (fun ω d => bridge (ω d)) = coordinateLaw N := by
    unfold independentNoise coordinateLaw
    rw [Measure.pi_map_pi (fun _ => measurable_bridge.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => OAIBridge.bridge_correspondence.2)
  have hm : Measurable (fun ω : Direction N → Noise => fun d : Direction N => bridge (ω d)) :=
    Measurable.of_eval fun d => measurable_bridge.comp (measurable_pi_apply d)
  rw [← h, Measure.map_map (continuous_affinePaths N β X Y).measurable hm]
  rfl

def survivalMass (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (X Y : Start N) : ℝ≥0∞ :=
  coordinateLaw N {b | projectedPath N L (affinePaths N β X Y b) ∈ survives N L a}

theorem torusBridge_survives (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Start N) :
    torusBridge N L β X Y (survives N L a) =
      ∑' k : Sector N, endpointWeight N β X (liftedEndpoint N L Y k) *
        survivalMass N L a β X (liftedEndpoint N L Y k) := by
  have hs := (survives_open N L a).measurableSet
  unfold torusBridge
  rw [Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  rw [Measure.map_apply (continuous_projectedPath N L).measurable hs,
    euclideanBridge, Measure.smul_apply, normalized_bridge_coordinates,
    Measure.map_apply (continuous_affinePaths N β X (liftedEndpoint N L Y k)).measurable
      (hs.preimage (continuous_projectedPath N L).measurable)]
  rfl

end SFLean.Full.W.PATH011
