module

public import SFLean.Full.Slabs.DetailedNodes
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH012.Tiling
public import SFLean.W.PATH024.Geometry
public import SFLean.W.PATH010.Representative

@[expose] public section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.SLW015

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge torusBridge

theorem euclidean_mass (N : ℕ) (δ : Duration) (Y Z : Start N) :
    euclideanBridge N δ Y Z univ = endpointWeight N δ Y Z := by
  let := (OAIBridge.euclidean_endpoint N δ Y Z).1
  simp [euclideanBridge]

theorem euclidean_heat_probability (N : ℕ) (δ : Duration) (Y : Start N) :
    IsProbabilityMeasure ((configurationLebesgue N).withDensity (endpointWeight N δ Y)) := by
  rw [← PATH018.packedGaussian_heat]
  infer_instance

theorem euclidean_heat_integral (N : ℕ) (δ : Duration) (Y : Start N) :
    (∫⁻ Z, endpointWeight N δ Y Z ∂configurationLebesgue N) = 1 := by
  have hp := euclidean_heat_probability N δ Y
  simpa only [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    using hp.measure_univ

theorem measurable_euclidean_bridge (N : ℕ) (δ : Duration) :
    Measurable (fun p : Start N × Start N => euclideanBridge N δ p.1 p.2) :=
  PATH024.measurable_euclideanBridge N δ

theorem measurable_physical_torus_bridge (N : ℕ) (L : Length) (δ : Duration) :
    Measurable (fun p : Configuration N L × Configuration N L =>
      torusBridge N L δ (representative N L p.1) (representative N L p.2)) :=
  (PATH024.measurable_torusBridge PATH024.measurable_euclideanBridge N L δ).comp
    (((PATH024.measurable_representative N L).comp measurable_fst).prodMk
      ((PATH024.measurable_representative N L).comp measurable_snd))

theorem measurable_physical_bridge : Physical fun N X _ _ G =>
    ∀ δ : Duration, Measurable (fun p : Config N X × Config N X =>
      G.bridge δ p.1 p.2) := by
  exact ⟨fun N L a _ δ => measurable_physical_torus_bridge N L δ,
    fun N L a Ω x₀ _ δ => measurable_euclidean_bridge N δ⟩

theorem euclidean_endpoint_map (N : ℕ) (δ : Duration) (Y Z : Start N) :
    (euclideanBridge N δ Y Z).map (fun x => (x zeroTime, x oneTime)) =
      endpointWeight N δ Y Z • Measure.dirac (Y,Z) := by
  have hm : Measurable (fun x : ContainerPath N => (x zeroTime, x oneTime)) :=
    (ContinuousMap.measurable_eval zeroTime).prodMk
      (ContinuousMap.measurable_eval oneTime)
  rw [euclideanBridge, Measure.map_smul _ hm.aemeasurable]
  congr 1
  have he : (fun x : ContainerPath N => (x zeroTime, x oneTime)) =ᵐ[
      normalizedEuclideanBridge N δ Y Z] (fun _ => (Y,Z)) :=
    (OAIBridge.euclidean_endpoint N δ Y Z).2.mono
      (fun x hx => Prod.ext hx.1 hx.2)
  rw [Measure.map_congr he, Measure.map_const]
  simp only [(OAIBridge.euclidean_endpoint N δ Y Z).1.measure_univ, one_smul]

end SFLean.Full.W.SLW015
