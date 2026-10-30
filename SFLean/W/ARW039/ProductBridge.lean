module

public import SFLean.Full.Area.RotationNodes
public import Mathlib.Probability.ProductMeasure

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.ARW039

open SFLean.Full.Defs.Paths SFLean.Full.Area

def assemblePaths (N : ℕ) (x : Fin N → Path) : ContainerPath N :=
  ContinuousMap.pi x

theorem continuous_assemblePaths (N : ℕ) : Continuous (assemblePaths N) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Fin N → Path) × Time => fun i => p.1 i p.2)
  fun_prop

theorem continuous_particlePath (N : ℕ) (i : Fin N) :
    Continuous (fun x : ContainerPath N => containerParticlePath N x i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => p.1 p.2 i)
  fun_prop

def particleBridgeMap (t : Duration) (X Y : R3) (ξ : Noise3) : Path :=
  containerParticlePath 1
    (euclideanPaths 1 t (fun _ => X) (fun _ => Y) (fun d => ξ d.2)) 0

theorem measurable_particleBridgeMap (t : Duration) (X Y : R3) :
    Measurable (particleBridgeMap t X Y) := by
  exact (continuous_particlePath 1 0).measurable.comp
    ((measurable_euclideanPaths 1 t (fun _ => X) (fun _ => Y)).comp
      (by fun_prop))

theorem noiseLaw_probability : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

theorem noise3Law_probability : IsProbabilityMeasure noise3Law := by
  have := noiseLaw_probability
  unfold noise3Law
  infer_instance

theorem independentNoise_curry (N : ℕ) :
    (independentNoise N).map (fun ω i c => ω (i, c)) =
      Measure.pi (fun _ : Fin N => noise3Law) := by
  have := noiseLaw_probability
  convert (Measure.infinitePi_map_curry
    (fun (_ : Fin N) (_ : Fin 3) => noiseLaw)) using 1 <;>
    simp only [Measure.infinitePi_eq_pi, independentNoise, noise3Law,
      MeasurableEquiv.coe_curry]
  rfl

theorem noise3Law_expand :
    noise3Law.map (fun (ξ : Noise3) (d : Direction 1) => ξ d.2) = independentNoise 1 := by
  have := noiseLaw_probability
  convert (measurePreserving_piCongrLeft (fun _ : Fin 3 => noiseLaw)
      (Equiv.uniqueProd (Fin 3) (Fin 1))).symm.map_eq using 1 <;>
    simp only [noise3Law, independentNoise]
  rfl

theorem particleBridgeMap_law (t : Duration) (X Y : R3) :
    noise3Law.map (particleBridgeMap t X Y) = singleBridge t X Y := by
  unfold particleBridgeMap singleBridge normalizedEuclideanBridge
  rw [Measure.map_map (continuous_particlePath 1 0).measurable
    (measurable_euclideanPaths 1 t (fun _ => X) (fun _ => Y))]
  rw [← noise3Law_expand, Measure.map_map]
  · rfl
  · exact (continuous_particlePath 1 0).measurable.comp
      (measurable_euclideanPaths 1 t (fun _ => X) (fun _ => Y))
  · fun_prop

theorem singleBridge_probability (t : Duration) (X Y : R3) :
    IsProbabilityMeasure (singleBridge t X Y) := by
  rw [← particleBridgeMap_law]
  have := noise3Law_probability
  infer_instance

theorem normalizedEuclideanBridge_product (N : ℕ) (t : Duration) (X Y : Start N) :
    normalizedEuclideanBridge N t X Y =
      (Measure.pi (fun i => singleBridge t (X i) (Y i))).map (assemblePaths N) := by
  have := noise3Law_probability
  have (i : Fin N) := singleBridge_probability t (X i) (Y i)
  have hmeas : Measurable (fun (ξ : Fin N → Noise3) i =>
      particleBridgeMap t (X i) (Y i) (ξ i)) :=
    Measurable.of_eval (fun i => (measurable_particleBridgeMap t (X i) (Y i)).comp
      (measurable_pi_apply i))
  have hpi : (Measure.pi (fun _ : Fin N => noise3Law)).map
      (fun ξ i => particleBridgeMap t (X i) (Y i) (ξ i)) =
      Measure.pi (fun i => singleBridge t (X i) (Y i)) := by
    simpa only [particleBridgeMap_law] using
      (Measure.pi_map_pi (μ := fun _ : Fin N => noise3Law)
        (fun i => (measurable_particleBridgeMap t (X i) (Y i)).aemeasurable))
  rw [← hpi, Measure.map_map (continuous_assemblePaths N).measurable hmeas,
    ← independentNoise_curry N, Measure.map_map]
  · rfl
  · exact (continuous_assemblePaths N).measurable.comp hmeas
  · fun_prop

theorem continuous_rotateContainerPath (N : ℕ) (Q : Orthogonal) :
    Continuous (rotateContainerPath N Q) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => fun i => Q (p.1 p.2 i))
  fun_prop

theorem normalizedEuclideanBridge_rotation (h : BridgeRotationStatement)
    (N : ℕ) (Q : Orthogonal) (t : Duration) (X Y : Start N) :
    MeasurePreserving (rotateContainerPath N Q) (normalizedEuclideanBridge N t X Y)
      (normalizedEuclideanBridge N t (rotateConfiguration N Q X) (rotateConfiguration N Q Y)) := by
  have (i : Fin N) := singleBridge_probability t (X i) (Y i)
  have (i : Fin N) := singleBridge_probability t (Q (X i)) (Q (Y i))
  have hprod : MeasurePreserving (fun (x : Fin N → Path) i => rotatePath Q (x i))
      (Measure.pi (fun i => singleBridge t (X i) (Y i)))
      (Measure.pi (fun i => singleBridge t (Q (X i)) (Q (Y i)))) :=
    measurePreserving_pi _ _ (fun i => h Q t (X i) (Y i))
  refine ⟨(continuous_rotateContainerPath N Q).measurable, ?_⟩
  rw [normalizedEuclideanBridge_product,
    Measure.map_map (continuous_rotateContainerPath N Q).measurable
      (continuous_assemblePaths N).measurable]
  have hcomm : rotateContainerPath N Q ∘ assemblePaths N =
      assemblePaths N ∘ (fun (x : Fin N → Path) i => rotatePath Q (x i)) := rfl
  rw [hcomm, ← Measure.map_map (continuous_assemblePaths N).measurable hprod.measurable,
    hprod.map_eq, normalizedEuclideanBridge_product]
  rfl

theorem endpointWeight_rotation (N : ℕ) (Q : Orthogonal) (t : Duration) (X Y : Start N) :
    endpointWeight N t (rotateConfiguration N Q X) (rotateConfiguration N Q Y) =
      endpointWeight N t X Y := by
  unfold endpointWeight heatDensity rotateConfiguration
  apply Finset.prod_congr rfl
  intro i _
  rw [← Q.map_sub, Q.norm_map]

theorem ProductBridgeRotationStatement_holds :
    SFLean.Full.Area.ProductBridgeRotationStatement := by
  intro h N Q t X Y
  unfold euclideanBridge
  rw [endpointWeight_rotation]
  exact (normalizedEuclideanBridge_rotation h N Q t X Y).smul_measure _

end SFLean.Full.W.ARW039
