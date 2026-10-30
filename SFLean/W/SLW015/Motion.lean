module

public import SFLean.W.SLW015.BridgeMass

@[expose] public section

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.SLW015

open SFLean.Full.Defs.Paths

attribute [local irreducible] euclideanBridge torusBridge normalizedEuclideanBridge

abbrev MotionNoise (N : ℕ) := Direction N → C(Time, ℝ)

def euclideanMotion (N : ℕ) (δ : Duration) (X : Start N)
    (w : MotionNoise N) : ContainerPath N :=
  ⟨fun u i => X i + Real.sqrt (2 * δ.val) • WithLp.toLp 2 (fun c => w (i,c) u),
    by fun_prop⟩

theorem continuous_euclideanMotion (N : ℕ) (δ : Duration) :
    Continuous (fun p : Start N × MotionNoise N => euclideanMotion N δ p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Start N × MotionNoise N) × Time =>
    fun i => p.1.1 i + Real.sqrt (2 * δ.val) • WithLp.toLp 2 (fun c => p.1.2 (i,c) p.2))
  fun_prop

def gaussianEnd (N : ℕ) (δ : Duration) (X : Start N) (z : Direction N → ℝ) : Start N :=
  PATH018.packStart N (fun d => X d.1 d.2 + Real.sqrt (2 * δ.val) * z d)

theorem continuous_gaussianEnd (N : ℕ) (δ : Duration) (X : Start N) :
    Continuous (gaussianEnd N δ X) := by
  unfold gaussianEnd PATH018.packStart
  fun_prop

theorem gaussianEnd_law (N : ℕ) (δ : Duration) (X : Start N) :
    (OAI.HardSphere.gaussianCoordinates N).map (gaussianEnd N δ X) =
      (configurationLebesgue N).withDensity (endpointWeight N δ X) := by
  have hδ := δ.property
  let F (z : Direction N → ℝ) (d : Direction N) :=
    X d.1 d.2 + Real.sqrt (2 * δ.val) * z d
  have hv : NNReal.mk (Real.sqrt (2 * δ.val) ^ 2)
      (sq_nonneg _) = Real.toNNReal (2 * δ.val) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mk, Real.sq_sqrt (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hscalar (d : Direction N) : (gaussianReal 0 1).map
      (fun z => X d.1 d.2 + Real.sqrt (2 * δ.val) * z) =
      gaussianReal (X d.1 d.2) (Real.toNNReal (2 * δ.val)) := by
    have hi : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    simpa only [mul_zero, add_zero, zero_add, mul_one, id_eq, hv] using
      (gaussianReal_const_add (gaussianReal_const_mul hi (Real.sqrt (2 * δ.val)))
        (X d.1 d.2)).map_eq
  have hF : (OAI.HardSphere.gaussianCoordinates N).map F =
      Measure.pi (fun d : Direction N => gaussianReal (X d.1 d.2)
        (Real.toNNReal (2 * δ.val))) := by
    unfold OAI.HardSphere.gaussianCoordinates F
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable
      (fun z : ℝ => (_ : ℝ) + Real.sqrt (2 * δ.val) * z)).aemeasurable)]
    simp only [hscalar]
  change (OAI.HardSphere.gaussianCoordinates N).map (PATH018.packStart N ∘ F) = _
  rw [← Measure.map_map (PATH018.continuous_packStart N).measurable
    (by unfold F; fun_prop), hF, PATH018.packedGaussian_heat]

theorem measurable_normalized_bridge (N : ℕ) (δ : Duration) :
    Measurable (fun p : Start N × Start N => normalizedEuclideanBridge N δ p.1 p.2) := by
  let : IsProbabilityMeasure (PATH018.familyLaw N) := PATH018.family_probability N
  simp_rw [PATH018.normalizedBridge_eq]
  exact PATH018.measurable_parameter_map _ (PATH018.continuous_physicalPaths N δ).measurable

theorem motion_from_bridges (N : ℕ) (δ : Duration) (X : Start N) :
    (configurationLebesgue N).bind (fun Y => euclideanBridge N δ X Y) =
      (OAI.HardSphere.coordinateWiener N).map (euclideanMotion N δ X) := by
  let g := OAI.HardSphere.gaussianCoordinates N
  let b := PATH018.familyLaw N
  let e := gaussianEnd N δ X
  have hb : b = OAI.HardSphere.coordinateBridge N := by
    simp only [b, PATH018.familyLaw, OAI.HardSphere.coordinateBridge,
      OAIBridge.bridge_correspondence.2]
  let : IsProbabilityMeasure b := PATH018.family_probability N
  have hK : Measurable (fun Y : Start N => normalizedEuclideanBridge N δ X Y) :=
    (measurable_normalized_bridge N δ).of_uncurry_left
  have hw : Measurable (endpointWeight N δ X) :=
    (PATH018.measurable_endpointWeight N δ).of_uncurry_left
  unfold euclideanBridge
  rw [← PATH018.bind_density _ hw hK, ← gaussianEnd_law,
    PATH018.bind_map_left _ (continuous_gaussianEnd N δ X).measurable hK]
  simp_rw [PATH018.normalizedBridge_eq]
  have hm : Measurable (fun p : (Direction N → ℝ) × PATH018.BridgeFamily N =>
      PATH018.physicalPaths N δ X (e p.1) p.2) :=
    (PATH018.continuous_physicalPaths N δ).measurable.comp
      ((measurable_const.prodMk ((continuous_gaussianEnd N δ X).measurable.comp
        measurable_fst)).prodMk measurable_snd)
  change g.bind (fun z => b.map (fun q => PATH018.physicalPaths N δ X (e z) q)) =
    (OAI.HardSphere.coordinateWiener N).map (euclideanMotion N δ X)
  rw [PATH018.bind_parameter_map g b hm]
  have hmotion : Measurable (euclideanMotion N δ X) :=
    (continuous_euclideanMotion N δ).measurable.of_uncurry_left
  rw [← (OAI.HardSphere.reconstructCoordinates_preserving N).map_eq,
    Measure.map_map hmotion (OAI.HardSphere.reconstructCoordinates_continuous N).measurable,
    ← hb]
  congr 1
  funext p
  ext u i c
  change X i c + u.val * ((X i c + Real.sqrt (2 * δ.val) * p.1 (i,c)) - X i c) +
    Real.sqrt (2 * δ.val) * p.2 (i,c) u =
    X i c + Real.sqrt (2 * δ.val) *
      (p.1 (i,c) * u.val + p.2 (i,c) u)
  ring

end SFLean.Full.W.SLW015
