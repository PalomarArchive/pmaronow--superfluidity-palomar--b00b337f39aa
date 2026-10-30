module

public import SFLean.W.PATH001.Scalar
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open SFLean.Full.Defs.Paths

namespace SFLean.Full.W.PATH001

def spatialNoiseLaw : Measure (Fin 3 → Noise) := Measure.pi (fun _ => noiseLaw)

theorem noiseLaw_probability : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

def directionEquiv : Direction 1 ≃ Fin 3 where
  toFun d := d.2
  invFun c := (0, c)
  left_inv d := by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · rfl
  right_inv _ := rfl

theorem spatialNoise_preserving :
    MeasurePreserving (fun ω : Direction 1 → Noise => fun c : Fin 3 => ω (0, c))
      (independentNoise 1) spatialNoiseLaw := by
  let : IsProbabilityMeasure noiseLaw := noiseLaw_probability
  exact measurePreserving_piCongrLeft (fun _ : Fin 3 => noiseLaw) directionEquiv

def spatialPath (β : Duration) (x y : R3) (ω : Fin 3 → Noise) : C(Time, R3) :=
  containerParticlePath 1 (euclideanPaths 1 β (fun _ => x) (fun _ => y)
    (fun d => ω d.2)) 0

theorem spatialPath_measurable (β : Duration) (x y : R3) :
    Measurable (spatialPath β x y) := by
  have h : Continuous (fun z : ContainerPath 1 => containerParticlePath 1 z 0) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath 1 × Time => p.1 p.2 0)
    fun_prop
  exact h.measurable.comp ((measurable_euclideanPaths 1 β (fun _ => x) (fun _ => y)).comp
    (measurable_pi_iff.2 (fun d => measurable_pi_apply d.2)))

theorem spatialPath_apply (β : Duration) (x y : R3) (ω : Fin 3 → Noise)
    (s : Time) (c : Fin 3) :
    spatialPath β x y ω s c = x c + s.val * (y c - x c) +
      Real.sqrt (2 * β.val) * OAI.HardSphere.Wiener.bridge (ω c) s := by
  change x c + s.val * (y c - x c) + Real.sqrt (2 * β.val) * bridge (ω c) s = _
  rw [OAIBridge.bridge_correspondence.1]

theorem singleBridge_eq (β : Duration) (x y : R3) :
    singleBridge β x y = spatialNoiseLaw.map (spatialPath β x y) := by
  have h : Continuous (fun z : ContainerPath 1 => containerParticlePath 1 z 0) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath 1 × Time => p.1 p.2 0)
    fun_prop
  rw [singleBridge, normalizedEuclideanBridge,
    Measure.map_map h.measurable (measurable_euclideanPaths 1 β (fun _ => x) (fun _ => y)),
    ← spatialNoise_preserving.map_eq,
    Measure.map_map (spatialPath_measurable β x y) spatialNoise_preserving.measurable]
  congr 1

theorem spatial_vertices (β : Duration) (x y : R3) (m : ℕ) (ω : Fin 3 → Noise) :
    dyadicVertices m (spatialPath β x y ω) = fun j => WithLp.toLp 2 (fun c =>
      x c + (meshTime m j.val).val * (y c - x c) +
        Real.sqrt (2 * β.val) * scalarVertices m (OAI.HardSphere.Wiener.bridge (ω c)) j) := by
  ext j c
  exact spatialPath_apply β x y ω _ c

theorem spatial_residual (β : Duration) (x y : R3) (m : ℕ) (ω : Fin 3 → Noise) :
    midpointResidual m (spatialPath β x y ω) = fun k => WithLp.toLp 2 (fun c =>
      Real.sqrt (2 * β.val) * scalarResidual m (OAI.HardSphere.Wiener.bridge (ω c)) k) := by
  ext k c
  change spatialPath β x y ω (midpointTime m k.val) c - (1 / 2 : ℝ) *
    (spatialPath β x y ω (meshTime m k.val) c +
      spatialPath β x y ω (meshTime m (k.val + 1)) c) = _
  rw [spatialPath_apply, spatialPath_apply, spatialPath_apply, midpointTime_average]
  unfold scalarResidual
  ring

theorem scaled_scalar_residual_law (β : Duration) (m : ℕ) :
    HasLaw (fun ω k => Real.sqrt (2 * β.val) *
      scalarResidual m (OAI.HardSphere.Wiener.bridge ω) k)
      (Measure.pi (fun _ : Fin (2 ^ m) =>
        gaussianReal 0 (Real.toNNReal (β.val / (2 * (2 : ℝ) ^ m))))) noiseLaw := by
  change HasLaw _ _ OAI.HardSphere.Wiener.law
  have hβ := β.property
  have hg := (scalar_joint_gaussian m).snd
  have hind := hg.iIndepFun_of_covariance_eq_zero (fun j k hjk => by
    rw [scalar_residual_cov, ite_eq_right hjk])
  have hs := hind.comp (fun _ z => Real.sqrt (2 * β.val) * z) (fun _ => by fun_prop)
  apply hs.hasLaw_pi
  intro k
  have hk : HasLaw (fun ω => scalarResidual m (OAI.HardSphere.Wiener.bridge ω) k)
      (gaussianReal 0 (Real.toNNReal (1 / (4 * (2 : ℝ) ^ m)))) OAI.HardSphere.Wiener.law := by
    refine ⟨(hg.eval k).aemeasurable, ?_⟩
    rw [(hg.eval k).map_eq_gaussianReal, scalar_residual_mean, ← covariance_self,
      scalar_residual_cov, ite_eq_left rfl]
    exact (hg.eval k).aemeasurable
  have hv : (NNReal.mk ((Real.sqrt (2 * β.val)) ^ 2) (sq_nonneg _)) *
      Real.toNNReal (1 / (4 * (2 : ℝ) ^ m)) =
      Real.toNNReal (β.val / (2 * (2 : ℝ) ^ m)) := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk,
      Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / (4 * (2 : ℝ) ^ m)),
      Real.coe_toNNReal _ (by positivity : 0 ≤ β.val / (2 * (2 : ℝ) ^ m)),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * β.val)]
    ring
  simpa only [mul_zero, hv, Function.comp_def] using
    gaussianReal_const_mul hk (Real.sqrt (2 * β.val))

end SFLean.Full.W.PATH001
