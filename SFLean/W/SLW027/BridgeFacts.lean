module

public import SFLean.Full.Slabs.Foundations
public import SFLean.Full.Defs.Paths.OAIBridge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.SLW027
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

set_option maxHeartbeats 1200000

theorem euclideanPaths_joint_measurable (N : ℕ) (s : Duration) :
    Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N s p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  apply Measurable.of_eval
  intro c
  change Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
    p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c) +
      Real.sqrt (2 * s.val) * bridge (p.2 (i,c)) t)
  have hb : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      bridge (p.2 (i,c)) t) := (ContinuousMap.measurable_eval t).comp
    (measurable_bridge.comp ((measurable_pi_apply (i,c)).comp measurable_snd))
  fun_prop

theorem euclideanBridge_measurable (N : ℕ) (s : Duration) :
    Measurable (fun p : Start N × Start N => euclideanBridge N s p.1 p.2) := by
  letI : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  letI : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  have hw : Measurable (fun p : Start N × Start N => endpointWeight N s p.1 p.2) := by
    unfold endpointWeight heatDensity
    fun_prop
  have hn : Measurable (fun p : Start N × Start N =>
      normalizedEuclideanBridge N s p.1 p.2) := by
    apply Measure.measurable_of_measurable_coe
    intro E hE
    simp only [normalizedEuclideanBridge,
      Measure.map_apply (measurable_euclideanPaths N s _ _) hE]
    exact measurable_measure_prodMk_left
      (hE.preimage (euclideanPaths_joint_measurable N s))
  apply Measure.measurable_of_measurable_coe
  intro E hE
  exact hw.mul ((Measure.measurable_coe hE).comp hn)

theorem representative_measurable (N : ℕ) (L : Length) :
    Measurable (representative N L) := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  exact Measurable.of_eval fun c =>
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIco L.val 0).measurable.comp
      ((measurable_pi_apply c).comp (measurable_pi_apply i)))

theorem normalizedEuclideanBridge_measurable (N : ℕ) (s : Duration) :
    Measurable (fun p : Start N × Start N => normalizedEuclideanBridge N s p.1 p.2) := by
  letI : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  letI : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [normalizedEuclideanBridge,
    Measure.map_apply (measurable_euclideanPaths N s _ _) hE]
  exact measurable_measure_prodMk_left
    (hE.preimage (euclideanPaths_joint_measurable N s))

def euclideanKernel (N : ℕ) (s : Duration) :
    ProbabilityTheory.Kernel (Start N × Start N) (ContainerPath N) :=
  ⟨fun p => euclideanBridge N s p.1 p.2, euclideanBridge_measurable N s⟩

theorem euclideanKernel_sfinite (N : ℕ) (s : Duration) :
    ProbabilityTheory.IsSFiniteKernel (euclideanKernel N s) := by
  let K : ProbabilityTheory.Kernel (Start N × Start N) (ContainerPath N) :=
    ⟨fun p => normalizedEuclideanBridge N s p.1 p.2,
      normalizedEuclideanBridge_measurable N s⟩
  letI : ProbabilityTheory.IsMarkovKernel K :=
    ⟨fun p => (OAIBridge.euclidean_endpoint N s p.1 p.2).1⟩
  have hw : Measurable (fun p : (Start N × Start N) × ContainerPath N =>
      endpointWeight N s p.1.1 p.1.2) := by
    unfold endpointWeight heatDensity
    fun_prop
  have heq : euclideanKernel N s = K.withDensity (fun p _ => endpointWeight N s p.1 p.2) := by
    ext p : 1
    rw [ProbabilityTheory.Kernel.withDensity_apply _ hw, withDensity_const]
    rfl
  rw [heq]
  exact ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity K (fun p _ => by
    unfold endpointWeight
    exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top))

theorem projectedPath_measurable (N : ℕ) (L : Length) :
    Measurable (projectedPath N L) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun x : ContainerPath N => projectConfiguration N L (x t))
  have hp : Continuous (projectConfiguration N L) := by
    unfold projectConfiguration project
    fun_prop
  exact hp.measurable.comp (ContinuousMap.measurable_eval t)

theorem liftedEndpoint_measurable (N : ℕ) (L : Length) (k : Sector N) :
    Measurable (fun p : Configuration N L × Configuration N L =>
      (representative N L p.1, liftedEndpoint N L (representative N L p.2) k)) := by
  exact ((representative_measurable N L).comp measurable_fst).prodMk
    (by
      have hr : Measurable (fun p : Configuration N L × Configuration N L =>
          representative N L p.2) := (representative_measurable N L).comp measurable_snd
      exact Measurable.of_eval fun i =>
        ((measurable_pi_apply i).comp hr).add measurable_const)

def torusKernel (N : ℕ) (L : Length) (s : Duration) :
    ProbabilityTheory.Kernel (Configuration N L × Configuration N L) (ConfigurationPath N L) :=
  ProbabilityTheory.Kernel.sum (fun k : Sector N =>
    ((euclideanKernel N s).comap
      (fun p => (representative N L p.1, liftedEndpoint N L (representative N L p.2) k))
      (liftedEndpoint_measurable N L k)).map (projectedPath N L))

theorem torusKernel_apply (N : ℕ) (L : Length) (s : Duration)
    (p : Configuration N L × Configuration N L) :
    torusKernel N L s p =
      torusBridge N L s (representative N L p.1) (representative N L p.2) := by
  simp only [torusKernel, ProbabilityTheory.Kernel.sum_apply,
    ProbabilityTheory.Kernel.map_apply _ (projectedPath_measurable N L),
    ProbabilityTheory.Kernel.comap_apply]
  rfl

theorem torusKernel_sfinite (N : ℕ) (L : Length) (s : Duration) :
    ProbabilityTheory.IsSFiniteKernel (torusKernel N L s) := by
  letI := euclideanKernel_sfinite N s
  unfold torusKernel
  infer_instance

theorem containerAllowed_open (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) : IsOpen (containerAllowed N L a Ω) := by
  have hD : IsOpen (dilatedContainer Ω L) :=
    (Homeomorph.smul (Units.mk0 L.val (ne_of_gt L.property))).isOpenMap Ω hΩ
  simp only [containerAllowed, setOf_and, setOf_forall]
  refine (isOpen_iInter_of_finite fun i => hD.preimage (continuous_apply i)).inter ?_
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun (_ : i ≠ j) =>
    isOpen_lt continuous_const (show Continuous (fun X : Start N => ‖X i - X j‖) by fun_prop)

theorem containerSurvives_open (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) : IsOpen (containerSurvives N L a Ω) := by
  simpa only [containerSurvives, range_subset_iff] using
    ContinuousMap.isOpen_setOfPred_range_subset (containerAllowed_open N L a Ω hΩ)

theorem survives_open (N : ℕ) (L : Length) (a : ℝ) : IsOpen (survives N L a) := by
  rw [(OAIBridge.configuration_path_correspondence N L a).2]
  exact OAI.HardSphere.staysAllowed_open N L a

end SFLean.Full.W.SLW027
