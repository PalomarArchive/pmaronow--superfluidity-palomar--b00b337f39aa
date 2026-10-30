module

public import SFLean.W.LTX021.Coordinates
public import SFLean.W.LTX021.FiniteBridge
public import SFLean.W.LTX021.KernelTools

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option maxHeartbeats 400000

namespace SFLean.Full.W.LTX021
open SFLean.Full.Torus SFLean.Full.Defs.Paths

theorem continuous_projectedPath (N : ℕ) (L : Length) : Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ContainerPath N × Time => projectConfiguration N L (z.1 z.2))
  unfold projectConfiguration project
  fun_prop

theorem continuous_particlePath (N : ℕ) (L : Length) (i : Fin N) :
    Continuous (fun x => particlePath N L x i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ConfigurationPath N L × Time => z.1 z.2 i)
  fun_prop

theorem measurable_euclideanPaths_joint (N : ℕ) (β : Duration) :
    Measurable (fun z : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N β z.1.1 z.1.2 z.2) := by
  let F (q : (Start N × Start N) × (Direction N → C(Time,ℝ))) : ContainerPath N :=
    ⟨fun t i => WithLp.toLp 2 (fun c => q.1.1 i c + t.val*(q.1.2 i c-q.1.1 i c) +
      Real.sqrt (2*β.val)*q.2 (i,c) t), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ((Start N × Start N) ×
      (Direction N → C(Time,ℝ))) × Time => fun i => WithLp.toLp 2 (fun c =>
        z.1.1.1 i c + z.2.val*(z.1.1.2 i c-z.1.1.1 i c) +
          Real.sqrt (2*β.val)*z.1.2 (i,c) z.2))
    fun_prop
  change Measurable (F ∘ fun z : (Start N × Start N) × (Direction N → Noise) =>
    (z.1,fun d => bridge (z.2 d)))
  exact hF.measurable.comp (measurable_fst.prodMk (Measurable.of_eval fun d =>
    measurable_bridge.comp ((measurable_pi_apply d).comp measurable_snd)))

attribute [local irreducible] euclideanPaths

theorem measurable_normalizedEuclideanBridge (N : ℕ) (β : Duration) :
    Measurable (fun q : Start N × Start N => normalizedEuclideanBridge N β q.1 q.2) := by
  letI : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  letI : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  exact measurable_parametric_map (independentNoise N) (measurable_euclideanPaths_joint N β)

attribute [local irreducible] normalizedEuclideanBridge

theorem measurable_euclideanBridge (N : ℕ) (β : Duration) :
    Measurable (fun q : Start N × Start N => euclideanBridge N β q.1 q.2) := by
  apply measurable_smul_measure _ (measurable_normalizedEuclideanBridge N β)
  unfold endpointWeight heatDensity
  fun_prop

attribute [local irreducible] euclideanBridge

theorem measurable_torusBridge (N : ℕ) (L : Length) (β : Duration) :
    Measurable (fun q : Start N × Start N => torusBridge N L β q.1 q.2) := by
  have hk (k : Sector N) : Measurable (fun q : Start N × Start N =>
      (euclideanBridge N β q.1 (liftedEndpoint N L q.2 k)).map (projectedPath N L)) := by
    have he : Measurable (fun q : Start N × Start N =>
        (q.1,liftedEndpoint N L q.2 k)) := by
      apply measurable_fst.prodMk
      unfold liftedEndpoint
      fun_prop
    exact (Measure.measurable_map _ (continuous_projectedPath N L).measurable).comp
      ((measurable_euclideanBridge N β).comp he)
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [torusBridge, Measure.sum_apply _ hA]
  exact Measurable.ennreal_tsum fun k => (Measure.measurable_coe hA).comp (hk k)

attribute [local irreducible] torusBridge representative

theorem measurable_singleBridge (p : SlabParams) (i j : Row p) :
    Measurable (fun E => singleBridge p E i j) := by
  have hx : Measurable (fun E : Exposed p =>
      fun _ : Fin 1 => representative p.N (side p) E.1.1 i) := by
    apply Measurable.of_eval
    intro a
    exact (measurable_pi_apply i).comp
      ((measurable_representative p.N (side p)).comp measurable_fst.fst)
  have hy : Measurable (fun E : Exposed p =>
      fun _ : Fin 1 => representative p.N (side p) E.1.2 j) := by
    apply Measurable.of_eval
    intro a
    exact (measurable_pi_apply j).comp
      ((measurable_representative p.N (side p)).comp measurable_fst.snd)
  exact (Measure.measurable_map _ (continuous_particlePath 1 (side p) 0).measurable).comp
    ((measurable_torusBridge 1 (side p) (slabDuration p)).comp (hx.prodMk hy))

attribute [local irreducible] singleBridge

theorem singleBridge_finite (p : SlabParams) (hs : standing p) (E : Exposed p) (i j : Row p) :
    IsFiniteMeasure (singleBridge p E i j) := by
  have hL : 3 ≤ (side p).val := by
    change (3 : ℝ) ≤ p.K.val
    exact_mod_cast (show 3 ≤ p.K.val from le_trans (by norm_num) hs.2.2.1)
  have hβ : (slabDuration p).val ≤ 2 := by
    change 2*p.t.val ≤ 2
    linarith [hs.2.2.2.2.2.1]
  letI := torusBridge_one_finite (side p) (slabDuration p) hL hβ
    (fun _ => representative p.N (side p) E.1.1 i)
    (fun _ => representative p.N (side p) E.1.2 j)
  unfold singleBridge
  infer_instance

theorem rowKernel_finite (p : SlabParams) (hs : standing p) (E : Exposed p) (i j : Row p) :
    IsFiniteMeasure (rowKernel p E i j) := by
  letI := singleBridge_finite p hs E i j
  unfold rowKernel
  infer_instance

theorem measurable_rowKernel (hb : HalfEventsBorelStatement) (p : SlabParams)
    (hs : standing p) (i j : Row p) : Measurable (fun E => rowKernel p E i j) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hB : MeasurableSet {z : Exposed p × RowPath p | z.2 ∈ A ∧ z.2 ∈ permitted p z.1 i j} :=
    (hA.preimage measurable_snd).inter ((hb p hs).2.2 i j)
  have hm := measurable_fiber_eval (fun E => singleBridge p E i j)
    (measurable_singleBridge p i j) (fun E => singleBridge_finite p hs E i j) hB
  convert hm using 1
  funext E
  rw [rowKernel, Measure.restrict_apply hA]
  rfl

end SFLean.Full.W.LTX021
