module

public import SFLean.Full.Slabs.Foundations
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW018
open SFLean.Full.Defs.Paths

/-- A jointly measurable map sends a fixed s-finite law to a measurable family. -/
theorem measurable_map_family {P E F : Type*} [MeasurableSpace P]
    [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E) [SFinite μ]
    (f : P × E → F) (hf : Measurable f) :
    Measurable (fun p => μ.map (fun x => f (p, x))) := by
  have hm : Measurable (fun p : P => (μ.map (Prod.mk p)).map f) :=
    (Measure.measurable_map f hf).comp Measurable.map_prodMk_left
  simpa only [Measure.map_map hf measurable_prodMk_left, Function.comp_def] using hm

/-- The canonical real representatives are Borel, including at the cut of the circle. -/
theorem measurable_representative (N : ℕ) (L : Length) :
    Measurable (representative N L) := by
  have : Fact (0 < L.val) := ⟨L.property⟩
  have he : Measurable (AddCircle.equivIco L.val 0) :=
    measurable_of_continuousOn_compl_singleton 0 (fun x hx =>
      (AddCircle.continuousAt_equivIco L.val 0 hx).continuousWithinAt)
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro c
  exact (measurable_subtype_coe.comp he).comp
    ((measurable_pi_apply c).comp (measurable_pi_apply i))

/-- Endpoint interpolation and the pinned Gaussian noise are jointly Borel. -/
theorem measurable_euclideanPaths_joint (N : ℕ) (β : Duration) :
    Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N β p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 _).comp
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

theorem measurable_endpointWeight (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => endpointWeight N β p.1 p.2) := by
  unfold endpointWeight heatDensity
  fun_prop

theorem measurable_euclideanBridge_family (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => euclideanBridge N β p.1 p.2) := by
  have : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  have hn : Measurable (fun p : Start N × Start N =>
      normalizedEuclideanBridge N β p.1 p.2) :=
    measurable_map_family (independentNoise N) _ (measurable_euclideanPaths_joint N β)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [euclideanBridge, Measure.smul_apply, smul_eq_mul]
  exact (measurable_endpointWeight N β).mul ((Measure.measurable_coe hs).comp hn)

theorem continuous_projectedPath (N : ℕ) (L : Length) :
    Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time =>
    projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

/-- Countably many lifted endpoint bridges give a Borel torus bridge family. -/
theorem measurable_torusBridge_family (N : ℕ) (L : Length) (β : Duration) :
    Measurable (fun p : Start N × Start N => torusBridge N L β p.1 p.2) := by
  have hl (k : Sector N) :
      Measurable (fun p : Start N × Start N => (p.1, liftedEndpoint N L p.2 k)) := by
    have h : Continuous (fun p : Start N × Start N => (p.1, liftedEndpoint N L p.2 k)) := by
      unfold liftedEndpoint
      fun_prop
    exact h.measurable
  have hk (k : Sector N) : Measurable (fun p : Start N × Start N =>
      (euclideanBridge N β p.1 (liftedEndpoint N L p.2 k)).map (projectedPath N L)) := by
    have hb := (measurable_euclideanBridge_family N β).comp (hl k)
    have hm := (Measure.measurable_map (projectedPath N L)
      (continuous_projectedPath N L).measurable).comp hb
    exact hm
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [torusBridge, Measure.sum_apply _ hs]
  exact Measurable.tsum (fun k => (Measure.measurable_coe hs).comp (hk k))

theorem BridgeFamilyMeasurableStatement_holds :
    SFLean.Full.Slabs.BridgeFamilyMeasurableStatement := by
  constructor
  · intro N L a _ s
    change Measurable (fun c : Configuration N L × Configuration N L =>
      torusBridge N L s (representative N L c.1) (representative N L c.2))
    have hr : Measurable (fun c : Configuration N L × Configuration N L =>
        (representative N L c.1, representative N L c.2)) :=
      ((measurable_representative N L).comp measurable_fst).prodMk
        ((measurable_representative N L).comp measurable_snd)
    have hm := (measurable_torusBridge_family N L s).comp hr
    exact hm
  · intro N L a Ω x₀ _ s
    change Measurable (fun c : Start N × Start N => euclideanBridge N s c.1 c.2)
    exact measurable_euclideanBridge_family N s

end SFLean.Full.W.SLW018
