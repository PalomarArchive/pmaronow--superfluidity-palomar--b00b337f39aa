module

public import SFLean.Full.Slabs.Foundations
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.SLW022
open SFLean.Full.Defs.Paths

theorem configuration_open_positive (N : ℕ) :
    Measure.IsOpenPosMeasure (configurationLebesgue N) := by
  unfold configurationLebesgue euclideanLebesgue
  infer_instance

theorem diagonal_bridge_positive (hsmall : BridgeSmallBallStatement)
    (N : ℕ) (β : Duration) (U : Set (ContainerPath N)) (hU : IsOpen U)
    (X : Start N) (hX : ContinuousMap.const Time X ∈ U) :
    0 < euclideanBridge N β X X U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hX
  have hsub : {x : ContainerPath N | ∀ t : Time, ∀ i, ‖x t i - X i‖ < ε} ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hε]
    intro t
    exact (dist_pi_lt_iff hε).2 fun i => by
      simpa only [ContinuousMap.const_apply, dist_eq_norm] using hx t i
  have hpos := (hsmall N β X ε hε).trans_le (measure_mono hsub)
  have hw : endpointWeight N β X X ≠ 0 := by
    unfold endpointWeight
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    unfold heatDensity
    exact mul_pos (Real.rpow_pos_of_pos
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) β.property) _) (Real.exp_pos _)
  simpa only [euclideanBridge, Measure.smul_apply, smul_eq_mul] using
    (pos_iff_ne_zero.mpr (mul_ne_zero hw hpos.ne'))

theorem measurable_map_family {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : Measure B) [SFinite μ]
    (F : A → B → C) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun a => μ.map (F a)) := by
  have h := (Measure.measurable_map (Function.uncurry F) hF).comp
    (Measurable.map_prodMk_left (ν := μ) (α := A))
  simpa only [Measure.map_map hF measurable_prodMk_left, Function.comp_def,
    Function.uncurry_apply_pair] using h

theorem measurable_diagonal_paths (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × (Direction N → Noise) =>
      euclideanPaths N β p.1 p.1 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro c
  change Measurable (fun p : Start N × (Direction N → Noise) =>
    p.1 i c + t.val * (p.1 i c - p.1 i c) +
      Real.sqrt (2 * β.val) * bridge (p.2 (i,c)) t)
  have hb : Measurable (fun p : Start N × (Direction N → Noise) =>
      bridge (p.2 (i,c)) t) :=
    ((ContinuousMap.measurable_eval t).comp measurable_bridge).comp
      ((measurable_pi_apply (i,c)).comp measurable_snd)
  fun_prop

theorem measurable_diagonal_bridge (N : ℕ) (β : Duration) :
    Measurable (fun X : Start N => euclideanBridge N β X X) := by
  have : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  have hn : Measurable (fun X : Start N => normalizedEuclideanBridge N β X X) :=
    measurable_map_family (independentNoise N) (fun X ω => euclideanPaths N β X X ω)
      (measurable_diagonal_paths N β)
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [euclideanBridge, Measure.smul_apply, smul_eq_mul, endpointWeight, sub_self]
  exact ((Measure.measurable_coe hs).comp hn).const_mul _

theorem continuous_projected_path (N : ℕ) (L : Length) :
    Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time =>
    projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

end SFLean.Full.W.SLW022
