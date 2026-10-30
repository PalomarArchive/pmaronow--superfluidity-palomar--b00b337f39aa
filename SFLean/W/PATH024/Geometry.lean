module

public import SFLean.Full.Winding.KernelNodes
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.PATH024
open SFLean.Full.Defs.Paths

attribute [local irreducible] euclideanBridge torusBridge killedKernel

theorem continuous_projectConfiguration (N : ℕ) (L : Length) :
    Continuous (projectConfiguration N L) := by
  unfold projectConfiguration project
  fun_prop

theorem continuous_projectedPath (N : ℕ) (L : Length) :
    Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_projectConfiguration N L).comp (by fun_prop)

theorem project_representative (N : ℕ) (L : Length) (X : Configuration N L) :
    projectConfiguration N L (representative N L X) = X := by
  funext i c
  exact (QuotientAddGroup.equivIcoMod L.property 0).symm_apply_apply (X i c)

theorem measurable_representative (N : ℕ) (L : Length) :
    Measurable (representative N L) := by
  have : Fact (0 < L.val) := ⟨L.property⟩
  have hm : Measurable (AddCircle.equivIco L.val (0 : ℝ)) :=
    measurable_of_continuousOn_compl_singleton _
      (continuousOn_of_forall_continuousAt fun x hx =>
        AddCircle.continuousAt_equivIco L.val 0 hx)
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 _).comp
  exact Measurable.of_eval fun c => measurable_subtype_coe.comp
    (hm.comp ((measurable_pi_apply c).comp (measurable_pi_apply i)))

theorem startLaw_finite (N : ℕ) (L : Length) : startLaw N L univ < ⊤ := by
  let : IsFiniteMeasureOnCompacts (configurationLebesgue N) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  have h : Bornology.IsBounded (fundamentalCube N L) := by
    apply Bornology.IsBounded.subset (Bornology.IsBounded.pi
      (fun _ : Fin N => Metric.isBounded_closedBall (x := (0 : R3)) (r := 3 * L.val)))
    intro X hX
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Metric.mem_closedBall,
      dist_zero_right]
    intro i
    rw [EuclideanSpace.norm_eq]
    have hc : ∀ c, (X i c)^2 ≤ L.val^2 := by
      intro c
      nlinarith [(hX i c).1, (hX i c).2, L.property]
    apply (Real.sqrt_le_left (mul_nonneg (by norm_num) L.property.le)).2
    calc
      ∑ c : Fin 3, ‖X i c‖ ^ 2 ≤ ∑ c : Fin 3, L.val^2 :=
        Finset.sum_le_sum (fun c _ => by simpa [Real.norm_eq_abs, sq_abs] using hc c)
      _ ≤ (3 * L.val)^2 := by simp; nlinarith [sq_nonneg L.val]
  change (configurationLebesgue N).restrict (fundamentalCube N L) univ < ⊤
  rw [Measure.restrict_apply_univ]
  exact h.measure_lt_top

theorem measurable_torusBridge (hj : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) :
    Measurable (fun p : Start N × Start N => torusBridge N L β p.1 p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [torusBridge, Measure.sum_apply _ hs,
    Measure.map_apply (continuous_projectedPath N L).measurable hs]
  apply Measurable.tsum
  intro k
  have hf : Measurable (fun p : Start N × Start N =>
      (p.1, liftedEndpoint N L p.2 k)) := by
    unfold liftedEndpoint
    exact measurable_fst.prodMk (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_snd).add measurable_const)
  have he : Measurable (fun p : Start N × Start N =>
      euclideanBridge N β p.1 (liftedEndpoint N L p.2 k)) :=
    (hj N β).comp hf
  exact (Measure.measurable_coe ((continuous_projectedPath N L).measurable hs)).comp he

theorem measurable_killedKernel (hj : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    Measurable (fun p : Configuration N L × Configuration N L =>
      killedKernel N L a β p.1 p.2) := by
  unfold killedKernel
  have he := (measurable_torusBridge hj N L β).comp
    (((measurable_representative N L).comp measurable_fst).prodMk
      ((measurable_representative N L).comp measurable_snd))
  exact (Measure.measurable_coe (hd.1 N L a).2.measurableSet).comp he

theorem measurable_symmetrizedKernel (hj : EuclideanKernelMeasurableStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    Measurable (fun p : Configuration N L × Configuration N L =>
      symmetrizedKernel N L a β p.1 p.2) := by
  unfold symmetrizedKernel
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  have hf : Measurable (fun p : Configuration N L × Configuration N L =>
      (p.1, fun i => p.2 (π i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (π i)).comp measurable_snd)
  exact (measurable_killedKernel hj hd N L a β).comp hf

theorem measurable_euclideanBridge : EuclideanKernelMeasurableStatement := by
  intro N β
  let : IsProbabilityMeasure (independentNoise N) := by
    unfold independentNoise noiseLaw
    infer_instance
  have hm : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) => euclideanPaths N β p.1.1 p.1.2 p.2) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    apply Measurable.of_eval
    intro i
    apply (WithLp.measurable_toLp 2 _).comp
    apply Measurable.of_eval
    intro c
    have hb : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) => bridge (p.2 (i,c)) t) :=
      (ContinuousMap.measurable_eval t).comp (measurable_bridge.comp ((measurable_pi_apply (i,c)).comp measurable_snd))
    change Measurable (fun p : (Start N × Start N) × (Direction N → Noise) => p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c) + Real.sqrt (2 * β.val) * bridge (p.2 (i,c)) t)
    exact (by fun_prop : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) => p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c))).add (hb.const_mul _)
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [euclideanBridge, Measure.smul_apply, smul_eq_mul]
  apply Measurable.mul
  · unfold endpointWeight heatDensity
    fun_prop
  · simp only [normalizedEuclideanBridge, Measure.map_apply (measurable_euclideanPaths N β _ _) hs]
    have hi := (measurable_const : Measurable (fun _ : (Start N × Start N) × (Direction N → Noise) => (1 : ℝ≥0∞))).indicator (hm hs)
    change Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      (euclideanPaths N β p.1.1 p.1.2 ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) p.2) at hi
    have heq : (fun p : Start N × Start N => ∫⁻ ω,
        (euclideanPaths N β p.1 p.2 ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) ω
          ∂independentNoise N) =
        (fun p : Start N × Start N =>
          (independentNoise N) (euclideanPaths N β p.1 p.2 ⁻¹' s)) := by
      funext p
      exact lintegral_indicator_one ((measurable_euclideanPaths N β p.1 p.2) hs)
    rw [← heq]
    exact hi.lintegral_prod_right' (ν := independentNoise N)

end SFLean.Full.W.PATH024
