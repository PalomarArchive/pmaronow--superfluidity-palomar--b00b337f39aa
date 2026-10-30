module

public import SFLean.Full.NCRI.LocalNodes
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX042
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurable_family_restrict {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : A → Measure X) (hμ : Measurable μ) (hfinite : ∀ a, IsFiniteMeasure (μ a))
    (S : Set (A × X)) (hS : MeasurableSet S) :
    Measurable (fun a => (μ a).restrict {x | (a,x) ∈ S}) := by
  let κ : ProbabilityTheory.Kernel A X := ⟨μ,hμ⟩
  apply Measure.measurable_of_measurable_coe
  intro T hT
  simp_rw [Measure.restrict_apply hT]
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
    ((measurable_snd hT).inter hS) hfinite (κ := κ)

theorem measurable_family_map {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : A → Measure X) (hμ : Measurable μ)
    (hfinite : ∀ a, IsFiniteMeasure (μ a)) (f : A × X → Y) (hf : Measurable f) :
    Measurable (fun a => (μ a).map (fun x => f (a,x))) := by
  let κ : ProbabilityTheory.Kernel A X := ⟨μ,hμ⟩
  apply Measure.measurable_of_measurable_coe
  intro T hT
  have heq (a : A) : (μ a).map (fun x => f (a,x)) T = μ a {x | f (a,x) ∈ T} :=
    Measure.map_apply (hf.comp measurable_prodMk_left) hT
  simp_rw [heq]
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
    (hT.preimage hf) hfinite (κ := κ)

theorem measurable_family_pi {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MeasurableSpace X] (μ : I → A → Measure X) (hμ : ∀ i, Measurable (μ i))
    (hfinite : ∀ i a, IsFiniteMeasure (μ i a)) :
    Measurable (fun a => Measure.pi (fun i => μ i a)) := by
  letI : ∀ a i, IsFiniteMeasure (μ i a) := fun a i => hfinite i a
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨S, hS, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (hS i (mem_univ i))).comp (hμ i)
  · simp_rw [Measure.pi_univ]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hμ i)

theorem measurable_bridge_inputs (δ : Duration) :
    Measurable (fun q : (R3 × R3) × (SFLean.Full.Defs.Paths.Direction 1 →
        SFLean.Full.Defs.Paths.Noise) =>
      SFLean.Full.Defs.Paths.euclideanPaths 1 δ (fun _ => q.1.1) (fun _ => q.1.2) q.2) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  apply Measurable.of_eval
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
  apply Measurable.of_eval
  intro c
  change Measurable (fun q : (R3 × R3) × (SFLean.Full.Defs.Paths.Direction 1 →
      SFLean.Full.Defs.Paths.Noise) => q.1.1 c + t.val * (q.1.2 c-q.1.1 c) +
        Real.sqrt (2*δ.val) * SFLean.Full.Defs.Paths.bridge (q.2 (i,c)) t)
  have hb := (ContinuousMap.measurable_eval t).comp
    (SFLean.Full.Defs.Paths.measurable_bridge.comp
      ((measurable_pi_apply (i,c)).comp
        (measurable_snd : Measurable (Prod.snd : (R3 × R3) ×
          (SFLean.Full.Defs.Paths.Direction 1 → SFLean.Full.Defs.Paths.Noise) → _))))
  fun_prop

theorem measurable_bridgeLaw (δ : Duration) :
    Measurable (fun q : R3 × R3 => bridgeLaw δ q.1 q.2) := by
  letI : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  letI : IsProbabilityMeasure (SFLean.Full.Defs.Paths.independentNoise 1) := by
    unfold SFLean.Full.Defs.Paths.independentNoise
    infer_instance
  have hm : Measurable (fun q : R3 × R3 =>
      SFLean.Full.Defs.Paths.normalizedEuclideanBridge 1 δ (fun _ => q.1) (fun _ => q.2)) := by
    exact measurable_family_map _ measurable_const (fun _ => inferInstance) _
      (measurable_bridge_inputs δ)
  exact (Measure.measurable_map
    (fun z => SFLean.Full.Defs.Paths.containerParticlePath 1 z 0) (by
      apply ContinuousMap.measurable_iff_eval.2
      intro t
      exact (measurable_pi_apply 0).comp (ContinuousMap.measurable_eval t))).comp hm

theorem finite_bridgeLaw (δ : Duration) (y z : R3) :
    IsFiniteMeasure (bridgeLaw δ y z) := by
  letI : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge
    SFLean.Full.Defs.Paths.normalizedEuclideanBridge SFLean.Full.Defs.Paths.independentNoise
  infer_instance

theorem measurable_bridgeMeasure (δ : Duration) :
    Measurable (fun q : R3 × R3 => bridgeMeasure δ q.1 q.2) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [bridgeMeasure, Measure.smul_apply, smul_eq_mul]
  apply Measurable.mul
  · unfold SFLean.Full.Defs.Paths.heatDensity
    fun_prop
  · exact (Measure.measurable_coe hA).comp (measurable_bridgeLaw δ)

theorem finite_bridgeMeasure (δ : Duration) (y z : R3) :
    IsFiniteMeasure (bridgeMeasure δ y z) := by
  letI := finite_bridgeLaw δ y z
  unfold bridgeMeasure
  exact ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

end SFLean.Full.W.LNX042
