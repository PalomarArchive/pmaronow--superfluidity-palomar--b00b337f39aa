module

public import SFLean.W.LNX039.Events

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LNX039
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurable_finite_pi {X I Y : Type*} [MeasurableSpace X] [Fintype I]
    [MeasurableSpace Y] (μ : X → I → Measure Y)
    (hm : ∀ i, Measurable (fun x => μ x i)) (hf : ∀ x i, IsFiniteMeasure (μ x i)) :
    Measurable (fun x => Measure.pi (μ x)) := by
  letI (x : X) (i : I) : IsFiniteMeasure (μ x i) := hf x i
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨s, hs, rfl⟩
    simp only [mem_univ_pi, mem_ofPred_eq] at hs
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hs i)).comp (hm i)
  · simp only [Measure.pi_univ]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hm i)

theorem measurable_variable_restrict {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : X → Measure Y) (hm : Measurable μ) (hf : ∀ x, IsFiniteMeasure (μ x))
    (A : Set (X × Y)) (hA : MeasurableSet A) :
    Measurable (fun x => (μ x).restrict (Prod.mk x ⁻¹' A)) := by
  let κ : ProbabilityTheory.Kernel X Y := ⟨μ, hm⟩
  apply Measure.measurable_of_measurable_coe
  intro B hB
  change Measurable (fun x => (μ x).restrict (Prod.mk x ⁻¹' A) B)
  simp only [Measure.restrict_apply hB]
  have h : MeasurableSet (A ∩ Prod.snd ⁻¹' B) := hA.inter (measurable_snd hB)
  convert ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) h hf using 1
  funext x
  congr 1
  ext y
  simp [and_comm]

theorem measurable_variable_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : X → Measure Y) (hm : Measurable μ)
    (hf : ∀ x, IsFiniteMeasure (μ x)) (f : X × Y → Z) (hfm : Measurable f) :
    Measurable (fun x => (μ x).map (fun y => f (x, y))) := by
  let κ : ProbabilityTheory.Kernel X Y := ⟨μ, hm⟩
  apply Measure.measurable_of_measurable_coe
  intro A hA
  change Measurable (fun x => (μ x).map (fun y => f (x, y)) A)
  have heq (x : X) : (μ x).map (fun y => f (x, y)) A =
      μ x (Prod.mk x ⁻¹' (f ⁻¹' A)) :=
    Measure.map_apply (hfm.comp measurable_prodMk_left) hA
  simp_rw [heq]
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) (hfm hA) hf

theorem probability_independentNoise (n : ℕ) :
    IsProbabilityMeasure (SFLean.Full.Defs.Paths.independentNoise n) := by
  unfold SFLean.Full.Defs.Paths.independentNoise SFLean.Full.Defs.Paths.noiseLaw
  infer_instance

theorem probability_bridgeLaw (δ : Duration) (y z : R3) : IsProbabilityMeasure (bridgeLaw δ y z) := by
  letI := probability_independentNoise 1
  unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge
    SFLean.Full.Defs.Paths.normalizedEuclideanBridge
  infer_instance

theorem finite_bridgeMeasure (δ : Duration) (y z : R3) : IsFiniteMeasure (bridgeMeasure δ y z) := by
  letI := probability_bridgeLaw δ y z
  refine ⟨?_⟩
  rw [bridgeMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

set_option maxHeartbeats 800000 in
theorem measurable_euclideanPaths_joint (n : ℕ) (δ : Duration) :
    Measurable (fun z : (SFLean.Full.Defs.Paths.Start n × SFLean.Full.Defs.Paths.Start n) ×
      (SFLean.Full.Defs.Paths.Direction n → SFLean.Full.Defs.Paths.Noise) =>
      SFLean.Full.Defs.Paths.euclideanPaths n δ z.1.1 z.1.2 z.2) := by
  let F (z : (SFLean.Full.Defs.Paths.Start n × SFLean.Full.Defs.Paths.Start n) ×
      (SFLean.Full.Defs.Paths.Direction n → C(Time, ℝ))) : SFLean.Full.Defs.Paths.ContainerPath n :=
    ⟨fun t i => WithLp.toLp 2 (fun c => z.1.1 i c + t.val*(z.1.2 i c-z.1.1 i c) +
      Real.sqrt (2*δ.val)*z.2 (i,c) t), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ((SFLean.Full.Defs.Paths.Start n × SFLean.Full.Defs.Paths.Start n) ×
        (SFLean.Full.Defs.Paths.Direction n → C(Time, ℝ))) × Time => fun i => WithLp.toLp 2 (fun c =>
      z.1.1.1 i c + z.2.val*(z.1.1.2 i c-z.1.1.1 i c) + Real.sqrt (2*δ.val)*z.1.2 (i,c) z.2))
    fun_prop
  have hn : Measurable (fun ω : SFLean.Full.Defs.Paths.Direction n → SFLean.Full.Defs.Paths.Noise =>
      fun d => SFLean.Full.Defs.Paths.bridge (ω d)) :=
    Measurable.of_eval fun d => SFLean.Full.Defs.Paths.measurable_bridge.comp (measurable_pi_apply d)
  change Measurable (fun z : (SFLean.Full.Defs.Paths.Start n × SFLean.Full.Defs.Paths.Start n) ×
      (SFLean.Full.Defs.Paths.Direction n → SFLean.Full.Defs.Paths.Noise) =>
    F (z.1, fun d => SFLean.Full.Defs.Paths.bridge (z.2 d)))
  exact hF.measurable.comp (measurable_fst.prodMk (hn.comp measurable_snd))

theorem measurable_bridgeLaw (δ : Duration) : Measurable (fun z : R3 × R3 => bridgeLaw δ z.1 z.2) := by
  have hpart : Continuous (fun z : SFLean.Full.Defs.Paths.ContainerPath 1 =>
      SFLean.Full.Defs.Paths.containerParticlePath 1 z 0) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : SFLean.Full.Defs.Paths.ContainerPath 1 × Time => z.1 z.2 0)
    fun_prop
  have hsingle : Measurable (fun z : (R3 × R3) ×
      (SFLean.Full.Defs.Paths.Direction 1 → SFLean.Full.Defs.Paths.Noise) =>
      SFLean.Full.Defs.Paths.containerParticlePath 1
        (SFLean.Full.Defs.Paths.euclideanPaths 1 δ (fun _ => z.1.1) (fun _ => z.1.2) z.2) 0) :=
    hpart.measurable.comp ((measurable_euclideanPaths_joint 1 δ).comp
      ((Measurable.of_eval fun _ => measurable_fst.fst).prodMk
        (Measurable.of_eval fun _ => measurable_fst.snd) |>.prodMk measurable_snd))
  letI := probability_independentNoise 1
  have hm := measurable_variable_map (fun _ : R3 × R3 => SFLean.Full.Defs.Paths.independentNoise 1)
    measurable_const (fun _ => inferInstance) _ hsingle
  convert hm using 1
  funext z
  unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge SFLean.Full.Defs.Paths.normalizedEuclideanBridge
  rw [Measure.map_map hpart.measurable (SFLean.Full.Defs.Paths.measurable_euclideanPaths _ _ _ _)]
  rfl

theorem measurable_bridgeMeasure (δ : Duration) :
    Measurable (fun z : R3 × R3 => bridgeMeasure δ z.1 z.2) := by
  have hh : Measurable (fun z : R3 × R3 =>
      ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity δ (z.2-z.1))) := by
    apply Measurable.ennreal_ofReal
    unfold SFLean.Full.Defs.Paths.heatDensity
    fun_prop
  apply Measure.measurable_of_measurable_coe
  intro A hA
  change Measurable (fun z : R3 × R3 => bridgeMeasure δ z.1 z.2 A)
  simp only [bridgeMeasure, Measure.smul_apply, smul_eq_mul]
  exact hh.mul ((Measure.measurable_coe hA).comp (measurable_bridgeLaw δ))

end SFLean.Full.W.LNX039
