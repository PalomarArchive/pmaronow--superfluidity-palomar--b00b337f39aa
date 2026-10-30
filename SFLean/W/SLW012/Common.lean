module

public import SFLean.Full.Slabs.DetailedNodes
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW012
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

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

theorem isOpen_allowed (N : ℕ) (L : Length) (a : ℝ) : IsOpen (allowed N L a) := by
  change IsOpen {X : Configuration N L | ∀ i j, i ≠ j →
    a < torusDistance L (X i) (X j)}
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by
      unfold torusDistance
      fun_prop)

theorem isOpen_containerAllowed (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) : IsOpen (containerAllowed N L a Ω) := by
  have hU : IsOpen (dilatedContainer Ω L) :=
    isOpenMap_smul₀ L.property.ne' Ω hΩ
  change IsOpen ({X : Start N | ∀ i, X i ∈ dilatedContainer Ω L} ∩
    {X : Start N | ∀ i j, i ≠ j → a < ‖X i - X j‖})
  apply IsOpen.inter
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => hU.preimage (continuous_apply i)
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)

theorem measurable_survives (N : ℕ) (L : Length) (a : ℝ) :
    MeasurableSet (survives N L a) := by
  have h := ContinuousMap.isOpen_setOfPred_mapsTo (X := Time)
    isCompact_univ (isOpen_allowed N L a)
  have ho : IsOpen (survives N L a) := by
    simpa only [survives, mapsTo_univ_iff, mem_ofPred_eq] using h
  exact ho.measurableSet

theorem measurable_containerSurvives (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) : MeasurableSet (containerSurvives N L a Ω) := by
  have h := ContinuousMap.isOpen_setOfPred_mapsTo (X := Time)
    isCompact_univ (isOpen_containerAllowed N L a Ω hΩ)
  have ho : IsOpen (containerSurvives N L a Ω) := by
    simpa only [containerSurvives, mapsTo_univ_iff, mem_ofPred_eq] using h
  exact ho.measurableSet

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

theorem measurable_euclideanBridge (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => euclideanBridge N β p.1 p.2) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  have hn : Measurable (fun p : Start N × Start N =>
      normalizedEuclideanBridge N β p.1 p.2) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [normalizedEuclideanBridge,
      Measure.map_apply (measurable_euclideanPaths N β _ _) hs]
    exact measurable_measure_prodMk_left (ν := independentNoise N)
      (hs.preimage (measurable_euclideanPaths_joint N β))
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [euclideanBridge, Measure.smul_apply, smul_eq_mul]
  apply Measurable.mul
  · unfold endpointWeight heatDensity
    fun_prop
  · exact (Measure.measurable_coe hs).comp hn

theorem measurable_measure_sum {A B I : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [Countable I] (f : I → A → Measure B)
    (hf : ∀ i, Measurable (f i)) : Measurable (fun x => Measure.sum (fun i => f i x)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.sum_apply _ hs]
  exact Measurable.tsum fun i => (Measure.measurable_coe hs).comp (hf i)

theorem measurable_measure_smul {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (c : ℝ≥0∞) {f : A → Measure B} (hf : Measurable f) :
    Measurable (fun x => c • f x) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ((Measure.measurable_coe hs).comp hf).const_mul c

theorem measurable_measure_restrict {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {f : A → Measure B} (hf : Measurable f)
    {t : Set B} (ht : MeasurableSet t) : Measurable (fun x => (f x).restrict t) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.restrict_apply hs]
  exact (Measure.measurable_coe (hs.inter ht)).comp hf

theorem sum_bind {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Countable I] (μ : Measure A) (f : I → A → Measure B) (hf : ∀ i, Measurable (f i)) :
    Measure.sum (fun i => μ.bind (f i)) = μ.bind (fun x => Measure.sum (fun i => f i x)) := by
  ext s hs
  rw [Measure.sum_apply _ hs,
    Measure.bind_apply hs (measurable_measure_sum f hf).aemeasurable]
  simp_rw [Measure.bind_apply hs (hf _).aemeasurable, Measure.sum_apply _ hs]
  exact (lintegral_tsum fun i => ((Measure.measurable_coe hs).comp (hf i)).aemeasurable).symm

theorem restrict_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → Measure B} (hf : Measurable f)
    {t : Set B} (ht : MeasurableSet t) :
    (μ.bind f).restrict t = μ.bind (fun x => (f x).restrict t) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.bind_apply (hs.inter ht) hf.aemeasurable,
    Measure.bind_apply hs (measurable_measure_restrict hf ht).aemeasurable]
  simp only [Measure.restrict_apply hs]

theorem smul_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (c : ℝ≥0∞) {f : A → Measure B} (hf : Measurable f) :
    c • μ.bind f = μ.bind (fun x => c • f x) := by
  ext s hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.bind_apply hs hf.aemeasurable,
    Measure.bind_apply hs (measurable_measure_smul c hf).aemeasurable]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact (lintegral_const_mul c ((Measure.measurable_coe hs).comp hf)).symm

theorem bind_restrict_input {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → Measure B} (hf : Measurable f)
    {t : Set A} (ht : MeasurableSet t) (hz : ∀ x ∉ t, f x = 0) :
    μ.bind f = (μ.restrict t).bind f := by
  ext s hs
  rw [Measure.bind_apply hs hf.aemeasurable,
    Measure.bind_apply hs hf.aemeasurable, ← lintegral_indicator ht]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ t
  · rw [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, hz x hx]

theorem bind_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) {p : A → B} (hp : Measurable p)
    {f : B → Measure C} (hf : Measurable f) :
    (μ.map p).bind f = μ.bind (fun x => f (p x)) := by
  ext s hs
  rw [Measure.bind_apply hs hf.aemeasurable,
    Measure.bind_apply (f := fun x => f (p x)) hs (hf.comp hp).aemeasurable]
  exact lintegral_map ((Measure.measurable_coe hs).comp hf) hp

end SFLean.Full.W.SLW012
