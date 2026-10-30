module

public import SFLean.Full.Cycles.ProductNodes
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CYW010
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem continuous_projected (N : ℕ) (L : Length) : Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time =>
    projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem continuous_split_start {N m r : ℕ} (e : SplitLabels N m r) :
    Continuous (splitStart e) := by
  unfold splitStart
  fun_prop

theorem continuous_split_euclidean {N m r : ℕ} (e : SplitLabels N m r) :
    Continuous (splitEuclideanPath e) := by
  apply Continuous.prodMk
  all_goals
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time => fun i => p.1 p.2 _)
    fun_prop

theorem continuous_split_torus {N m r : ℕ} (L : Length) (e : SplitLabels N m r) :
    Continuous (splitTorusPath L e) := by
  apply Continuous.prodMk
  all_goals
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ConfigurationPath N L × Time => fun i => p.1 p.2 _)
    fun_prop

theorem map_bind {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) {f : A → Measure B} (hf : Measurable f)
    {g : B → C} (hg : Measurable g) :
    (μ.bind f).map g = μ.bind (fun x => (f x).map g) := by
  unfold Measure.bind
  rw [← Measure.join_map_map hg, Measure.map_map (Measure.measurable_map g hg) hf]
  rfl

theorem bind_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) {g : A → B} (hg : Measurable g)
    {f : B → Measure C} (hf : Measurable f) :
    (μ.map g).bind f = μ.bind (fun x => f (g x)) := by
  unfold Measure.bind
  rw [Measure.map_map hf hg]
  rfl

theorem measurable_product {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] {f : A → Measure B} {g : A → Measure C}
    (hf : Measurable f) (hg : Measurable g)
    (hff : ∀ a, IsFiniteMeasure (f a)) (hgf : ∀ a, IsFiniteMeasure (g a)) :
    Measurable (fun a => (f a).prod (g a)) := by
  exact FiniteMeasure.measurable_fun_prod.comp
    ((Measurable.subtype_mk hf (h := hff)).prodMk
      (Measurable.subtype_mk hg (h := hgf)))

theorem bind_product {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (ν : Measure B) [SFinite ν]
    {f : A → Measure C} {g : B → Measure D} (hf : Measurable f) (hg : Measurable g)
    (hff : ∀ a, IsFiniteMeasure (f a)) (hgf : ∀ b, IsFiniteMeasure (g b))
    [IsFiniteMeasure (μ.bind f)] [IsFiniteMeasure (ν.bind g)] :
    (μ.prod ν).bind (fun p => (f p.1).prod (g p.2)) = (μ.bind f).prod (ν.bind g) := by
  have hp : Measurable (fun p : A × B => (f p.1).prod (g p.2)) :=
    measurable_product (hf.comp measurable_fst) (hg.comp measurable_snd)
    (fun p => hff p.1) (fun p => hgf p.2)
  apply (Measure.prod_eq _).symm
  intro s t hs ht
  rw [Measure.bind_apply (hs.prod ht) hp.aemeasurable,
    Measure.bind_apply hs hf.aemeasurable, Measure.bind_apply ht hg.aemeasurable]
  simp_rw [Measure.prod_prod]
  exact lintegral_prod_mul ((Measure.measurable_coe hs).comp hf).aemeasurable
    ((Measure.measurable_coe ht).comp hg).aemeasurable

theorem start_finite (N : ℕ) (L : Length) : IsFiniteMeasure (startLaw N L) := by
  letI : IsFiniteMeasureOnCompacts euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  letI : IsFiniteMeasureOnCompacts (configurationLebesgue N) := by
    unfold configurationLebesgue
    infer_instance
  let K : Set R3 := WithLp.toLp 2 '' (univ.pi (fun _ : Fin 3 => Icc 0 L.val))
  have hK : IsCompact K :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).image (by fun_prop)
  have hs : fundamentalCube N L ⊆ univ.pi (fun _ : Fin N => K) := by
    intro X hX i _
    exact ⟨WithLp.ofLp (X i), fun c _ => ⟨(hX i c).1, (hX i c).2.le⟩, rfl⟩
  refine ⟨?_⟩
  rw [startLaw, Measure.restrict_apply_univ]
  exact (measure_mono hs).trans_lt (isCompact_univ_pi (fun _ => hK)).measure_lt_top

theorem normalized_probability (N : ℕ) (β : Duration) (X Y : Start N) :
    IsProbabilityMeasure (normalizedEuclideanBridge N β X Y) := by
  letI : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  letI : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  unfold normalizedEuclideanBridge
  infer_instance

theorem weight_finite (N : ℕ) (β : Duration) (X Y : Start N) :
    endpointWeight N β X Y ≠ ∞ := by
  exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

theorem bridge_finite (N : ℕ) (β : Duration) (X Y : Start N) :
    IsFiniteMeasure (euclideanBridge N β X Y) := by
  letI := normalized_probability N β X Y
  exact (normalizedEuclideanBridge N β X Y).smul_finite (weight_finite N β X Y)

theorem bridge_mass (N : ℕ) (β : Duration) (X Y : Start N) :
    euclideanBridge N β X Y univ = endpointWeight N β X Y := by
  letI := normalized_probability N β X Y
  simp [euclideanBridge]

theorem weight_bound (N : ℕ) (β : Duration) (X Y : Start N) :
    endpointWeight N β X Y ≤ endpointWeight N β 0 0 := by
  apply Finset.prod_le_prod
  intro i _
  apply ENNReal.ofReal_le_ofReal
  have hβ := β.property
  have he : Real.exp (-‖Y i - X i‖ ^ 2 / (4 * β.val)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  simpa [heatDensity] using mul_le_mul_of_nonneg_left he
    (Real.rpow_nonneg (by positivity : 0 ≤ 4 * Real.pi * β.val) (-3 / 2 : ℝ))

end SFLean.Full.W.CYW010
