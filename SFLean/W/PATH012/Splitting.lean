module

public import SFLean.Full.Defs.Paths.BridgeNodes
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.PATH012
open SFLean.Full.Defs.Paths

theorem continuous_projectedPath (N : ℕ) (L : Length) : Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time =>
    projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem continuous_splitEuclidean (N : ℕ) (β γ : Duration) :
    Continuous (splitEuclidean N β γ) := by
  unfold splitEuclidean
  refine (continuous_eval_const _).prodMk ?_
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time => p.1 (prefixTime β γ p.2))
    unfold prefixTime
    fun_prop
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time => p.1 (suffixTime β γ p.2))
    unfold suffixTime
    fun_prop

theorem split_survives_iff (N : ℕ) (L : Length) (a : ℝ) (β γ : Duration)
    (x : ContainerPath N) :
    projectedPath N L x ∈ survives N L a ↔
      projectedPath N L (splitEuclidean N β γ x).2.1 ∈ survives N L a ∧
      projectedPath N L (splitEuclidean N β γ x).2.2 ∈ survives N L a := by
  change (∀ t : Time, projectConfiguration N L (x t) ∈ allowed N L a) ↔
    (∀ u : Time, projectConfiguration N L (x (prefixTime β γ u)) ∈ allowed N L a) ∧
    (∀ u : Time, projectConfiguration N L (x (suffixTime β γ u)) ∈ allowed N L a)
  constructor
  · intro h
    exact ⟨fun u => h _, fun u => h _⟩
  · rintro ⟨h₁, h₂⟩ t
    have hb := β.property
    have hg := γ.property
    have hs : 0 < β.val + γ.val := add_pos hb hg
    by_cases ht : t.val ≤ β.val / (β.val + γ.val)
    · let u : Time := ⟨(β.val + γ.val) * t.val / β.val,
        div_nonneg (mul_nonneg hs.le t.property.1) hb.le,
        (div_le_one hb).2 (by nlinarith [(le_div_iff₀ hs).1 ht])⟩
      have he : prefixTime β γ u = t := by
        apply Subtype.ext
        change β.val / (β.val + γ.val) * ((β.val + γ.val) * t.val / β.val) = t.val
        field_simp
      simpa only [he] using h₁ u
    · let u : Time := ⟨((β.val + γ.val) * t.val - β.val) / γ.val,
        div_nonneg (by nlinarith [(div_lt_iff₀ hs).1 (lt_of_not_ge ht)]) hg.le,
        (div_le_one hg).2 (by nlinarith [t.property.2])⟩
      have he : suffixTime β γ u = t := by
        apply Subtype.ext
        change (β.val + γ.val * (((β.val + γ.val) * t.val - β.val) / γ.val)) /
          (β.val + γ.val) = t.val
        field_simp
        <;> ring
      simpa only [he] using h₂ u

def liftedSurvival (N : ℕ) (L : Length) (a : ℝ) : Set (ContainerPath N) :=
  projectedPath N L ⁻¹' survives N L a

theorem measurableSet_liftedSurvival (h : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) : MeasurableSet (liftedSurvival N L a) :=
  (h.1 N L a).2.measurableSet.preimage (continuous_projectedPath N L).measurable

theorem euclideanBridge_finite (N : ℕ) (β : Duration) (X Y : Start N) :
    IsFiniteMeasure (euclideanBridge N β X Y) := by
  letI : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  letI : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  letI : IsProbabilityMeasure (normalizedEuclideanBridge N β X Y) := by
    unfold normalizedEuclideanBridge
    infer_instance
  have hw : endpointWeight N β X Y ≠ ∞ := by
    unfold endpointWeight
    exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)
  exact (normalizedEuclideanBridge N β X Y).smul_finite hw

theorem measurable_family_prod {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] {μ : A → Measure B} {ν : A → Measure C}
    (hμ : Measurable μ) (hν : Measurable ν)
    (hμf : ∀ a, IsFiniteMeasure (μ a)) (hνf : ∀ a, IsFiniteMeasure (ν a)) :
    Measurable (fun a => (μ a).prod (ν a)) := by
  exact FiniteMeasure.measurable_fun_prod.comp
    ((Measurable.subtype_mk hμ (h := hμf)).prodMk
      (Measurable.subtype_mk hν (h := hνf)))

theorem measurable_family_attach {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : A → Measure B} (hμ : Measurable μ) (hμf : ∀ a, IsFiniteMeasure (μ a)) :
    Measurable (fun a => (μ a).map (Prod.mk a)) := by
  classical
  letI : ∀ a, IsFiniteMeasure (μ a) := hμf
  apply Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod
  · rintro s ⟨u, hu, v, hv, rfl⟩
    simp only [Measure.map_apply measurable_prodMk_left (hu.prod hv),
      mk_preimage_prod_right_eq_if, apply_ite, measure_empty]
    exact (((Measure.measurable_coe hv).comp hμ).indicator hu)
  · simpa only [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
      preimage_univ, Function.comp_def] using
      (Measure.measurable_coe MeasurableSet.univ).comp hμ

theorem euclidean_killed_split (hm : EuclideanKernelMeasurableStatement)
    (hsplit : EuclideanBridgeSplitStatement) (hd : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β γ : Duration) (X Z : Start N) :
    euclideanBridge N (addDuration β γ) X Z (liftedSurvival N L a) =
      ∫⁻ Y, euclideanBridge N β X Y (liftedSurvival N L a) *
        euclideanBridge N γ Y Z (liftedSurvival N L a) ∂configurationLebesgue N := by
  let B := liftedSurvival N L a
  have hB : MeasurableSet B := measurableSet_liftedSurvival hd N L a
  let E : Set (Start N × (ContainerPath N × ContainerPath N)) := univ ×ˢ (B ×ˢ B)
  have hE : MeasurableSet E := MeasurableSet.univ.prod (hB.prod hB)
  have hpre : splitEuclidean N β γ ⁻¹' E = B := by
    ext x
    simpa only [E, mem_preimage, mem_prod, mem_univ, true_and, B, liftedSurvival] using
      (split_survives_iff N L a β γ x).symm
  have hleft : Measurable (fun Y => euclideanBridge N β X Y) :=
    (hm N β).of_uncurry_left
  have hright : Measurable (fun Y => euclideanBridge N γ Y Z) :=
    (hm N γ).of_uncurry_right
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge N β X Y) :=
    fun Y => euclideanBridge_finite N β X Y
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge N γ Y Z) :=
    fun Y => euclideanBridge_finite N γ Y Z
  have hprod := measurable_family_prod hleft hright
    (fun Y => euclideanBridge_finite N β X Y)
    (fun Y => euclideanBridge_finite N γ Y Z)
  have hatt := measurable_family_attach hprod (fun _ => inferInstance)
  have he := congrArg (fun μ : Measure (Start N × (ContainerPath N × ContainerPath N)) => μ E)
    (hsplit N β γ X Z)
  rw [Measure.map_apply (continuous_splitEuclidean N β γ).measurable hE, hpre,
    Measure.bind_apply hE hatt.aemeasurable] at he
  rw [he]
  apply lintegral_congr
  intro Y
  rw [Measure.map_apply measurable_prodMk_left hE]
  simp only [E, mk_preimage_prod_right_eq_if, mem_univ, if_true, Measure.prod_prod, B]

end SFLean.Full.W.PATH012
