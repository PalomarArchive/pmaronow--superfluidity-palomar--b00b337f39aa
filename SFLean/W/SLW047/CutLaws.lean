module

public import SFLean.Full.Slabs.Refinements
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW047

open SFLean.Full.Slabs SFLean.Full.Defs.Paths

theorem measurable_finite_pi {A I : Type*} [MeasurableSpace A] [Fintype I]
    {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : ∀ i, A → Measure (E i)) (hm : ∀ i, Measurable (μ i))
    [∀ i a, IsFiniteMeasure (μ i a)] :
    Measurable (fun a => Measure.pi (fun i => μ i a)) := by
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ (fun i _ =>
      (Measure.measurable_coe (hs i (mem_univ i))).comp (hm i))
  · simp_rw [Measure.pi_univ]
    exact Finset.measurable_prod _ (fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hm i))

theorem measurable_attach {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (μ : A → Measure E) (hm : Measurable μ) [∀ a, IsFiniteMeasure (μ a)] :
    Measurable (fun a => (μ a).map (Prod.mk a)) := by
  apply Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    have heq : (fun a => (μ a).map (Prod.mk a) (s ×ˢ t)) =
        s.indicator (fun a => μ a t) := by
      funext a
      rw [Measure.map_apply measurable_prodMk_left (hs.prod ht)]
      by_cases ha : a ∈ s <;> simp [ha]
    rw [heq]
    exact ((Measure.measurable_coe ht).comp hm).indicator hs
  · simp only [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
      preimage_univ]
    exact (Measure.measurable_coe MeasurableSet.univ).comp hm

theorem projection_bind_attach {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (μ : Measure A) (ν : A → Measure E) (hm : Measurable ν)
    [∀ a, IsFiniteMeasure (ν a)] :
    (μ.bind (fun a => (ν a).map (Prod.mk a))).map Prod.fst =
      μ.withDensity (fun a => ν a univ) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    Measure.bind_apply (measurable_fst hs) (measurable_attach ν hm).aemeasurable,
    withDensity_apply _ hs]
  calc
    _ = ∫⁻ a, s.indicator (fun a => ν a univ) a ∂μ := by
      apply lintegral_congr
      intro a
      rw [Measure.map_apply measurable_prodMk_left (measurable_fst hs)]
      by_cases ha : a ∈ s <;> simp [Set.preimage, ha]
    _ = _ := lintegral_indicator hs _

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

omit [TopologicalSpace X] in
theorem adjacentCuts_measurable (β δ : Duration) (j : Fin (slabCount β δ)) :
    Measurable (adjacentCuts (N := N) (X := X) β δ j) :=
  (measurable_pi_apply j).prodMk (measurable_pi_apply (nextIndex j))

theorem rawProduct_measurable (G : Gas N X) (β δ : Duration)
    (hm : ∀ s, Measurable (rawSlab G s))
    (hf : ∀ s c, kernelMass G s c ≠ ⊤) : Measurable (rawProduct G β δ) := by
  let : ∀ (j : Fin (slabCount β δ)) (c : Cuts N X β δ),
      IsFiniteMeasure (rawSlab G (slabDuration β δ j) (adjacentCuts β δ j c)) :=
    fun j c => ⟨lt_top_iff_ne_top.mpr (hf _ _)⟩
  exact measurable_finite_pi _ (fun j => (hm _).comp (adjacentCuts_measurable β δ j))

theorem cut_projection (G : Gas N X) (β δ : Duration)
    (hm : ∀ s, Measurable (rawSlab G s))
    (hf : ∀ s c, kernelMass G s c ≠ ⊤) :
    (decomposedLaw G β δ).map Prod.fst = cutLaw G β δ := by
  let : ∀ (s : Duration) (c : Config N X × Config N X),
      IsFiniteMeasure (rawSlab G s c) :=
    fun s c => ⟨lt_top_iff_ne_top.mpr (hf s c)⟩
  let : ∀ c, IsFiniteMeasure (rawProduct G β δ c) := fun c => by
    unfold rawProduct
    infer_instance
  have hp := rawProduct_measurable G β δ hm hf
  have hmass : Measurable (fun c => rawProduct G β δ c univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp hp
  rw [decomposedLaw, Measure.map_smul _ measurable_fst.aemeasurable,
    projection_bind_attach _ _ hp, ← withDensity_smul _ hmass, cutLaw]
  congr 1
  funext c
  change (G.Z β)⁻¹ * rawProduct G β δ c univ = cutDensity G β δ c
  rw [cutDensity, rawProduct, Measure.pi_univ]
  rfl

theorem CutProjectionNodeStatement_holds : SFLean.Full.Slabs.CutProjectionNodeStatement := by
  intro hm hf
  constructor
  · intro N L a hs β δ _
    exact cut_projection _ β δ (fun s => ((hm.1 N L a hs).2.2 s).1) (hf.1 N L a hs)
  · intro N L a Ω x₀ hs β δ _
    exact cut_projection _ β δ (fun s => ((hm.2 N L a Ω x₀ hs).2.2 s).1)
      (hf.2 N L a Ω x₀ hs)

theorem nullCuts (G : Gas N X) (β δ : Duration)
    (hm : ∀ s, Measurable (kernelMass G s)) :
    (cutLaw G β δ) {c | ∃ j,
      kernelMass G (slabDuration β δ j) (adjacentCuts β δ j c) = 0} = 0 := by
  classical
  have hmass (j : Fin (slabCount β δ)) :
      Measurable (fun c => kernelMass G (slabDuration β δ j) (adjacentCuts β δ j c)) :=
    (hm _).comp (adjacentCuts_measurable β δ j)
  have hbad : MeasurableSet {c : Cuts N X β δ | ∃ j,
      kernelMass G (slabDuration β δ j) (adjacentCuts β δ j c) = 0} := by
    convert MeasurableSet.iUnion (fun j => (hmass j) (measurableSet_singleton 0)) using 1
    ext c
    simp
  rw [cutLaw, withDensity_apply _ hbad]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem hbad] with c hc
  obtain ⟨j, hj⟩ := hc
  change cutDensity G β δ c = 0
  simp only [cutDensity]
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]

theorem NullCutsNodeStatement_holds : SFLean.Full.Slabs.NullCutsNodeStatement := by
  intro hm _ _
  constructor
  · intro N L a hs β δ _
    exact nullCuts _ β δ (fun s => ((hm.1 N L a hs).2.2 s).2)
  · intro N L a Ω x₀ hs β δ _
    exact nullCuts _ β δ (fun s => ((hm.2 N L a Ω x₀ hs).2.2 s).2)

end SFLean.Full.W.SLW047
