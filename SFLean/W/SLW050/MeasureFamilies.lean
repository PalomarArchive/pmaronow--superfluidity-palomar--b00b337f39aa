module

public import SFLean.Full.Slabs.Refinements
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

set_option backward.isDefEq.respectTransparency false

namespace SFLean.Full.W.SLW050

variable {A B C ι : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

theorem measurable_finite_pi [Fintype ι] (μ : ι → A → Measure B)
    (hμ : ∀ i, Measurable (μ i)) [∀ i a, IsFiniteMeasure (μ i a)] :
    Measurable (fun a => Measure.pi (fun i => μ i a)) := by
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (hs i (mem_univ i))).comp (hμ i)
  · simp only [Measure.pi_univ]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hμ i)

theorem measurable_pair_finite (μ : A → Measure B) (hμ : Measurable μ)
    [∀ a, IsFiniteMeasure (μ a)] (f : A → C) (hf : Measurable f) :
    Measurable (fun a => (μ a).map (fun b => (f a, b))) := by
  apply Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    have he : (fun a => (μ a).map (fun b => (f a, b)) (s ×ˢ t)) =
        (f ⁻¹' s).indicator (fun a => μ a t) := by
      funext a
      rw [Measure.map_apply measurable_prodMk_left (hs.prod ht)]
      by_cases ha : f a ∈ s
      · simp [ha]
      · simp [ha]
    rw [he]
    exact ((Measure.measurable_coe ht).comp hμ).indicator (hf hs)
  · simp only [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
      preimage_univ]
    exact (Measure.measurable_coe MeasurableSet.univ).comp hμ

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem raw_finite (G : Gas N X)
    (hfin : ∀ (s : Duration) c, kernelMass G s c ≠ ⊤)
    (s : Duration) (c : Config N X × Config N X) : IsFiniteMeasure (rawSlab G s c) :=
  ⟨lt_top_iff_ne_top.mpr (hfin s c)⟩

theorem measurable_rawProduct (G : Gas N X)
    (hm : ∀ s : Duration, Measurable (rawSlab G s))
    (hfin : ∀ (s : Duration) c, kernelMass G s c ≠ ⊤) (β δ : Duration) :
    Measurable (rawProduct G β δ) := by
  haveI : ∀ (i : Fin (slabCount β δ)) (c : Cuts N X β δ),
      IsFiniteMeasure (rawSlab G (slabDuration β δ i) (adjacentCuts β δ i c)) :=
    fun i c => raw_finite G hfin _ _
  exact measurable_finite_pi (fun i c => rawSlab G (slabDuration β δ i) (adjacentCuts β δ i c))
    (fun i => (hm _).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply _)))

theorem measurable_joint_rawProduct (G : Gas N X)
    (hm : ∀ s : Duration, Measurable (rawSlab G s))
    (hfin : ∀ (s : Duration) c, kernelMass G s c ≠ ⊤) (β δ : Duration) :
    Measurable (fun c : Cuts N X β δ =>
      (rawProduct G β δ c).map (fun p => (c, p))) := by
  haveI : ∀ (s : Duration) c, IsFiniteMeasure (rawSlab G s c) := raw_finite G hfin
  haveI : ∀ c : Cuts N X β δ, IsFiniteMeasure (rawProduct G β δ c) :=
    fun c => inferInstanceAs (IsFiniteMeasure (Measure.pi _))
  exact measurable_pair_finite _ (measurable_rawProduct G hm hfin β δ) _ measurable_id

theorem measurable_joint_rawSlab (G : Gas N X)
    (hm : ∀ s : Duration, Measurable (rawSlab G s))
    (hfin : ∀ (s : Duration) c, kernelMass G s c ≠ ⊤) (s : Duration) :
    Measurable (fun c : Config N X × Config N X =>
      (rawSlab G s c).map (fun d => (c, d))) := by
  haveI : ∀ c, IsFiniteMeasure (rawSlab G s c) := raw_finite G hfin s
  exact measurable_pair_finite _ (hm s) _ measurable_id

end SFLean.Full.W.SLW050
