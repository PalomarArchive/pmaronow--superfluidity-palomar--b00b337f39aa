module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.MeasureTheory.Measure.Trim

@[expose] public section

noncomputable section

open MeasureTheory Set MeasurableSpace
open scoped ENNReal

namespace SFLean.Full.W.RTW014

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Domination on a generating semiring extends to measures when the upper measure has
finite spanning sets in that semiring. -/
theorem measure_le_of_semiring {μ ν : Measure α} {C : Set (Set α)}
    (hC : IsSetSemiring C) (hgen : ‹MeasurableSpace α› = generateFrom C)
    (hspan : ν.FiniteSpanningSetsIn C) (hle : ∀ s ∈ C, μ s ≤ ν s) : μ ≤ ν := by
  let content : AddContent ℝ≥0∞ C :=
    { toFun := fun s => ν s
      empty' := measure_empty
      sUnion' := by
        intro I hI hd hU
        simpa only [sUnion_eq_biUnion, Finset.mem_coe, id_eq] using
          measure_biUnion_finset hd (fun s hs => by
          rw [hgen]
          exact measurableSet_generateFrom (hI hs)) }
  have hsub : content.IsSigmaSubadditive := fun _ _ _ => measure_iUnion_le (μ := ν) _
  let ρ := content.measure hC hgen.le hsub
  have heq : ν = ρ := hspan.ext hgen hC.isPiSystem (fun s hs =>
    (content.measure_eq hC hgen hsub hs).symm)
  rw [heq]
  apply Measure.le_iff.mpr
  intro s _
  exact (le_inducedOuterMeasure.mpr hle : μ.toOuterMeasure ≤
    inducedOuterMeasure (fun s _ => content s) hC.empty_mem addContent_empty) s |>.trans
      (OuterMeasure.le_trim _ _)

/-- Measurable rectangles form a semiring, using two disjoint rectangles for a difference. -/
theorem measurable_rectangles_semiring :
    IsSetSemiring (image2 (· ×ˢ ·) {s : Set α | MeasurableSet s}
      {t : Set β | MeasurableSet t}) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨∅, MeasurableSet.empty, ∅, MeasurableSet.empty, empty_prod⟩
  · rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨u, hu, v, hv, rfl⟩
    rw [prod_inter_prod]
    exact ⟨s ∩ u, hs.inter hu, t ∩ v, ht.inter hv, rfl⟩
  · rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨u, hu, v, hv, rfl⟩
    refine ⟨{(s \ u) ×ˢ t, (s ∩ u) ×ˢ (t \ v)}, ?_, ?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨s \ u, hs.diff hu, t, ht, rfl⟩
      · exact ⟨s ∩ u, hs.inter hu, t \ v, ht.diff hv, rfl⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton]
      apply Set.PairwiseDisjoint.insert
      · simp
      · intro a ha hne
        simp only [mem_singleton_iff] at ha
        subst a
        exact disjoint_left.mpr (by intro x hx hy; exact hx.1.2 hy.1.2)
    · ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, sUnion_insert, sUnion_singleton,
        mem_sdiff, mem_prod, mem_inter_iff, mem_union]
      tauto

/-- Rectangle bounds imply domination by the product of two sigma-finite measures. -/
theorem measure_le_product {μ : Measure α} {ν : Measure β}
    [SigmaFinite μ] [SigmaFinite ν] {ρ : Measure (α × β)}
    (h : ∀ s t, MeasurableSet s → MeasurableSet t → ρ (s ×ˢ t) ≤ μ s * ν t) :
    ρ ≤ μ.prod ν := by
  apply measure_le_of_semiring measurable_rectangles_semiring generateFrom_prod.symm
    (μ.toFiniteSpanningSetsIn.prod ν.toFiniteSpanningSetsIn)
  rintro _ ⟨s, hs, t, ht, rfl⟩
  rw [Measure.prod_prod]
  exact h s t hs ht

end SFLean.Full.W.RTW014
