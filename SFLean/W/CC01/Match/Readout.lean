module

public import SFLean.W.F2LTO025.RawLaw
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Match

open SFLean.Full.Fix2.LTOR

abbrev ReadoutSpace (S : SFLean.SkeletonB.SurgeryModel) :=
  S.Exp × ((ℕ → ℕ) × (ℕ → S.Path))

/-- Retained coordinates are padded with fixed values outside their label set. -/
def readout (S : SFLean.SkeletonB.SurgeryModel) (d : S.Path) (x : S.X) :
    ReadoutSpace S :=
  (S.exposed x,
    (fun n => if n ∈ S.rowLabels (S.exposed x) then S.matchingCode x n else 0,
     fun n => if n ∈ S.rowLabels (S.exposed x) then S.pathsCode x n else d))

/-- The same coordinates with a fixed exposed datum. -/
def fixedReadout (S : SFLean.SkeletonB.SurgeryModel) (d : S.Path) (E : S.Exp)
    (x : S.X) : ReadoutSpace S :=
  (E, (fun n => if n ∈ S.rowLabels E then S.matchingCode x n else 0,
       fun n => if n ∈ S.rowLabels E then S.pathsCode x n else d))

/-- A fiber readout uses only the matching, paths, and original-label maps. -/
def fiberReadout (S : SFLean.SkeletonB.SurgeryModel) (d : S.Path) (E : S.Exp)
    (y : SFLean.Surgery.State (S.I E) (S.J E) S.Path) : ReadoutSpace S :=
  (E,
    (fun n => if h : ∃ i, S.rowCode E i = n then S.slotCode E (y.matching h.choose) else 0,
     fun n => if h : ∃ i, S.rowCode E i = n then y.paths h.choose else d))

theorem rowCode_mem (S : SFLean.SkeletonB.SurgeryModel)
    (hMF : S.MeasurableFamilyLaws) (E : S.Exp) (i : S.I E) :
    S.rowCode E i ∈ S.rowLabels E := by
  rw [← (hMF.2.2.2.2.2.2.2.2.2 E).2.2.1]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem measurable_readout (S : SFLean.SkeletonB.SurgeryModel) (d : S.Path)
    (hMF : S.MeasurableFamilyLaws) (hexp : Measurable S.exposed) :
    Measurable (readout S d) := by
  have hmem (n : ℕ) : MeasurableSet {x | n ∈ S.rowLabels (S.exposed x)} :=
    (Set.to_countable {a : Finset ℕ | n ∈ a}).measurableSet.preimage (hMF.1.comp hexp)
  exact hexp.prodMk ((Measurable.of_eval fun n =>
    Measurable.ite (hmem n) (hMF.2.2.2.2.2.2.2.1 n) measurable_const).prodMk
    (Measurable.of_eval fun n =>
      Measurable.ite (hmem n) (hMF.2.2.2.2.2.2.2.2.1 n) measurable_const))

theorem readout_embed (S : SFLean.SkeletonB.SurgeryModel) (d : S.Path)
    (hMF : S.MeasurableFamilyLaws) (hs : StructuralMatchingV2 S)
    (E : S.Exp) (y : SFLean.Surgery.State (S.I E) (S.J E) S.Path) :
    readout S d (S.embed E y) = fiberReadout S d E y := by
  have hexp := (hs.2.2.2.2.2.2.2.2.2 E).2.2.2.1 y
  have hc := hMF.2.2.2.2.2.2.2.2.2 E
  apply Prod.ext hexp
  apply Prod.ext <;> funext n
  · dsimp only [fiberReadout]
    change (if n ∈ S.rowLabels (S.exposed (S.embed E y)) then
      S.matchingCode (S.embed E y) n else 0) = _
    rw [hexp]
    by_cases h : ∃ i, S.rowCode E i = n
    · have hn : n ∈ S.rowLabels E := h.choose_spec ▸ rowCode_mem S hMF E h.choose
      simp only [ite_eq_left hn, dite_eq_left h]
      exact (congrArg (S.matchingCode (S.embed E y)) h.choose_spec.symm).trans
        (hc.2.2.2.2.2.2.2 y h.choose).1
    · have hn : n ∉ S.rowLabels E := by
        rw [← hc.2.2.1]
        simpa only [Finset.mem_image, Finset.mem_univ, true_and] using h
      simp only [ite_eq_right hn, dite_eq_right h]
  · dsimp only [fiberReadout]
    change (if n ∈ S.rowLabels (S.exposed (S.embed E y)) then
      S.pathsCode (S.embed E y) n else d) = _
    rw [hexp]
    by_cases h : ∃ i, S.rowCode E i = n
    · have hn : n ∈ S.rowLabels E := h.choose_spec ▸ rowCode_mem S hMF E h.choose
      simp only [ite_eq_left hn, dite_eq_left h]
      exact (congrArg (S.pathsCode (S.embed E y)) h.choose_spec.symm).trans
        (hc.2.2.2.2.2.2.2 y h.choose).2
    · have hn : n ∉ S.rowLabels E := by
        rw [← hc.2.2.1]
        simpa only [Finset.mem_image, Finset.mem_univ, true_and] using h
      simp only [ite_eq_right hn, dite_eq_right h]

theorem fiberReadout_injective (S : SFLean.SkeletonB.SurgeryModel) (d : S.Path)
    (hMF : S.MeasurableFamilyLaws) (E : S.Exp) :
    Function.Injective (fiberReadout S d E) := by
  intro a b hab
  have hc := hMF.2.2.2.2.2.2.2.2.2 E
  have hmatch : a.matching = b.matching := by
    ext i
    have hi : ∃ j, S.rowCode E j = S.rowCode E i := ⟨i, rfl⟩
    have hji : hi.choose = i := hc.1 hi.choose_spec
    have h := congrArg (fun q : ReadoutSpace S => q.2.1 (S.rowCode E i)) hab
    dsimp only [fiberReadout] at h
    simp only [dite_eq_left hi, hji] at h
    exact hc.2.1 h
  have hpaths : a.paths = b.paths := by
    funext i
    have hi : ∃ j, S.rowCode E j = S.rowCode E i := ⟨i, rfl⟩
    have hji : hi.choose = i := hc.1 hi.choose_spec
    have h := congrArg (fun q : ReadoutSpace S => q.2.2 (S.rowCode E i)) hab
    dsimp only [fiberReadout] at h
    simpa only [dite_eq_left hi, hji] using h
  cases a
  cases b
  cases hmatch
  cases hpaths
  rfl

theorem readout_injective (S : SFLean.SkeletonB.SurgeryModel) (d : S.Path)
    (hMF : S.MeasurableFamilyLaws) (hs : StructuralMatchingV2 S) :
    Function.Injective (readout S d) := by
  intro x z h
  have hz : S.exposed z = S.exposed x := (congrArg Prod.fst h).symm
  obtain ⟨a, ha⟩ := (hs.2.2.2.2.2.2.2.2.2 (S.exposed x)).2.2.2.2.1 x rfl
  obtain ⟨b, hb⟩ := (hs.2.2.2.2.2.2.2.2.2 _).2.2.2.2.1 z hz
  have hab : readout S d (S.embed (S.exposed x) a) =
      readout S d (S.embed (S.exposed x) b) := by rw [ha, hb]; exact h
  rw [readout_embed S d hMF hs, readout_embed S d hMF hs] at hab
  exact ha.symm.trans ((congrArg (S.embed _)
    (fiberReadout_injective S d hMF _ hab)).trans hb)

theorem readout_measurableEmbedding (S : SFLean.SkeletonB.SurgeryModel) (d : S.Path)
    (hMF : S.MeasurableFamilyLaws) (hs : StructuralMatchingV2 S) :
    MeasurableEmbedding (readout S d) := by
  let := hs.2.2.1
  let := hs.2.2.2.1
  let := hs.2.2.2.2.1
  exact (measurable_readout S d hMF hs.2.2.2.2.2.1).measurableEmbedding
    (readout_injective S d hMF hs)

theorem map_embeddedRaw_readout (S : SFLean.SkeletonB.SurgeryModel) (d : S.Path)
    (hMF : S.MeasurableFamilyLaws) (hs : StructuralMatchingV2 S) (E : S.Exp) :
    (SFLean.Full.W.F2LTO025.embeddedRaw S E).map (readout S d) =
      ∑ τ : S.I E ≃ S.J E,
        ((S.fiber E).M τ).map (fun ω => fiberReadout S d E ⟨τ, ω⟩) := by
  have hm := measurable_readout S d hMF hs.2.2.2.2.2.1
  have he := (hs.2.2.2.2.2.2.2.2.2 E).2.2.1
  rw [SFLean.Full.W.F2LTO025.embeddedRaw, Measure.map_finset_sum' hm.aemeasurable]
  apply Finset.sum_congr rfl
  intro τ _
  have hslice : Measurable (fun ω => S.embed E ⟨τ, ω⟩) :=
    he.comp (SFLean.Surgery.measurable_state_mk τ)
  rw [Measure.map_map hm hslice]
  congr 1
  funext ω
  exact readout_embed S d hMF hs E ⟨τ, ω⟩

end SFLean.Full.W.CC01.Match
