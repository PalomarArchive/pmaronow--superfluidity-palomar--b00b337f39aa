module

public import SFLean.W.CC01.Match.Permutations
public import SFLean.Full.Contrib.CC01.Match.Residuals
public import SFLean.W.LTX013.AllocationBorel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Match
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR SFLean.Full.Defs.Paths
open SFLean.Full.W.F2LTO026 (rowEquiv slotEquiv rowEquiv_val slotEquiv_val)

theorem fiberReadout_matching (S : SFLean.SkeletonB.SurgeryModel) (d : S.Path)
    (hMF : S.MeasurableFamilyLaws) (E : S.Exp)
    (y : SFLean.Surgery.State (S.I E) (S.J E) S.Path) (i : S.I E) :
    (fiberReadout S d E y).2.1 (S.rowCode E i) = S.slotCode E (y.matching i) := by
  have hi : ∃ j, S.rowCode E j = S.rowCode E i := ⟨i, rfl⟩
  have hj := (hMF.2.2.2.2.2.2.2.2.2 E).1 hi.choose_spec
  simp only [fiberReadout, dite_eq_left hi, hj]

theorem fiberReadout_paths (S : SFLean.SkeletonB.SurgeryModel) (d : S.Path)
    (hMF : S.MeasurableFamilyLaws) (E : S.Exp)
    (y : SFLean.Surgery.State (S.I E) (S.J E) S.Path) (i : S.I E) :
    (fiberReadout S d E y).2.2 (S.rowCode E i) = y.paths i := by
  have hi : ∃ j, S.rowCode E j = S.rowCode E i := ⟨i, rfl⟩
  have hj := (hMF.2.2.2.2.2.2.2.2.2 E).1 hi.choose_spec
  simp only [fiberReadout, dite_eq_left hi, hj]

theorem measurable_physicalReadout {c : Choices} {p : SlabParams}
    {A : SurgeryAdapter p} (ha : EncodingAgreementV2 c p A) (E : Exposed p) :
    Measurable (physicalReadout p A E) := by
  apply Measurable.prodMk measurable_const
  apply Measurable.prodMk <;> apply measurable_pi_iff.mpr <;> intro n
  · by_cases hn : n < p.N
    · by_cases hr : (⟨n, hn⟩ : Row p) ∈ rows p E
      · simpa only [Function.comp_def, physicalReadout, dite_eq_left hn, ite_eq_left hr] using
          ((measurable_of_finite (fun r : Row p => r.val)).comp
            ((SFLean.Full.W.LTX013.measurable_slot p ⟨n, hn⟩).comp measurable_fst))
      · simpa only [Function.comp_def, physicalReadout, dite_eq_left hn, ite_eq_right hr] using
          (measurable_const : Measurable (fun _ : Marked p => (0 : ℕ)))
    · simpa only [Function.comp_def, physicalReadout, dite_eq_right hn] using
        (measurable_const : Measurable (fun _ : Marked p => (0 : ℕ)))
  · by_cases hn : n < p.N
    · by_cases hr : (⟨n, hn⟩ : Row p) ∈ rows p E
      · simpa only [Function.comp_def, physicalReadout, dite_eq_left hn, ite_eq_left hr] using
          (ha.2.2.2.2.1.comp ((SFLean.Full.W.LTX013.measurable_pathOf p ⟨n, hn⟩).comp
            measurable_fst))
      · simpa only [Function.comp_def, physicalReadout, dite_eq_left hn, ite_eq_right hr] using
          (measurable_const : Measurable (fun _ : Marked p =>
            A.pathEquiv (ContinuousMap.const Time 0)))
    · simpa only [Function.comp_def, physicalReadout, dite_eq_right hn] using
        (measurable_const : Measurable (fun _ : Marked p =>
          A.pathEquiv (ContinuousMap.const Time 0)))

theorem physicalReadout_reconstruct {c : Choices} {p : SlabParams}
    {A : SurgeryAdapter p} (ha : EncodingAgreementV2 c p A) (E : Exposed p)
    (hE : attained p E) (π : {π : Equiv.Perm (Row p) // matchesFrozen p E π})
    (ω : Row p → RowPath p) :
    physicalReadout p A E (reconstruct p E π.val ω) =
      fiberReadout A.seed (A.pathEquiv (ContinuousMap.const Time 0)) (A.expEquiv E)
        ⟨genericMatching ha E hE π, retainedPaths ha E hE ω⟩ := by
  have hMF := encoding_family ha
  have hlabels := (encoding_labels ha E hE).1
  let z := reconstruct p E π.val ω
  let d := A.pathEquiv (ContinuousMap.const Time 0)
  let y : SFLean.Surgery.State (A.seed.I (A.expEquiv E)) (A.seed.J (A.expEquiv E))
      A.seed.Path := ⟨genericMatching ha E hE π, retainedPaths ha E hE ω⟩
  have hmatch (i : A.seed.I (A.expEquiv E)) :
      (physicalReadout p A E z).2.1 (A.seed.rowCode (A.expEquiv E) i) =
        (fiberReadout A.seed d (A.expEquiv E) y).2.1 (A.seed.rowCode (A.expEquiv E) i) := by
    have hcode : (rowEquiv ha E hE i).val.val = A.seed.rowCode (A.expEquiv E) i :=
      rowEquiv_val ha E hE i
    rw [← hcode]
    simp only [physicalReadout, dite_eq_left (rowEquiv ha E hE i).val.isLt,
      ite_eq_left (rowEquiv ha E hE i).property]
    conv_rhs => rw [hcode]
    rw [fiberReadout_matching A.seed d hMF]
    have hh := genericMatching_apply ha E hE π i
    have hs := slotEquiv_val ha E hE (genericMatching ha E hE π i)
    exact (congrArg Fin.val hh).symm.trans hs
  have hpath (i : A.seed.I (A.expEquiv E)) :
      (physicalReadout p A E z).2.2 (A.seed.rowCode (A.expEquiv E) i) =
        (fiberReadout A.seed d (A.expEquiv E) y).2.2 (A.seed.rowCode (A.expEquiv E) i) := by
    have hcode : (rowEquiv ha E hE i).val.val = A.seed.rowCode (A.expEquiv E) i :=
      rowEquiv_val ha E hE i
    rw [← hcode]
    simp only [physicalReadout, dite_eq_left (rowEquiv ha E hE i).val.isLt,
      ite_eq_left (rowEquiv ha E hE i).property]
    conv_rhs => rw [hcode]
    rw [fiberReadout_paths A.seed d hMF]
    change A.pathEquiv (pathOf p (reconstruct p E π.val ω).1 (rowEquiv ha E hE i).val) = _
    rw [SFLean.Full.W.LTX020.pathOf_reconstruct]
    rfl
  have hoff (n : ℕ) (hn : n ∉ A.seed.rowLabels (A.expEquiv E)) :
      (physicalReadout p A E z).2.1 n = 0 ∧ (physicalReadout p A E z).2.2 n = d := by
    have hnot (hnN : n < p.N) : (⟨n, hnN⟩ : Row p) ∉ rows p E := by
      intro hr
      apply hn
      rw [hlabels]
      exact Finset.mem_image_of_mem _ hr
    by_cases hnN : n < p.N
    · simp only [physicalReadout, dite_eq_left hnN, ite_eq_right (hnot hnN), d, and_self]
    · simp only [physicalReadout, dite_eq_right hnN, d, and_self]
  have hfoff (n : ℕ) (hn : n ∉ A.seed.rowLabels (A.expEquiv E)) :
      (fiberReadout A.seed d (A.expEquiv E) y).2.1 n = 0 ∧
        (fiberReadout A.seed d (A.expEquiv E) y).2.2 n = d := by
    have hnot : ¬ ∃ i, A.seed.rowCode (A.expEquiv E) i = n := by
      rintro ⟨i, hi⟩
      exact hn (hi ▸ rowCode_mem A.seed hMF _ i)
    simp only [fiberReadout, dite_eq_right hnot, and_self]
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext <;> funext n
  · by_cases hn : n ∈ A.seed.rowLabels (A.expEquiv E)
    · rw [← (hMF.2.2.2.2.2.2.2.2.2 (A.expEquiv E)).2.2.1] at hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      exact hmatch i
    · exact (hoff n hn).1.trans (hfoff n hn).1.symm
  · by_cases hn : n ∈ A.seed.rowLabels (A.expEquiv E)
    · rw [← (hMF.2.2.2.2.2.2.2.2.2 (A.expEquiv E)).2.2.1] at hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      exact hpath i
    · exact (hoff n hn).2.trans (hfoff n hn).2.symm

theorem matchingMeasure_coordinates {c : Choices} {p : SlabParams}
    {A : SurgeryAdapter p} (ha : EncodingAgreementV2 c p A) (hp : standing p)
    (E : Exposed p) (hE : attained p E)
    (π : {π : Equiv.Perm (Row p) // matchesFrozen p E π}) :
    (matchingMeasure p E π.val).map (physicalReadout p A E) =
      ((A.seed.fiber (A.expEquiv E)).M (genericMatching ha E hE π)).map (fun ω =>
        fiberReadout A.seed (A.pathEquiv (ContinuousMap.const Time 0)) (A.expEquiv E)
          ⟨genericMatching ha E hE π, ω⟩) := by
  have hMF := encoding_family ha
  have hs := encoding_structure ha
  let d := A.pathEquiv (ContinuousMap.const Time 0)
  let τ := genericMatching ha E hE π
  have hf : Measurable (fun ω => fiberReadout A.seed d (A.expEquiv E) ⟨τ, ω⟩) := by
    have hm : Measurable (fun ω => readout A.seed d (A.seed.embed (A.expEquiv E) ⟨τ, ω⟩)) :=
      (measurable_readout A.seed d hMF hs.2.2.2.2.2.1).comp
      (((hs.2.2.2.2.2.2.2.2.2 (A.expEquiv E)).2.2.1).comp
        (SFLean.Surgery.measurable_state_mk τ))
    convert hm using 1
    funext ω
    exact (readout_embed A.seed d hMF hs _ ⟨τ, ω⟩).symm
  have hproduct := matchingProduct_retainedPaths ha hp E hE τ π.val
    (fun i => (genericMatching_apply ha E hE π i).symm)
  have hrec : Measurable (reconstruct p E π.val) :=
    (SFLean.Full.W.LTX021.measurable_reconstruct p π.val).comp measurable_prodMk_left
  rw [matchingMeasure, ite_eq_left π.property,
    Measure.map_map (measurable_physicalReadout ha E) hrec,
    ← hproduct, Measure.map_map hf (measurable_retainedPaths ha E hE)]
  congr 1
  funext ω
  exact physicalReadout_reconstruct ha E hE π ω

theorem CoordinateMatchingStatement_holds :
    SFLean.Full.Contrib.CC01.Match.CoordinateMatchingStatement := by
  intro c _ p hp A ha E hE
  have hm := measurable_physicalReadout ha E
  rw [matchingRaw, Measure.sum_fintype, Measure.map_finset_sum' hm.aemeasurable]
  have hfilter :
      (∑ π : Equiv.Perm (Row p), (matchingMeasure p E π).map (physicalReadout p A E)) =
      ∑ π ∈ Finset.univ.filter (matchesFrozen p E),
        (matchingMeasure p E π).map (physicalReadout p A E) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro π _ hn
    have hnot : ¬ matchesFrozen p E π := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hn
    simp only [matchingMeasure, ite_eq_right hnot, Measure.map_zero]
  rw [hfilter, Finset.sum_subtype (p := fun π : Equiv.Perm (Row p) => matchesFrozen p E π)
    (Finset.univ.filter (matchesFrozen p E))
    (fun π => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  calc
    _ = ∑ π : {π : Equiv.Perm (Row p) // matchesFrozen p E π},
        ((A.seed.fiber (A.expEquiv E)).M (genericMatching ha E hE π)).map (fun ω =>
          fiberReadout A.seed (A.pathEquiv (ContinuousMap.const Time 0)) (A.expEquiv E)
            ⟨genericMatching ha E hE π, ω⟩) := by
      apply Finset.sum_congr rfl
      intro π _
      exact matchingMeasure_coordinates ha hp.1 E hE π
    _ = _ := (matchingIndexEquiv ha hp.1 E hE).sum_comp (fun τ =>
      ((A.seed.fiber (A.expEquiv E)).M τ).map (fun ω =>
        fiberReadout A.seed (A.pathEquiv (ContinuousMap.const Time 0)) (A.expEquiv E)
          ⟨τ, ω⟩))

end SFLean.Full.W.CC01.Match
