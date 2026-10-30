module

public import SFLean.Full.Contrib.CC01.Model.Concrete.RawProducts
public import SFLean.Full.Contrib.CC01.Model.Raw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def physicalReadout (p : Parameters) (E : Exposed p) (z : Marked p) : Ambient p :=
  (E, ((fun i => if i ∈ rowSet p E then z.1.2.1.val i else i),
    fun i => if i ∈ rowSet p E then pathOf p z.1 i else 0))

theorem measurable_physicalReadout (p : Parameters) (E : Exposed p) :
    Measurable (physicalReadout p E) := by
  apply measurable_const.prodMk
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i
  · by_cases hi : i ∈ rowSet p E
    · simpa only [physicalReadout, ite_eq_left hi, Function.comp_def] using
        ((SFLean.Full.W.LNX045.measurable_slot p i).comp measurable_fst)
    · simpa only [physicalReadout, ite_eq_right hi] using
        (measurable_const : Measurable (fun _ : Marked p => i))
  · by_cases hi : i ∈ rowSet p E
    · simpa only [physicalReadout, ite_eq_left hi, Function.comp_def] using
        ((SFLean.Full.W.LNX045.measurable_pathOf p i).comp measurable_fst)
    · simpa only [physicalReadout, ite_eq_right hi] using
        (measurable_const : Measurable (fun _ : Marked p => (0 : Path)))

theorem physicalReadout_reconstruct (p : Parameters) (E : Exposed p) (hE : attained p E)
    (π : {π : Equiv.Perm (Row p) // matchesFrozen p E π}) (ω : Row p → Path) :
    physicalReadout p E (reconstruct p E π.val ω) =
      (embedState p E ⟨matchingIndex p E hE π, retainedPaths p E ω⟩).val := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i
  · by_cases hi : i ∈ rowSet p E
    · simp only [physicalReadout, ite_eq_left hi, embedState, encodeMatching, dite_eq_left hi]
      rfl
    · simp only [physicalReadout, ite_eq_right hi, embedState, encodeMatching, dite_eq_right hi]
  · by_cases hi : i ∈ rowSet p E
    · simp only [physicalReadout, ite_eq_left hi, embedState, encodePaths, dite_eq_left hi]
      rfl
    · simp only [physicalReadout, ite_eq_right hi, embedState, encodePaths, dite_eq_right hi]

theorem matchingMeasure_coordinates (p : Parameters) (E : Exposed p) (hE : attained p E)
    (π : {π : Equiv.Perm (Row p) // matchesFrozen p E π}) :
    (matchingMeasure p E π.val).map (physicalReadout p E) =
      ((localFiber p E).M (matchingIndex p E hE π)).map
        (fun ω => (embedState p E ⟨matchingIndex p E hE π,ω⟩).val) := by
  let τ := matchingIndex p E hE π
  have hf : Measurable (fun ω => (embedState p E ⟨τ,ω⟩).val) :=
    measurable_subtype_coe.comp
      ((measurable_embedState p E).comp (SFLean.Surgery.measurable_state_mk τ))
  have hproduct := matchingProduct_retainedPaths p E hE τ π.val (fun i => rfl)
  have hrec : Measurable (reconstruct p E π.val) :=
    (SFLean.Full.W.LNX038.measurable_reconstruct p π.val).comp measurable_prodMk_left
  rw [matchingMeasure, ite_eq_left π.property,
    Measure.map_map (measurable_physicalReadout p E) hrec,
    ← hproduct, Measure.map_map hf (measurable_retainedPaths p E)]
  congr 1

theorem coordinate_matching (p : Parameters) (E : Exposed p) (hE : attained p E) :
    (matchingRaw p E).map (physicalReadout p E) =
      ∑ τ : ↥(rowSet p E) ≃ ↥(slotSet p E),
        ((localFiber p E).M τ).map (fun ω => (embedState p E ⟨τ,ω⟩).val) := by
  have hm := measurable_physicalReadout p E
  rw [matchingRaw, Measure.sum_fintype, Measure.map_finset_sum' hm.aemeasurable]
  have hfilter :
      (∑ π : Equiv.Perm (Row p), (matchingMeasure p E π).map (physicalReadout p E)) =
      ∑ π ∈ Finset.univ.filter (matchesFrozen p E),
        (matchingMeasure p E π).map (physicalReadout p E) := by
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
        ((localFiber p E).M (matchingIndex p E hE π)).map
          (fun ω => (embedState p E ⟨matchingIndex p E hE π,ω⟩).val) := by
      apply Finset.sum_congr rfl
      intro π _
      exact matchingMeasure_coordinates p E hE π
    _ = _ := (matchingIndexEquiv p E hE).sum_comp (fun τ =>
      ((localFiber p E).M τ).map (fun ω => (embedState p E ⟨τ,ω⟩).val))

end SFLean.Full.Contrib.CC01.Model.Concrete
