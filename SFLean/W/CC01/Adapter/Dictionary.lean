module

public import SFLean.W.CC01.Adapter.Extension
public import SFLean.W.LTX013.Probability
public import Mathlib.Probability.Kernel.Composition.MapComap

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Adapter
open SFLean.Full.Torus

def exposureMap (p : SlabParams) (q : Coordinates p) : Exposed p := q.val.1

theorem measurable_exposureMap (p : SlabParams) : Measurable (exposureMap p) :=
  measurable_fst.comp measurable_subtype_coe

def readMatching (p : SlabParams) (q : Coordinates p) (i : Row p) : ℕ :=
  if i ∈ completedRows p q.val.1 then (q.val.2.1 i).val else frozenSlot p q.val.1 i

def readPath (p : SlabParams) (q : Coordinates p) (i : Row p) : RowPath p :=
  if i ∈ completedRows p q.val.1 then q.val.2.2 i else frozenPath p q.val.1 i

theorem measurable_readMatching (p : SlabParams) (i : Row p) :
    Measurable (fun q => readMatching p q i) := by
  apply Measurable.ite
  · exact (measurableSet_mem_finset i).preimage
      ((measurable_completedRows p).comp (measurable_exposureMap p))
  · exact (measurable_of_countable Fin.val).comp
      ((measurable_pi_apply i).comp (measurable_snd.fst.comp measurable_subtype_coe))
  · exact (measurable_frozenSlot p i).comp (measurable_exposureMap p)

theorem measurable_readPath (p : SlabParams) (i : Row p) :
    Measurable (fun q => readPath p q i) := by
  apply Measurable.ite
  · exact (measurableSet_mem_finset i).preimage
      ((measurable_completedRows p).comp (measurable_exposureMap p))
  · exact (measurable_pi_apply i).comp (measurable_snd.snd.comp measurable_subtype_coe)
  · exact (SFLean.Full.W.LTX021.measurable_frozenPath p i).comp (measurable_exposureMap p)

theorem readMatching_embedMarked (p : SlabParams) (z : Marked p) (i : Row p) :
    readMatching p (embedMarked p z) i = (z.1.2.1.val i).val := by
  change (if i ∈ completedRows p (expose p z) then
    ((markedCoordinates p z).2.1 i).val else frozenSlot p (expose p z) i) = _
  rw [completedRows_expose]
  by_cases hi : i ∈ rows p (expose p z)
  · change i ∈ retained p z.2 at hi
    simp only [rows, expose, markedCoordinates, ite_eq_left hi]
  · rw [ite_eq_right hi]
    rw [frozenSlot, SFLean.Full.W.F2LTO024.frozen_expose p z i hi]
    rfl

theorem readPath_embedMarked (p : SlabParams) (z : Marked p) (i : Row p) :
    readPath p (embedMarked p z) i = pathOf p z.1 i := by
  change (if i ∈ completedRows p (expose p z) then
    (markedCoordinates p z).2.2 i else frozenPath p (expose p z) i) = _
  rw [completedRows_expose]
  by_cases hi : i ∈ rows p (expose p z)
  · change i ∈ retained p z.2 at hi
    simp only [rows, expose, markedCoordinates, ite_eq_left hi]
  · rw [ite_eq_right hi]
    exact SFLean.Full.W.F2LTO024.frozenPath_expose p z i hi

theorem selected_dictionary (p : SlabParams)
    (e : Marked p ≃ᵐ Coordinates p)
    (he : ∀ z, selected p z → e z = embedMarked p z)
    (z : Marked p) (hz : selected p z) :
    exposureMap p (e z) = expose p z ∧
      ∀ i, readMatching p (e z) i = (z.1.2.1.val i).val ∧
        readPath p (e z) i = pathOf p z.1 i := by
  rw [he z hz]
  exact ⟨rfl, fun i => ⟨readMatching_embedMarked p z i, readPath_embedMarked p z i⟩⟩

theorem exposure_agrees_ae (p : SlabParams) (hp : standing p)
    (e : Marked p ≃ᵐ Coordinates p)
    (he : ∀ z, selected p z → e z = embedMarked p z) :
    ∀ᵐ z ∂markedSlab p, exposureMap p (e z) = expose p z := by
  filter_upwards [(SFLean.Full.W.LTX013.SlabProbabilityStatement_holds p hp).2.2]
    with z hz
  exact (selected_dictionary p e he z hz).1

theorem exposure_law_transport (p : SlabParams) (hp : standing p)
    (e : Marked p ≃ᵐ Coordinates p)
    (he : ∀ z, selected p z → e z = embedMarked p z) :
    ((markedSlab p).map e).map (exposureMap p) = exposedLaw p := by
  rw [Measure.map_map (measurable_exposureMap p) e.measurable, exposedLaw]
  exact Measure.map_congr (exposure_agrees_ae p hp e he)

theorem coordinate_conditional_markov (p : SlabParams) (e : Marked p ≃ᵐ Coordinates p)
    (hκ : ProbabilityTheory.IsMarkovKernel (conditionalKernel p)) :
    ProbabilityTheory.IsMarkovKernel ((conditionalKernel p).map e) := by
  letI := hκ
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map _ e.measurable

theorem coordinate_dictionary_exists (p : SlabParams) (hp : standing p) :
    ∃ e : Marked p ≃ᵐ Coordinates p,
      (∀ z, selected p z → exposureMap p (e z) = expose p z ∧
        ∀ i, readMatching p (e z) i = (z.1.2.1.val i).val ∧
          readPath p (e z) i = pathOf p z.1 i) ∧
      ((markedSlab p).map e).map (exposureMap p) = exposedLaw p := by
  obtain ⟨e, he⟩ := coordinate_extension p hp.2.1
  exact ⟨e, selected_dictionary p e he, exposure_law_transport p hp e he⟩

end SFLean.Full.W.CC01.Adapter
