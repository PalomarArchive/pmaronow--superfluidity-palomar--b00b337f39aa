module

public import SFLean.W.CC01.Adapter.LegalCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SFLean.Full.W.CC01.Adapter.Complete
open SFLean.Full.Torus

theorem selected_valid (p : SlabParams) (z : Marked p) (hz : selected p z) :
    coordinateValid p (Adapter.markedCoordinates p z) := by
  have hl := legal_selected p z hz
  have hr : rowSet p (expose p z) = completedRows p (expose p z) := by
    rw [rowSet, ite_eq_left hl, completedRows_expose]
  have hs : slotSet p (expose p z) = completedSlots p (expose p z) := by
    rw [slotSet, ite_eq_left hl, completedSlots_expose]
  unfold coordinateValid
  change Set.BijOn _ (↑(rowSet p (expose p z)) : Set (Row p))
    (↑(slotSet p (expose p z)) : Set (Row p)) ∧
    ∀ i, i ∉ rowSet p (expose p z) →
      (Adapter.markedCoordinates p z).2.1 i = i ∧ (Adapter.markedCoordinates p z).2.2 i = 0
  rw [hr, hs]
  exact Adapter.markedCoordinates_valid p z

def selectedMap (p : SlabParams) (z : {z : Marked p // selected p z}) : Coordinates p :=
  ⟨Adapter.markedCoordinates p z.val, selected_valid p z.val z.property⟩

theorem measurable_selectedMap (p : SlabParams) : Measurable (selectedMap p) :=
  (measurable_subtype_coe.comp
    ((Adapter.measurable_embedMarked p).comp measurable_subtype_coe)).subtype_mk

theorem selectedMap_injective (p : SlabParams) : Function.Injective (selectedMap p) := by
  intro x y he
  apply Subtype.ext
  apply Adapter.embedMarked_injective p
  exact Subtype.ext (congrArg (fun q : Coordinates p => q.val) he)

theorem selectedMap_embedding (p : SlabParams) : MeasurableEmbedding (selectedMap p) := by
  letI := Adapter.marked_standardBorel p
  letI := coordinates_standardBorel p
  letI : StandardBorelSpace {z : Marked p // selected p z} :=
    (SFLean.Full.W.LTX012.measurableSet_selected p).standardBorel
  exact (measurable_selectedMap p).measurableEmbedding (selectedMap_injective p)

def reserve (p : SlabParams) (c : Cuts p) : Coordinates p :=
  embedState p (Adapter.emptyExposure p c)
    ⟨labelEquiv p (Adapter.emptyExposure p c), fun _ => 0⟩

theorem reserve_not_range (p : SlabParams) (hN : 0 < p.N) (c : Cuts p) :
    reserve p c ∉ Set.range (selectedMap p) := by
  rintro ⟨z, he⟩
  have he' : expose p z.val = Adapter.emptyExposure p c :=
    congrArg (fun q : Coordinates p => q.val.1) he
  exact Adapter.emptyExposure_unbalanced p hN c (he' ▸ balanced_expose p z.val)

theorem complement_not_countable (p : SlabParams) (hN : 0 < p.N) :
    ¬ Countable ((Set.range (selectedMap p))ᶜ : Set (Coordinates p)) := by
  intro hc
  letI := hc
  let f : Cuts p → ((Set.range (selectedMap p))ᶜ : Set (Coordinates p)) :=
    fun c => ⟨reserve p c, reserve_not_range p hN c⟩
  have hf : Function.Injective f := by
    intro c d he
    exact congrArg (fun q : ((Set.range (selectedMap p))ᶜ : Set (Coordinates p)) =>
      q.val.val.1.1) he
  exact Adapter.cuts_not_countable p hN hf.countable

theorem extension (p : SlabParams) (hN : 0 < p.N) :
    ∃ e : Marked p ≃ᵐ Coordinates p,
      ∀ z (hz : selected p z), e z = selectedMap p ⟨z, hz⟩ := by
  letI := Adapter.marked_standardBorel p
  letI := coordinates_standardBorel p
  let s : Set (Marked p) := {z | selected p z}
  have hs : MeasurableSet s := SFLean.Full.W.LTX012.measurableSet_selected p
  have hf := selectedMap_embedding p
  have ht := hf.measurableSet_range
  letI : StandardBorelSpace (sᶜ : Set (Marked p)) := hs.compl.standardBorel
  letI : StandardBorelSpace ((Set.range (selectedMap p))ᶜ : Set (Coordinates p)) :=
    ht.compl.standardBorel
  let ec := PolishSpace.measurableEquivOfNotCountable
    (Adapter.rawComplement_not_countable p hN) (complement_not_countable p hN)
  let e := (MeasurableEquiv.sumCompl hs).symm.trans
    ((MeasurableEquiv.sumCongr hf.equivRange ec).trans (MeasurableEquiv.sumCompl ht))
  refine ⟨e, ?_⟩
  intro z hz
  have hss : (MeasurableEquiv.sumCompl hs).symm z = Sum.inl ⟨z, hz⟩ := by
    simp [MeasurableEquiv.sumCompl, Equiv.sumCompl, s, hz]
  change (MeasurableEquiv.sumCompl ht)
    ((MeasurableEquiv.sumCongr hf.equivRange ec) ((MeasurableEquiv.sumCompl hs).symm z)) = _
  rw [hss]
  change (hf.equivRange ⟨z, hz⟩).val = selectedMap p ⟨z, hz⟩
  exact congrArg Subtype.val (hf.equivRange_apply ⟨z, hz⟩)

end SFLean.Full.W.CC01.Adapter.Complete
