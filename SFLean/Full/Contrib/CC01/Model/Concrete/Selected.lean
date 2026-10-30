module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Space
public import SFLean.W.LNX045.Borel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def markedCoordinates (p : Parameters) (z : Marked p) : Ambient p :=
  (expose p z, ((fun i => if i ∈ retained p z.2 then z.1.2.1.val i else i),
    fun i => if i ∈ retained p z.2 then pathOf p z.1 i else 0))

theorem selected_valid (p : Parameters) (z : Marked p) (hz : selected p z) :
    coordinateValid p (markedCoordinates p z) := by
  have hr := rowSet_attained p (expose p z) ⟨z, hz, rfl⟩
  have hs := slotSet_attained p (expose p z) ⟨z, hz, rfl⟩
  rw [coordinateValid, markedCoordinates, hr, hs]
  change Set.BijOn _ (↑(retained p z.2) : Set (Row p))
    (↑(slots p (expose p z)) : Set (Row p)) ∧ _
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      change i ∈ retained p z.2 at hi
      change (if i ∈ retained p z.2 then z.1.2.1.val i else i) ∈ slots p (expose p z)
      rw [ite_eq_left hi]
      exact (SFLean.Full.W.LNX038.slot_expose_iff p z i).2 hi
    · intro i hi j hj he
      change i ∈ retained p z.2 at hi
      change j ∈ retained p z.2 at hj
      simp only [if_pos hi, if_pos hj] at he
      exact z.1.2.1.property.1 he
    · intro j hj
      obtain ⟨i, rfl⟩ := z.1.2.1.property.2 j
      have hi := (SFLean.Full.W.LNX038.slot_expose_iff p z i).1 hj
      exact ⟨i, hi, if_pos hi⟩
  · intro i hi
    change i ∉ retained p z.2 at hi
    simp only [if_neg hi, and_self]

def selectedMap (p : Parameters) (z : {z : Marked p // selected p z}) : Coordinates p :=
  ⟨markedCoordinates p z.val, selected_valid p z.val z.property⟩

theorem measurable_markedCoordinates (p : Parameters) : Measurable (markedCoordinates p) := by
  apply (SFLean.Full.W.LNX035.measurable_expose p).prodMk
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    exact ((SFLean.Full.W.LNX045.measurable_slot p i).comp measurable_fst).ite
      ((SFLean.Full.W.LNX035.retained_borel p i).preimage measurable_snd) measurable_const
  · apply Measurable.of_eval
    intro i
    exact ((SFLean.Full.W.LNX045.measurable_pathOf p i).comp measurable_fst).ite
      ((SFLean.Full.W.LNX035.retained_borel p i).preimage measurable_snd) measurable_const

theorem markedCoordinates_injective (p : Parameters) :
    Function.Injective (markedCoordinates p) := by
  intro z w hh
  have hE : expose p z = expose p w := congrArg Prod.fst hh
  have hL : z.2 = w.2 := congrArg (fun E : Exposed p => E.2.2.1) hE
  have hr (i : Row p) : i ∈ retained p z.2 ↔ i ∈ retained p w.2 := by rw [hL]
  have hperm : z.1.2.1 = w.1.2.1 := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ retained p z.2
    · have he := congrArg (fun q : Ambient p => q.2.1 i) hh
      simpa only [markedCoordinates, if_pos hi, if_pos ((hr i).mp hi)] using he
    · have hf := congrArg (fun E : Exposed p => E.2.2.2 i) hE
      rw [SFLean.Full.W.LNX038.frozen_expose p z i hi,
        SFLean.Full.W.LNX038.frozen_expose p w i (fun h => hi ((hr i).mpr h))] at hf
      exact congrArg Prod.fst (Sum.inr.inj hf)
  have hp : pathOf p z.1 = pathOf p w.1 := by
    funext i
    by_cases hi : i ∈ retained p z.2
    · have he := congrArg (fun q : Ambient p => q.2.2 i) hh
      simpa only [markedCoordinates, if_pos hi, if_pos ((hr i).mp hi)] using he
    · have hf := congrArg (fun E : Exposed p => E.2.2.2 i) hE
      rw [SFLean.Full.W.LNX038.frozen_expose p z i hi,
        SFLean.Full.W.LNX038.frozen_expose p w i (fun h => hi ((hr i).mpr h))] at hf
      exact congrArg Prod.snd (Sum.inr.inj hf)
  have hpath : z.1.2.2 = w.1.2.2 := by
    apply ContinuousMap.ext
    intro t
    funext i
    exact congrArg (fun f : Row p → Path => f i t) hp
  exact Prod.ext (Prod.ext (congrArg (fun E : Exposed p => E.1) hE)
    (Prod.ext hperm hpath)) hL

theorem measurable_selectedMap (p : Parameters) : Measurable (selectedMap p) :=
  ((measurable_markedCoordinates p).comp measurable_subtype_coe).subtype_mk

theorem selectedMap_injective (p : Parameters) : Function.Injective (selectedMap p) := by
  intro x y he
  exact Subtype.ext (markedCoordinates_injective p (congrArg Subtype.val he))

theorem marked_standardBorel (p : Parameters) : StandardBorelSpace (Marked p) := by
  letI : Countable (LabelList p) := SFLean.Full.W.LNX041.labelList_countable p
  letI : StandardBorelSpace (LabelList p) := inferInstance
  letI : StandardBorelSpace (Allocation p) := inferInstance
  letI : StandardBorelSpace (Cuts p) := inferInstance
  letI : StandardBorelSpace (SFLean.Full.Defs.Paths.PermCode p.N) := inferInstance
  letI : StandardBorelSpace (ConfigurationPath p.N) := inferInstance
  infer_instance

theorem selectedMap_embedding (p : Parameters) (hΩ : IsOpen p.Ω) :
    MeasurableEmbedding (selectedMap p) := by
  letI := marked_standardBorel p
  letI := coordinates_standardBorel p
  letI : StandardBorelSpace {z : Marked p // selected p z} :=
    (SFLean.Full.W.LNX035.selected_borel p hΩ).standardBorel
  exact (measurable_selectedMap p).measurableEmbedding (selectedMap_injective p)

end SFLean.Full.Contrib.CC01.Model.Concrete
