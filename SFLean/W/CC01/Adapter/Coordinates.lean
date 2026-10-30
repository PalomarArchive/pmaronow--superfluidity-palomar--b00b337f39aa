module

public import SFLean.W.CC01.Adapter.NullFibers
public import SFLean.Proofs.Surgery.B2
public import SFLean.W.LTX012.ExposureBorel
public import SFLean.W.SGW002.StateCoding

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SFLean.Full.W.CC01.Adapter
open SFLean.Full.Torus

abbrev Ambient (p : SlabParams) :=
  Exposed p × ((Row p → Row p) × (Row p → RowPath p))

def coordinateValid (p : SlabParams) (q : Ambient p) : Prop :=
  Set.BijOn q.2.1 (completedRows p q.1) (completedSlots p q.1) ∧
  ∀ i, i ∉ completedRows p q.1 → q.2.1 i = i ∧ q.2.2 i = 0

abbrev Coordinates (p : SlabParams) := {q : Ambient p // coordinateValid p q}
abbrev LocalState (p : SlabParams) (E : Exposed p) :=
  SFLean.Surgery.State ↥(completedRows p E) ↥(completedSlots p E) (RowPath p)

def encodeMatching (p : SlabParams) (E : Exposed p)
    (σ : ↥(completedRows p E) ≃ ↥(completedSlots p E)) (i : Row p) : Row p :=
  if hi : i ∈ completedRows p E then (σ ⟨i, hi⟩).val else i

def encodePaths (p : SlabParams) (E : Exposed p)
    (ω : ↥(completedRows p E) → RowPath p) (i : Row p) : RowPath p :=
  if hi : i ∈ completedRows p E then ω ⟨i, hi⟩ else 0

theorem encodeMatching_bijOn (p : SlabParams) (E : Exposed p)
    (σ : ↥(completedRows p E) ≃ ↥(completedSlots p E)) :
    Set.BijOn (encodeMatching p E σ) (completedRows p E) (completedSlots p E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    change i ∈ completedRows p E at hi
    change encodeMatching p E σ i ∈ completedSlots p E
    rw [encodeMatching, dite_eq_left hi]
    exact (σ ⟨i, hi⟩).property
  · intro i hi j hj he
    change i ∈ completedRows p E at hi
    change j ∈ completedRows p E at hj
    simp only [encodeMatching, dif_pos hi, dif_pos hj] at he
    exact congrArg Subtype.val (σ.injective (Subtype.ext he))
  · intro j hj
    refine ⟨(σ.symm ⟨j, hj⟩).val, (σ.symm ⟨j, hj⟩).property, ?_⟩
    simp only [encodeMatching, dif_pos (σ.symm ⟨j, hj⟩).property, σ.apply_symm_apply]

def embedState (p : SlabParams) (E : Exposed p) (y : LocalState p E) : Coordinates p :=
  ⟨(E, (encodeMatching p E y.matching, encodePaths p E y.paths)),
    encodeMatching_bijOn p E y.matching, by
      intro i hi
      simp only [encodeMatching, encodePaths, dif_neg hi, and_self]⟩

def decodeMatching (p : SlabParams) (q : Coordinates p) :
    ↥(completedRows p q.val.1) ≃ ↥(completedSlots p q.val.1) :=
  Equiv.ofBijective (fun i => ⟨q.val.2.1 i, q.property.1.1 i.property⟩)
    ⟨by
      intro i j h
      exact Subtype.ext (q.property.1.2.1 i.property j.property (congrArg Subtype.val h)), by
      intro j
      obtain ⟨i, hi, hij⟩ := q.property.1.2.2 j.property
      exact ⟨⟨i, hi⟩, Subtype.ext hij⟩⟩

def decodeState (p : SlabParams) (q : Coordinates p) : LocalState p q.val.1 :=
  ⟨decodeMatching p q, fun i => q.val.2.2 i⟩

theorem embed_decode (p : SlabParams) (q : Coordinates p) :
    embedState p q.val.1 (decodeState p q) = q := by
  apply Subtype.ext
  change (q.val.1, (encodeMatching p q.val.1 (decodeMatching p q),
    encodePaths p q.val.1 (fun i => q.val.2.2 i))) = (q.val.1, q.val.2)
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ completedRows p q.val.1
    · simp only [embedState, encodeMatching, dif_pos hi, decodeState, decodeMatching,
        Equiv.ofBijective_apply]
    · exact (dif_neg hi).trans (q.property.2 i hi).1.symm
  · funext i
    by_cases hi : i ∈ completedRows p q.val.1
    · simp only [embedState, encodePaths, dif_pos hi, decodeState]
    · exact (dif_neg hi).trans (q.property.2 i hi).2.symm

theorem decode_embed (p : SlabParams) (E : Exposed p) (y : LocalState p E) :
    decodeState p (embedState p E y) = y := by
  cases y with
  | mk σ ω =>
    have hσ : decodeMatching p (embedState p E ⟨σ, ω⟩) = σ := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      change encodeMatching p E σ i = (σ i).val
      exact dite_eq_left i.property
    have hω : (fun i : ↥(completedRows p E) =>
        (embedState p E ⟨σ, ω⟩).val.2.2 i) = ω := by
      funext i
      simp only [embedState, encodePaths, dif_pos i.property]
    exact congrArg₂ SFLean.Surgery.State.mk hσ hω

theorem embedState_injective (p : SlabParams) (E : Exposed p) :
    Function.Injective (embedState p E) := by
  intro x y h
  have hσ : x.matching = y.matching := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have he := congrArg (fun q : Coordinates p => q.val.2.1 i) h
    simpa only [embedState, encodeMatching, dite_eq_left i.property] using he
  have hω : x.paths = y.paths := by
    funext i
    have he := congrArg (fun q : Coordinates p => q.val.2.2 i) h
    simpa only [embedState, encodePaths, dite_eq_left i.property] using he
  cases x
  cases y
  cases hσ
  cases hω
  rfl

theorem measurableSet_coordinateValid (p : SlabParams) :
    MeasurableSet {q | coordinateValid p q} := by
  let d : Ambient p → (Finset (Row p) × (Finset (Row p) × (Row p → Row p))) :=
    fun q => (completedRows p q.1, (completedSlots p q.1, q.2.1))
  have hd : Measurable d :=
    ((measurable_completedRows p).comp measurable_fst).prodMk
      (((measurable_completedSlots p).comp measurable_fst).prodMk measurable_snd.fst)
  have hb : MeasurableSet {q : Ambient p |
      Set.BijOn q.2.1 (completedRows p q.1) (completedSlots p q.1)} :=
    (Set.to_countable {z : Finset (Row p) × (Finset (Row p) × (Row p → Row p)) |
      Set.BijOn z.2.2 z.1 z.2.1}).measurableSet.preimage hd
  apply hb.inter
  have hs (i : Row p) : MeasurableSet {q : Ambient p |
      i ∉ completedRows p q.1 → q.2.1 i = i ∧ q.2.2 i = 0} := by
    have hm : MeasurableSet {q : Ambient p | i ∈ completedRows p q.1} :=
      (measurableSet_mem_finset i).preimage ((measurable_completedRows p).comp measurable_fst)
    exact hm.compl.imp
      ((measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd.fst)
        measurable_const).inter
        (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd.snd)
          measurable_const))
  convert MeasurableSet.iInter hs using 1
  ext q
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  rfl

theorem ambient_standardBorel (p : SlabParams) : StandardBorelSpace (Ambient p) := by
  letI : Countable (LabelList p) := SFLean.Full.W.LTX012.labelList_countable p
  letI : StandardBorelSpace (LabelList p) := inferInstance
  letI : Fact (0 < (side p).val) := ⟨(side p).property⟩
  letI : BorelSpace (AddCircle (side p).val) := inferInstance
  letI : PolishSpace (AddCircle (side p).val) := inferInstance
  letI : StandardBorelSpace (AddCircle (side p).val) := inferInstance
  letI : BorelSpace (SFLean.Full.Defs.Paths.Torus (side p)) := inferInstance
  letI : PolishSpace (SFLean.Full.Defs.Paths.Torus (side p)) := inferInstance
  letI : StandardBorelSpace (RowPath p) := inferInstance
  letI : StandardBorelSpace (SFLean.Full.Defs.Paths.Configuration p.N (side p)) := inferInstance
  letI : StandardBorelSpace (Cuts p) := inferInstance
  letI : StandardBorelSpace (Allocation p) := inferInstance
  letI : StandardBorelSpace (Unit ⊕ (Row p × RowPath p)) :=
    SFLean.Full.W.SGW002.sum_standardBorel
  change StandardBorelSpace (Exposed p × ((Row p → Row p) × (Row p → RowPath p)))
  infer_instance

theorem coordinates_standardBorel (p : SlabParams) : StandardBorelSpace (Coordinates p) := by
  letI := ambient_standardBorel p
  exact (measurableSet_coordinateValid p).standardBorel

theorem measurable_embedState (p : SlabParams) (E : Exposed p) :
    Measurable (embedState p E) := by
  apply SFLean.Surgery.measurable_state_test
    (fun σ ω => embedState p E ⟨σ, ω⟩)
  intro σ
  apply Measurable.subtype_mk
  change Measurable (fun ω : ↥(completedRows p E) → RowPath p =>
    (E, (encodeMatching p E σ, encodePaths p E ω)))
  apply measurable_const.prodMk
  apply measurable_const.prodMk
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ completedRows p E
  · simpa only [encodePaths, dif_pos hi] using
      (measurable_pi_apply (⟨i, hi⟩ : ↥(completedRows p E)))
  · simpa only [encodePaths, dif_neg hi] using
      (measurable_const : Measurable (fun _ : ↥(completedRows p E) → RowPath p =>
        (0 : RowPath p)))

def markedCoordinates (p : SlabParams) (z : Marked p) : Ambient p :=
  (expose p z, ((fun i => if i ∈ retained p z.2 then z.1.2.1.val i else i),
    fun i => if i ∈ retained p z.2 then pathOf p z.1 i else 0))

theorem markedCoordinates_valid (p : SlabParams) (z : Marked p) :
    coordinateValid p (markedCoordinates p z) := by
  rw [coordinateValid, markedCoordinates, completedRows_expose, completedSlots_expose]
  change Set.BijOn _ (↑(retained p z.2) : Set (Row p))
    (↑(slots p (expose p z)) : Set (Row p)) ∧ _
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      change i ∈ retained p z.2 at hi
      change (if i ∈ retained p z.2 then z.1.2.1.val i else i) ∈ slots p (expose p z)
      rw [ite_eq_left hi]
      exact (SFLean.Full.W.F2LTO024.slot_mem_expose_iff p z i).2 hi
    · intro i hi j hj he
      change i ∈ retained p z.2 at hi
      change j ∈ retained p z.2 at hj
      simp only [if_pos hi, if_pos hj] at he
      exact z.1.2.1.property.1 he
    · intro j hj
      obtain ⟨i, rfl⟩ := z.1.2.1.property.2 j
      have hi := (SFLean.Full.W.F2LTO024.slot_mem_expose_iff p z i).1 hj
      exact ⟨i, hi, if_pos hi⟩
  · intro i hi
    change i ∉ retained p z.2 at hi
    simp only [if_neg hi, and_self]

def embedMarked (p : SlabParams) (z : Marked p) : Coordinates p :=
  ⟨markedCoordinates p z, markedCoordinates_valid p z⟩

theorem embedMarked_injective (p : SlabParams) : Function.Injective (embedMarked p) := by
  intro z z' h
  have hh := congrArg Subtype.val h
  change markedCoordinates p z = markedCoordinates p z' at hh
  have hE : expose p z = expose p z' := congrArg Prod.fst hh
  apply SFLean.Full.W.F2LTO024.marked_eq_of_coordinates p z z' hE
  · intro i hi
    change i ∈ retained p z.2 at hi
    have hi' : i ∈ retained p z'.2 := by
      change i ∈ rows p (expose p z')
      rwa [← hE]
    have he := congrArg (fun q : Ambient p => q.2.1 i) hh
    simpa only [markedCoordinates, if_pos hi, if_pos hi'] using he
  · intro i hi
    change i ∈ retained p z.2 at hi
    have hi' : i ∈ retained p z'.2 := by
      change i ∈ rows p (expose p z')
      rwa [← hE]
    have he := congrArg (fun q : Ambient p => q.2.2 i) hh
    simpa only [markedCoordinates, if_pos hi, if_pos hi'] using he

theorem measurable_embedMarked (p : SlabParams) : Measurable (embedMarked p) := by
  apply Measurable.subtype_mk
  apply (SFLean.Full.W.LTX012.measurable_expose p).prodMk
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    exact ((SFLean.Full.W.LTX012.measurable_slot p i).comp measurable_fst).ite
      ((measurableSet_mem_finset i).preimage
        ((SFLean.Full.W.LTX012.measurable_retained p).comp measurable_snd)) measurable_const
  · apply Measurable.of_eval
    intro i
    exact ((SFLean.Full.W.LTX012.measurable_pathOf p i).comp measurable_fst).ite
      ((measurableSet_mem_finset i).preimage
        ((SFLean.Full.W.LTX012.measurable_retained p).comp measurable_snd)) measurable_const

end SFLean.Full.W.CC01.Adapter
