module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Labels
public import SFLean.Proofs.Surgery.B2

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

abbrev Ambient (p : Parameters) :=
  Exposed p × ((Row p → Row p) × (Row p → Path))

def coordinateValid (p : Parameters) (q : Ambient p) : Prop :=
  Set.BijOn q.2.1 (rowSet p q.1) (slotSet p q.1) ∧
  ∀ i, i ∉ rowSet p q.1 → q.2.1 i = i ∧ q.2.2 i = 0

abbrev Coordinates (p : Parameters) := {q : Ambient p // coordinateValid p q}
abbrev LocalState (p : Parameters) (E : Exposed p) :=
  SFLean.Surgery.State ↥(rowSet p E) ↥(slotSet p E) (Path)

def encodeMatching (p : Parameters) (E : Exposed p)
    (σ : ↥(rowSet p E) ≃ ↥(slotSet p E)) (i : Row p) : Row p :=
  if hi : i ∈ rowSet p E then (σ ⟨i, hi⟩).val else i

def encodePaths (p : Parameters) (E : Exposed p)
    (ω : ↥(rowSet p E) → Path) (i : Row p) : Path :=
  if hi : i ∈ rowSet p E then ω ⟨i, hi⟩ else 0

theorem encodeMatching_bijOn (p : Parameters) (E : Exposed p)
    (σ : ↥(rowSet p E) ≃ ↥(slotSet p E)) :
    Set.BijOn (encodeMatching p E σ) (rowSet p E) (slotSet p E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    change i ∈ rowSet p E at hi
    change encodeMatching p E σ i ∈ slotSet p E
    rw [encodeMatching, dite_eq_left hi]
    exact (σ ⟨i, hi⟩).property
  · intro i hi j hj he
    change i ∈ rowSet p E at hi
    change j ∈ rowSet p E at hj
    simp only [encodeMatching, dif_pos hi, dif_pos hj] at he
    exact congrArg Subtype.val (σ.injective (Subtype.ext he))
  · intro j hj
    refine ⟨(σ.symm ⟨j, hj⟩).val, (σ.symm ⟨j, hj⟩).property, ?_⟩
    simp only [encodeMatching, dif_pos (σ.symm ⟨j, hj⟩).property, σ.apply_symm_apply]

def embedState (p : Parameters) (E : Exposed p) (y : LocalState p E) : Coordinates p :=
  ⟨(E, (encodeMatching p E y.matching, encodePaths p E y.paths)),
    encodeMatching_bijOn p E y.matching, by
      intro i hi
      simp only [encodeMatching, encodePaths, dif_neg hi, and_self]⟩

def decodeMatching (p : Parameters) (q : Coordinates p) :
    ↥(rowSet p q.val.1) ≃ ↥(slotSet p q.val.1) :=
  Equiv.ofBijective (fun i => ⟨q.val.2.1 i, q.property.1.1 i.property⟩)
    ⟨by
      intro i j h
      exact Subtype.ext (q.property.1.2.1 i.property j.property (congrArg Subtype.val h)), by
      intro j
      obtain ⟨i, hi, hij⟩ := q.property.1.2.2 j.property
      exact ⟨⟨i, hi⟩, Subtype.ext hij⟩⟩

def decodeState (p : Parameters) (q : Coordinates p) : LocalState p q.val.1 :=
  ⟨decodeMatching p q, fun i => q.val.2.2 i⟩

theorem embed_decode (p : Parameters) (q : Coordinates p) :
    embedState p q.val.1 (decodeState p q) = q := by
  apply Subtype.ext
  change (q.val.1, (encodeMatching p q.val.1 (decodeMatching p q),
    encodePaths p q.val.1 (fun i => q.val.2.2 i))) = (q.val.1, q.val.2)
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ rowSet p q.val.1
    · simp only [embedState, encodeMatching, dif_pos hi, decodeState, decodeMatching,
        Equiv.ofBijective_apply]
    · exact (dif_neg hi).trans (q.property.2 i hi).1.symm
  · funext i
    by_cases hi : i ∈ rowSet p q.val.1
    · simp only [embedState, encodePaths, dif_pos hi, decodeState]
    · exact (dif_neg hi).trans (q.property.2 i hi).2.symm

theorem decode_embed (p : Parameters) (E : Exposed p) (y : LocalState p E) :
    decodeState p (embedState p E y) = y := by
  cases y with
  | mk σ ω =>
    have hσ : decodeMatching p (embedState p E ⟨σ, ω⟩) = σ := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      change encodeMatching p E σ i = (σ i).val
      exact dite_eq_left i.property
    have hω : (fun i : ↥(rowSet p E) =>
        (embedState p E ⟨σ, ω⟩).val.2.2 i) = ω := by
      funext i
      simp only [embedState, encodePaths, dif_pos i.property]
    exact congrArg₂ SFLean.Surgery.State.mk hσ hω

theorem embedState_injective (p : Parameters) (E : Exposed p) :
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

theorem measurableSet_coordinateValid (p : Parameters) :
    MeasurableSet {q | coordinateValid p q} := by
  let d : Ambient p → (Finset (Row p) × (Finset (Row p) × (Row p → Row p))) :=
    fun q => (rowSet p q.1, (slotSet p q.1, q.2.1))
  have hd : Measurable d :=
    ((measurable_rowSet p).comp measurable_fst).prodMk
      (((measurable_slotSet p).comp measurable_fst).prodMk measurable_snd.fst)
  have hb : MeasurableSet {q : Ambient p |
      Set.BijOn q.2.1 (rowSet p q.1) (slotSet p q.1)} :=
    (Set.to_countable {z : Finset (Row p) × (Finset (Row p) × (Row p → Row p)) |
      Set.BijOn z.2.2 z.1 z.2.1}).measurableSet.preimage hd
  apply hb.inter
  have hs (i : Row p) : MeasurableSet {q : Ambient p |
      i ∉ rowSet p q.1 → q.2.1 i = i ∧ q.2.2 i = 0} := by
    have hm : MeasurableSet {q : Ambient p | i ∈ rowSet p q.1} :=
      (measurableSet_mem_finset i).preimage ((measurable_rowSet p).comp measurable_fst)
    exact hm.compl.imp
      ((measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd.fst)
        measurable_const).inter
        (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd.snd)
          measurable_const))
  convert MeasurableSet.iInter hs using 1
  ext q
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  rfl

theorem exposed_standardBorel (p : Parameters) : StandardBorelSpace (Exposed p) := by
  letI : Countable (LabelList p) := SFLean.Full.W.LNX041.labelList_countable p
  letI : StandardBorelSpace (LabelList p) := inferInstance
  letI : StandardBorelSpace (Allocation p) := inferInstance
  letI : StandardBorelSpace (Cuts p) := inferInstance
  letI : StandardBorelSpace (Unit ⊕ (Row p × Path)) :=
    SFLean.Full.W.SGW002.sum_standardBorel
  infer_instance

theorem ambient_standardBorel (p : Parameters) : StandardBorelSpace (Ambient p) := by
  letI := exposed_standardBorel p
  infer_instance

theorem coordinates_standardBorel (p : Parameters) : StandardBorelSpace (Coordinates p) := by
  letI := ambient_standardBorel p
  exact (measurableSet_coordinateValid p).standardBorel

theorem measurable_embedState (p : Parameters) (E : Exposed p) :
    Measurable (embedState p E) := by
  apply SFLean.Surgery.measurable_state_test
    (fun σ ω => embedState p E ⟨σ, ω⟩)
  intro σ
  apply Measurable.subtype_mk
  change Measurable (fun ω : ↥(rowSet p E) → Path =>
    (E, (encodeMatching p E σ, encodePaths p E ω)))
  apply measurable_const.prodMk
  apply measurable_const.prodMk
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ rowSet p E
  · simpa only [encodePaths, dif_pos hi] using
      (measurable_pi_apply (⟨i, hi⟩ : ↥(rowSet p E)))
  · simpa only [encodePaths, dif_neg hi] using
      (measurable_const : Measurable (fun _ : ↥(rowSet p E) → Path =>
        (0 : Path)))

end SFLean.Full.Contrib.CC01.Model.Concrete
