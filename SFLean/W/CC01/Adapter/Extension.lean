module

public import SFLean.W.CC01.Adapter.Coordinates
public import SFLean.W.LTX041.Tables
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SFLean.Full.W.CC01.Adapter
open SFLean.Full.Torus SFLean.Full.Defs.Paths

def extendEmbedding {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Set X) (hs : MeasurableSet s) (f : X → Y) (hf : MeasurableEmbedding f)
    (e : (sᶜ : Set X) ≃ᵐ ((f '' s)ᶜ : Set Y)) : X ≃ᵐ Y :=
  (MeasurableEquiv.sumCompl hs).symm.trans
    ((MeasurableEquiv.sumCongr (hf.equivImage s) e).trans
      (MeasurableEquiv.sumCompl (hf.measurableSet_image' hs)))

theorem extendEmbedding_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Set X) (hs : MeasurableSet s) (f : X → Y) (hf : MeasurableEmbedding f)
    (e : (sᶜ : Set X) ≃ᵐ ((f '' s)ᶜ : Set Y)) (x : X) (hx : x ∈ s) :
    extendEmbedding s hs f hf e x = f x := by
  simp [extendEmbedding, MeasurableEquiv.sumCompl, Equiv.sumCompl, hx,
    MeasurableEquiv.sumCongr, MeasurableEmbedding.equivImage, Equiv.Set.image]
  rfl

theorem marked_standardBorel (p : SlabParams) : StandardBorelSpace (Marked p) := by
  letI : Countable (LabelList p) := SFLean.Full.W.LTX012.labelList_countable p
  letI : StandardBorelSpace (LabelList p) := inferInstance
  letI : Fact (0 < (side p).val) := ⟨(side p).property⟩
  letI : BorelSpace (AddCircle (side p).val) := inferInstance
  letI : PolishSpace (AddCircle (side p).val) := inferInstance
  letI : StandardBorelSpace (Torus (side p)) := inferInstance
  letI : StandardBorelSpace (Configuration p.N (side p)) := inferInstance
  letI : StandardBorelSpace (Cuts p) := inferInstance
  letI : StandardBorelSpace (ConfigurationPath p.N (side p)) := inferInstance
  letI : StandardBorelSpace (PermCode p.N) := inferInstance
  infer_instance

theorem embedMarked_measurableEmbedding (p : SlabParams) :
    MeasurableEmbedding (embedMarked p) := by
  letI := marked_standardBorel p
  letI := coordinates_standardBorel p
  exact (measurable_embedMarked p).measurableEmbedding (embedMarked_injective p)

def selectedCoordinates (p : SlabParams) : Set (Coordinates p) :=
  embedMarked p '' {z | selected p z}

theorem measurableSet_selectedCoordinates (p : SlabParams) :
    MeasurableSet (selectedCoordinates p) :=
  (embedMarked_measurableEmbedding p).measurableSet_image'
    (SFLean.Full.W.LTX012.measurableSet_selected p)

theorem cuts_not_countable (p : SlabParams) (hN : 0 < p.N) : ¬ Countable (Cuts p) := by
  have ht : ¬ Countable (AddCircle (side p).val) := by
    intro hc
    letI := hc
    letI : Fact (0 < (side p).val) := ⟨(side p).property⟩
    have hI := Countable.of_equiv (AddCircle (side p).val)
      (AddCircle.equivIco (side p).val 0)
    have hset : (Ico (0 : ℝ) (0 + (side p).val)).Countable :=
      (Set.countable_coe_iff).mp hI
    have hle := Cardinal.Real.Ico_countable_iff.mp hset
    linarith [(side p).property]
  intro hc
  letI := hc
  let f : AddCircle (side p).val → Cuts p := fun x => ((fun _ _ => x), 0)
  have hf : Function.Injective f := by
    intro x y he
    exact congrArg (fun q : Cuts p => q.1 ⟨0, hN⟩ 0) he
  exact ht hf.countable

def rawReserve (p : SlabParams) (hN : 0 < p.N) (c : Cuts p) : Marked p :=
  ((c, (⟨id, Function.bijective_id⟩, 0)), fun _ => ⟨[⟨0, hN⟩, ⟨0, hN⟩]⟩)

theorem rawReserve_not_selected (p : SlabParams) (hN : 0 < p.N) (c : Cuts p) :
    ¬ selected p (rawReserve p hN c) := by
  intro hz
  let v : Cell p := fun _ => ⟨0, p.K.property⟩
  have hn := (SFLean.Full.W.LTX041.listChoice_properties p
    (rawReserve p hN c).1 v ((rawReserve p hN c).2 v) (hz.2 v)).1
  simpa [rawReserve] using hn

def emptyExposure (p : SlabParams) (c : Cuts p) : Exposed p :=
  (c, ((fun _ => false), ((fun _ => ⟨[]⟩), fun _ => Sum.inl ())))

theorem emptyExposure_rows (p : SlabParams) (c : Cuts p) :
    rows p (emptyExposure p c) = ∅ := by
  ext i
  simp [rows, retained, emptyExposure]

theorem emptyExposure_slots (p : SlabParams) (c : Cuts p) :
    slots p (emptyExposure p c) = Finset.univ := by
  simp [slots, emptyExposure]

theorem emptyExposure_unbalanced (p : SlabParams) (hN : 0 < p.N) (c : Cuts p) :
    ¬ balanced p (emptyExposure p c) := by
  intro hb
  simp only [balanced, emptyExposure_rows, emptyExposure_slots, Finset.card_empty,
    Finset.card_univ, Fintype.card_fin] at hb
  omega

def coordinateReserve (p : SlabParams) (c : Cuts p) : Coordinates p :=
  embedState p (emptyExposure p c) ⟨completedEquiv p (emptyExposure p c), fun _ => 0⟩

theorem coordinateReserve_not_selected (p : SlabParams) (hN : 0 < p.N) (c : Cuts p) :
    coordinateReserve p c ∉ selectedCoordinates p := by
  rintro ⟨z, _, he⟩
  have he' : expose p z = emptyExposure p c :=
    congrArg (fun q : Coordinates p => q.val.1) he
  exact emptyExposure_unbalanced p hN c (he' ▸ balanced_expose p z)

theorem rawComplement_not_countable (p : SlabParams) (hN : 0 < p.N) :
    ¬ Countable ({z : Marked p | selected p z}ᶜ : Set (Marked p)) := by
  intro hc
  letI := hc
  let f : Cuts p → ({z : Marked p | selected p z}ᶜ : Set (Marked p)) :=
    fun c => ⟨rawReserve p hN c, rawReserve_not_selected p hN c⟩
  have hf : Function.Injective f := by
    intro c d he
    exact congrArg (fun z : ({z : Marked p | selected p z}ᶜ : Set (Marked p)) =>
      z.val.1.1) he
  exact cuts_not_countable p hN hf.countable

theorem coordinateComplement_not_countable (p : SlabParams) (hN : 0 < p.N) :
    ¬ Countable ((selectedCoordinates p)ᶜ : Set (Coordinates p)) := by
  intro hc
  letI := hc
  let f : Cuts p → ((selectedCoordinates p)ᶜ : Set (Coordinates p)) :=
    fun c => ⟨coordinateReserve p c, coordinateReserve_not_selected p hN c⟩
  have hf : Function.Injective f := by
    intro c d he
    exact congrArg (fun q : ((selectedCoordinates p)ᶜ : Set (Coordinates p)) =>
      q.val.val.1.1) he
  exact cuts_not_countable p hN hf.countable

theorem coordinate_extension (p : SlabParams) (hN : 0 < p.N) :
    ∃ e : Marked p ≃ᵐ Coordinates p,
      ∀ z, selected p z → e z = embedMarked p z := by
  letI := marked_standardBorel p
  letI := coordinates_standardBorel p
  let s : Set (Marked p) := {z | selected p z}
  have hs : MeasurableSet s := SFLean.Full.W.LTX012.measurableSet_selected p
  have ht : MeasurableSet (embedMarked p '' s) := measurableSet_selectedCoordinates p
  letI : StandardBorelSpace (sᶜ : Set (Marked p)) := hs.compl.standardBorel
  letI : StandardBorelSpace ((embedMarked p '' s)ᶜ : Set (Coordinates p)) :=
    ht.compl.standardBorel
  letI : StandardBorelSpace ((selectedCoordinates p)ᶜ : Set (Coordinates p)) :=
    (measurableSet_selectedCoordinates p).compl.standardBorel
  let e := PolishSpace.measurableEquivOfNotCountable
    (rawComplement_not_countable p hN) (coordinateComplement_not_countable p hN)
  refine ⟨extendEmbedding s hs (embedMarked p) (embedMarked_measurableEmbedding p) e, ?_⟩
  exact fun z hz => extendEmbedding_apply s hs (embedMarked p)
    (embedMarked_measurableEmbedding p) e z hz

end SFLean.Full.W.CC01.Adapter
