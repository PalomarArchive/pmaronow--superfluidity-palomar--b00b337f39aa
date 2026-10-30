module

public import SFLean.Full.Contrib.CC01.Model.LocalTransport
public import SFLean.W.LNX038.Coordinates
public import SFLean.W.LNX039.Matching
public import SFLean.W.LNX035.Tables
public import SFLean.W.LNX041.Exposure
public import SFLean.W.SGW002.StateCoding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurable_rows (p : Parameters) : Measurable (rows p) := by
  letI : Countable (LabelList p) := SFLean.Full.W.LNX041.labelList_countable p
  exact (measurable_of_countable (retained p)).comp measurable_snd.snd.fst

def frozenSlot (p : Parameters) (E : Exposed p) (i : Row p) : ℕ :=
  Sum.elim (fun _ => p.N) (fun q => q.1.val) (E.2.2.2 i)

theorem frozenSlot_ne_iff (p : Parameters) (E : Exposed p) (i j : Row p) :
    frozenSlot p E i ≠ j.val ↔ ∀ ω, E.2.2.2 i ≠ Sum.inr (j, ω) := by
  unfold frozenSlot
  cases h : E.2.2.2 i with
  | inl u => simp [ne_of_gt j.isLt]
  | inr q =>
    rcases q with ⟨k, η⟩
    simp only [Sum.elim_inr, ne_eq, Sum.inr.injEq, Prod.mk.injEq]
    constructor
    · intro hk ω he
      exact hk (congrArg Fin.val he.1)
    · intro hk hkj
      exact hk η ⟨Fin.ext hkj, rfl⟩

theorem measurable_frozenSlot (p : Parameters) (i : Row p) :
    Measurable (fun E => frozenSlot p E i) :=
  (measurable_const.sumElim ((measurable_of_countable Fin.val).comp measurable_fst)).comp
    ((measurable_pi_apply i).comp measurable_snd.snd.snd)

theorem measurable_slots (p : Parameters) : Measurable (slots p) := by
  let g : (Row p → ℕ) → Finset (Row p) :=
    fun f => Finset.univ.filter (fun j => ∀ i, f i ≠ j.val)
  have hg : Measurable (fun E => g (frozenSlot p E)) :=
    (measurable_of_countable g).comp
      (Measurable.of_eval fun i => measurable_frozenSlot p i)
  convert hg using 1
  funext E
  apply Finset.ext
  intro j
  simp only [slots, g, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' fun i => (frozenSlot_ne_iff p E i j).symm

def balanced (p : Parameters) (E : Exposed p) : Prop :=
  (rows p E).card = (slots p E).card

theorem measurableSet_balanced (p : Parameters) : MeasurableSet {E | balanced p E} :=
  measurableSet_eq_fun
    ((measurable_of_countable Finset.card).comp
      (measurable_rows p))
    ((measurable_of_countable Finset.card).comp (measurable_slots p))

theorem balanced_expose (p : Parameters) (z : Marked p) : balanced p (expose p z) := by
  let f : ↥(rows p (expose p z)) → ↥(slots p (expose p z)) :=
    fun i => ⟨z.1.2.1.val i, (SFLean.Full.W.LNX038.slot_expose_iff p z i).mpr i.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact Subtype.ext (z.1.2.1.property.1 (congrArg Subtype.val h))
    · intro j
      obtain ⟨i, hi⟩ := z.1.2.1.property.2 j.val
      have hir : i ∈ rows p (expose p z) :=
        (SFLean.Full.W.LNX038.slot_expose_iff p z i).mp (hi ▸ j.property)
      exact ⟨⟨i, hir⟩, Subtype.ext hi⟩
  exact (by simpa only [balanced, Fintype.card_coe] using
    Fintype.card_congr (Equiv.ofBijective f hf))

def boundedLists (p : Parameters) (E : Exposed p) : Prop :=
  ∀ v, (E.2.2.1 v).entries.length ≤ p.groups * p.perCell

def legal (p : Parameters) (E : Exposed p) : Prop :=
  balanced p E ∧ boundedLists p E

def rowSet (p : Parameters) (E : Exposed p) : Finset (Row p) :=
  if legal p E then rows p E else ∅

def slotSet (p : Parameters) (E : Exposed p) : Finset (Row p) :=
  if legal p E then slots p E else ∅

theorem measurableSet_legal (p : Parameters) : MeasurableSet {E | legal p E} := by
  letI : Countable (LabelList p) := SFLean.Full.W.LNX041.labelList_countable p
  exact (measurableSet_balanced p).inter
    (((Set.to_countable {L : Allocation p | ∀ v, (L v).entries.length ≤ p.groups * p.perCell}).measurableSet).preimage
      measurable_snd.snd.fst)

theorem measurable_rowSet (p : Parameters) : Measurable (rowSet p) :=
  (measurable_rows p).ite (measurableSet_legal p) measurable_const

theorem measurable_slotSet (p : Parameters) : Measurable (slotSet p) :=
  (measurable_slots p).ite (measurableSet_legal p) measurable_const

theorem legal_selected (p : Parameters) (z : Marked p) (hz : selected p z) :
    legal p (expose p z) := by
  refine ⟨balanced_expose p z, ?_⟩
  intro v
  have h := (SFLean.Full.W.LNX035.chosen_list (hz.2.2 v)).2.1
  rcases h with h | h
  · exact h.le
  · simp only [expose, h, List.length_nil, Nat.zero_le]

theorem legal_attained (p : Parameters) (E : Exposed p) (hE : attained p E) : legal p E := by
  obtain ⟨z, hz, rfl⟩ := hE
  exact legal_selected p z hz

theorem rowSet_attained (p : Parameters) (E : Exposed p) (hE : attained p E) :
    rowSet p E = rows p E := ite_eq_left (legal_attained p E hE)

theorem slotSet_attained (p : Parameters) (E : Exposed p) (hE : attained p E) :
    slotSet p E = slots p E := ite_eq_left (legal_attained p E hE)

theorem cardinalities (p : Parameters) (E : Exposed p) :
    (rowSet p E).card = (slotSet p E).card := by
  by_cases h : legal p E
  · simpa only [rowSet, slotSet, ite_eq_left h] using
      (show (rows p E).card = (slots p E).card from h.1)
  · simp only [rowSet, slotSet, ite_eq_right h]

def labelEquiv (p : Parameters) (E : Exposed p) : ↥(rowSet p E) ≃ ↥(slotSet p E) :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using cardinalities p E)


end SFLean.Full.Contrib.CC01.Model.Concrete
