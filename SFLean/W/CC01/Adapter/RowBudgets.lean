module

public import SFLean.W.CC01.Adapter.Extension
public import SFLean.W.CC01.Adapter.Quantifiers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SFLean.Full.W.CC01.Adapter.Complete
open SFLean.Full.Torus

def boundedLists (p : SlabParams) (E : Exposed p) : Prop :=
  ∀ v, (E.2.2.1 v).entries.length ≤ p.m * p.M

def legal (p : SlabParams) (E : Exposed p) : Prop :=
  balanced p E ∧ boundedLists p E

def rowSet (p : SlabParams) (E : Exposed p) : Finset (Row p) :=
  if legal p E then rows p E else ∅

def slotSet (p : SlabParams) (E : Exposed p) : Finset (Row p) :=
  if legal p E then slots p E else ∅

theorem measurableSet_legal (p : SlabParams) : MeasurableSet {E | legal p E} := by
  letI : Countable (LabelList p) := SFLean.Full.W.LTX012.labelList_countable p
  exact (measurableSet_balanced p).inter
    (((Set.to_countable {L : Allocation p | ∀ v, (L v).entries.length ≤ p.m * p.M}).measurableSet).preimage
      measurable_snd.snd.fst)

theorem measurable_rowSet (p : SlabParams) : Measurable (rowSet p) :=
  (SFLean.Full.W.LTX021.measurable_rows p).ite (measurableSet_legal p) measurable_const

theorem measurable_slotSet (p : SlabParams) : Measurable (slotSet p) :=
  (measurable_slots p).ite (measurableSet_legal p) measurable_const

theorem legal_selected (p : SlabParams) (z : Marked p) (hz : selected p z) :
    legal p (expose p z) := by
  refine ⟨balanced_expose p z, ?_⟩
  intro v
  have h := (SFLean.Full.W.LTX041.listChoice_properties p z.1 v (z.2 v) (hz.2 v)).2.1
  rcases h with h | h
  · exact h.le
  · simp only [expose, h, List.length_nil, Nat.zero_le]

theorem legal_attained (p : SlabParams) (E : Exposed p) (hE : attained p E) : legal p E := by
  obtain ⟨z, hz, rfl⟩ := hE
  exact legal_selected p z hz

theorem rowSet_attained (p : SlabParams) (E : Exposed p) (hE : attained p E) :
    rowSet p E = rows p E := ite_eq_left (legal_attained p E hE)

theorem slotSet_attained (p : SlabParams) (E : Exposed p) (hE : attained p E) :
    slotSet p E = slots p E := ite_eq_left (legal_attained p E hE)

theorem cardinalities (p : SlabParams) (E : Exposed p) :
    (rowSet p E).card = (slotSet p E).card := by
  by_cases h : legal p E
  · simpa only [rowSet, slotSet, ite_eq_left h] using
      (show (rows p E).card = (slots p E).card from h.1)
  · simp only [rowSet, slotSet, ite_eq_right h]

def labelEquiv (p : SlabParams) (E : Exposed p) : ↥(rowSet p E) ≃ ↥(slotSet p E) :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using cardinalities p E)

theorem anchor_entry (p : SlabParams) (E : Exposed p) (i : Row p) (hi : i ∈ rows p E) :
    i ∈ (E.2.2.1 (anchor p E i)).entries := by
  have hex := SFLean.Full.W.LTX041.retained_exists_cell p E.2.2.1 i hi
  change i ∈ (E.2.2.1 (if h : ∃ v, i ∈ (E.2.2.1 v).entries then h.choose else _)).entries
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem group_range (p : SlabParams) (hM : 0 < p.M) (E : Exposed p)
    (i : ↥(rowSet p E)) : groupIndex p E i ∈ Finset.Icc 1 p.m := by
  have hl : legal p E := by
    by_contra hn
    have := i.property
    simp only [rowSet, ite_eq_right hn, Finset.notMem_empty] at this
  have hi : i.val ∈ rows p E := by simpa only [rowSet, ite_eq_left hl] using i.property
  have hidx := List.idxOf_lt_length_iff.mpr (anchor_entry p E i hi)
  have hlt : (E.2.2.1 (anchor p E i)).entries.idxOf i.val < p.m * p.M :=
    hidx.trans_le (hl.2 _)
  have hdiv : (E.2.2.1 (anchor p E i)).entries.idxOf i.val / p.M < p.m :=
    (Nat.div_lt_iff_lt_mul hM).mpr hlt
  exact Finset.mem_Icc.mpr ⟨by simp [groupIndex], by change _ / _ + 1 ≤ _; omega⟩

theorem group_budget (p : SlabParams) (hM : 0 < p.M) (E : Exposed p)
    (a : ℕ) (v : Cell p) :
    ((rowSet p E).filter (fun i => anchor p E i = v ∧ groupIndex p E i = a)).card ≤ p.M := by
  let s := (rowSet p E).filter (fun i => anchor p E i = v ∧ groupIndex p E i = a)
  let f : ↥s → Fin p.M := fun i => ⟨(E.2.2.1 v).entries.idxOf i.val % p.M, Nat.mod_lt _ hM⟩
  have hf : Function.Injective f := by
    intro i j he
    obtain ⟨hir, hiv, hig⟩ := Finset.mem_filter.mp i.property
    obtain ⟨hjr, hjv, hjg⟩ := Finset.mem_filter.mp j.property
    have hl : legal p E := by
      by_contra hn
      simp only [rowSet, ite_eq_right hn, Finset.notMem_empty] at hir
    have hi : i.val ∈ rows p E := by simpa only [rowSet, ite_eq_left hl] using hir
    have him := anchor_entry p E i.val hi
    rw [hiv] at him
    have hq : (E.2.2.1 v).entries.idxOf i.val / p.M =
        (E.2.2.1 v).entries.idxOf j.val / p.M := by
      unfold groupIndex at hig hjg
      rw [hiv] at hig
      rw [hjv] at hjg
      omega
    have hm : (E.2.2.1 v).entries.idxOf i.val % p.M =
        (E.2.2.1 v).entries.idxOf j.val % p.M := congrArg Fin.val he
    have hidx : (E.2.2.1 v).entries.idxOf i.val = (E.2.2.1 v).entries.idxOf j.val := by
      have hi' := Nat.mod_add_div ((E.2.2.1 v).entries.idxOf i.val) p.M
      have hj' := Nat.mod_add_div ((E.2.2.1 v).entries.idxOf j.val) p.M
      rw [hq, hm] at hi'
      exact hi'.symm.trans hj'
    exact Subtype.ext ((List.idxOf_inj him).mp hidx)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

end SFLean.Full.W.CC01.Adapter.Complete
