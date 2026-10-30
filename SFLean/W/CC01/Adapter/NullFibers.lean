module

public import SFLean.W.F2LTO024.Coordinates
public import SFLean.W.LTX021.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SFLean.Full.W.CC01.Adapter
open SFLean.Full.Torus

def frozenSlot (p : SlabParams) (E : Exposed p) (i : Row p) : ℕ :=
  Sum.elim (fun _ => p.N) (fun q => q.1.val) (E.2.2.2 i)

theorem frozenSlot_ne_iff (p : SlabParams) (E : Exposed p) (i j : Row p) :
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

theorem measurable_frozenSlot (p : SlabParams) (i : Row p) :
    Measurable (fun E => frozenSlot p E i) :=
  (measurable_const.sumElim ((measurable_of_countable Fin.val).comp measurable_fst)).comp
    ((measurable_pi_apply i).comp measurable_snd.snd.snd)

theorem measurable_slots (p : SlabParams) : Measurable (slots p) := by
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

def balanced (p : SlabParams) (E : Exposed p) : Prop :=
  (rows p E).card = (slots p E).card

def completedRows (p : SlabParams) (E : Exposed p) : Finset (Row p) :=
  if balanced p E then rows p E else ∅

def completedSlots (p : SlabParams) (E : Exposed p) : Finset (Row p) :=
  if balanced p E then slots p E else ∅

theorem measurableSet_balanced (p : SlabParams) : MeasurableSet {E | balanced p E} :=
  measurableSet_eq_fun
    ((measurable_of_countable Finset.card).comp
      (SFLean.Full.W.LTX021.measurable_rows p))
    ((measurable_of_countable Finset.card).comp (measurable_slots p))

theorem measurable_completedRows (p : SlabParams) : Measurable (completedRows p) :=
  (SFLean.Full.W.LTX021.measurable_rows p).ite (measurableSet_balanced p) measurable_const

theorem measurable_completedSlots (p : SlabParams) : Measurable (completedSlots p) :=
  (measurable_slots p).ite (measurableSet_balanced p) measurable_const

theorem completed_card (p : SlabParams) (E : Exposed p) :
    (completedRows p E).card = (completedSlots p E).card := by
  by_cases h : balanced p E
  · simpa only [completedRows, completedSlots, ite_eq_left h] using
      (show (rows p E).card = (slots p E).card from h)
  · simp only [completedRows, completedSlots, if_neg h]

def completedEquiv (p : SlabParams) (E : Exposed p) :
    ↥(completedRows p E) ≃ ↥(completedSlots p E) :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using completed_card p E)

theorem balanced_expose (p : SlabParams) (z : Marked p) : balanced p (expose p z) :=
  by simpa only [balanced, Fintype.card_coe] using
    Fintype.card_congr (SFLean.Full.W.F2LTO024.retainedEquiv p z)

theorem balanced_attained (p : SlabParams) (E : Exposed p) (hE : attained p E) :
    balanced p E :=
  SFLean.Full.W.F2LTO024.rows_slots_card p E hE

theorem completedRows_expose (p : SlabParams) (z : Marked p) :
    completedRows p (expose p z) = rows p (expose p z) :=
  if_pos (balanced_expose p z)

theorem completedSlots_expose (p : SlabParams) (z : Marked p) :
    completedSlots p (expose p z) = slots p (expose p z) :=
  if_pos (balanced_expose p z)

theorem completedRows_attained (p : SlabParams) (E : Exposed p) (hE : attained p E) :
    completedRows p E = rows p E := if_pos (balanced_attained p E hE)

theorem completedSlots_attained (p : SlabParams) (E : Exposed p) (hE : attained p E) :
    completedSlots p E = slots p E := if_pos (balanced_attained p E hE)

theorem unbalanced_empty (p : SlabParams) (E : Exposed p) (hE : ¬ balanced p E) :
    completedRows p E = ∅ ∧ completedSlots p E = ∅ :=
  ⟨if_neg hE, if_neg hE⟩

theorem unbalanced_state_unique (p : SlabParams) (E : Exposed p)
    (hE : ¬ balanced p E)
    (x y : SFLean.Surgery.State ↥(completedRows p E) ↥(completedSlots p E) (RowPath p)) :
    x = y := by
  have hi : IsEmpty ↥(completedRows p E) := by
    rw [(unbalanced_empty p E hE).1]
    infer_instance
  cases x with
  | mk σ ω =>
    cases y with
    | mk τ η =>
      have hσ : σ = τ := Equiv.ext (fun i => isEmptyElim i)
      have hω : ω = η := funext (fun i => isEmptyElim i)
      cases hσ
      cases hω
      rfl

end SFLean.Full.W.CC01.Adapter
