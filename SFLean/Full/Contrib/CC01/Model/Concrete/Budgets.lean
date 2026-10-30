module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Labels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def listAt (p : Parameters) (E : Exposed p) (v : Cell) : LabelList p :=
  if h : v ∈ active p then E.2.2.1 ⟨v, h⟩ else ⟨[]⟩

def groupIndex (p : Parameters) (E : Exposed p) (i : Row p) : ℕ :=
  (listAt p E (anchor p E i)).entries.idxOf i / p.perCell + 1

theorem anchor_active (p : Parameters) (E : Exposed p) (i : Row p)
    (hi : i ∈ rows p E) : anchor p E i ∈ active p := by
  have hex := SFLean.Full.W.LNX035.retained_witness hi
  change (if h : ∃ v : ActiveCell p, i ∈ (E.2.2.1 v).entries then
    h.choose.val else fun _ => 0) ∈ active p
  rw [dite_eq_left hex]
  exact hex.choose.property

theorem anchor_entry (p : Parameters) (E : Exposed p) (i : Row p) (hi : i ∈ rows p E) :
    i ∈ (listAt p E (anchor p E i)).entries := by
  have hex := SFLean.Full.W.LNX035.retained_witness hi
  unfold anchor
  rw [dite_eq_left hex]
  simp only [listAt, dite_eq_left hex.choose.property]
  exact hex.choose_spec

theorem listAt_length (p : Parameters) (E : Exposed p) (hl : legal p E) (v : Cell) :
    (listAt p E v).entries.length ≤ p.groups*p.perCell := by
  unfold listAt
  split_ifs with hv
  · exact hl.2 ⟨v, hv⟩
  · simp

theorem group_range (p : Parameters) (hM : 0 < p.perCell) (E : Exposed p)
    (i : ↥(rowSet p E)) : groupIndex p E i ∈ Finset.Icc 1 p.groups := by
  have hl : legal p E := by
    by_contra hn
    have := i.property
    simp only [rowSet, ite_eq_right hn, Finset.notMem_empty] at this
  have hi : i.val ∈ rows p E := by simpa only [rowSet, ite_eq_left hl] using i.property
  have hidx := List.idxOf_lt_length_iff.mpr (anchor_entry p E i hi)
  have hlt : (listAt p E (anchor p E i)).entries.idxOf i.val < p.groups * p.perCell :=
    hidx.trans_le (listAt_length p E hl _)
  have hdiv : (listAt p E (anchor p E i)).entries.idxOf i.val / p.perCell < p.groups :=
    (Nat.div_lt_iff_lt_mul hM).mpr hlt
  exact Finset.mem_Icc.mpr ⟨by simp [groupIndex], by change _ / _ + 1 ≤ _; omega⟩

theorem group_budget (p : Parameters) (hM : 0 < p.perCell) (E : Exposed p)
    (a : ℕ) (v : Cell) :
    ((rowSet p E).filter (fun i => anchor p E i = v ∧ groupIndex p E i = a)).card ≤ p.perCell := by
  let s := (rowSet p E).filter (fun i => anchor p E i = v ∧ groupIndex p E i = a)
  let f : ↥s → Fin p.perCell := fun i => ⟨(listAt p E v).entries.idxOf i.val % p.perCell, Nat.mod_lt _ hM⟩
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
    have hq : (listAt p E v).entries.idxOf i.val / p.perCell =
        (listAt p E v).entries.idxOf j.val / p.perCell := by
      unfold groupIndex at hig hjg
      rw [hiv] at hig
      rw [hjv] at hjg
      omega
    have hm : (listAt p E v).entries.idxOf i.val % p.perCell =
        (listAt p E v).entries.idxOf j.val % p.perCell := congrArg Fin.val he
    have hidx : (listAt p E v).entries.idxOf i.val = (listAt p E v).entries.idxOf j.val := by
      have hi' := Nat.mod_add_div ((listAt p E v).entries.idxOf i.val) p.perCell
      have hj' := Nat.mod_add_div ((listAt p E v).entries.idxOf j.val) p.perCell
      rw [hq, hm] at hi'
      exact hi'.symm.trans hj'
    exact Subtype.ext ((List.idxOf_inj him).mp hidx)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

end SFLean.Full.Contrib.CC01.Model.Concrete
