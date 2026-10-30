module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Analytic
public import SFLean.W.CC01.Vuln.Proof

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem groupRows_mem_entries (p : Parameters) (L : Allocation p) (a : ℕ)
    (v : ActiveCell p) {i : Row p} (hi : i ∈ groupRows p L a v) : i ∈ (L v).entries := by
  exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hi))

theorem groupRows_index (p : Parameters) (L : Allocation p) (a : ℕ)
    (v : ActiveCell p) (ha : 1 ≤ a) (hM : 0 < p.perCell) (hL : (L v).entries.Nodup)
    {i : Row p} (hi : i ∈ groupRows p L a v) :
    (L v).entries.idxOf i / p.perCell + 1 = a := by
  obtain ⟨j,hj,hji⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hi)
  have hjM : j < p.perCell := (lt_min_iff.mp hj).1
  have hjlen : j < ((L v).entries.drop ((a-1)*p.perCell)).length := (lt_min_iff.mp hj).2
  have hlen : (a-1)*p.perCell+j < (L v).entries.length := by
    simp only [List.length_drop] at hjlen
    omega
  have helem : (L v).entries[(a-1)*p.perCell+j] = i := by
    simpa only [List.getElem_drop] using hji
  have hidx : (L v).entries.idxOf i = (a-1)*p.perCell+j := by
    rw [← helem]
    exact hL.idxOf_getElem _ _
  rw [hidx, Nat.mul_comm (a-1) p.perCell, Nat.mul_add_div hM, Nat.div_eq_of_lt hjM]
  omega

theorem selected_entry_anchor (p : Parameters) (z : Marked p) (hz : selected p z)
    (v : ActiveCell p) (i : Row p) (hi : i ∈ (z.2 v).entries) :
    anchor p (expose p z) i = v.val := by
  have hex : ∃ w : ActiveCell p, i ∈ (z.2 w).entries := ⟨v,hi⟩
  change (if h : ∃ w : ActiveCell p, i ∈ (z.2 w).entries then h.choose.val else _) = v.val
  rw [dite_eq_left hex]
  exact SFLean.Full.W.LNX035.cell_unique
    ((SFLean.Full.W.LNX035.chosen_list (hz.2.2 hex.choose)).2.2 i hex.choose_spec).1
    ((SFLean.Full.W.LNX035.chosen_list (hz.2.2 v)).2.2 i hi).1

theorem groupRows_metadata (p : Parameters) (z : Marked p) (hz : selected p z)
    (a : ℕ) (v : ActiveCell p) (ha : 1 ≤ a) (hM : 0 < p.perCell)
    (i : Row p) (hi : i ∈ groupRows p z.2 a v) :
    i ∈ rows p (expose p z) ∧ anchor p (expose p z) i = v.val ∧
      groupIndex p (expose p z) i = a := by
  have hi' := groupRows_mem_entries p z.2 a v hi
  have hanchor := selected_entry_anchor p z hz v i hi'
  refine ⟨?_,hanchor,?_⟩
  · exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,List.mem_toFinset.mpr hi'⟩
  · unfold groupIndex
    rw [hanchor]
    simp only [listAt, dite_eq_left v.property]
    exact groupRows_index p z.2 a v ha hM (SFLean.Full.W.LNX035.chosen_list (hz.2.2 v)).1 hi

theorem accessibleCount_le (d : Context) (hs : standing d.parameters)
    (z : Marked d.parameters) (hz : selected d.parameters z) (a : ℕ)
    (v : ActiveCell d.parameters) (ha : 1 ≤ a) :
    accessibleCount d.parameters z a v ≤
      SFLean.Surgery.count (localRows d (expose d.parameters z)) a
        (decodeState d.parameters (selectedMap d.parameters ⟨z,hz⟩)).matching
        (routeCellEquiv v.val) := by
  let p := d.parameters
  let E := expose p z
  let U := (groupRows p z.2 a v).filter (fun i => accessible p E i (z.1.2.1.val i))
  let T := Finset.univ.filter (fun i : ↥(rowSet p E) =>
    (localRows d E).anch i = routeCellEquiv v.val ∧ (localRows d E).grp i = a ∧
    (localRows d E).A i ((decodeState p (selectedMap p ⟨z,hz⟩)).matching i) = true)
  change U.card ≤ T.card
  have hM : 0 < p.perCell := by have hh : 1 ≤ p.perCell := hs.2.2.2.2.2.2.2.2.2.2; omega
  have hincl : U ⊆ T.image Subtype.val := by
    intro i hi
    obtain ⟨hig,hia⟩ := Finset.mem_filter.mp hi
    have hm := groupRows_metadata p z hz a v ha hM i hig
    have hir : i ∈ rowSet p E := (rowSet_attained p E ⟨z,hz,rfl⟩).symm ▸ hm.1
    let j : ↥(rowSet p E) := ⟨i,hir⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, rfl⟩
    · exact congrArg routeCellEquiv hm.2.1
    · exact hm.2.2
    · change decide (accessible p E i
        ((decodeMatching p (selectedMap p ⟨z,hz⟩)) j).val) = true
      have hmatch : ((decodeMatching p (selectedMap p ⟨z,hz⟩)) j).val = z.1.2.1.val i := by
        change (if i ∈ retained p z.2 then z.1.2.1.val i else i) = z.1.2.1.val i
        exact ite_eq_left hm.1
      rw [hmatch]
      exact decide_eq_true hia
  have hh := Finset.card_le_card hincl
  rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hh

theorem vulnerable_inclusion (d : Context) (hs : standing d.parameters)
    (z : Marked d.parameters) (hz : selected d.parameters z) (a : ℕ) (ha : 1 ≤ a) :
    (seed d hs (stateEquiv d.parameters hs)).vulnerable a (stateEquiv d.parameters hs z) ⊆
      (vulnerable d.parameters (badThreshold d.spatial d.choices.toGroupChoice) a z).image routeCellEquiv := by
  rw [stateEquiv_selected d.parameters hs z hz]
  intro w hw
  obtain ⟨v,rfl⟩ := routeCellEquiv.surjective w
  obtain ⟨hact,hcnt⟩ := Finset.mem_filter.mp hw
  have hv : v ∈ active d.parameters := by
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hact
    exact routeCellEquiv.injective he ▸ hu
  have hh := accessibleCount_le d hs z hz a ⟨v,hv⟩ ha
  refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
  refine Finset.mem_image.mpr ⟨⟨v,hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  exact lt_of_le_of_lt hh hcnt

end SFLean.Full.Contrib.CC01.Model.Concrete
