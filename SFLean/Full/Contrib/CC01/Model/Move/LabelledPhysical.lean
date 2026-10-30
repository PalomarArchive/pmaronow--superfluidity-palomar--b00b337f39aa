module

public import SFLean.Full.Contrib.CC01.Model.Move.CoordinateFacts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem physical_labeledMove_of_selected (d : Context) (hs : standing d.parameters)
    (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : SFLean.Surgery.LabeledRoute (seed d hs (stateEquiv d.parameters hs)).geom
      ((seed d hs (stateEquiv d.parameters hs)).rows x.val.1) a)
    (y : LocalState d.parameters x.val.1)
    (hx : selected d.parameters ((stateEquiv d.parameters hs).symm x))
    (hy : selected d.parameters ((stateEquiv d.parameters hs).symm
      (embedState d.parameters x.val.1 y)))
    (hmatch : y.matching = SFLean.Surgery.ract (decodeState d.parameters x).matching u.perm)
    (hpaths : ∀ i ∉ u.selected, y.paths i = (decodeState d.parameters x).paths i) :
    physical (labeledMove d hs (stateEquiv d.parameters hs) x a u y) := by
  let p := d.parameters
  let e := stateEquiv p hs
  let q := embedState p x.val.1 y
  let z := e.symm x
  let w := e.symm q
  have he : expose p z = expose p w :=
    (selected_coordinate_exposed p hs x hx).symm.trans
      (selected_coordinate_exposed p hs q hy)
  have hxrow := selected_coordinate_row p hs x hx
  have hyrow := selected_coordinate_row p hs q hy
  have hxstart := selected_coordinate_start p hs x hx
  have hystart := selected_coordinate_start p hs q hy
  have hxend := selected_coordinate_end p hs x hx
  have hyend := selected_coordinate_end p hs q hy
  have hret := selected_coordinate_retained p hs x hx
  have hydecode : decodeState p q = y := decode_embed p x.val.1 y
  have hend (i : ↥(rowSet p x.val.1)) : w.1.2.2 1 i.val =
      x.val.1.1.2 (y.matching i).val := by
    have h := hyend i
    rw [hydecode] at h
    exact h
  have hrow (i : ↥(rowSet p x.val.1)) : y.paths i = pathOf p w.1 i.val := by
    have h := (hyrow i).2
    rw [hydecode] at h
    exact h
  have hlabel (k : ℕ) (hk : k < u.1.toRoute.cells.length) :
      routeLabel (labeledMove d hs e x a u y) k = (u.2 ⟨k,hk⟩).val.val := by
    exact dif_pos hk
  have hvertex (k : ℕ) (hk : k < u.1.toRoute.cells.length) :
      routeVertex (labeledMove d hs e x a u y) k =
        SFLean.Full.Routes.cellEquiv 0 u.1.toRoute.cells[k] := by
    change SFLean.Full.Routes.cellEquiv 0 (u.1.toRoute.cells.getD k _) = _
    rw [List.getD_eq_getElem _ _ hk]
  refine ⟨?_,?_,?_⟩
  · intro k hk
    change k < u.1.toRoute.cells.length at hk
    have hlen : 0 < u.1.toRoute.cells.length := by have := u.1.toRoute.three_le; omega
    have hn : (k+1)%u.1.toRoute.cells.length < u.1.toRoute.cells.length := Nat.mod_lt _ hlen
    let i : ↥(rowSet p x.val.1) := (u.2 ⟨k,hk⟩).val
    let j : ↥(rowSet p x.val.1) := (u.2 ⟨(k+1)%u.1.toRoute.cells.length,hn⟩).val
    have hir : i.val ∈ retained p z.2 := hret ▸ i.property
    have ha : anchor p x.val.1 i.val = SFLean.Full.Routes.cellEquiv 0 u.1.toRoute.cells[k] := by
      have h := congrArg (SFLean.Full.Routes.cellEquiv 0) (u.2 ⟨k,hk⟩).property.1
      exact h
    simp only [labeledMove_length]
    rw [hlabel k hk,hlabel _ hn,hvertex k hk,hvertex _ hn]
    refine ⟨?_,?_,?_,?_⟩
    · change z.1.2.2 0 i.val ∈ _
      have ha' : anchor p (expose p z) i.val =
          SFLean.Full.Routes.cellEquiv 0 u.1.toRoute.cells[k] :=
        (congrArg (fun E : Exposed p => anchor p E i.val)
          (selected_coordinate_exposed p hs x hx)).symm.trans ha
      have hstart : z.1.2.2 0 i.val = z.1.1.1 i.val := (hx.2.1 i.val).1
      rw [hstart,← ha']
      exact selected_anchor_cell p z hx i.val hir
    · exact face_center_distance _ _ (u.1.toRoute.adj k hk)
    · exact selected_row_distance p z hx i.val hir
    · change w.1.2.2 1 i.val = z.1.2.2 1 j.val
      rw [hend i,hxend j,hmatch]
      have hperm : u.perm i = j := u.2.perm_apply_label ⟨k,hk⟩
      change x.val.1.1.2 ((decodeState p x).matching (u.perm i)).val = _
      rw [hperm]
  · intro i
    change w.1.2.2 0 i = z.1.2.2 0 i
    exact (hystart i).trans (hxstart i).symm
  · intro i hi
    change particle w.1.2.2 i = particle z.1.2.2 i
    change pathOf p w.1 i = pathOf p z.1 i
    by_cases hir : i ∈ rowSet p x.val.1
    · let r : ↥(rowSet p x.val.1) := ⟨i,hir⟩
      have hnot : r ∉ u.selected := by
        intro hm
        change r ∈ u.2.rows.toFinset at hm
        have hm' := List.mem_toFinset.mp hm
        change r ∈ List.ofFn (fun k => (u.2 k).val) at hm'
        obtain ⟨k,hk⟩ := List.mem_ofFn.mp hm'
        have hl : routeLabel (labeledMove d hs e x a u y) k.val = i := by
          rw [hlabel k.val k.isLt]
          exact congrArg Subtype.val hk
        exact hi k.val k.isLt hl
      exact (hrow r).symm.trans ((hpaths r hnot).trans (hxrow r).2)
    · have hnot : i ∉ retained p z.2 := by rwa [← hret]
      exact (selected_frozen_paths p z w he i hnot).symm

end SFLean.Full.Contrib.CC01.Model.Move
