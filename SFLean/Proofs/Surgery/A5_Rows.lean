module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-!
# Selected-row geometry for Lemma 7.11

Source: `06-surgery.tex`, Lemma 7.11 (`lem:surgery-fields`).
The support identity is consumed from the explicit finite-index contract.
-/
noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery
variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {a : Grp}

lemma a5_mem_selected {γ : Route G} (ℓ : Labeling D γ a) (i : I) :
    i ∈ ℓ.selected ↔ ∃ k, (ℓ k).1 = i := by
  simp [Labeling.selected, Labeling.rows, List.mem_ofFn]

lemma a5_selected_group {γ : Route G} (ℓ : Labeling D γ a) {i : I}
    (hi : i ∈ ℓ.selected) : D.grp i = a := by
  obtain ⟨k, rfl⟩ := (a5_mem_selected ℓ i).1 hi
  exact (ℓ k).2.2

lemma a5_selected_anchor {γ : Route G} (ℓ : Labeling D γ a) {i : I}
    (hi : i ∈ ℓ.selected) : D.anch i ∈ γ.cells := by
  obtain ⟨k, rfl⟩ := (a5_mem_selected ℓ i).1 hi
  rw [(ℓ k).2.1]
  exact List.getElem_mem _

lemma a5_selected_anchor_injective {γ : Route G} (ℓ : Labeling D γ a)
    {i j : I} (hi : i ∈ ℓ.selected) (hj : j ∈ ℓ.selected)
    (hij : D.anch i = D.anch j) : i = j := by
  obtain ⟨k, rfl⟩ := (a5_mem_selected ℓ i).1 hi
  obtain ⟨l, rfl⟩ := (a5_mem_selected ℓ j).1 hj
  have hkl : k = l := Fin.ext ((List.Nodup.getElem_inj_iff γ.nodup).1
    ((ℓ k).2.1.symm.trans (hij.trans (ℓ l).2.1)))
  rw [hkl]

lemma a5_selected_cell_card {γ : Route G} (ℓ : Labeling D γ a) (v : Cell) :
    (ℓ.selected.filter fun i => D.anch i = v).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro i hi j hj
  exact a5_selected_anchor_injective ℓ (mem_filter.1 hi).1 (mem_filter.1 hj).1
    ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)

lemma a5_rows_nodup {γ : Route G} (ℓ : Labeling D γ a) : ℓ.rows.Nodup := by
  rw [Labeling.rows, List.nodup_ofFn]
  intro k l h
  exact Fin.ext ((List.Nodup.getElem_inj_iff γ.nodup).1
    ((ℓ k).2.1.symm.trans ((congrArg D.anch h).trans (ℓ l).2.1)))

lemma a5_perm_face {γ : Route G} (ℓ : Labeling D γ a) {i : I}
    (hi : i ∈ ℓ.selected) : G.face (D.anch i) (D.anch (ℓ.perm i)) := by
  obtain ⟨k, rfl⟩ := (a5_mem_selected ℓ i).1 hi
  have h := List.formPerm_apply_getElem ℓ.rows (a5_rows_nodup ℓ) k
    (by simp [Labeling.rows])
  have heq : ℓ.perm (ℓ k).1 =
      (ℓ ⟨(k + 1) % γ.cells.length, Nat.mod_lt _ (Fin.pos k)⟩).1 := by
    simpa [Labeling.perm, Labeling.rows] using h
  rw [heq, (ℓ k).2.1, (ℓ _).2.1]
  exact γ.adj k k.isLt

lemma a5_conjugate_support (hindex : ActiveRouteIndexStatement G D)
    (p q : LabeledRoute G D a) :
    (conjugate p.perm q.perm).support = p.selected.image q.perm := by
  change (q.perm * p.2.perm * q.perm⁻¹).support = p.2.selected.image q.perm
  rw [Equiv.Perm.support_conj, hindex.2.2 a p.1.toRoute p.2]
  exact Finset.map_eq_image _ _

lemma a5_image_selected_subset (hindex : ActiveRouteIndexStatement G D)
    (p q : LabeledRoute G D a) : p.selected.image q.perm ⊆ p.selected ∪ q.selected := by
  intro i hi
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
  apply mem_union.2
  by_cases hq : k ∈ q.selected
  · right
    have hsupport := (Equiv.Perm.apply_mem_support (f := q.perm)).2
      (by simpa [LabeledRoute.perm, LabeledRoute.selected,
        hindex.2.2 a q.1.toRoute q.2] using hq)
    simpa [LabeledRoute.perm, LabeledRoute.selected,
      hindex.2.2 a q.1.toRoute q.2] using hsupport
  · left
    have heq : q.perm k = k := by
      apply not_not.mp
      simpa [← Equiv.Perm.mem_support, LabeledRoute.perm, LabeledRoute.selected,
        hindex.2.2 a q.1.toRoute q.2] using hq
    simpa [heq] using hk

lemma a5_image_selected_neighborhood (hG : GeomLaws G)
    (hindex : ActiveRouteIndexStatement G D) (p q : LabeledRoute G D a)
    {i : I} (hi : i ∈ p.selected.image q.perm) :
    D.anch i ∈ neighborhood G 1 (some p.1.toRoute) := by
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
  refine ⟨D.anch k, ?_, ?_⟩
  · simpa using a5_selected_anchor p.2 hk
  · by_cases hq : k ∈ q.selected
    · rw [hG.2.1]
      exact le_of_eq (hG.2.2.2.1 _ _ (a5_perm_face q.2 hq))
    · have heq : q.perm k = k := by
        apply not_not.mp
        simpa [← Equiv.Perm.mem_support, LabeledRoute.perm, LabeledRoute.selected,
          hindex.2.2 a q.1.toRoute q.2] using hq
      rw [heq, hG.1]
      omega

end SFLean.Surgery
