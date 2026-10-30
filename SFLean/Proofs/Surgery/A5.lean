module

public import SFLean.Proofs.Surgery.A5_Rows
public import SFLean.Proofs.Surgery.A5_Counts

@[expose] public section

/-!
# Lemma 7.11: changes of the bad fields

Source: `06-surgery.tex`, Lemma 7.11 (`lem:surgery-fields`), lines 417–428.
The theorem proves the frozen A5 contract with its own dependency and geometric premise.
-/
noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery
variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {a : Grp}

lemma a5_changed_support (σ : I ≃ J) (π : Equiv.Perm I) (i : I) :
    ract σ π i ≠ σ i ↔ i ∈ π.support := by
  simp only [ract, Equiv.trans_apply, Equiv.Perm.mem_support, ne_eq, σ.injective.eq_iff]

lemma a5_two_route_budget (p q : LabeledRoute G D a) (σ τ : I ≃ J)
    (hmove : ∀ i, τ i ≠ σ i → i ∈ p.selected ∪ q.selected) (v : Cell) :
    #{i | D.anch i = v ∧ τ i ≠ σ i} ≤ 2 := by
  calc
    _ ≤ #((p.selected ∪ q.selected).filter fun i => D.anch i = v) := by
      apply card_le_card
      intro i hi
      obtain ⟨hv, hne⟩ := (mem_filter.1 hi).2
      exact mem_filter.2 ⟨hmove i hne, hv⟩
    _ = #((p.selected.filter fun i => D.anch i = v) ∪
        (q.selected.filter fun i => D.anch i = v)) := by rw [filter_union]
    _ ≤ #(p.selected.filter fun i => D.anch i = v) +
        #(q.selected.filter fun i => D.anch i = v) := card_union_le _ _
    _ ≤ 2 := by
      have hp := a5_selected_cell_card p.2 v
      have hq := a5_selected_cell_card q.2 v
      change #(p.2.selected.filter fun i => D.anch i = v) +
        #(q.2.selected.filter fun i => D.anch i = v) ≤ 2
      omega

/-- Lemma 7.11, with the exact frozen dependency implication. -/
theorem node_a5 (G : CellGeom Cell) (D : RowData I J Cell Grp) : NodeA5Statement G D := by
  intro hindex hG a p q σ
  have hp : p.perm.support = p.selected := hindex.2.2 a p.1.toRoute p.2
  have hq : q.perm.support = q.selected := hindex.2.2 a q.1.toRoute q.2
  have hconj := a5_conjugate_support hindex p q
  have hmove : ∀ τ ∈
      ({ract σ p.perm, ract σ q.perm, ract σ (conjugate p.perm q.perm)} : Finset (I ≃ J)),
      ∀ i, τ i ≠ σ i → i ∈ p.selected ∪ q.selected := by
    intro τ hτ i hi
    simp only [mem_insert, mem_singleton] at hτ
    rcases hτ with rfl | rfl | rfl
    · exact mem_union_left _ (hp ▸ (a5_changed_support σ p.perm i).1 hi)
    · exact mem_union_right _ (hq ▸ (a5_changed_support σ q.perm i).1 hi)
    · exact a5_image_selected_subset hindex p q
        (hconj ▸ (a5_changed_support σ (conjugate p.perm q.perm) i).1 hi)
  refine ⟨hconj, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    have hcell := a5_two_route_budget p q σ τ (hmove τ hτ)
    have hcount := a5_count_change_bound (D := D) a σ τ hcell
    refine ⟨hcell, ?_, hcount, a5_bad_subset_vuln a σ τ hcount⟩
    intro i hi
    rcases mem_union.1 (hmove τ hτ i hi) with h | h
    · exact a5_selected_group p.2 h
    · exact a5_selected_group q.2 h
  · apply a5_bad_symmDiff_subset
    intro i hi
    have hsel : i ∈ p.selected := hp ▸ (a5_changed_support σ p.perm i).1 hi
    exact List.mem_toFinset.2 (a5_selected_anchor p.2 hsel)
  · apply a5_bad_symmDiff_subset
    intro i hi
    have hsel : i ∈ q.selected := hq ▸ (a5_changed_support σ q.perm i).1 hi
    exact List.mem_toFinset.2 (a5_selected_anchor q.2 hsel)
  · apply a5_bad_symmDiff_subset
    intro i hi
    exact a5_image_selected_neighborhood hG hindex p q
      (hconj ▸ (a5_changed_support σ (conjugate p.perm q.perm) i).1 hi)

end SFLean.Surgery
