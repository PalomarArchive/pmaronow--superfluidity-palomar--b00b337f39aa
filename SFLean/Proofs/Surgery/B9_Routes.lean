module

public import SFLean.Proofs.Surgery.B9_Masses

@[expose] public section

/-! Route facts needed by the union comparison. -/
noncomputable section
open Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp : Type*} [Fintype I] [DecidableEq I]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}

/-- The selected row list is simple. -/
theorem b9_rows_nodup {a : Grp} (u : LabeledRoute G D a) : u.2.rows.Nodup := by
  unfold Labeling.rows
  rw [List.nodup_ofFn]
  intro k k' h
  have h' : (u.2 k).1 = (u.2 k').1 := h
  have he : u.1.toRoute.cells[k] = u.1.toRoute.cells[k'] := by
    rw [← (u.2 k).2.1, ← (u.2 k').2.1, h']
  exact Fin.ext ((List.Nodup.getElem_inj_iff u.1.toRoute.nodup).mp he)

/-- Selected rows are precisely the labeling values. -/
theorem b9_mem_selected_iff {a : Grp} (u : LabeledRoute G D a) (i : I) :
    i ∈ u.selected ↔ ∃ k, (u.2 k).1 = i := by
  simp [LabeledRoute.selected, Labeling.selected, Labeling.rows]

/-- Each selected anchor is a route cell. -/
theorem b9_selected_anchor {a : Grp} (u : LabeledRoute G D a) {i : I}
    (hi : i ∈ u.selected) : D.anch i ∈ u.1.toRoute.cells := by
  obtain ⟨k, rfl⟩ := (b9_mem_selected_iff u i).mp hi
  rw [(u.2 k).2.1]
  exact List.getElem_mem k.isLt

/-- Consecutive selected rows have face-neighbor anchors. -/
theorem b9_selected_successor {a : Grp} (u : LabeledRoute G D a) {i : I}
    (hi : i ∈ u.selected) : G.face (D.anch i) (D.anch (u.perm i)) := by
  obtain ⟨k, rfl⟩ := (b9_mem_selected_iff u i).mp hi
  have he := List.formPerm_apply_getElem u.2.rows (b9_rows_nodup u) k
    (by simp [Labeling.rows])
  have he' : u.perm (u.2 k).1 =
      (u.2 ⟨(k+1)%u.1.toRoute.cells.length, Nat.mod_lt _ (Fin.pos k)⟩).1 := by
    simpa [LabeledRoute.perm, Labeling.perm, Labeling.rows] using he
  rw [he', (u.2 k).2.1, (u.2 _).2.1]
  exact u.1.toRoute.adj k k.isLt

/-- The inverse selected row is also a face neighbor. -/
theorem b9_selected_predecessor (hG : GeomLaws G) {a : Grp}
    (u : LabeledRoute G D a) {i : I} (hi : i ∈ u.selected) :
    G.face (D.anch i) (D.anch (u.perm⁻¹ i)) := by
  have he := b9_selected_successor u (b9_inv_mem_selected u hi)
  apply hG.2.2.2.2.1
  simpa using he

/-- Accessibility implies that every composed assignment on the union is crossed. -/
theorem b9_composed_crossed (hG : GeomLaws G) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J)
    (hA : SourceAccessible D u v σ) {i : I} (hi : i ∈ u.selected ∪ v.selected) :
    crossed G D i (ract σ (u.perm⁻¹*v.perm⁻¹) i) := by
  by_cases hiv : i ∈ v.selected
  · by_cases hk : v.perm⁻¹ i ∈ u.selected
    · refine ⟨v.perm⁻¹ i, ract σ v.perm⁻¹ i,
        Or.inr (b9_selected_predecessor hG v hiv), hA.2 i hiv, ?_⟩
      exact hA.1 _ hk
    · have he : u.perm⁻¹ (v.perm⁻¹ i) = v.perm⁻¹ i := b9_inv_fixed_outside u hk
      refine ⟨i, ract σ v.perm⁻¹ i, Or.inl rfl, hA.2 i hiv, ?_⟩
      change D.A i (σ (u.perm⁻¹ (v.perm⁻¹ i))) = true
      rw [he]
      exact hA.2 i hiv
  · have hiu := (mem_union.mp hi).resolve_right hiv
    have he := b9_inv_fixed_outside v hiv
    refine ⟨i, ract σ u.perm⁻¹ i, Or.inl rfl, hA.1 i hiu, ?_⟩
    simpa [ract, Equiv.Perm.mul_apply, he] using hA.1 i hiu

/-- The composed matching fixes every assignment outside the union. -/
theorem b9_composed_outside {a b : Grp} (u : LabeledRoute G D a)
    (v : LabeledRoute G D b) (σ : I ≃ J) {i : I}
    (hi : i ∉ u.selected ∪ v.selected) :
    ract σ (u.perm⁻¹*v.perm⁻¹) i = σ i := by
  have hs : i ∉ u.selected := fun h => hi (mem_union_left _ h)
  have ht : i ∉ v.selected := fun h => hi (mem_union_right _ h)
  simp [ract, Equiv.Perm.mul_apply, b9_inv_fixed_outside v ht, b9_inv_fixed_outside u hs]

/-- Far rows have no anchors within the encounter radius of the other route. -/
theorem b9_far_distance {a b : Grp} (u : LabeledRoute G D a)
    (v : LabeledRoute G D b) (R : ℕ) {i k : I}
    (hi : i ∈ farRows D R u v) (hk : k ∈ v.selected) :
    R < G.dist (D.anch i) (D.anch k) := by
  have hn := (mem_sdiff.mp hi).2
  have hs := (mem_sdiff.mp hi).1
  by_contra h
  apply hn
  exact mem_filter.mpr ⟨hs, D.anch k, b9_selected_anchor v hk, by omega⟩

/-- A shared row is near on both routes. -/
theorem b9_shared_near (hG : GeomLaws G) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (R : ℕ) :
    u.selected ∩ v.selected ⊆ nearRows D R u v := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_inter.mp hi).1, D.anch i,
    b9_selected_anchor v (mem_inter.mp hi).2, by rw [hG.1]; exact Nat.zero_le _⟩

/-- Far rows are disjoint from the other selected set. -/
theorem b9_far_disjoint (hG : GeomLaws G) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (R : ℕ) :
    Disjoint (farRows D R u v) v.selected := by
  apply Finset.disjoint_left.mpr
  intro i hi hk
  exact (mem_sdiff.mp hi).2 (b9_shared_near hG u v R (mem_inter.mpr ⟨(mem_sdiff.mp hi).1,hk⟩))

/-- On the second far block the composed assignment equals its second source. -/
theorem b9_composed_far (hG : GeomLaws G) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (R : ℕ) (hR : 1 ≤ R)
    (σ : I ≃ J) {i : I} (hi : i ∈ farRows D R v u) :
    ract σ (u.perm⁻¹*v.perm⁻¹) i = ract σ v.perm⁻¹ i := by
  have hk : v.perm⁻¹ i ∉ u.selected := by
    intro hk
    have hdist := b9_far_distance v u R hi hk
    have hf := b9_selected_predecessor hG v (mem_sdiff.mp hi).1
    rw [hG.2.2.2.1 _ _ hf] at hdist
    omega
  change σ (u.perm⁻¹ (v.perm⁻¹ i)) = σ (v.perm⁻¹ i)
  rw [b9_inv_fixed_outside u hk]

end SFLean.Surgery
