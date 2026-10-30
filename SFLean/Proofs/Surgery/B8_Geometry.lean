module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-! Lemma 7.8, Step 1: selected-row geometry and the local opponent budget. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}

lemma b8_selected_iff {a : Grp} (u : LabeledRoute G D a) (i : I) :
    i ∈ u.selected ↔ ∃ k, (u.2 k).1 = i := by
  simp [LabeledRoute.selected, Labeling.selected, Labeling.rows, List.mem_ofFn]

lemma b8_anchor_injective {a : Grp} (u : LabeledRoute G D a) :
    Set.InjOn D.anch u.selected := by
  intro i hi k hk heq
  obtain ⟨s, rfl⟩ := (b8_selected_iff u i).1 hi
  obtain ⟨t, rfl⟩ := (b8_selected_iff u k).1 hk
  have hst : s = t := Fin.ext ((List.Nodup.getElem_inj_iff u.1.toRoute.nodup).1
    ((u.2 s).2.1.symm.trans (heq.trans (u.2 t).2.1)))
  subst t
  rfl

lemma b8_fixed_outside {a : Grp} (u : LabeledRoute G D a) {i : I}
    (hi : i ∉ u.selected) : u.perm i = i := by
  exact List.formPerm_apply_of_notMem (by simpa [LabeledRoute.selected, Labeling.selected] using hi)

lemma b8_inv_fixed_outside {a : Grp} (u : LabeledRoute G D a) {i : I}
    (hi : i ∉ u.selected) : u.perm⁻¹ i = i := by
  apply u.perm.injective
  simpa using (b8_fixed_outside u hi).symm

lemma b8_four_matching_eq_outside {a b : Grp} (u : LabeledRoute G D a)
    (v : LabeledRoute G D b) (σ τ : I ≃ J)
    (hτ : τ ∈ ({σ, ract σ u.perm⁻¹, ract σ v.perm⁻¹,
      ract σ (u.perm⁻¹ * v.perm⁻¹)} : Finset (I ≃ J))) {i : I}
    (hi : i ∉ u.selected ∪ v.selected) : τ i = σ i := by
  have hu : u.perm⁻¹ i = i := b8_inv_fixed_outside u (fun h => hi (mem_union_left _ h))
  have hv : v.perm⁻¹ i = i := b8_inv_fixed_outside v (fun h => hi (mem_union_right _ h))
  simp only [mem_insert, mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl <;> simp [ract, Equiv.Perm.mul_apply, hu, hv]

lemma b8_four_crossed (hsec : SectorsCombinatorialStatement G D) (hG : GeomLaws G)
    {a b : Grp} (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ τ : I ≃ J)
    (hsrc : SourceAccessible D u v σ)
    (hτ : τ ∈ ({σ, ract σ u.perm⁻¹, ract σ v.perm⁻¹,
      ract σ (u.perm⁻¹ * v.perm⁻¹)} : Finset (I ≃ J)))
    {i : I} (hi : i ∈ u.selected ∪ v.selected) : crossed G D i (τ i) := by
  have hc := (hsec hG).2 a b u v σ hsrc.1 hsrc.2 i hi
  simp only [mem_insert, mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2

lemma b8_neighbor_count (hG : GeomLaws G) {R C : ℕ} (hball : BallBound G R C)
    {a b : Grp} (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    {i : I} (hi : i ∈ u.selected ∪ v.selected) :
    #{k ∈ u.selected ∪ v.selected | k ≠ i ∧ G.dist (D.anch i) (D.anch k) ≤ R} ≤ 2*C-1 := by
  let B := (u.selected ∪ v.selected).filter fun k => G.dist (D.anch i) (D.anch k) ≤ R
  have hroute (s : Finset I) (hinj : Set.InjOn D.anch s) :
      (s.filter fun k => G.dist (D.anch i) (D.anch k) ≤ R).card ≤ C := by
    let t := s.filter fun k => G.dist (D.anch i) (D.anch k) ≤ R
    calc t.card = (t.image D.anch).card := (card_image_of_injOn
      (hinj.mono (filter_subset _ _))).symm
    _ ≤ C := hball (D.anch i) _ (by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 hk).2)
  have hB : B.card ≤ 2*C := by
    dsimp [B]
    rw [filter_union]
    exact (card_union_le _ _).trans (by
      have hu := hroute u.selected (b8_anchor_injective u)
      have hv := hroute v.selected (b8_anchor_injective v)
      omega)
  have hiB : i ∈ B := mem_filter.2 ⟨hi, by rw [hG.1]; exact Nat.zero_le _⟩
  have heq : (u.selected ∪ v.selected).filter
      (fun k => k ≠ i ∧ G.dist (D.anch i) (D.anch k) ≤ R) = B.erase i := by
    ext k
    simp [B, and_assoc, and_left_comm, and_comm]
  rw [heq, card_erase_of_mem hiB]
  omega

end SFLean.Surgery
