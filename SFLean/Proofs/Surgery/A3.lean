module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-!
# Lemma 7.4: crossed pairings in the four matchings

Source: Aronow–Lopatto, `06-surgery.tex`, Lemma 7.4 (`lem:surgery-sectors`).
The two route dependencies are explicit, exactly as in the frozen A3 contract.
-/

noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery

variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}

omit [Fintype I] in
/-- Selected rows are exactly the values of the route labeling. -/
theorem a3_mem_selected_iff {γ : Route G} {a : Grp} (ℓ : Labeling D γ a) (i : I) :
    i ∈ ℓ.selected ↔ ∃ k, (ℓ k).1 = i := by
  simp [Labeling.selected, Labeling.rows, List.mem_ofFn]

/-- The route permutation preserves its selected rows. -/
theorem a3_perm_mem_selected (hIndex : ActiveRouteIndexStatement G D)
    {a : Grp} (p : LabeledRoute G D a) {i : I} (hi : i ∈ p.selected) :
    p.perm i ∈ p.selected := by
  have hs : p.perm.support = p.selected := hIndex.2.2 a p.1.toRoute p.2
  rw [← hs] at hi ⊢
  exact Equiv.Perm.apply_mem_support.mpr hi

/-- The inverse route permutation preserves its selected rows. -/
theorem a3_inv_mem_selected (hIndex : ActiveRouteIndexStatement G D)
    {a : Grp} (p : LabeledRoute G D a) {i : I} (hi : i ∈ p.selected) :
    p.perm⁻¹ i ∈ p.selected := by
  have hs : p.perm⁻¹.support = p.selected := by
    rw [Equiv.Perm.support_inv]
    exact hIndex.2.2 a p.1.toRoute p.2
  rw [← hs] at hi ⊢
  exact Equiv.Perm.apply_mem_support.mpr hi

/-- Rows outside a route are fixed by its inverse permutation. -/
theorem a3_inv_apply_of_not_mem (hIndex : ActiveRouteIndexStatement G D)
    {a : Grp} (p : LabeledRoute G D a) {i : I} (hi : i ∉ p.selected) :
    p.perm⁻¹ i = i := by
  have hs : p.perm.support = p.selected := hIndex.2.2 a p.1.toRoute p.2
  apply Equiv.Perm.notMem_support.mp
  simpa only [Equiv.Perm.support_inv, hs] using hi

omit [Fintype I] in
/-- A selected row and its successor have face-neighboring anchors. -/
theorem a3_face_apply (hApi : LabelingApiStatement G D)
    {γ : Route G} {a : Grp} (ℓ : Labeling D γ a) {i : I} (hi : i ∈ ℓ.selected) :
    G.face (D.anch i) (D.anch (ℓ.perm i)) := by
  obtain ⟨k, rfl⟩ := (a3_mem_selected_iff ℓ i).mp hi
  rw [(hApi γ a ℓ).2.1 k, (ℓ k).2.1,
    (ℓ ⟨(k + 1) % γ.cells.length, Nat.mod_lt _ (Fin.pos k)⟩).2.1]
  exact γ.adj k.val k.isLt

/-- Face symmetry gives the corresponding predecessor edge. -/
theorem a3_face_inv_apply (hApi : LabelingApiStatement G D)
    (hIndex : ActiveRouteIndexStatement G D) (hG : GeomLaws G)
    {a : Grp} (p : LabeledRoute G D a) {i : I} (hi : i ∈ p.selected) :
    G.face (D.anch i) (D.anch (p.perm⁻¹ i)) := by
  have hf := a3_face_apply hApi p.2 (a3_inv_mem_selected hIndex p hi)
  have hf' : G.face (D.anch (p.perm⁻¹ i)) (D.anch i) := by
    simpa [LabeledRoute.perm] using hf
  exact hG.2.2.2.2.1 _ _ hf'

omit [Fintype I] [DecidableEq I] in
/-- Every accessible pairing is crossed, using its own row twice. -/
theorem a3_crossed_of_accessible {i : I} {j : J} (h : D.A i j = true) :
    crossed G D i j :=
  ⟨i, j, Or.inl rfl, h, h⟩

/-- The two sectors of Lemma 7.4(1). -/
theorem a3_forward_sectors (hApi : LabelingApiStatement G D)
    (hIndex : ActiveRouteIndexStatement G D) {a : Grp}
    (p : LabeledRoute G D a) (σ : I ≃ J)
    (hA : ∀ i ∈ p.selected, D.A i (σ i) = true) :
    ∀ i ∈ p.selected, crossed G D i (σ i) ∧ crossed G D i (ract σ p.perm i) := by
  intro i hi
  refine ⟨a3_crossed_of_accessible (hA i hi), ?_⟩
  exact ⟨p.perm i, σ i, Or.inr (a3_face_apply hApi p.2 hi),
    hA i hi, hA _ (a3_perm_mem_selected hIndex p hi)⟩

/-- Lemma 7.4 in the exact frozen A3 contract. -/
theorem node_a3 [Fintype J] [DecidableEq J]
    (G : CellGeom Cell) (D : RowData I J Cell Grp) : NodeA3Statement G D := by
  intro hA1 hIndex hG
  have hApi := hA1.1
  refine ⟨fun _ p σ hA => a3_forward_sectors hApi hIndex p σ hA, ?_⟩
  intro a b p q σ hp hq
  have hbaseP : ∀ i ∈ p.selected, crossed G D i (σ i) := by
    intro i hi
    have h := (a3_forward_sectors hApi hIndex p (ract σ p.perm⁻¹) hp i hi).2
    simpa [ract] using h
  have hbaseQ : ∀ i ∈ q.selected, crossed G D i (σ i) := by
    intro i hi
    have h := (a3_forward_sectors hApi hIndex q (ract σ q.perm⁻¹) hq i hi).2
    simpa [ract] using h
  have hbase : ∀ i ∈ p.selected ∪ q.selected, crossed G D i (σ i) := by
    intro i hi
    exact (mem_union.mp hi).elim (hbaseP i) (hbaseQ i)
  have hfirst : ∀ i ∈ p.selected ∪ q.selected,
      crossed G D i (ract σ p.perm⁻¹ i) := by
    intro i hi
    by_cases hip : i ∈ p.selected
    · exact a3_crossed_of_accessible (hp i hip)
    · simpa only [ract, Equiv.trans_apply, a3_inv_apply_of_not_mem hIndex p hip]
        using hbase i hi
  have hsecond : ∀ i ∈ p.selected ∪ q.selected,
      crossed G D i (ract σ q.perm⁻¹ i) := by
    intro i hi
    by_cases hiq : i ∈ q.selected
    · exact a3_crossed_of_accessible (hq i hiq)
    · simpa only [ract, Equiv.trans_apply, a3_inv_apply_of_not_mem hIndex q hiq]
        using hbase i hi
  intro i hi
  refine ⟨hbase i hi, hfirst i hi, hsecond i hi, ?_⟩
  change crossed G D i (σ (p.perm⁻¹ (q.perm⁻¹ i)))
  by_cases hiq : i ∈ q.selected
  · by_cases hkp : q.perm⁻¹ i ∈ p.selected
    · exact ⟨q.perm⁻¹ i, ract σ q.perm⁻¹ i,
        Or.inr (a3_face_inv_apply hApi hIndex hG q hiq), hq i hiq, hp _ hkp⟩
    · rw [a3_inv_apply_of_not_mem hIndex p hkp]
      exact hsecond i hi
  · rw [a3_inv_apply_of_not_mem hIndex q hiq]
    exact hfirst i hi

end SFLean.Surgery
