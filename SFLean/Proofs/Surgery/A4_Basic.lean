module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section

/-!
# Selected rows and unchanged matching coordinates for node A4
Source: Chapter 7, (N1)–(N4), Lemmas 7.9 and 7.13(1).
-/
noncomputable section
open Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}
variable {a b : Grp} {γ δ : Route G}

lemma a4_mem_selected (ℓ : Labeling D γ a) {i : I} :
    i ∈ ℓ.selected ↔ ∃ k, (ℓ k).val = i := by
  simp [Labeling.selected, Labeling.rows]

lemma a4_selected_anchor (ℓ : Labeling D γ a) {i : I} (hi : i ∈ ℓ.selected) :
    D.anch i ∈ γ.cells := by
  obtain ⟨k, rfl⟩ := (a4_mem_selected ℓ).mp hi
  rw [(ℓ k).property.1]
  exact List.getElem_mem k.isLt

lemma a4_selected_group (ℓ : Labeling D γ a) {i : I} (hi : i ∈ ℓ.selected) :
    D.grp i = a := by
  obtain ⟨k, rfl⟩ := (a4_mem_selected ℓ).mp hi
  exact (ℓ k).property.2

lemma a4_anchor_injective (ℓ : Labeling D γ a) :
    Set.InjOn D.anch (ℓ.selected : Set I) := by
  intro i hi j hj hij
  obtain ⟨k, rfl⟩ := (a4_mem_selected ℓ).mp hi
  obtain ⟨l, rfl⟩ := (a4_mem_selected ℓ).mp hj
  have hkl : k = l := Fin.ext <| (List.Nodup.getElem_inj_iff γ.nodup).mp
    ((ℓ k).property.1.symm.trans (hij.trans (ℓ l).property.1))
  rw [hkl]

lemma a4_perm_fixed (ℓ : Labeling D γ a) {i : I} (hi : i ∉ ℓ.selected) :
    ℓ.perm i = i := by
  apply List.formPerm_apply_of_notMem
  simpa [Labeling.selected] using hi

lemma a4_perm_inv_fixed (ℓ : Labeling D γ a) {i : I} (hi : i ∉ ℓ.selected) :
    ℓ.perm⁻¹ i = i := by
  apply ℓ.perm.injective
  simpa using (a4_perm_fixed ℓ hi).symm

lemma a4_perm_step (ℓ : Labeling D γ a) (k : Fin γ.cells.length) :
    ℓ.perm (ℓ k).val = (ℓ ⟨(k.val + 1) % γ.cells.length, Nat.mod_lt _ (Fin.pos k)⟩).val := by
  have hd : ℓ.rows.Nodup := by
    apply List.nodup_ofFn_ofInjective
    intro x y h
    apply Fin.ext
    apply (List.Nodup.getElem_inj_iff γ.nodup).mp
    exact (ℓ x).property.1.symm.trans ((congrArg D.anch h).trans (ℓ y).property.1)
  simpa [Labeling.perm, Labeling.rows] using
    List.formPerm_apply_getElem ℓ.rows hd k.val (by simpa [Labeling.rows] using k.isLt)

lemma a4_inv_anchor_face (ℓ : Labeling D γ a) {i : I} (hi : i ∈ ℓ.selected) :
    G.face (D.anch (ℓ.perm⁻¹ i)) (D.anch i) := by
  have hinv : ℓ.perm⁻¹ i ∈ ℓ.selected := by
    by_contra h
    have hf := a4_perm_fixed ℓ h
    have he : i = ℓ.perm⁻¹ i := (ℓ.perm.apply_symm_apply i).symm.trans hf
    exact h (he ▸ hi)
  obtain ⟨k, hk⟩ := (a4_mem_selected ℓ).mp hinv
  have hs : (ℓ ⟨(k.val + 1) % γ.cells.length, Nat.mod_lt _ (Fin.pos k)⟩).val = i := by
    rw [← a4_perm_step ℓ k, hk]
    exact ℓ.perm.apply_symm_apply i
  rw [← hk, (ℓ k).property.1, ← hs,
    (ℓ ⟨(k.val + 1) % γ.cells.length, Nat.mod_lt _ (Fin.pos k)⟩).property.1]
  exact γ.adj k.val k.isLt

lemma a4_count_congr (σ τ : I ≃ J) (v : Cell)
    (h : ∀ i, D.anch i = v → D.grp i = a → τ i = σ i) :
    count D a τ v = count D a σ v := by
  unfold count
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨hv, hg, hA⟩ <;> refine ⟨hv, hg, ?_⟩
  · simpa [h i hv hg] using hA
  · simpa [h i hv hg] using hA

lemma a4_rate_congr (ℓ : Labeling D γ a) (σ τ : I ≃ J)
    (h : ∀ i, D.anch i ∈ γ.cells → τ i = σ i) : rate ℓ τ = rate ℓ σ := by
  apply Finset.prod_congr rfl
  intro k _
  have hc : count D a τ γ.cells[k] = count D a σ γ.cells[k] :=
    a4_count_congr σ τ _ (fun i hi _ => h i (hi ▸ List.getElem_mem k.isLt))
  have hr := h (ℓ k).val (a4_selected_anchor ℓ ((a4_mem_selected ℓ).mpr ⟨k, rfl⟩))
  simp only [hc, hr]

lemma a4_disjoint_commute (hidx : ActiveRouteIndexStatement G D)
    (ℓ : Labeling D γ a) (m : Labeling D δ b) (h : Disjoint ℓ.selected m.selected) :
    ℓ.perm * m.perm = m.perm * ℓ.perm := by
  apply Equiv.Perm.Disjoint.commute
  apply Equiv.Perm.disjoint_iff_disjoint_support.mpr
  simpa [hidx.2.2 a γ ℓ, hidx.2.2 b δ m] using h

end SFLean.Surgery
