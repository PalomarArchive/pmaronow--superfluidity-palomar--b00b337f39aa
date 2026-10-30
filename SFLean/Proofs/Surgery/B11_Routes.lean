module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-! Elementary route facts used in the exact comparison. -/
noncomputable section
open Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B11
variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}

theorem rows_nodup {γ : Route G} {a : Grp} (ℓ : Labeling D γ a) : ℓ.rows.Nodup := by
  unfold Labeling.rows
  rw [List.nodup_ofFn]
  intro k k' h
  have hk := (ℓ k).2.1
  have hk' := (ℓ k').2.1
  have h' : (ℓ k).1 = (ℓ k').1 := h
  have : γ.cells[k] = γ.cells[k'] := by rw [← hk, ← hk', h']
  exact Fin.ext ((List.Nodup.getElem_inj_iff γ.nodup).1 this)

theorem perm_label {γ : Route G} {a : Grp} (ℓ : Labeling D γ a)
    (k : Fin γ.cells.length) :
    ℓ.perm (ℓ k).1 = (ℓ ⟨(k + 1) % γ.cells.length, Nat.mod_lt _ (Fin.pos k)⟩).1 := by
  have h := List.formPerm_apply_getElem ℓ.rows (rows_nodup ℓ) k (by simp [Labeling.rows])
  simpa [Labeling.perm, Labeling.rows] using h

theorem perm_off {a : Grp} (u : LabeledRoute G D a) (i : I) (hi : i ∉ u.selected) :
    u.perm i = i := by
  exact List.formPerm_apply_of_notMem (by simpa [LabeledRoute.selected, Labeling.selected] using hi)

theorem inv_off {a : Grp} (u : LabeledRoute G D a) (i : I) (hi : i ∉ u.selected) :
    u.perm⁻¹ i = i := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact (perm_off u i hi).symm

theorem route_step {a : Grp} (u : LabeledRoute G D a) (i : I) (hi : i ∈ u.selected) :
    u.perm i ∈ u.selected ∧ G.face (D.anch i) (D.anch (u.perm i)) := by
  obtain ⟨k, rfl⟩ : ∃ k, (u.2 k).1 = i := by
    simpa [LabeledRoute.selected, Labeling.selected, Labeling.rows] using hi
  rw [show u.perm (u.2 k).1 =
    (u.2 ⟨(k+1) % u.1.toRoute.cells.length, Nat.mod_lt _ (Fin.pos k)⟩).1 from perm_label u.2 k]
  constructor
  · simp [LabeledRoute.selected, Labeling.selected, Labeling.rows]
  · rw [(u.2 k).2.1, (u.2 ⟨(k+1) % u.1.toRoute.cells.length,
      Nat.mod_lt _ (Fin.pos k)⟩).2.1]
    exact u.1.toRoute.adj k k.isLt

theorem source_crossed {a : Grp} (u : LabeledRoute G D a) (σ : I ≃ J)
    (ha : ∀ i ∈ u.selected, D.A i (ract σ u.perm⁻¹ i) = true) :
    ∀ i ∈ u.selected, crossed G D i (σ i) := by
  intro i hi
  have hs := route_step u i hi
  refine ⟨u.perm i, ract σ u.perm⁻¹ i, Or.inr hs.2, ha i hi, ?_⟩
  simpa [ract] using ha (u.perm i) hs.1

theorem access_of_rate_ne_zero {a : Grp} (u : LabeledRoute G D a)
    (RM : RouteMap G Skel) (τ : I ≃ J) (Γ : Skel) (hn : u.R RM τ Γ ≠ 0) :
    ∀ i ∈ u.selected, D.A i (τ i) = true := by
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, (u.2 k).1 = i := by
    simpa [LabeledRoute.selected, Labeling.selected, Labeling.rows] using hi
  by_contra hA
  have hz : rate u.2 τ = 0 := by
    unfold rate
    exact prod_eq_zero (mem_univ k) (by simp [hA])
  simp [LabeledRoute.R, selRate, hz] at hn

theorem reindex_four (π π' : Equiv.Perm I)
    (f : (I ≃ J) → (I ≃ J) → (I ≃ J) → ℝ≥0∞) :
    ∑ σ : I ≃ J, f (ract σ (π⁻¹ * π'⁻¹)) (ract σ π⁻¹) (ract σ π'⁻¹) =
      ∑ τ : I ≃ J, f τ (ract τ π') (ract τ (conjugate π π')) := by
  refine Fintype.sum_equiv (ractEquiv (π⁻¹ * π'⁻¹)) _ _ ?_
  intro σ
  congr 1 <;> ext i <;> simp [ractEquiv, ract, conjugate, Equiv.Perm.mul_apply]

end SFLean.Surgery.B11
