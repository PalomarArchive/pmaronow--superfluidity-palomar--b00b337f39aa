module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-! Definition 7.5 and Lemma 7.8: route API and reindexing, ported from Probes 1–2. -/
noncomputable section
open Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}

theorem Labeling.rows_nodup {γ : Route G} {a : Grp} (ℓ : Labeling D γ a) : ℓ.rows.Nodup := by
  unfold Labeling.rows
  rw [List.nodup_ofFn]
  intro k k' h
  have hk := (ℓ k).2.1
  have hk' := (ℓ k').2.1
  have h' : (ℓ k).1 = (ℓ k').1 := h
  have : γ.cells[k] = γ.cells[k'] := by rw [← hk, ← hk', h']
  exact Fin.ext ((List.Nodup.getElem_inj_iff γ.nodup).1 this)

theorem Labeling.perm_apply_label {γ : Route G} {a : Grp} (ℓ : Labeling D γ a)
    (k : Fin γ.cells.length) :
    ℓ.perm (ℓ k).1 = (ℓ ⟨(k + 1) % γ.cells.length, Nat.mod_lt _ (Fin.pos k)⟩).1 := by
  have h := List.formPerm_apply_getElem ℓ.rows ℓ.rows_nodup k (by simp [Labeling.rows])
  simpa [Labeling.perm, Labeling.rows] using h

theorem Labeling.perm_apply_of_notMem {γ : Route G} {a : Grp} (ℓ : Labeling D γ a) {i : I}
    (hi : i ∉ ℓ.rows) : ℓ.perm i = i :=
  List.formPerm_apply_of_notMem hi

theorem reindex_four {I J M : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommMonoid M] (π π' : Equiv.Perm I) (f : (I ≃ J) → (I ≃ J) → (I ≃ J) → M) :
    ∑ σ : I ≃ J, f (ract σ (π⁻¹ * π'⁻¹)) (ract σ π⁻¹) (ract σ π'⁻¹)
      = ∑ τ : I ≃ J, f τ (ract τ π') (ract τ (π' * π * π'⁻¹)) := by
  refine Fintype.sum_equiv (ractEquiv (π⁻¹ * π'⁻¹)) _ _ ?_
  intro σ
  congr 1 <;> ext i <;> simp [ractEquiv, ract, Equiv.Perm.mul_apply]


/-- The two complete algebraic portions of Probes 1–2. -/
theorem node_a1 (G : CellGeom Cell) (D : RowData I J Cell Grp) : NodeA1Statement G D := by
  constructor
  · intro γ a ℓ
    exact ⟨ℓ.rows_nodup, ℓ.perm_apply_label, fun i hi => ℓ.perm_apply_of_notMem hi⟩
  · intro π π' f
    exact reindex_four π π' f

end SFLean.Surgery
