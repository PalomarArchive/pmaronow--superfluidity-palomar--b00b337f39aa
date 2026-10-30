module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Data.List.Basic
public import Mathlib.GroupTheory.Perm.List

@[expose] public section

/-!
# Definition 7.5: active route indices and selected-row support

Source: Aronow–Lopatto, `06-surgery.tex`, lines 174–215.
Routes retain their start and orientation, as in the frozen finite index.
The predecessor node supplies the selected-row list's distinctness.
-/

noncomputable section

namespace SFLean.Surgery

variable {I J Cell Grp : Type*}
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}

/-- Route certificates do not affect equality once the cell lists agree. -/
theorem Route.eq_of_cells_eq {γ γ' : Route G} (h : γ.cells = γ'.cells) : γ = γ' := by
  cases γ
  cases γ'
  cases h
  rfl

/-- Forgetting active-cell membership certificates is injective. -/
theorem ActiveRoute.toRoute_injective :
    Function.Injective (ActiveRoute.toRoute (G := G) (D := D)) := by
  intro γ γ' h
  apply Subtype.ext
  apply Subtype.ext
  exact (List.map_injective_iff.mpr Subtype.val_injective) (congrArg Route.cells h)

/-- Every route contained in the active cells has an active-route index. -/
theorem ActiveRoute.exists_toRoute (γ : Route G)
    (hactive : ∀ v ∈ γ.cells, v ∈ D.Λact) :
    ∃ γ₀ : ActiveRoute G D, γ₀.toRoute = γ := by
  classical
  let l : List {v : Cell // v ∈ D.Λact} :=
    γ.cells.attach.map (fun v => ⟨v.1, hactive v.1 v.2⟩)
  have hl : l.map Subtype.val = γ.cells := by
    simp [l, List.map_map, Function.comp_def]
  have hnodup : l.Nodup := List.Nodup.of_map Subtype.val (hl.symm ▸ γ.nodup)
  have hroute : IsRouteCells G (l.map Subtype.val) := by
    rw [hl]
    exact ⟨γ.nodup, γ.three_le, γ.adj⟩
  refine ⟨⟨⟨l, hnodup⟩, hroute⟩, ?_⟩
  apply Route.eq_of_cells_eq
  exact hl

/-- A route cycle moves exactly the selected rows. -/
theorem Labeling.perm_support_eq_selected [Fintype I] [DecidableEq I]
    (hapi : LabelingApiStatement G D)
    {a : Grp} {γ : Route G} (ℓ : Labeling D γ a) :
    ℓ.perm.support = ℓ.selected := by
  have hnodup := (hapi γ a ℓ).1
  have hlength : 3 ≤ ℓ.rows.length := by
    simpa only [Labeling.rows, List.length_ofFn] using γ.three_le
  change ℓ.rows.formPerm.support = ℓ.rows.toFinset
  apply List.support_formPerm_of_nodup _ hnodup
  intro i hi
  have := congrArg List.length hi
  simp only [List.length_singleton] at this
  omega

/-- Definition 7.5: the complete frozen active-route indexing node. -/
theorem node_a1_index [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [DecidableEq Cell] [DecidableEq Grp] (G : CellGeom Cell) (D : RowData I J Cell Grp) :
    NodeA1IndexStatement G D := by
  intro hA1
  refine ⟨ActiveRoute.toRoute_injective, ?_, ?_⟩
  · exact fun γ hactive => ActiveRoute.exists_toRoute γ hactive
  · exact fun a γ ℓ => Labeling.perm_support_eq_selected hA1.1 ℓ

end SFLean.Surgery
