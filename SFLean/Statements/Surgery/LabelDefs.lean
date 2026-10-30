module

public import SFLean.Statements.Surgery.AlgebraDefs

@[expose] public section

/-! Chapter 7, Lemma 7.12 (`lem:surgery-labels`), shared cells and relaxed tests, lines 461–475. -/
noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery
variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq Cell] [DecidableEq Grp]

/-- Lemma 7.12 (`lem:surgery-labels`): shared cells, where the two labelings choose the same row. -/
def sharedCells {G : CellGeom Cell} (D : RowData I J Cell Grp) {a b : Grp} {γ γ' : Route G}
    (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' b) : Finset Cell :=
  (ℓ.selected ∩ ℓ'.selected).image D.anch
/-- Lemma 7.12 (`lem:surgery-labels`): predecessor position on the second oriented route. -/
def predecessor {G : CellGeom Cell} (γ : Route G) (k : Fin γ.cells.length) : Fin γ.cells.length :=
  ⟨(k.val + γ.cells.length - 1) % γ.cells.length, Nat.mod_lt _ (by have := γ.three_le; omega)⟩
/-- Lemma 7.12 (`lem:surgery-labels`): first relaxed product, with shared-cell tests removed.
Counts are positive in every use of the relaxed bound. -/
def relaxedFirst {G : CellGeom Cell} (D : RowData I J Cell Grp) {a : Grp} {γ γ' : Route G}
    (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) (σ : I ≃ J) : ℝ :=
  ∏ k : Fin γ.cells.length,
    (if γ.cells[k] ∈ sharedCells D ℓ ℓ' ∨ D.A (ℓ k).1 (σ (ℓ k).1) = true then 1 else 0) /
      (count D a σ γ.cells[k] : ℝ)
/-- Lemma 7.12 (`lem:surgery-labels`): second relaxed product, including successors of shared cells.
Counts are positive in every use of the relaxed bound. -/
def relaxedSecond {G : CellGeom Cell} (D : RowData I J Cell Grp) {a : Grp} {γ γ' : Route G}
    (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) (σ : I ≃ J) : ℝ :=
  ∏ k : Fin γ'.cells.length,
    (if γ'.cells[k] ∈ sharedCells D ℓ ℓ' ∨
        γ'.cells[predecessor γ' k] ∈ sharedCells D ℓ ℓ' ∨ D.A (ℓ' k).1 (σ (ℓ' k).1) = true
      then 1 else 0) / (count D a σ γ'.cells[k] : ℝ)

end SFLean.Surgery
