module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

/-!
# Definition 7.5: outgoing selected mass

Source: `06-surgery.tex`, lines 206–209, following `def:surgery-move`.
The finite route index and ordinary rate normalization are explicit dependencies.
The routing law supplies active-cell containment and avoidance of the bad set.
-/

noncomputable section
open Finset
open scoped NNReal ENNReal Classical

namespace SFLean.Surgery

variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {RM : RouteMap G Skel}

omit [DecidableEq I] in
/-- Every cell on the selected route has a positive accessible-row count. -/
theorem selected_route_count_pos (hrow : RowLaws D) (h5a : H5a D RM)
    (a : Grp) (τ : I ≃ J) (Γ : Skel) (γ : Route G)
    (hsel : RM.route (bad D a τ) Γ = some γ) :
    ∀ k : Fin γ.cells.length, 0 < count D a τ γ.cells[k] := by
  intro k
  have hv := h5a (bad D a τ) (Finset.filter_subset _ _) Γ γ hsel
    γ.cells[k] (List.getElem_mem k.isLt)
  have hcount : D.mstar ≤ count D a τ γ.cells[k] := by
    apply Nat.le_of_not_lt
    intro hlt
    exact hv.2 (Finset.mem_filter.mpr ⟨hv.1, hlt⟩)
  exact lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 4) hrow.1) hcount

omit [DecidableEq I] in
/-- Summing selected rates over one route's labelings gives its selection indicator. -/
theorem sum_sel_rate_eq_indicator (hrate : RateNormalizationStatement G D)
    (hrow : RowLaws D) (h5a : H5a D RM)
    (a : Grp) (τ : I ≃ J) (Γ : Skel) (γ : Route G) :
    (∑ ℓ : Labeling D γ a, selRate RM ℓ τ Γ) =
      if RM.route (bad D a τ) Γ = some γ then 1 else 0 := by
  by_cases hsel : RM.route (bad D a τ) Γ = some γ
  · simp only [selRate, hsel, ite_true]
    rw [← ENNReal.ofNNReal_finsetSum,
      hrate γ a τ (selected_route_count_pos hrow h5a a τ Γ γ hsel)]
    rfl
  · simp [selRate, hsel]

/-- The selected outgoing mass equals the acceptance indicator. -/
theorem outgoing_mass (hindex : ActiveRouteIndexStatement G D)
    (hrate : RateNormalizationStatement G D) : OutgoingMassStatement G D RM := by
  intro hrow h5a a τ Γ
  change (∑ p : (Σ γ : ActiveRoute G D, Labeling D γ.toRoute a),
    selRate RM p.2 τ Γ) = _
  rw [Fintype.sum_sigma]
  simp_rw [sum_sel_rate_eq_indicator hrate hrow h5a]
  cases hsel : RM.route (bad D a τ) Γ with
  | none => simp
  | some γ =>
    have hactive : ∀ v ∈ γ.cells, v ∈ D.Λact := by
      intro v hv
      exact (h5a (bad D a τ) (Finset.filter_subset _ _) Γ γ hsel v hv).1
    obtain ⟨γ₀, hγ₀⟩ := hindex.2.1 γ hactive
    simp only [Option.some.injEq, ← hγ₀, hindex.1.eq_iff]
    simp

/-- The complete outgoing-mass node with exactly its frozen arguments. -/
theorem node_a2 (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) :
    NodeA2Statement G D RM :=
  fun hindex hrate => outgoing_mass hindex hrate

end SFLean.Surgery
