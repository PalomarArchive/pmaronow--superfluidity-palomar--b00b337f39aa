module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Definition 7.5: independent label normalization, ported from Probe 2. -/
noncomputable section
open Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}

theorem sum_rate_eq_one (γ : Route G) (a : Grp) (τ : I ≃ J)
    (hpos : ∀ k : Fin γ.cells.length, 0 < count D a τ γ.cells[k]) :
    ∑ ℓ : Labeling D γ a, rate ℓ τ = 1 := by
  unfold rate Labeling
  rw [← Fintype.prod_sum (fun k (i : {i : I // D.anch i = γ.cells[k] ∧ D.grp i = a}) =>
    if D.A i.1 (τ i.1) then (count D a τ γ.cells[k] : ℝ≥0)⁻¹ else 0)]
  refine Finset.prod_eq_one fun k _ => ?_
  have hc : (count D a τ γ.cells[k] : ℝ≥0) ≠ 0 := by exact_mod_cast (hpos k).ne'
  have hcard : #({x : {i : I // D.anch i = γ.cells[k] ∧ D.grp i = a} | D.A x.1 (τ x.1) = true}
      : Finset _) = count D a τ γ.cells[k] := by
    unfold count
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
    tauto
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
  exact mul_inv_cancel₀ hc


/-- The complete label-normalization node. -/
theorem node_a2_rate (G : CellGeom Cell) (D : RowData I J Cell Grp) : NodeA2RateStatement G D :=
  fun γ a τ hpos => sum_rate_eq_one γ a τ hpos

end SFLean.Surgery
