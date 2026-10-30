module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

/-! A bound on the sum of selected rates, derived directly from the finite labels. -/
noncomputable section
open Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B14
variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}

lemma sum_rate (γ : Route G) (a : Grp) (τ : I ≃ J)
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

lemma sum_selected (RM : RouteMap G Skel) (hrow : RowLaws D) (h5a : H5a D RM)
    (a : Grp) (τ : I ≃ J) (Γ : Skel) (γ : Route G) :
    (∑ ℓ : Labeling D γ a, selRate RM ℓ τ Γ) =
      if RM.route (bad D a τ) Γ = some γ then 1 else 0 := by
  by_cases hsel : RM.route (bad D a τ) Γ = some γ
  · simp only [selRate, hsel, ite_true]
    rw [← ENNReal.ofNNReal_finsetSum, sum_rate γ a τ]
    · rfl
    · intro k
      have hv := h5a (bad D a τ) (filter_subset _ _) Γ γ hsel
        γ.cells[k] (List.getElem_mem k.isLt)
      have hc : D.mstar ≤ count D a τ γ.cells[k] := by
        apply Nat.le_of_not_lt
        intro hlt
        exact hv.2 (mem_filter.mpr ⟨hv.1, hlt⟩)
      exact lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 4) hrow.1) hc
  · simp [selRate, hsel]

lemma sum_rates_le_one (RM : RouteMap G Skel) (hrow : RowLaws D) (h5a : H5a D RM)
    (a : Grp) (τ : I ≃ J) (Γ : Skel) :
    (∑ u : LabeledRoute G D a, u.R RM τ Γ) ≤ 1 := by
  change (∑ u : (Σ γ : ActiveRoute G D, Labeling D γ.toRoute a), selRate RM u.2 τ Γ) ≤ 1
  rw [Fintype.sum_sigma]
  simp_rw [sum_selected RM hrow h5a]
  have hinj : Function.Injective (ActiveRoute.toRoute (G := G) (D := D)) := by
    intro γ γ' h
    apply Subtype.ext
    apply Subtype.ext
    exact (List.map_injective_iff.mpr Subtype.val_injective) (congrArg Route.cells h)
  by_cases hex : ∃ γ : ActiveRoute G D, RM.route (bad D a τ) Γ = some γ.toRoute
  · obtain ⟨γ, hγ⟩ := hex
    rw [sum_eq_single γ]
    · simp [hγ]
    · intro γ' _ hne
      have hn : RM.route (bad D a τ) Γ ≠ some γ'.toRoute := by
        intro h
        exact hne (hinj (Option.some.inj (h.symm.trans hγ)))
      simp [hn]
    · simp
  · have hn : ∀ γ : ActiveRoute G D, RM.route (bad D a τ) Γ ≠ some γ.toRoute := by
      simpa only [not_exists] using hex
    simp [hn]

end SFLean.Surgery.B14
