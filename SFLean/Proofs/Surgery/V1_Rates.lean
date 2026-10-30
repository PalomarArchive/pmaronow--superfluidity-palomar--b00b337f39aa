module

public import SFLean.Proofs.Surgery.V1_Routing
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! The individual rate and the complete outgoing mass in the V1 witness. -/
noncomputable section
open Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.V1

theorem route_injective : Function.Injective
    (ActiveRoute.toRoute (G := geom) (D := rows)) := by
  intro γ δ h
  apply Subtype.ext
  apply Subtype.ext
  exact List.map_injective_iff.mpr Subtype.val_injective (congrArg Route.cells h)

def labels : Labeling rows square.toRoute 0 := fun k =>
  ⟨(square.toRoute.cells[k], 0), rfl, rfl⟩

def move : LabeledRoute geom rows 0 := ⟨square, labels⟩

theorem individual_rate (σ : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4)) (Γ : Bool) :
    move.R router σ Γ = 1/256 := by
  unfold LabeledRoute.R selRate
  rw [bad_eq]
  simp only [router, ↓reduceIte, move]
  change (↑(∏ k : Fin square.toRoute.cells.length,
    if true then (count rows 0 σ square.toRoute.cells[k] : ℝ≥0)⁻¹ else 0) : ℝ≥0∞) = _
  simp only [↓reduceIte, count_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num [square, ActiveRoute.toRoute]

theorem sum_labels (γ : ActiveRoute geom rows)
    (σ : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4)) :
    ∑ ℓ : Labeling rows γ.toRoute 0, rate ℓ σ = 1 := by
  have normalize {I J Cell Grp : Type} [Fintype I] [DecidableEq I]
      [DecidableEq Cell] [DecidableEq Grp] {G : CellGeom Cell}
      {D : RowData I J Cell Grp} (ρ : Route G) (a : Grp) (τ : I ≃ J)
      (hpos : ∀ k : Fin ρ.cells.length, 0 < count D a τ ρ.cells[k]) :
      ∑ ℓ : Labeling D ρ a, rate ℓ τ = 1 := by
    unfold rate Labeling
    rw [← Fintype.prod_sum (fun k (i : {i : I // D.anch i = ρ.cells[k] ∧ D.grp i = a}) =>
      if D.A i.1 (τ i.1) then (count D a τ ρ.cells[k] : ℝ≥0)⁻¹ else 0)]
    refine Finset.prod_eq_one fun k _ => ?_
    have hc : (count D a τ ρ.cells[k] : ℝ≥0) ≠ 0 := by exact_mod_cast (hpos k).ne'
    have hcard : #({x : {i : I // D.anch i = ρ.cells[k] ∧ D.grp i = a} |
        D.A x.1 (τ x.1) = true} : Finset _) = count D a τ ρ.cells[k] := by
      unfold count
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
      tauto
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
    exact mul_inv_cancel₀ hc
  apply normalize
  intro k
  rw [count_eq]
  decide

theorem outgoing_mass (σ : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4)) (Γ : Bool) :
    (∑ u : LabeledRoute geom rows 0, u.R router σ Γ) = 1 := by
  change (∑ u : (Σ γ : ActiveRoute geom rows, Labeling rows γ.toRoute 0),
    selRate router u.2 σ Γ) = 1
  rw [Fintype.sum_sigma]
  have hs (γ : ActiveRoute geom rows) :
      (∑ ℓ : Labeling rows γ.toRoute 0, selRate router ℓ σ Γ) =
        if γ = square then 1 else 0 := by
    by_cases hγ : γ = square
    · subst γ
      simp only [selRate, bad_eq, router, ↓reduceIte]
      exact_mod_cast sum_labels square σ
    · have hr : square.toRoute ≠ γ.toRoute := fun h => hγ (route_injective h).symm
      simp [selRate, bad_eq, router, hr, hγ]
  simp_rw [hs]
  simp

end SFLean.Surgery.V1
