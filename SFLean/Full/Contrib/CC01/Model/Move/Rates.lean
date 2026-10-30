module

public import SFLean.Full.Contrib.CC01.Model.Move.Refresh

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Surgery

variable {I J C A G : Type*} [Fintype I] [DecidableEq I]
  [DecidableEq C] [DecidableEq A]

/-- A zero accessible count contributes zero, so no lower count assumption is needed. -/
theorem sum_rate_le_one (D : RowData I J C A) (geom : CellGeom C)
    (γ : Route geom) (a : A) (τ : I ≃ J) :
    ∑ l : Labeling D γ a, rate l τ ≤ 1 := by
  unfold rate Labeling
  rw [← Fintype.prod_sum (fun k (i : {i : I // D.anch i = γ.cells[k] ∧ D.grp i = a}) =>
    if D.A i.val (τ i.val) then (count D a τ γ.cells[k] : ℝ≥0)⁻¹ else 0)]
  apply Finset.prod_le_one
  intro k _
  have hcard : (Finset.univ.filter
      (fun i : {i : I // D.anch i = γ.cells[k] ∧ D.grp i = a} =>
        D.A i.val (τ i.val) = true)).card = count D a τ γ.cells[k] := by
    unfold count
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
    tauto
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, hcard]
  exact mul_inv_le_one

/-- The chosen rooted output can contribute at most one total unit of label rate. -/
theorem sum_selected_rates_le_one (D : RowData I J C A) (geom : CellGeom C)
    (RM : RouteMap geom G) (a : A) (τ : I ≃ J) (Γ : G) :
    (∑ u : LabeledRoute geom D a, u.R RM τ Γ) ≤ 1 := by
  change (∑ u : (Σ γ : ActiveRoute geom D, Labeling D γ.toRoute a),
    selRate RM u.2 τ Γ) ≤ 1
  rw [Fintype.sum_sigma]
  have hinj : Function.Injective (ActiveRoute.toRoute (G := geom) (D := D)) := by
    intro γ γ' h
    apply Subtype.ext
    apply Subtype.ext
    exact (List.map_injective_iff.mpr Subtype.val_injective) (congrArg Route.cells h)
  by_cases hex : ∃ γ : ActiveRoute geom D, RM.route (bad D a τ) Γ = some γ.toRoute
  · obtain ⟨γ,hγ⟩ := hex
    rw [Finset.sum_eq_single γ]
    · simp only [selRate, hγ, ite_true, ← ENNReal.ofNNReal_finsetSum]
      exact_mod_cast sum_rate_le_one D geom γ.toRoute a τ
    · intro γ' _ hne
      have hn : RM.route (bad D a τ) Γ ≠ some γ'.toRoute := by
        intro h
        exact hne (hinj (Option.some.inj (h.symm.trans hγ)))
      simp [selRate, hn]
    · simp
  · have hn : ∀ γ : ActiveRoute geom D, RM.route (bad D a τ) Γ ≠ some γ.toRoute := by
      simpa only [not_exists] using hex
    simp [selRate, hn]

open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem sum_labeledMeasure_mass_le_one (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (Γ : SFLean.Full.Routes.AreaSeed d.H) :
    (∑ u, labeledMeasure d hs e x a Γ u) univ ≤ 1 := by
  rw [Measure.finsetSum_apply]
  exact (Finset.sum_le_sum fun u _ => labeledMeasure_mass_le d hs e x a Γ u).trans
    (sum_selected_rates_le_one _ _ _ _ _ _)

end SFLean.Full.Contrib.CC01.Model.Move
