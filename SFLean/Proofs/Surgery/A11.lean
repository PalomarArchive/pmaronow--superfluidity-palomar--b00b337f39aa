module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

/-!
# Lemma 7.13(3): pointwise cross-group summation

Source: Aronow–Lopatto, commit `edaf382`, `06-surgery.tex`, lines 496–523.
The selected rates restrict both route indices to the returned routes. Their total
mass is one on acceptance, and rejection has zero encounter loss after subtracting one.
No distinctness of the group labels or sign condition on C_ch is needed here.
-/

noncomputable section
open Finset
open scoped NNReal ENNReal Classical

namespace SFLean.Surgery

variable {I J Cell Grp Skel : Type*}
variable [Fintype I]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {RM : RouteMap G Skel}

/-- Selected rates are finite before conversion to real numbers. -/
theorem a11_rate_ne_top {a : Grp} (u : LabeledRoute G D a) (σ : I ≃ J) (Γ : Skel) :
    u.R RM σ Γ ≠ ⊤ := by
  unfold LabeledRoute.R selRate
  split <;> simp

/-- The outgoing-mass identity also holds for the real-valued rates. -/
theorem a11_sum_rate_toReal (hMass : OutgoingMassStatement G D RM)
    (hRows : RowLaws D) (hRouter : H5a D RM) (a : Grp) (σ : I ≃ J) (Γ : Skel) :
    (∑ u : LabeledRoute G D a, (u.R RM σ Γ).toReal) =
      if RM.route (bad D a σ) Γ = none then 0 else 1 := by
  rw [← ENNReal.toReal_sum (fun u _ => a11_rate_ne_top u σ Γ)]
  rw [hMass hRows hRouter a σ Γ]
  split <;> simp

/-- A weighted route-pair sum only reads the two routes returned by the router. -/
theorem a11_weighted_route_sum (a b : Grp) (σ : I ≃ J) (Γ Γ' : Skel)
    (f : Option (Route G) → Option (Route G) → ℝ) :
    (∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D b,
      f (some u.1.toRoute) (some v.1.toRoute) *
        (u.R RM σ Γ).toReal * (v.R RM σ Γ').toReal) =
      f (RM.route (bad D a σ) Γ) (RM.route (bad D b σ) Γ') *
        (∑ u : LabeledRoute G D a, (u.R RM σ Γ).toReal) *
        (∑ v : LabeledRoute G D b, (v.R RM σ Γ').toReal) := by
  calc
    _ = ∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D b,
        f (RM.route (bad D a σ) Γ) (RM.route (bad D b σ) Γ') *
          (u.R RM σ Γ).toReal * (v.R RM σ Γ').toReal := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      by_cases hu : RM.route (bad D a σ) Γ = some u.1.toRoute
      · by_cases hv : RM.route (bad D b σ) Γ' = some v.1.toRoute
        · rw [hu, hv]
        · simp [LabeledRoute.R, selRate, hv]
      · simp [LabeledRoute.R, selRate, hu]
    _ = _ := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]

/-- The weighted encounter-loss sum equals the loss at the returned routes. -/
theorem a11_weighted_loss_eq (hMass : OutgoingMassStatement G D RM)
    (hRows : RowLaws D) (hRouter : H5a D RM)
    (R : ℕ) (η : ℝ) (a b : Grp) (σ : I ≃ J) (Γ Γ' : Skel) :
    (∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D b,
      (encounterLoss η (JR R (some u.1.toRoute) (some v.1.toRoute)) - 1) *
        (u.R RM σ Γ).toReal * (v.R RM σ Γ').toReal) =
      encounterLoss η (JR R (RM.route (bad D a σ) Γ) (RM.route (bad D b σ) Γ')) - 1 := by
  rw [a11_weighted_route_sum a b σ Γ Γ' (fun γ γ' => encounterLoss η (JR R γ γ') - 1)]
  rw [a11_sum_rate_toReal hMass hRows hRouter a σ Γ,
    a11_sum_rate_toReal hMass hRows hRouter b σ Γ']
  cases ha : RM.route (bad D a σ) Γ <;> cases hb : RM.route (bad D b σ) Γ' <;>
    simp [JR, encounter, encounterLoss]

variable [DecidableEq I]

/-- Lemma 7.13(3), the exact frozen deterministic node. -/
theorem node_a11 (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) :
    NodeA11Statement G D RM := by
  intro hMass _hCross hScalar hRows hRouter R Rc η Cch hη hηhalf a b σ Γ Γ' hFields
  have hEncounter :
      (JR R (RM.route (bad D a σ) Γ) (RM.route (bad D b σ) Γ') : ℝ) ≤
        Xab D RM R Rc Cch a b σ Γ Γ' :=
    hFields.2.2 (bad D a σ) (bad D b σ) subset_union_left subset_union_right
  refine ⟨hEncounter, ?_, ?_⟩
  · exact le_of_eq (a11_weighted_loss_eq hMass hRows hRouter R η a b σ Γ Γ')
  · apply sub_le_sub_right
    exact (hScalar.1 η _ hη hηhalf).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hEncounter (by positivity)))

end SFLean.Surgery
