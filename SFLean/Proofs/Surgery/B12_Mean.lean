module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite matching means for the cross-group estimate

The matching marginal is computed directly from the named fiber law.
-/

noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical

namespace SFLean.Surgery.B12

variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem measurable_state_mk (τ : I ≃ J) :
    Measurable (fun ω : I → P => State.mk τ ω) := by
  change Measurable[_, MeasurableSpace.comap _ _] _
  rw [measurable_comap_iff]
  exact measurable_const.prodMk measurable_id

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem measurable_matching :
    Measurable[inferInstance, (⊤ : MeasurableSpace (I ≃ J))]
      (fun x : State I J P => x.matching) := by
  exact measurable_fst.comp (comap_measurable (fun x : State I J P => (x.matching, x.paths)))

theorem mean_matching (F : Fiber I J P) (f : (I ≃ J) → ℝ≥0∞) :
    F.mean (fun τ _ => f τ) = ∑ τ : I ≃ J, (F.Z τ / F.Ξ) * f τ := by
  unfold Fiber.mean Fiber.μE
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  have hf : Measurable[⊤, inferInstance] f := measurable_from_top
  have hstate : Measurable (fun x : State I J P => f x.matching) :=
    hf.comp (measurable_matching (P := P))
  rw [lintegral_map hstate (measurable_state_mk τ)]
  change F.Ξ⁻¹ * (∫⁻ _ : I → P, f τ ∂F.M τ) = _
  rw [lintegral_const]
  have hmass : F.M τ Set.univ = F.Z τ := by
    simp [Fiber.M, withDensity_apply, Fiber.Z]
  rw [hmass]
  simp only [div_eq_mul_inv]
  ring

theorem mean_matching_ne_top (F : Fiber I J P) (hF : FiberBase F)
    (f : (I ≃ J) → ℝ≥0∞) (hf : ∀ τ, f τ ≠ ⊤) :
    F.mean (fun τ _ => f τ) ≠ ⊤ := by
  rw [mean_matching]
  apply ENNReal.sum_ne_top.mpr
  intro τ _
  apply ENNReal.mul_ne_top _ (hf τ)
  apply ENNReal.div_ne_top _ (ne_of_gt hF.2.1)
  exact ne_top_of_le_ne_top hF.2.2 (Finset.single_le_sum (fun _ _ => zero_le) (mem_univ τ))

theorem mean_matching_toReal (F : Fiber I J P) (hF : FiberBase F)
    (f : (I ≃ J) → ℝ≥0∞) (hf : ∀ τ, f τ ≠ ⊤) :
    (F.mean (fun τ _ => f τ)).toReal = F.matchingMean (fun τ => (f τ).toReal) := by
  rw [mean_matching, ENNReal.toReal_sum]
  · simp only [Fiber.matchingMean, ENNReal.toReal_mul]
  · intro τ _
    apply ENNReal.mul_ne_top _ (hf τ)
    apply ENNReal.div_ne_top _ (ne_of_gt hF.2.1)
    exact ne_top_of_le_ne_top hF.2.2
      (Finset.single_le_sum (fun _ _ => zero_le) (mem_univ τ))

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem rate_ne_top {G : CellGeom Cell} {D : RowData I J Cell Grp}
    {a : Grp} (u : LabeledRoute G D a) (RM : RouteMap G Skel) (τ : I ≃ J) (Γ : Skel) :
    u.R RM τ Γ ≠ ⊤ := by
  unfold LabeledRoute.R selRate
  split <;> simp

theorem matchingMean_mono (F : Fiber I J P) {f g : (I ≃ J) → ℝ}
    (h : ∀ τ, f τ ≤ g τ) : F.matchingMean f ≤ F.matchingMean g := by
  exact Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (h τ) ENNReal.toReal_nonneg

theorem matchingMean_const_mul (F : Fiber I J P) (c : ℝ) (f : (I ≃ J) → ℝ) :
    F.matchingMean (fun τ => c * f τ) = c * F.matchingMean f := by
  simp only [Fiber.matchingMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  ring

theorem matchingMean_sum (F : Fiber I J P) {α : Type*} [Fintype α]
    (f : α → (I ≃ J) → ℝ) :
    (∑ a, F.matchingMean (f a)) = F.matchingMean (fun τ => ∑ a, f a τ) := by
  simp only [Fiber.matchingMean, Finset.mul_sum]
  exact Finset.sum_comm

end SFLean.Surgery.B12
