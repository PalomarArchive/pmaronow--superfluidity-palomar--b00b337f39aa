module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

/-!
# Matching marginal for the B13 signed expansion

Source: Chapter 7, Definition 7.1 and Theorem 7.14, Step 2.
The marginal formula is derived from the explicitly named law.
-/
noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [MeasurableSpace P]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem b13_measurable_matching :
    @Measurable (State I J P) (I ≃ J) inferInstance ⊤ State.matching :=
  measurable_fst.comp (comap_measurable (fun x : State I J P => (x.matching, x.paths)))

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem b13_measurable_mk (τ : I ≃ J) :
    Measurable (fun ω : I → P => State.mk τ ω) := by
  apply measurable_comap_iff.2
  exact measurable_const.prodMk measurable_id

theorem b13_mean_matching (F : Fiber I J P) (f : (I ≃ J) → ℝ≥0∞) :
    F.mean (fun τ _ => f τ) = ∑ τ : I ≃ J, (F.Z τ / F.Ξ) * f τ := by
  have hf : Measurable (fun x : State I J P => f x.matching) :=
    measurable_from_top.comp b13_measurable_matching
  unfold Fiber.mean Fiber.μE
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [lintegral_map hf (b13_measurable_mk τ)]
  simp only [lintegral_const, Fiber.M, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, Fiber.Z, div_eq_mul_inv]
  ac_rfl

theorem b13_weight_ne_top (F : Fiber I J P) (hF : FiberBase F) (τ : I ≃ J) :
    F.Z τ / F.Ξ ≠ ⊤ := by
  apply ENNReal.div_ne_top
  · exact ne_top_of_le_ne_top hF.2.2 (Finset.single_le_sum (fun _ _ => bot_le) (mem_univ τ))
  · exact ne_of_gt hF.2.1

theorem b13_mean_matching_ne_top (F : Fiber I J P) (hF : FiberBase F)
    (f : (I ≃ J) → ℝ≥0∞) (hf : ∀ τ, f τ ≠ ⊤) :
    F.mean (fun τ _ => f τ) ≠ ⊤ := by
  rw [b13_mean_matching]
  exact ENNReal.sum_ne_top.2 fun τ _ => ENNReal.mul_ne_top (b13_weight_ne_top F hF τ) (hf τ)

theorem b13_mean_matching_toReal (F : Fiber I J P) (hF : FiberBase F)
    (f : (I ≃ J) → ℝ≥0∞) (hf : ∀ τ, f τ ≠ ⊤) :
    (F.mean (fun τ _ => f τ)).toReal = F.matchingMean (fun τ => (f τ).toReal) := by
  rw [b13_mean_matching, ENNReal.toReal_sum]
  · simp only [Fiber.matchingMean, ENNReal.toReal_mul]
  · intro τ _
    exact ENNReal.mul_ne_top (b13_weight_ne_top F hF τ) (hf τ)

theorem b13_matchingMean_four (F : Fiber I J P) (f g h k : (I ≃ J) → ℝ) :
    F.matchingMean (fun τ => f τ - g τ - h τ + k τ) =
      F.matchingMean f - F.matchingMean g - F.matchingMean h + F.matchingMean k := by
  simp only [Fiber.matchingMean, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem b13_matchingMean_const_mul (F : Fiber I J P) (c : ℝ) (f : (I ≃ J) → ℝ) :
    F.matchingMean (fun τ => c * f τ) = c * F.matchingMean f := by
  simp only [Fiber.matchingMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  exact (mul_left_comm _ _ _)

theorem b13_matchingMean_sum (F : Fiber I J P) {α : Type*} [Fintype α]
    (f : α → (I ≃ J) → ℝ) :
    (∑ u, F.matchingMean (f u)) = F.matchingMean (fun τ => ∑ u, f u τ) := by
  simp only [Fiber.matchingMean, Finset.mul_sum]
  exact Finset.sum_comm

end SFLean.Surgery
