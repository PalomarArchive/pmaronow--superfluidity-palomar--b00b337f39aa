module

public import SFLean.W.ACAL36.Operator
public import SFLean.W.THX002.KernelPair
public import SFLean.Full.Thermal.Spatial.Tilt

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.ACAL36
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem integrable_series {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℕ → X → ℂ) (hm : ∀ k, Measurable (F k))
    (hi : ∀ k, Integrable (F k) μ)
    (hs : Summable (fun k => ∫ x, ‖F k x‖ ∂μ)) :
    Integrable (fun x => ∑' k, F k x) μ := by
  have he (k : ℕ) : (∫⁻ x, ‖F k x‖ₑ ∂μ) = ‖∫ x, ‖F k x‖ ∂μ‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi k),
      Real.enorm_of_nonneg (integral_nonneg (fun x => norm_nonneg (F k x)))]
  have ht : (∑' k, ∫⁻ x, ‖F k x‖ₑ ∂μ) < ⊤ := by
    simp only [he]
    exact lt_top_iff_ne_top.mpr (tsum_enorm_ne_top_iff_summable_norm.mpr hs.norm)
  refine ⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ x, ‖∑' k, F k x‖ₑ ∂μ) ≤ ∫⁻ x, ∑' k, ‖F k x‖ₑ ∂μ :=
      lintegral_mono (fun x => enorm_tsum_le_tsum_enorm)
    _ = ∑' k, ∫⁻ x, ‖F k x‖ₑ ∂μ :=
      lintegral_tsum (fun k => (hm k).enorm.aemeasurable)
    _ < ⊤ := ht

theorem rootKernelTerm_norm_summable {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (hs : Summable (fun k => Real.sqrt (σ.weight k)))
    (u v : Scalar g j) :
    Summable (fun k => ∫ Z, ‖THX002.kernelPairTerm (rootState σ) u v k Z‖
      ∂(configLaw g j).prod (configLaw g j)) := by
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun Z => norm_nonneg _))
    (f := fun k => Real.sqrt (σ.weight k) * ((‖u‖ ^ 2 + 1) / 2) * ((1 + ‖v‖ ^ 2) / 2))
  · intro k
    by_cases hk : 0 < σ.weight k
    · rw [THX002.kernelPairTerm_norm_integral]
      simp only [rootState, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hA := THX002.scalar_inner_norm_integral_le u (σ.vector k).1
      have hB := THX002.scalar_inner_norm_integral_le (σ.vector k).1 v
      rw [hσ.2.2.1 k hk, one_pow] at hA hB
      have hp := mul_le_mul hA hB
        (integral_nonneg (fun X => norm_nonneg _)) (by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
    · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
      simp [THX002.kernelPairTerm, rootState, hz]
  · exact (hs.mul_right _).mul_right _

theorem rootKernelTerm_measurable {g : Geometry} {j : ℕ} (σ : State g j)
    (u v : Scalar g j) (k : ℕ) :
    Measurable (THX002.kernelPairTerm (rootState σ) u v k) := by
  have hm (a b : Scalar g j) : Measurable (fun X => inner ℂ (a X) (b X)) :=
    (Lp.stronglyMeasurable a).measurable.inner (Lp.stronglyMeasurable b).measurable
  exact (measurable_const.mul ((hm u (σ.vector k).1).comp measurable_fst)).mul
    ((hm (σ.vector k).1 v).comp measurable_snd)

theorem halfKernel_pair {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (hs : Summable (fun k => Real.sqrt (σ.weight k)))
    (u v : Scalar g j) :
    Integrable (fun Z : Config j × Config j => star (u Z.1) * halfKernel σ Z.1 Z.2 * v Z.2)
      ((configLaw g j).prod (configLaw g j)) ∧
    inner ℂ u (rootOperator σ v) =
      ∫ Z : Config j × Config j, star (u Z.1) * halfKernel σ Z.1 Z.2 * v Z.2
        ∂((configLaw g j).prod (configLaw g j)) := by
  have he (Z : Config j × Config j) :
      (∑' k, THX002.kernelPairTerm (rootState σ) u v k Z) =
        star (u Z.1) * halfKernel σ Z.1 Z.2 * v Z.2 :=
    THX002.kernelPairTerm_tsum (rootState σ) u v Z
  have hi := THX002.kernelPairTerm_integrable (rootState σ) u v
  have hn := rootKernelTerm_norm_summable hσ hs u v
  constructor
  · simpa only [he] using integrable_series _ _ (rootKernelTerm_measurable σ u v) hi hn
  · rw [rootOperator_pair hσ hs]
    have h := (hasSum_integral_of_summable_integral_norm hi hn).tsum_eq
    simpa only [THX002.kernelPairTerm_integral, he, statePair] using h

theorem squareRoot_kernel_of_summable {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (hs : Summable (fun k => Real.sqrt (σ.weight k))) :
    ∃ A B : Scalar g j →L[ℂ] Scalar g j,
      B.IsPositive ∧ B.comp B = A ∧
      (∀ u v, inner ℂ u (A v) = statePair σ u v) ∧
      ∀ u v : Scalar g j,
        Integrable (fun Z : Config j × Config j =>
          star (u Z.1) * halfKernel σ Z.1 Z.2 * v Z.2)
          ((configLaw g j).prod (configLaw g j)) ∧
        inner ℂ u (B v) = ∫ Z : Config j × Config j,
          star (u Z.1) * halfKernel σ Z.1 Z.2 * v Z.2
          ∂((configLaw g j).prod (configLaw g j)) :=
  ⟨THX002.stateOperator σ, rootOperator σ, rootOperator_positive σ,
    rootOperator_square hσ hs, THX002.stateOperator_pair hσ, halfKernel_pair hσ hs⟩

end SFLean.Full.W.ACAL36
