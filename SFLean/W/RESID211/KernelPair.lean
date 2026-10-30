module

public import SFLean.W.AFD3301.Trace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID211
open SFLean.Full.Thermal.Energy

theorem kernelPairTerm_norm_summable {g : Geometry} {j : ℕ} {ρ : State g j}
    (hw : ∀ n, 0 ≤ ρ.weight n)
    (hm : Summable (fun n => ρ.weight n * ‖(ρ.vector n).1‖ ^ 2))
    (u v : Scalar g j) :
    Summable (fun n => ∫ Z, ‖THX002.kernelPairTerm ρ u v n Z‖
      ∂(configLaw g j).prod (configLaw g j)) := by
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun Z => norm_nonneg _))
    (f := fun n => (ρ.weight n * ‖(ρ.vector n).1‖ ^ 2) * (‖u‖ * ‖v‖))
  · intro n
    rw [THX002.kernelPairTerm_norm_integral, abs_of_nonneg (hw n)]
    have hA : (∫ X, ‖inner ℂ (u X) ((ρ.vector n).1 X)‖ ∂configLaw g j) ≤
        ‖u‖ * ‖(ρ.vector n).1‖ := by
      simpa only [RCLike.inner_apply, starRingEnd_apply, norm_mul, norm_star, mul_comm]
        using AFD3301.scalar_inner_norm_integral_le_mul u (ρ.vector n).1
    have hB : (∫ X, ‖inner ℂ ((ρ.vector n).1 X) (v X)‖ ∂configLaw g j) ≤
        ‖(ρ.vector n).1‖ * ‖v‖ := by
      simpa only [RCLike.inner_apply, starRingEnd_apply, norm_mul, norm_star, mul_comm]
        using AFD3301.scalar_inner_norm_integral_le_mul (ρ.vector n).1 v
    have hp := mul_le_mul hA hB
      (integral_nonneg (fun X => norm_nonneg _)) (by positivity)
    calc
      _ = ρ.weight n * ((∫ X, ‖inner ℂ (u X) ((ρ.vector n).1 X)‖ ∂configLaw g j) *
          (∫ X, ‖inner ℂ ((ρ.vector n).1 X) (v X)‖ ∂configLaw g j)) := by ring
      _ ≤ ρ.weight n * ((‖u‖ * ‖(ρ.vector n).1‖) * (‖(ρ.vector n).1‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hp (hw n)
      _ = _ := by ring
  · exact hm.mul_right _

theorem statePair_kernel_integral {g : Geometry} {j : ℕ} {ρ : State g j}
    (hw : ∀ n, 0 ≤ ρ.weight n)
    (hm : Summable (fun n => ρ.weight n * ‖(ρ.vector n).1‖ ^ 2))
    (u v : Scalar g j) :
    statePair ρ u v =
      ∫ Z : Config j × Config j, star (u Z.1) * stateKernel ρ Z.1 Z.2 * v Z.2
        ∂(configLaw g j).prod (configLaw g j) := by
  have h := (hasSum_integral_of_summable_integral_norm
    (THX002.kernelPairTerm_integrable ρ u v)
    (kernelPairTerm_norm_summable hw hm u v)).tsum_eq
  simpa only [statePair, THX002.kernelPairTerm_integral, THX002.kernelPairTerm_tsum] using h

theorem scalar_mass_summable {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) :
    Summable (fun n => σ.weight n * ‖(σ.vector n).1‖ ^ 2) := by
  have he (n : ℕ) : σ.weight n * ‖(σ.vector n).1‖ ^ 2 = σ.weight n := by
    by_cases hn : 0 < σ.weight n
    · rw [(hσ.2.2.1 n hn).2, one_pow, mul_one]
    · have hz := le_antisymm (le_of_not_gt hn) (hσ.1 n)
      simp [hz]
  simpa only [he] using hσ.2.1.summable

theorem statePair_eq_of_kernel_eq {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {σ ρ : State g j} (hσ : stateValid r O σ)
    (hw : ∀ n, 0 ≤ ρ.weight n)
    (hm : Summable (fun n => ρ.weight n * ‖(ρ.vector n).1‖ ^ 2))
    (he : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel σ X Y = stateKernel ρ X Y) (u v : Scalar g j) :
    statePair σ u v = statePair ρ u v := by
  have := THX002.configLaw_sigmaFinite g j
  have hprod : ∀ᵐ Z ∂(configLaw g j).prod (configLaw g j),
      stateKernel σ Z.1 Z.2 = stateKernel ρ Z.1 Z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (THX002.stateKernel_measurable σ)
      (THX002.stateKernel_measurable ρ))).mpr he
  rw [statePair_kernel_integral hσ.1 (scalar_mass_summable hσ),
    statePair_kernel_integral hw hm]
  apply integral_congr_ae
  exact hprod.mono (fun Z hZ => by dsimp only; rw [hZ])

end SFLean.Full.W.RESID211
