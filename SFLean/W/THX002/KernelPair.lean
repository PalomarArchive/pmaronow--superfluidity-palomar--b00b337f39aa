module

public import SFLean.W.THX002.StateEntropy
public import SFLean.W.THX002.Symmetry
public import SFLean.W.THW025.KernelTrace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THX002

open SFLean.Full.Thermal.Energy

theorem configLaw_sigmaFinite (g : Geometry) (j : ℕ) : SigmaFinite (configLaw g j) := by
  have := THW018.pointLaw_sigmaFinite g
  dsimp [configLaw]
  infer_instance

theorem scalar_norm_sq_integrable {g : Geometry} {j : ℕ} (u : Scalar g j) :
    Integrable (fun X => ‖u X‖ ^ 2) (configLaw g j) := by
  simpa only [norm_mul, norm_star, ← pow_two] using
    (THW025.scalar_diagonal_integrable u).norm

theorem scalar_inner_norm_integral_le {g : Geometry} {j : ℕ} (u v : Scalar g j) :
    (∫ X, ‖inner ℂ (u X) (v X)‖ ∂configLaw g j) ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  have hq := ((scalar_norm_sq_integrable u).add (scalar_norm_sq_integrable v)).div_const 2
  calc
    _ ≤ ∫ X, (‖u X‖ ^ 2 + ‖v X‖ ^ 2) / 2 ∂configLaw g j := by
      apply integral_mono (L2.integrable_inner u v).norm hq
      intro X
      simp only [RCLike.inner_apply, norm_mul, starRingEnd_apply, norm_star, Pi.add_apply]
      nlinarith [sq_nonneg (‖u X‖ - ‖v X‖)]
    _ = _ := by
      rw [integral_div, integral_add (scalar_norm_sq_integrable u)
        (scalar_norm_sq_integrable v), THW025.scalar_norm_sq_integral,
        THW025.scalar_norm_sq_integral]

def kernelPairTerm {g : Geometry} {j : ℕ} (σ : State g j) (u v : Scalar g j)
    (k : ℕ) (Z : Config j × Config j) : ℂ :=
  (σ.weight k : ℂ) * inner ℂ (u Z.1) ((σ.vector k).1 Z.1) *
    inner ℂ ((σ.vector k).1 Z.2) (v Z.2)

theorem kernelPairTerm_integrable {g : Geometry} {j : ℕ} (σ : State g j)
    (u v : Scalar g j) (k : ℕ) :
    Integrable (kernelPairTerm σ u v k) ((configLaw g j).prod (configLaw g j)) := by
  have := configLaw_sigmaFinite g j
  exact ((L2.integrable_inner u (σ.vector k).1).const_mul (σ.weight k : ℂ)).mul_prod
    (L2.integrable_inner (σ.vector k).1 v)

theorem kernelPairTerm_norm_integral {g : Geometry} {j : ℕ} (σ : State g j)
    (u v : Scalar g j) (k : ℕ) :
    (∫ Z, ‖kernelPairTerm σ u v k Z‖ ∂(configLaw g j).prod (configLaw g j)) =
      |σ.weight k| *
        (∫ X, ‖inner ℂ (u X) ((σ.vector k).1 X)‖ ∂configLaw g j) *
        (∫ Y, ‖inner ℂ ((σ.vector k).1 Y) (v Y)‖ ∂configLaw g j) := by
  have := configLaw_sigmaFinite g j
  simp only [kernelPairTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  rw [integral_const_mul, integral_prod_mul
    (fun X : Config j => ‖inner ℂ (u X) ((σ.vector k).1 X)‖)
    (fun Y : Config j => ‖inner ℂ ((σ.vector k).1 Y) (v Y)‖)]

theorem kernelPairTerm_norm_summable {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (u v : Scalar g j) :
    Summable (fun k => ∫ Z, ‖kernelPairTerm σ u v k Z‖
      ∂(configLaw g j).prod (configLaw g j)) := by
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun Z => norm_nonneg _))
    (f := fun k => σ.weight k * ((‖u‖ ^ 2 + 1) / 2) * ((1 + ‖v‖ ^ 2) / 2))
  · intro k
    by_cases hk : 0 < σ.weight k
    · rw [kernelPairTerm_norm_integral, abs_of_nonneg (hσ.1 k)]
      have hA := scalar_inner_norm_integral_le u (σ.vector k).1
      have hB := scalar_inner_norm_integral_le (σ.vector k).1 v
      rw [hσ.2.2.1 k hk, one_pow] at hA hB
      have hprod := mul_le_mul hA hB
        (integral_nonneg (fun X => norm_nonneg _)) (by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod (hσ.1 k)
    · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
      simp [kernelPairTerm, hz]
  · exact (hσ.2.1.summable.mul_right _).mul_right _

theorem kernelPairTerm_integral {g : Geometry} {j : ℕ} (σ : State g j)
    (u v : Scalar g j) (k : ℕ) :
    (∫ Z, kernelPairTerm σ u v k Z ∂(configLaw g j).prod (configLaw g j)) =
      (σ.weight k : ℂ) * inner ℂ u (σ.vector k).1 * inner ℂ (σ.vector k).1 v := by
  have := configLaw_sigmaFinite g j
  simp only [kernelPairTerm, mul_assoc]
  rw [integral_const_mul, integral_prod_mul
    (fun X : Config j => inner ℂ (u X) ((σ.vector k).1 X))
    (fun Y : Config j => inner ℂ ((σ.vector k).1 Y) (v Y)),
    ← L2.inner_def, ← L2.inner_def]

theorem kernelPairTerm_tsum {g : Geometry} {j : ℕ} (σ : State g j)
    (u v : Scalar g j) (Z : Config j × Config j) :
    (∑' k, kernelPairTerm σ u v k Z) =
      star (u Z.1) * stateKernel σ Z.1 Z.2 * v Z.2 := by
  rw [stateKernel, ← tsum_mul_left, ← tsum_mul_right]
  apply tsum_congr
  intro k
  simp only [kernelPairTerm, RCLike.inner_apply, starRingEnd_apply]
  ring

theorem statePair_kernel_integral {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (u v : Scalar g j) :
    statePair σ u v =
      ∫ Z : Config j × Config j, star (u Z.1) * stateKernel σ Z.1 Z.2 * v Z.2
        ∂(configLaw g j).prod (configLaw g j) := by
  have h := (hasSum_integral_of_summable_integral_norm
    (kernelPairTerm_integrable σ u v) (kernelPairTerm_norm_summable hσ u v)).tsum_eq
  simpa only [statePair, kernelPairTerm_integral, kernelPairTerm_tsum] using h

theorem stateKernel_measurable {g : Geometry} {j : ℕ} (σ : State g j) :
    Measurable (fun Z : Config j × Config j => stateKernel σ Z.1 Z.2) := by
  apply Measurable.tsum
  intro k
  exact (measurable_const.mul
    ((Lp.stronglyMeasurable (σ.vector k).1).measurable.comp measurable_fst)).mul
      (continuous_star.measurable.comp
        ((Lp.stronglyMeasurable (σ.vector k).1).measurable.comp measurable_snd))

theorem statePair_eq_of_kernel_eq {g : Geometry} {j : ℕ} {σ ρ : State g j}
    (hσ : spectralStateValid σ) (hρ : spectralStateValid ρ)
    (he : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel σ X Y = stateKernel ρ X Y) (u v : Scalar g j) :
    statePair σ u v = statePair ρ u v := by
  have := configLaw_sigmaFinite g j
  have hprod : ∀ᵐ Z ∂(configLaw g j).prod (configLaw g j),
      stateKernel σ Z.1 Z.2 = stateKernel ρ Z.1 Z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (stateKernel_measurable σ)
      (stateKernel_measurable ρ))).mpr he
  rw [statePair_kernel_integral hσ, statePair_kernel_integral hρ]
  apply integral_congr_ae
  exact hprod.mono (fun Z hZ => by dsimp only; rw [hZ])

theorem entropy_eq_of_kernel_eq {g : Geometry} {j : ℕ} {σ ρ : State g j}
    (hσ : spectralStateValid σ) (hρ : spectralStateValid ρ)
    (hfσ : finiteEntropy σ) (hfρ : finiteEntropy ρ)
    (he : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel σ X Y = stateKernel ρ X Y) : entropy σ = entropy ρ :=
  entropy_eq_of_statePair_eq hσ hρ hfσ hfρ (statePair_eq_of_kernel_eq hσ hρ he)

theorem stateOperator_eq_of_kernel_eq {g : Geometry} {j : ℕ} {σ ρ : State g j}
    (hσ : spectralStateValid σ) (hρ : spectralStateValid ρ)
    (he : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel σ X Y = stateKernel ρ X Y) : stateOperator σ = stateOperator ρ :=
  stateOperator_eq_of_statePair_eq hσ hρ (statePair_eq_of_kernel_eq hσ hρ he)

theorem coordinateMarginal_kernel_unique {g : Geometry} {i j : ℕ} {hi : i ≤ j}
    {σ : State g j} {ρ τ : State g i}
    (hρ : coordinateMarginal hi σ ρ) (hτ : coordinateMarginal hi σ τ) :
    ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i, stateKernel ρ X Y = stateKernel τ X Y := by
  filter_upwards [hρ, hτ] with X hXρ hXτ
  filter_upwards [hXρ, hXτ] with Y hYρ hYτ
  exact hYρ.2.trans hYτ.2.symm

theorem coordinateMarginal_operator_unique {g : Geometry} {i j : ℕ} {hi : i ≤ j}
    {σ : State g j} {ρ τ : State g i}
    (hρ : spectralStateValid ρ) (hτ : spectralStateValid τ)
    (hmρ : coordinateMarginal hi σ ρ) (hmτ : coordinateMarginal hi σ τ) :
    stateOperator ρ = stateOperator τ :=
  stateOperator_eq_of_kernel_eq hρ hτ (coordinateMarginal_kernel_unique hmρ hmτ)

theorem coordinateMarginal_entropy_unique {g : Geometry} {i j : ℕ} {hi : i ≤ j}
    {σ : State g j} {ρ τ : State g i}
    (hρ : spectralStateValid ρ) (hτ : spectralStateValid τ)
    (hfρ : finiteEntropy ρ) (hfτ : finiteEntropy τ)
    (hmρ : coordinateMarginal hi σ ρ) (hmτ : coordinateMarginal hi σ τ) :
    entropy ρ = entropy τ :=
  entropy_eq_of_kernel_eq hρ hτ hfρ hfτ (coordinateMarginal_kernel_unique hmρ hmτ)

end SFLean.Full.W.THX002
