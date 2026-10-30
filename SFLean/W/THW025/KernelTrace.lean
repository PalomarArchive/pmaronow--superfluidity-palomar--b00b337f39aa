module

public import SFLean.Full.Thermal.Energy.Foundations
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW025

open SFLean.Full.Thermal.Energy

theorem scalar_diagonal_integrable {g : Geometry} {j : ℕ} (u : Scalar g j) :
    Integrable (fun X => u X * star (u X)) (configLaw g j) := by
  convert L2.integrable_inner (𝕜 := ℂ) u u using 1

theorem scalar_diagonal_integral {g : Geometry} {j : ℕ} (u : Scalar g j) :
    ∫ X, u X * star (u X) ∂configLaw g j = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  convert (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u) using 1
  norm_cast

theorem scalar_norm_sq_integral {g : Geometry} {j : ℕ} (u : Scalar g j) :
    ∫ X, ‖u X‖ ^ 2 ∂configLaw g j = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  simp only [inner_self_eq_norm_sq]

theorem weighted_diagonal_norm_integral {g : Geometry} {j : ℕ}
    (w : ℝ) (u : Scalar g j) :
    ∫ X, ‖(w : ℂ) * u X * star (u X)‖ ∂configLaw g j = |w| * ‖u‖ ^ 2 := by
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [mul_assoc, ← sq]
  rw [integral_const_mul, scalar_norm_sq_integral]

theorem weight_mul_norm_sq {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (k : ℕ) :
    σ.weight k * ‖(σ.vector k).1‖ ^ 2 = σ.weight k := by
  by_cases hk : 0 < σ.weight k
  · rw [hσ.2.2.1 k hk]
    simp
  · have hzero : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
    simp [hzero]

theorem stateKernel_diagonal_integral {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) :
    ∫ X, stateKernel σ X X ∂configLaw g j = 1 := by
  let F : ℕ → Config j → ℂ := fun k X =>
    (σ.weight k : ℂ) * (σ.vector k).1 X * star ((σ.vector k).1 X)
  have hF (k : ℕ) : Integrable (F k) (configLaw g j) := by
    simpa only [F, mul_assoc] using
      (scalar_diagonal_integrable (σ.vector k).1).const_mul (σ.weight k : ℂ)
  have hFnorm (k : ℕ) : (∫ X, ‖F k X‖ ∂configLaw g j) = σ.weight k := by
    rw [weighted_diagonal_norm_integral, abs_of_nonneg (hσ.1 k)]
    exact weight_mul_norm_sq hσ k
  have hFsum : Summable (fun k => ∫ X, ‖F k X‖ ∂configLaw g j) := by
    simpa only [hFnorm] using hσ.2.1.summable
  have hFint (k : ℕ) : (∫ X, F k X ∂configLaw g j) = (σ.weight k : ℂ) := by
    simp only [F, mul_assoc, integral_const_mul, scalar_diagonal_integral]
    exact_mod_cast weight_mul_norm_sq hσ k
  have hs := hasSum_integral_of_summable_integral_norm hF hFsum
  simp only [hFint] at hs
  have hsone : HasSum (fun k => (σ.weight k : ℂ)) 1 := by
    simpa only [Complex.ofReal_one] using (Complex.hasSum_ofReal.mpr hσ.2.1)
  exact hs.unique hsone

theorem stateKernel_diagonal_integrable {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) :
    Integrable (fun X => stateKernel σ X X) (configLaw g j) := by
  by_contra h
  have htrace := stateKernel_diagonal_integral hσ
  rw [integral_undef h] at htrace
  exact zero_ne_one htrace

end SFLean.Full.W.THW025
