module

public import SFLean.Full.Contrib.FKP.FreeEnergy
public import OAI.Analysis.HardSphere.Geometry.NormSqIntegral

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators

namespace SFLean.Full.W.FKP

/-- Reflection in a measurable survival set preserves the pointwise absolute value. -/
theorem indicator_reflection_norm_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Set Ω) (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    ‖(2 : ℂ) • ((Lp.memLp f).indicator hS).toLp (S.indicator f) - f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub
    ((2 : ℂ) • ((Lp.memLp f).indicator hS).toLp (S.indicator f)) f,
    Lp.coeFn_smul (2 : ℂ) (((Lp.memLp f).indicator hS).toLp (S.indicator f)),
    ((Lp.memLp f).indicator hS).coeFn_toLp] with ω hsub hsmul hind
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hind]
  by_cases h : ω ∈ S
  · simp only [indicator_of_mem h, smul_eq_mul]
    convert le_refl ‖f ω‖ using 1
    congr 1
    ring
  · simp only [indicator_of_notMem h, smul_zero, zero_sub, norm_neg, le_refl]

/-- The deficit comparison needs no geometry of the survival event. -/
theorem endpoint_deficit_le_twice_killed
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e₀ e₁ : H →ₗᵢ[ℂ] K) (M : K →L[ℂ] K)
    (hM : ∀ v : K, ‖(2 : ℂ) • M v - v‖ ≤ ‖v‖) (u : H) :
    ‖u‖ ^ 2 - (inner ℂ u (e₀.toContinuousLinearMap.adjoint (e₁ u))).re ≤
      2 * (‖u‖ ^ 2 -
        (inner ℂ u (e₀.toContinuousLinearMap.adjoint (M (e₁ u)))).re) := by
  have h := re_inner_le_norm (𝕜 := ℂ) (e₀ u) ((2 : ℂ) • M (e₁ u) - e₁ u)
  have hb := hM (e₁ u)
  have hi₀ : inner ℂ (e₀ u) (e₁ u) =
      inner ℂ u (e₀.toContinuousLinearMap.adjoint (e₁ u)) :=
    (e₀.toContinuousLinearMap.adjoint_inner_right u (e₁ u)).symm
  have hi₁ : inner ℂ (e₀ u) (M (e₁ u)) =
      inner ℂ u (e₀.toContinuousLinearMap.adjoint (M (e₁ u))) :=
    (e₀.toContinuousLinearMap.adjoint_inner_right u (M (e₁ u))).symm
  rw [inner_sub_right, inner_smul_right, hi₀, hi₁] at h
  change ((2 : ℂ) * inner ℂ u (e₀.toContinuousLinearMap.adjoint (M (e₁ u))) -
    inner ℂ u (e₀.toContinuousLinearMap.adjoint (e₁ u))).re ≤ _ at h
  rw [Complex.sub_re, Complex.mul_re] at h
  norm_num at h
  simp only [LinearIsometry.norm_map] at h hb
  have hmul := mul_le_mul_of_nonneg_left hb (norm_nonneg u)
  nlinarith

end SFLean.Full.W.FKP
