module

public import SFLean.Full.Contrib.BHYP.FeynmanKac
public import Mathlib

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK21S

open Contrib.BHYP

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem l2_integral_sq (g : Lp ℂ 2 μ) :
    (∫ x, ‖g x‖^2 ∂μ) = ‖g‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re]
  · congr 1
    ext x
    simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]
  · exact L2.integrable_inner g g

theorem weighted_fst_square_integrable (q : X × X → ℝ) (hq : Measurable q)
    (hq0 : ∀ z, 0 ≤ q z) (C : ℝ) (hb : ∀ z, q z ≤ C) (g : Lp ℂ 2 μ) :
    Integrable (fun z : X × X => q z * ‖g z.1‖^2) (μ.prod μ) := by
  have hi : Integrable (fun z : X × X => ‖g z.1‖^2) (μ.prod μ) := by
    simpa only [mul_one] using
      ((Lp.memLp g).norm.integrable_sq.mul_prod (integrable_const (1 : ℝ)))
  exact hi.bdd_mul hq.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa only [Real.norm_of_nonneg (hq0 z)] using hb z)

theorem weighted_fst_square (q : X × X → ℝ) (hq : Measurable q)
    (hq0 : ∀ z, 0 ≤ q z) (C : ℝ) (hb : ∀ z, q z ≤ C)
    (hrow : ∀ x, (∫ y, q (x,y) ∂μ) = 1) (g : Lp ℂ 2 μ) :
    (∫ z : X × X, q z * ‖g z.1‖^2 ∂μ.prod μ) = ‖g‖^2 := by
  rw [integral_prod _ (weighted_fst_square_integrable μ q hq hq0 C hb g)]
  simp_rw [integral_mul_const, hrow, one_mul]
  exact l2_integral_sq μ g

theorem schur_pairing_bound (q : X × X → ℝ) (hq : Measurable q)
    (hq0 : ∀ z, 0 ≤ q z) (C : ℝ) (hb : ∀ z, q z ≤ C)
    (hrow : ∀ x, (∫ y, q (x,y) ∂μ) = 1)
    (hcol : ∀ y, (∫ x, q (x,y) ∂μ) = 1)
    (b : ℝ) (hb0 : 0 ≤ b) (K : X → X → ℂ)
    (hK : ∀ x y, ‖K x y‖ ≤ b * q (x,y))
    (f g : Lp ℂ 2 μ) (hI : Integrable (kernelPair μ K f g) (μ.prod μ)) :
    ‖∫ z, kernelPair μ K f g z ∂μ.prod μ‖ ≤ b * ‖f‖ * ‖g‖ := by
  let A (z : X × X) : ℝ := Real.sqrt (q z) * ‖g z.1‖
  let B (z : X × X) : ℝ := Real.sqrt (q z) * ‖f z.2‖
  have hA : Measurable A :=
    (Real.continuous_sqrt.measurable.comp hq).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst).norm
  have hB : Measurable B :=
    (Real.continuous_sqrt.measurable.comp hq).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).norm
  have hA2 (z : X × X) : A z ^ 2 = q z * ‖g z.1‖^2 := by
    dsimp [A]
    rw [mul_pow, Real.sq_sqrt (hq0 z)]
  have hB2 (z : X × X) : B z ^ 2 = q z * ‖f z.2‖^2 := by
    dsimp [B]
    rw [mul_pow, Real.sq_sqrt (hq0 z)]
  have hAmem : MemLp A 2 (μ.prod μ) := by
    apply (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr
    simp_rw [hA2]
    exact weighted_fst_square_integrable μ q hq hq0 C hb g
  have hBmem : MemLp B 2 (μ.prod μ) := by
    apply (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr
    simp_rw [hB2]
    simpa [Function.comp_def] using
      (weighted_fst_square_integrable μ (q ∘ Prod.swap) (hq.comp measurable_swap)
        (fun z => hq0 z.swap) C (fun z => hb z.swap) f).swap
  have hAn : (∫ z, A z ^ 2 ∂μ.prod μ) = ‖g‖^2 := by
    simp_rw [hA2]
    exact weighted_fst_square μ q hq hq0 C hb hrow g
  have hBn : (∫ z, B z ^ 2 ∂μ.prod μ) = ‖f‖^2 := by
    simp_rw [hB2]
    rw [integral_prod_symm _ (by
      simpa only [hB2] using hBmem.integrable_sq)]
    simp_rw [integral_mul_const, hcol, one_mul]
    exact l2_integral_sq μ f
  have hcs : (∫ z, A z * B z ∂μ.prod μ) ≤ ‖g‖ * ‖f‖ := by
    have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa only [ENNReal.ofReal_ofNat] using hAmem)
      (by simpa only [ENNReal.ofReal_ofNat] using hBmem)
    have hAn0 (z) : 0 ≤ A z := by dsimp [A]; positivity
    have hBn0 (z) : 0 ≤ B z := by dsimp [B]; positivity
    simp_rw [Real.norm_of_nonneg (hAn0 _), Real.norm_of_nonneg (hBn0 _),
      Real.rpow_two, hAn, hBn, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_norm] at hh
    exact hh
  have hAB (z : X × X) : A z * B z = q z * ‖g z.1‖ * ‖f z.2‖ := by
    dsimp [A, B]
    calc
      _ = (Real.sqrt (q z))^2 * ‖g z.1‖ * ‖f z.2‖ := by ring
      _ = _ := by rw [Real.sq_sqrt (hq0 z)]
  calc
    _ ≤ ∫ z, b * (A z * B z) ∂μ.prod μ := by
      apply (norm_integral_le_integral_norm _).trans
      apply integral_mono_ae hI.norm (hAmem.integrable_mul hBmem |>.const_mul b)
      apply ae_of_all
      intro z
      simp only [kernelPair, norm_mul, norm_star, Pi.mul_apply]
      rw [hAB]
      calc
        _ ≤ ‖g z.1‖ * (b * q z) * ‖f z.2‖ := by
          gcongr
          exact hK z.1 z.2
        _ = _ := by ring
    _ = b * (∫ z, A z * B z ∂μ.prod μ) := integral_const_mul _ _
    _ ≤ b * (‖g‖ * ‖f‖) := mul_le_mul_of_nonneg_left hcs hb0
    _ = _ := by ring

end SFLean.Full.W.UFK21S
