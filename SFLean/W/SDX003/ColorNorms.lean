module

public import SFLean.Full.Thermal.Sandwich.Colors
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace SFLean.Full.W.SDX003

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

def normalizedAmplitude (B : ColorGeometry X N C) (σ : Assignment N C)
    (x : Configuration X N) : ℝ :=
  Real.exp (-totalColorLog B x) * colorAmplitude B σ x

theorem colorAllowed_of_amplitude_ne_zero (B : ColorGeometry X N C)
    (hB : ColorBounds B) (σ : Assignment N C) (x : Configuration X N)
    (hx : x ∈ originalAllowed B) (ha : colorAmplitude B σ x ≠ 0) :
    x ∈ colorAllowed B σ := by
  classical
  refine ⟨fun i _ => hx.1 i, fun i j hij _ _ => hx.2 i j hij, ?_⟩
  intro i n hi
  by_contra hn
  apply ha
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi, hB.2.2.2.1 n (x i) hn]

theorem normalizedAmplitude_sq_sum (B : ColorGeometry X N C)
    (hs : SquaredColorNormStatement B) (hw : ∀ n, 0 ≤ B.weight n)
    (x : Configuration X N) :
    (∑ σ : Assignment N C, normalizedAmplitude B σ x ^ 2) = 1 := by
  simp only [normalizedAmplitude, mul_pow]
  rw [← Finset.mul_sum, hs hw x, ← Real.exp_nat_mul, ← Real.exp_add]
  convert Real.exp_zero using 1
  congr 1
  ring

theorem lp_two_enorm_sq {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f : Lp ℂ 2 μ) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa only [Lp.enorm_def, NNReal.coe_ofNat, ENNReal.coe_ofNat,
    ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (Lp.aestronglyMeasurable f))

theorem sum_enorm_mul_sq {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : (∑ i, a i ^ 2) = 1) (z : ℂ) :
    (∑ i, ‖(a i : ℂ) * z‖ₑ ^ 2) = ‖z‖ₑ ^ 2 := by
  simp only [enorm_mul, mul_pow, ← Finset.sum_mul]
  have h : (∑ i, ‖(a i : ℂ)‖ₑ ^ 2) = 1 := by
    simp_rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (a i)), ha]
    simp
  rw [h, one_mul]

theorem measurable_normalizedAmplitude (B : ColorGeometry X N C)
    (hB : ColorBounds B) (σ : Assignment N C) :
    Measurable (normalizedAmplitude B σ) := by
  classical
  have hc (i : Fin N) (n : Fin C) :
      Measurable (fun x : Configuration X N => B.cutoff n (x i)) :=
    (hB.2.1 n).comp (measurable_pi_apply i)
  have hl (i : Fin N) : Measurable (fun x : Configuration X N => colorLog B (x i)) := by
    apply Measurable.const_mul
    apply Measurable.log
    apply Measurable.const_add
    exact Finset.measurable_fun_sum _ (fun n _ => (hc i n).pow_const 2 |>.const_mul _)
  have ht : Measurable (totalColorLog B) :=
    Finset.measurable_fun_sum _ (fun i _ => hl i)
  have ha : Measurable (colorAmplitude B σ) := by
    apply Finset.measurable_fun_prod
    intro i _
    cases hi : σ i with
    | none => exact measurable_const
    | some n => exact (hc i n).const_mul _
  exact ht.neg.exp.mul ha

theorem normalized_component_lintegral (B : ColorGeometry X N C) (hB : ColorBounds B)
    (f : OriginalLabelled B) (σ : Assignment N C)
    (g : Lp ℂ 2 (B.law.restrict (colorAllowed B σ)))
    (hg : ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      g x = (normalizedAmplitude B σ x : ℂ) * zeroOriginal B f x) :
    ‖g‖ₑ ^ 2 = ∫⁻ x, ‖(normalizedAmplitude B σ x : ℂ) * f x‖ₑ ^ 2
      ∂B.law.restrict (originalAllowed B) := by
  classical
  have ho := hB.2.2.2.2.1
  have hc := hB.2.2.2.2.2 σ
  rw [lp_two_enorm_sq]
  calc
    (∫⁻ x, ‖g x‖ₑ ^ 2 ∂B.law.restrict (colorAllowed B σ)) =
        ∫⁻ x, ‖(normalizedAmplitude B σ x : ℂ) * zeroOriginal B f x‖ₑ ^ 2
          ∂B.law.restrict (colorAllowed B σ) :=
      lintegral_congr_ae (hg.mono (fun x hx => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hx))
    _ = ∫⁻ x, ‖(normalizedAmplitude B σ x : ℂ) * zeroOriginal B f x‖ₑ ^ 2
          ∂B.law := by
      rw [← lintegral_indicator hc]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ colorAllowed B σ
      · simp [hx]
      · have hz : (normalizedAmplitude B σ x : ℂ) * zeroOriginal B f x = 0 := by
          by_cases ho' : x ∈ originalAllowed B
          · have ha : colorAmplitude B σ x = 0 := by
              by_contra hn
              exact hx (colorAllowed_of_amplitude_ne_zero B hB σ x ho' hn)
            simp [normalizedAmplitude, ha]
          · simp [zeroOriginal, ho']
        simp [hx, hz]
    _ = ∫⁻ x, ‖(normalizedAmplitude B σ x : ℂ) * f x‖ₑ ^ 2
          ∂B.law.restrict (originalAllowed B) := by
      rw [← lintegral_indicator ho]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ originalAllowed B <;> simp [zeroOriginal, hx]

theorem normalized_color_norm (B : ColorGeometry X N C)
    (hs : SquaredColorNormStatement B) (hB : ColorBounds B)
    (f : OriginalLabelled B) (g : ColoredLabelled B)
    (hg : ∀ σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      (g σ) x = (normalizedAmplitude B σ x : ℂ) * zeroOriginal B f x) :
    ‖g‖ = ‖f‖ := by
  classical
  have hp : ‖g‖ₑ ^ 2 = ∑ σ, ‖g σ‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [PiLp.norm_sq_eq_of_L2,
      ENNReal.ofReal_sum_of_nonneg (fun σ _ => sq_nonneg ‖g σ‖)]
  have hm (σ : Assignment N C) : AEMeasurable
      (fun x => ‖(normalizedAmplitude B σ x : ℂ) * f x‖ₑ ^ 2)
      (B.law.restrict (originalAllowed B)) := by
    exact (((measurable_normalizedAmplitude B hB σ).complex_ofReal.aemeasurable).mul
      (Lp.aestronglyMeasurable f).aemeasurable).enorm.pow_const 2
  have he : ‖g‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
    rw [hp]
    simp_rw [normalized_component_lintegral B hB f _ _ (hg _)]
    rw [← lintegral_finsetSum' _ (fun σ _ => hm σ)]
    simp_rw [sum_enorm_mul_sq _ (normalizedAmplitude_sq_sum B hs hB.1 _)]
    exact (lp_two_enorm_sq _ f).symm
  have hr : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
    simpa using congrArg ENNReal.toReal he
  nlinarith [norm_nonneg g, norm_nonneg f]

end SFLean.Full.W.SDX003
