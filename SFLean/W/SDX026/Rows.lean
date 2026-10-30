module

public import SFLean.W.SDX026.Transfer

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SDX026

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {s t : Set Y}

theorem supported_row_transfer (hs : MeasurableSet s) (ht : MeasurableSet t)
    (a : Y → ℝ) (k : Y → Y → ℝ) (f u v : Y → ℂ)
    (hu : u =ᵐ[μ.restrict t] fun y => (a y : ℂ) * s.indicator f y)
    (hk : ∀ᵐ x ∂μ.restrict t,
      Integrable (fun y => (k x y : ℂ) * u y) (μ.restrict t) ∧
        v x = ∫ y, (k x y : ℂ) * u y ∂μ.restrict t) :
    ∀ᵐ x ∂μ.restrict s,
      Integrable (fun y => (((t ×ˢ t).indicator
        (fun z => a z.1 * a z.2 * k z.1 z.2)) (x, y) : ℂ) * f y) (μ.restrict s) ∧
      t.indicator (fun z => (a z : ℂ) * v z) x =
        ∫ y, (((t ×ˢ t).indicator (fun z => a z.1 * a z.2 * k z.1 z.2))
          (x, y) : ℂ) * f y ∂μ.restrict s := by
  classical
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' ht).1 hk)] with x hx
  by_cases hxt : x ∈ t
  · have hx' := hx hxt
    let F : Y → ℂ := fun y => (k x y : ℂ) * (a y : ℂ) * f y
    have hF : (fun y => (k x y : ℂ) * u y) =ᵐ[μ.restrict t] s.indicator F := by
      filter_upwards [hu] with y hy
      by_cases hys : y ∈ s <;> simp [hy, F, hys, mul_assoc]
    have hFi : Integrable (t.indicator F) (μ.restrict s) :=
      (integrable_indicator_swap hs ht F).1 (hx'.1.congr hF)
    have heq : (fun y => (((t ×ˢ t).indicator
        (fun z => a z.1 * a z.2 * k z.1 z.2)) (x, y) : ℂ) * f y) =
        (fun y => (a x : ℂ) * t.indicator F y) := by
      funext y
      by_cases hyt : y ∈ t <;>
        simp [Set.indicator, mem_prod, hxt, hyt, F, Complex.ofReal_mul,
          mul_assoc, mul_comm, mul_left_comm]
    rw [heq]
    refine ⟨hFi.const_mul _, ?_⟩
    rw [Set.indicator_of_mem hxt, integral_const_mul, hx'.2,
      integral_congr_ae hF, integral_indicator_swap hs ht F]
  · have heq : (fun y => (((t ×ˢ t).indicator
        (fun z => a z.1 * a z.2 * k z.1 z.2)) (x, y) : ℂ) * f y) = 0 := by
      funext y
      simp [Set.indicator, mem_prod, hxt]
    rw [heq]
    simp [hxt]

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

def colorKernelTerm (B : ColorGeometry X N C)
    (k : Assignment N C → Configuration X N → Configuration X N → ℝ)
    (σ : Assignment N C) (x y : Configuration X N) : ℝ :=
  ((colorAllowed B σ ×ˢ colorAllowed B σ).indicator
    (fun z => colorAmplitude B σ z.1 * colorAmplitude B σ z.2 * k σ z.1 z.2)) (x, y)

theorem expanded_kernel_sum (B : ColorGeometry X N C)
    (k : Assignment N C → Configuration X N → Configuration X N → ℝ)
    (x y : Configuration X N) :
    expandedColorKernel B k x y = ∑ σ, colorKernelTerm B k σ x y := by
  classical
  simp [expandedColorKernel, colorKernelTerm, Set.indicator, mem_prod]

theorem sector_row_expansion (B : ColorGeometry X N C) (hB : ColorBounds B)
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) (hV : ColorMapFormula B V)
    (σ : Assignment N C)
    (T : Lp ℂ 2 (B.law.restrict (colorAllowed B σ)) →L[ℂ]
      Lp ℂ 2 (B.law.restrict (colorAllowed B σ)))
    (k : Assignment N C → Configuration X N → Configuration X N → ℝ)
    (hT : RealKernelRepresents (B.law.restrict (colorAllowed B σ)) T (k σ))
    (f : OriginalLabelled B) :
    ∀ᵐ x ∂B.law.restrict (originalAllowed B),
      Integrable (fun y => (colorKernelTerm B k σ x y : ℂ) * f y)
        (B.law.restrict (originalAllowed B)) ∧
      (colorAllowed B σ).indicator (fun z => (colorAmplitude B σ z : ℂ) * T (V f σ) z) x =
        ∫ y, (colorKernelTerm B k σ x y : ℂ) * f y
          ∂B.law.restrict (originalAllowed B) := by
  apply supported_row_transfer hB.2.2.2.2.1 (hB.2.2.2.2.2 σ)
    (colorAmplitude B σ) (k σ) f (V f σ) (T (V f σ))
  · filter_upwards [hV f σ] with x hx
    simpa only [zeroOriginal, Set.indicator] using hx
  · exact hT.2 (V f σ)

end SFLean.Full.W.SDX026
