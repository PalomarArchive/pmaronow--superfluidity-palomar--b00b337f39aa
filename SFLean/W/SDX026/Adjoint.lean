module

public import SFLean.W.SDX026.Transfer

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SDX026

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

theorem weighted_sector_memLp (B : ColorGeometry X N C) (hB : ColorBounds B)
    (σ : Assignment N C) (g : Lp ℂ 2 (B.law.restrict (colorAllowed B σ))) :
    MemLp ((colorAllowed B σ).indicator (fun x => (colorAmplitude B σ x : ℂ) * g x))
      2 (B.law.restrict (originalAllowed B)) := by
  apply indicator_memLp_transfer hB.2.2.2.2.1 (hB.2.2.2.2.2 σ)
  exact bounded_mul_memLp (Complex.measurable_ofReal.comp (amplitude_measurable B hB σ))
    (complex_amplitude_bounded B hB σ) (Lp.memLp g)

theorem color_adjoint_formula (B : ColorGeometry X N C) (hB : ColorBounds B)
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) (hV : ColorMapFormula B V)
    (g : ColoredLabelled B) :
    ∀ᵐ x ∂B.law.restrict (originalAllowed B),
      V.adjoint g x = ∑ σ : Assignment N C,
        (colorAllowed B σ).indicator (fun y => (colorAmplitude B σ y : ℂ) * g σ y) x := by
  classical
  let q (σ : Assignment N C) : OriginalLabelled B :=
    (weighted_sector_memLp B hB σ (g σ)).toLp _
  have hq (σ : Assignment N C) :
      (fun x => q σ x) =ᵐ[B.law.restrict (originalAllowed B)]
        (colorAllowed B σ).indicator (fun x => (colorAmplitude B σ x : ℂ) * g σ x) :=
    MemLp.coeFn_toLp _
  have heq : V.adjoint g = ∑ σ, q σ := by
    apply ext_inner_left ℂ
    intro f
    rw [V.adjoint_inner_right, PiLp.inner_apply, inner_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [L2.inner_def, L2.inner_def]
    calc
      _ = ∫ x, inner ℂ ((colorAmplitude B σ x : ℂ) *
          (originalAllowed B).indicator (fun y => f y) x) (g σ x)
          ∂B.law.restrict (colorAllowed B σ) := by
        apply integral_congr_ae
        filter_upwards [hV f σ] with x hx
        simpa only [zeroOriginal, Set.indicator] using congrArg (fun z => inner ℂ z (g σ x)) hx
      _ = ∫ x, inner ℂ (f x) ((colorAllowed B σ).indicator
          (fun y => (colorAmplitude B σ y : ℂ) * g σ y) x)
          ∂B.law.restrict (originalAllowed B) :=
        weighted_restrict_inner hB.2.2.2.2.1 (hB.2.2.2.2.2 σ) _ f (g σ)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hq σ] with x hx
        rw [hx]
  rw [heq]
  apply (Lp.coeFn_fun_finsetSum Finset.univ q).trans
  filter_upwards [ae_all_iff.mpr hq] with x hx
  exact Finset.sum_congr rfl (fun σ _ => hx σ)

end SFLean.Full.W.SDX026
