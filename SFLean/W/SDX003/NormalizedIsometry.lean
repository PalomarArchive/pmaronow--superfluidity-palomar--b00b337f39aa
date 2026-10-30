module

public import SFLean.W.SDX003.ColorNorms

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace SFLean.Full.W.SDX003

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

theorem NormalizedColorIsometryStatement_holds (B : ColorGeometry X N C) :
    SFLean.Full.Thermal.Sandwich.NormalizedColorIsometryStatement B := by
  intro hs hB V A hV hA
  let W : OriginalLabelled B →L[ℂ] ColoredLabelled B := (multiplier A (-1)).comp V
  have hW (f : OriginalLabelled B) (σ : Assignment N C) :
      ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
        (W f σ) x = (normalizedAmplitude B σ x : ℂ) * zeroOriginal B f x := by
    filter_upwards [hA (-1) (V f) σ, hV f σ] with x he hv
    change (multiplier A (-1) (V f) σ) x = _
    rw [he, hv]
    simp only [normalizedAmplitude, neg_one_mul, Complex.ofReal_mul, mul_assoc]
  let U : OriginalLabelled B →ₗᵢ[ℂ] ColoredLabelled B :=
    { toLinearMap := W.toLinearMap
      norm_map' := fun f => normalized_color_norm B hs hB f (W f) (hW f) }
  refine ⟨U, ?_, ?_⟩
  · exact hW
  · apply ContinuousLinearMap.ext
    intro f
    apply PiLp.ext
    intro σ
    apply Lp.ext
    filter_upwards [hA 1 (U f) σ, hW f σ, hV f σ] with x he hw hv
    change (V f σ) x = (multiplier A 1 (U f) σ) x
    change (U f σ) x = _ at hw
    rw [he, hw, hv]
    simp only [one_mul, normalizedAmplitude, Complex.ofReal_mul, mul_assoc]
    have hc : (Real.exp (totalColorLog B x) : ℂ) *
        (Real.exp (-totalColorLog B x) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one]
    rw [← mul_assoc, ← mul_assoc, hc, one_mul]

end SFLean.Full.W.SDX003
