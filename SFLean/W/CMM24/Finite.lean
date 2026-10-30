module

public import SFLean.W.CMM24.Bounds
public import SFLean.W.CMM24.LoopNormalization

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM24

open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.CMM24
open SFLean.Full.Thermal.Sandwich SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Start)

theorem halfSquare_ne_top (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W) (u : ℝ) (hu : 0 ≤ u) :
    halfSquare a W u ≠ ⊤ := by
  have hfinite (σ : Assignment a.q.N (a.nstar + 1)) :
      sectorLaw a σ Set.univ ≠ ⊤ := by
    let := sectorLaw_finite a ha σ
    exact measure_ne_top _ _
  unfold halfSquare
  apply ENNReal.sum_ne_top.mpr
  intro σ _
  let C : ℝ≥0∞ := ENNReal.ofReal ((symmetricBound a u σ).toReal ^ 2)
  let B : ℝ≥0∞ := ∑ τ : Assignment a.q.N (a.nstar + 1),
    sectorLaw a τ Set.univ * C
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.mpr fun τ _ =>
    ENNReal.mul_ne_top (hfinite τ) ENNReal.ofReal_ne_top
  have hpoint (τ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
      ENNReal.ofReal
        (‖((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ)‖ ^ 2) ≤ C := by
    apply ENNReal.ofReal_le_ofReal
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg
    exact ENNReal.toReal_mono (symmetricBound_ne_top a u σ)
      (symmetricMixedKernel_uniform_bound a W hW u hu σ τ X Y)
  apply ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (hfinite σ) hB)
  calc
    _ ≤ ∫⁻ _X, B ∂sectorLaw a σ := by
      apply lintegral_mono
      intro X
      apply Finset.sum_le_sum
      intro τ _
      calc
        _ ≤ ∫⁻ _Y, C ∂sectorLaw a τ := lintegral_mono fun Y => hpoint τ X Y
        _ = _ := by rw [lintegral_const, mul_comm]
    _ = _ := by rw [lintegral_const, mul_comm]

theorem coloredLoop_ne_top_of_convolution
    (hconvolution : MixedHalfConvolutionStatement)
    (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W) : coloredLoop a W ≠ ⊤ := by
  rw [coloredLoop_eq_diagonal, hconvolution a ha W hW]
  apply halfSquare_ne_top a ha W hW
  have hT : 0 < a.q.T := ha.2.1.2.2.2.2.2.1
  exact (half_pos (inv_pos.mpr hT)).le

end SFLean.Full.W.CMM24
