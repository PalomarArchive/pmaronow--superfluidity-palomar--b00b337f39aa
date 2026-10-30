module

public import SFLean.W.RESID321.Bridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID321
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID321

theorem NativeBridgeRowSquareStatement_of_convolution
    (h : NativeBridgeHalfConvolutionStatement) : NativeBridgeRowSquareStatement := by
  intro g hg O hO hfinite s
  filter_upwards [h g hg O hO hfinite s] with X hX
  obtain ⟨hmass, hconv⟩ := hX
  have hm : AEStronglyMeasurable (nativeHalfRow g O s X) (configLaw g 1) := by
    have hm' := (Complex.measurable_ofReal.comp_aemeasurable
      hmass.ennreal_toReal).aestronglyMeasurable
    convert hm' using 1
    funext Y
    exact nativeHalfRow_eq g O s X Y
  have hsq : (∫⁻ Y, ENNReal.ofReal (‖nativeHalfRow g O s X Y‖ ^ 2) ∂configLaw g 1) =
      (physicalRegion g ∩ nativeRegion g O).indicator
        (SFLean.Full.Contrib.ACAL17.killedDiagonal g (nativeRegion g O) s) (X 0) := by
    simpa only [nativeHalfRow_norm_sq] using hconv
  have hfin : (∫⁻ Y, ENNReal.ofReal (‖nativeHalfRow g O s X Y‖ ^ 2)
      ∂configLaw g 1) < ⊤ := by
    rw [hsq]
    by_cases hx : X 0 ∈ physicalRegion g ∩ nativeRegion g O
    · rw [indicator_of_mem hx]
      exact lt_top_iff_ne_top.mpr (ACAL17.killedDiagonal_ne_top _ _ _ _)
    · rw [indicator_of_notMem hx]
      exact ENNReal.zero_lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr ⟨hm.norm.pow 2, ?_⟩, hsq⟩
  exact (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun Y => sq_nonneg ‖nativeHalfRow g O s X Y‖))).mpr hfin

end SFLean.Full.W.RESID321
