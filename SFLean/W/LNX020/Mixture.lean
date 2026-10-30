module

public import SFLean.Full.NCRI.GainNodes
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LNX020
open SFLean.Full.NCRI

theorem ConditionalMixtureStatement_holds :
    SFLean.Full.NCRI.ConditionalMixtureStatement := by
  intro E _ η κ y CB hη hκ hCB hf hrows
  let := hη
  let := hκ
  have hmeas := hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hmean : Integrable (fun e => ∫ w, |bridgeArea (y e) w| ∂κ e) η := by
    apply (integrable_const CB).mono' hmeas.aestronglyMeasurable
    filter_upwards [hrows] with e he
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    exact he.2
  have hi : Integrable (fun p : E × Path => |bridgeArea (y p.1) p.2|)
      (η.compProd κ) := by
    apply (Measure.integrable_compProd_iff hf.aestronglyMeasurable).2
    refine ⟨hrows.mono (fun _ h => h.1), ?_⟩
    simpa only [Real.norm_eq_abs, abs_abs] using hmean
  refine ⟨hi, ?_⟩
  rw [Measure.integral_compProd hi]
  calc
    _ ≤ ∫ _ : E, CB ∂η :=
      integral_mono_ae hmean (integrable_const CB) (hrows.mono fun _ h => h.2)
    _ = CB * (η univ).toReal := by simp [Measure.real, mul_comm]

end SFLean.Full.W.LNX020
