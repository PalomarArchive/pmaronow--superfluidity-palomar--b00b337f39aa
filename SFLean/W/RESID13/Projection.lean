module

public import SFLean.W.RESID13.GramDiagonal
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID13

theorem projection_withDensity
    {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]
    (η : Measure Y) (e : X × Z ≃ᵐ Y) (he : MeasurePreserving e (μ.prod ν) η)
    (F : Y → ℝ≥0∞) (hF : Measurable F) :
    Measure.map (fun y => (e.symm y).1) (η.withDensity F) =
      μ.withDensity (fun x => ∫⁻ z, F (e (x,z)) ∂ν) := by
  have hp : Measurable (fun y => (e.symm y).1) := measurable_fst.comp e.symm.measurable
  ext s hs
  rw [Measure.map_apply hp hs, withDensity_apply _ (hp hs), withDensity_apply _ hs]
  calc
    _ = ∫⁻ y, ((fun y => (e.symm y).1) ⁻¹' s).indicator F y ∂η :=
      (lintegral_indicator (hp hs) F).symm
    _ = ∫⁻ p : X × Z, ((fun y => (e.symm y).1) ⁻¹' s).indicator F (e p)
        ∂μ.prod ν := (he.lintegral_comp (hF.indicator (hp hs))).symm
    _ = ∫⁻ x, ∫⁻ z, ((fun y => (e.symm y).1) ⁻¹' s).indicator F (e (x,z)) ∂ν ∂μ :=
      lintegral_prod _ ((hF.indicator (hp hs)).comp e.measurable).aemeasurable
    _ = ∫⁻ x, s.indicator (fun x => ∫⁻ z, F (e (x,z)) ∂ν) x ∂μ := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ s <;> simp [hx]
    _ = _ := lintegral_indicator hs _

end SFLean.Full.W.RESID13
