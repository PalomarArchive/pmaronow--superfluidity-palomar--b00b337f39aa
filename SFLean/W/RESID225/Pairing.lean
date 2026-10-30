module

public import SFLean.W.RESID225.ColorSlices

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID225

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.AFD3301 SFLean.Full.W.DEDUP16 SFLean.Full.W.THW071

theorem colorField_kernel {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) {σ : State g J} (hσ : spectralStateValid σ)
    (j : Fin (J+1)) {w : ℝ} (hw : 0 < w) {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J)) :
    ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
      fieldKernel (ν := Measure.count.prod (configLaw g b)) (colorField σ m j w F) (X,Y) =
        (∫ Z, sectorKernel σ m j.val (F (X,Z)) (F (Y,Z)) ∂configLaw g b) / (w : ℂ) := by
  have hc : 0 ≤ (Nat.choose J j.val : ℝ) / w :=
    div_nonneg (Nat.cast_nonneg _) hw.le
  have hk := coordinateStateField_kernel hF hσ hc
    (colorFactor_continuous hm (firstLabels J j.val)).measurable
    (fun X => (sq_le_one_iff_abs_le_one _).mpr (colorFactor_abs_le_one hm _ X))
  filter_upwards [hk] with X hX
  filter_upwards [hX] with Y hY
  rw [show fieldKernel (ν := Measure.count.prod (configLaw g b))
    (colorField σ m j w F) (X,Y) = _ from hY, ← integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro Z
  simp only [sectorKernel, colorFactor_firstLabels, Complex.ofReal_div,
    Complex.ofReal_natCast]
  ring

theorem ColorSlicePairingStatement_holds :
    SFLean.Full.Contrib.DEDUP16.ColorSlicePairingStatement := by
  intro g J a b O m hm σ hσ _hk j w hw F hF ι ρ hρ hrel u v
  have := THX002.configLaw_sigmaFinite g b
  have he : ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
      stateKernel ρ X Y = fieldKernel (ν := Measure.count.prod (configLaw g b))
        (colorField σ m j w F) (X,Y) := by
    filter_upwards [hrel, colorField_kernel hm hσ j hw hF] with X hrX hkX
    filter_upwards [hrX, hkX] with Y hrY hkY
    exact hrY.2.trans hkY.symm
  rw [statePair_of_fieldKernel hρ (colorField_measurable hm σ j w hF.measurable)
    (colorField_memLp hm hσ j hw hF) he]
  apply integral_congr_ae
  filter_upwards [colorField_slice_eq hm hσ j hw hF ι] with z hz
  rw [hz]

end SFLean.Full.W.RESID225
