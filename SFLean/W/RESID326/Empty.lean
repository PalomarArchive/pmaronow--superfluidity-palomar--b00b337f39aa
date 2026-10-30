module

public import SFLean.W.RESID326.Convolution

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID326
open SFLean.Full.Thermal.Energy

/-- A zero row has zero split products and a zero averaged row. -/
theorem permutation_half_square_of_zero_row {g : Geometry} {h : HeatKernelData g}
    {r t : ℝ} {j : ℕ} {W : Point → ℝ} (X : Config j)
    (hz : ∀ᵐ Y ∂configLaw g j, h.labelled r j W (t/2) X Y = 0) :
    (∀ π : Equiv.Perm (Fin j), Integrable
      (fun Z => h.labelled r j W (t/2) X Z *
        h.labelled r j W (t/2) Z (fun i => X (π i))) (configLaw g j)) ∧
    ENNReal.ofReal ((j.factorial : ℝ)⁻¹) *
      ∑ π : Equiv.Perm (Fin j), ENNReal.ofReal
        (splitKernel g h r j W t X (fun i => X (π i))) =
      ∫⁻ Y, ENNReal.ofReal (‖Contrib.RESID221.boseKernel g h r j W (t/2) X Y‖ ^ 2)
        ∂configLaw g j := by
  have hprod (π : Equiv.Perm (Fin j)) :
      (fun Z => h.labelled r j W (t/2) X Z *
        h.labelled r j W (t/2) Z (fun i => X (π i))) =ᵐ[configLaw g j] 0 := by
    filter_upwards [hz] with Z hZ
    simp only [hZ, zero_mul, Pi.zero_apply]
  have hsplit (π : Equiv.Perm (Fin j)) :
      splitKernel g h r j W t X (fun i => X (π i)) = 0 :=
    integral_eq_zero_of_ae (hprod π)
  have hπ (π : Equiv.Perm (Fin j)) :=
    (THW079.permuteConfig_preserving g π).quasiMeasurePreserving.tendsto_ae.eventually hz
  have hb : Contrib.RESID221.boseKernel g h r j W (t/2) X =ᵐ[configLaw g j] 0 := by
    filter_upwards [ae_all_iff.mpr hπ] with Y hY
    have hY' (π : Equiv.Perm (Fin j)) :
        h.labelled r j W (t/2) X (fun i => Y (π i)) = 0 := hY π
    simp only [Contrib.RESID221.boseKernel, hY', Finset.sum_const_zero, mul_zero,
      Complex.ofReal_zero, Pi.zero_apply]
  refine ⟨fun π => (integrable_zero (Config j) ℝ (configLaw g j)).congr (hprod π).symm, ?_⟩
  simp only [hsplit, ENNReal.ofReal_zero, Finset.sum_const_zero, mul_zero]
  symm
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hb] with Y hY
  simp only [hY, Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    ENNReal.ofReal_zero]

theorem permutation_half_square_of_labelled_empty {g : Geometry} {h : HeatKernelData g}
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h)
    {r t : ℝ} {j : ℕ} {W : Point → ℝ}
    (hr : 0 < r) (hj : 0 < j) (hW : boundedField W) (ht : 0 < t)
    (he : ¬ ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) :
    ∀ᵐ X ∂configLaw g j,
      (∀ π : Equiv.Perm (Fin j), Integrable
        (fun Z => h.labelled r j W (t/2) X Z *
          h.labelled r j W (t/2) Z (fun i => X (π i))) (configLaw g j)) ∧
      ENNReal.ofReal ((j.factorial : ℝ)⁻¹) *
        ∑ π : Equiv.Perm (Fin j), ENNReal.ofReal
          (splitKernel g h r j W t X (fun i => X (π i))) =
        ∫⁻ Y, ENNReal.ofReal (‖Contrib.RESID221.boseKernel g h r j W (t/2) X Y‖ ^ 2)
          ∂configLaw g j := by
  filter_upwards [(hres.2 r j W hr hj hW).2.1 he (t/2) (half_pos ht)] with X hX
  exact permutation_half_square_of_zero_row X hX

end SFLean.Full.W.RESID326
