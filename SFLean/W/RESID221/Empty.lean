module

public import SFLean.Full.Contrib.DEDUP12.TraceNodes
public import SFLean.W.ARM24.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID221
open SFLean.Full.Thermal.Energy

/-- The split kernel vanishes off a null set of first endpoints in an empty sector. -/
theorem splitKernel_zero_of_labelled_empty
    (p : Parameters) (hp : parametersValid p) (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hempty : ¬ ∃ u ∈ formDomain p.geometry (radius p) j univ false, ‖u.1‖ = 1) :
    ∀ᵐ X ∂configLaw p.geometry j, ∀ Y,
      splitKernel p.geometry h (radius p) j W p.T⁻¹ X Y = 0 := by
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹ / 2 := half_pos (inv_pos.mpr hp.2.2.2.1)
  have hz := (hres.2 (radius p) j W hr hj hW).2.1 hempty (p.T⁻¹/2) ht
  filter_upwards [hz] with X hX
  intro Y
  apply integral_eq_zero_of_ae
  filter_upwards [hX] with Z hZ
  simp only [hZ, zero_mul, Pi.zero_apply]

theorem permutationTrace_zero_of_labelled_empty
    (p : Parameters) (hp : parametersValid p) (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hempty : ¬ ∃ u ∈ formDomain p.geometry (radius p) j univ false, ‖u.1‖ = 1) :
    Contrib.DEDUP12.permutationTrace p h j W = 0 := by
  have hz (π : Equiv.Perm (Fin j)) :
      (∫⁻ X : Config j, ENNReal.ofReal
        (splitKernel p.geometry h (radius p) j W p.T⁻¹ X (fun i => X (π i)))
        ∂configLaw p.geometry j) = 0 := by
    calc
      _ = ∫⁻ _ : Config j, 0 ∂configLaw p.geometry j := by
        apply lintegral_congr_ae
        filter_upwards [splitKernel_zero_of_labelled_empty p hp h hres j hj W hW hempty]
          with X hX
        rw [hX, ENNReal.ofReal_zero]
      _ = 0 := lintegral_zero
  simp only [Contrib.DEDUP12.permutationTrace, hz, Finset.sum_const_zero, mul_zero]

/-- Empty labelled sectors of the exact trace identity require no further kernel facts. -/
theorem symmetricMinmaxTrace_of_labelled_empty
    (p : Parameters) (hp : parametersValid p) (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hempty : ¬ ∃ u ∈ formDomain p.geometry (radius p) j univ false, ‖u.1‖ = 1) :
    partition p j W = Contrib.DEDUP12.permutationTrace p h j W := by
  have hs : ¬ nonzeroSector p.geometry (radius p) j := by
    rintro ⟨u, hu, hn⟩
    exact hempty ⟨u, bosonicDomain_subset_labelled _ _ _ _ hu, hn⟩
  rw [ARM24.partition_zero_of_empty p (Nat.ne_of_gt hj) hs W,
    permutationTrace_zero_of_labelled_empty p hp h hres j hj W hW hempty]

end SFLean.Full.W.RESID221
