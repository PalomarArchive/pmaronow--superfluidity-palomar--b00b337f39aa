module

public import SFLean.W.CCAL68.Projection

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL68
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW018

/-- Finite Bose averaging of the individual Gram products equals the square
norm of the projected row. The factorial occurs exactly once. -/
theorem permutation_gram_trace (g : Geometry) (j : ℕ)
    (f : Config j → Scalar g j) (hf : StronglyMeasurable f)
    (a : Equiv.Perm (Fin j) → Config j → ℝ)
    (ha : ∀ π, ∀ᵐ X ∂configLaw g j,
      a π X = (inner ℂ (f X) (reindexScalar g j π (f X))).re ∧
      0 ≤ (inner ℂ (f X) (reindexScalar g j π (f X))).re) :
    ENNReal.ofReal ((Nat.factorial j : ℝ)⁻¹) *
        ∑ π : Equiv.Perm (Fin j), ∫⁻ X, ENNReal.ofReal (a π X) ∂configLaw g j =
      ∫⁻ X, ENNReal.ofReal (‖symmetrizeScalar g j (f X)‖ ^ 2) ∂configLaw g j := by
  have hm (π : Equiv.Perm (Fin j)) :
      Measurable (fun X => ENNReal.ofReal
        ((inner ℂ (f X) (reindexScalar g j π (f X))).re)) :=
    (Complex.continuous_re.comp_stronglyMeasurable
      (hf.inner (𝕜 := ℂ)
        ((reindexScalar g j π).continuous.comp_stronglyMeasurable hf))).measurable.ennreal_ofReal
  calc
    _ = ENNReal.ofReal ((Nat.factorial j : ℝ)⁻¹) *
        ∑ π : Equiv.Perm (Fin j), ∫⁻ X, ENNReal.ofReal
          ((inner ℂ (f X) (reindexScalar g j π (f X))).re) ∂configLaw g j := by
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      apply lintegral_congr_ae
      filter_upwards [ha π] with X hX
      rw [hX.1]
    _ = ∫⁻ X, ENNReal.ofReal ((Nat.factorial j : ℝ)⁻¹) *
        ∑ π : Equiv.Perm (Fin j), ENNReal.ofReal
          ((inner ℂ (f X) (reindexScalar g j π (f X))).re) ∂configLaw g j := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum _ (fun π _ => hm π)]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr ha] with X hX
      exact (symmetrizeScalar_ennreal g j (f X) (fun π => (hX π).2)).symm

end SFLean.Full.W.CCAL68
