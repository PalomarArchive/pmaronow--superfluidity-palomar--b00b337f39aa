module

public import SFLean.W.CC01.Dens.Rectangles
public import SFLean.W.LNX034.Marked
public import SFLean.W.LNX035.Exposure
public import SFLean.W.LNX039.Matching
public import SFLean.W.LNX038.BridgeProduct

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.W.CC01.Factor
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

/-- With no legal configuration, the actual marked measure is zero. -/
theorem markedSlab_eq_zero_of_empty (p : Parameters) (hΩ : IsOpen p.Ω)
    (hne : ¬ (configuration p.Ω p.N (side p) (r p)).Nonempty) : markedSlab p = 0 := by
  have hs : ∀ᵐ z ∂markedSlab p, selected p z :=
    SFLean.Full.W.LNX034.markedSlab_selected p hΩ
  have hf : ∀ᵐ z ∂markedSlab p, False := hs.mono fun z hz => hne ⟨z.1.2.2 0, hz.1 0⟩
  apply Measure.measure_univ_eq_zero.mp
  simpa only [ae_iff, not_false_eq_true, ofPred_true] using hf

/-- Finiteness includes both the probability and empty-configuration branches. -/
theorem markedSlab_finite (p : Parameters) (hs : standing p) : IsFiniteMeasure (markedSlab p) := by
  by_cases hne : (configuration p.Ω p.N (side p) (r p)).Nonempty
  · letI := SFLean.Full.W.LNX034.markedSlab_probability p hs hne
    infer_instance
  · rw [markedSlab_eq_zero_of_empty p hs.1.1 hne]
    infer_instance

/-- Rectangles determine every measurable nonnegative joint test. -/
theorem referenceFactorization_at_of_rectangles (p : Parameters) (hs : standing p)
    (νref : Measure (Exposed p))
    (hrect : ∀ U : Set (Exposed p), MeasurableSet U →
      ∀ V : Set (Marked p), MeasurableSet V →
      markedSlab p ((expose p ⁻¹' U) ∩ V) = ∫⁻ E in U, matchingRaw p E V ∂νref) :
    ∀ f : Exposed p × Marked p → ℝ≥0∞, Measurable f →
      (∫⁻ z, f (expose p z,z) ∂markedSlab p) =
        ∫⁻ E, ∫⁻ z, f (E,z) ∂matchingRaw p E ∂νref := by
  letI := markedSlab_finite p hs
  have hR : Measurable (matchingRaw p) := by
    apply Measure.measurable_of_measurable_coe
    exact SFLean.Full.W.LNX039.MatchingBorelStatement_holds p hs
  exact SFLean.Full.W.CC01.Dens.joint_test_identity_of_rectangles (markedSlab p)
    (expose p) (SFLean.Full.W.LNX035.measurable_expose p) νref (matchingRaw p) hR
    (SFLean.Full.W.LNX038.matchingRaw_finite p) hrect

end SFLean.Full.W.CC01.Factor
