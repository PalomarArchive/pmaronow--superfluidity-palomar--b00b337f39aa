module

public import SFLean.W.NIX030.SmoothTests
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.NIX030
open SFLean.Full.Operators SFLean.Full.Normal

theorem continuous_bound (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (hf : Continuous f) : ∃ C : ℝ, ∀ Z, ‖f Z‖ ≤ C := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun Z => hC Z (mem_univ Z)⟩

theorem continuous_integrable (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (hf : Continuous f) : Integrable f (torusLaw n L) := by
  haveI := torusLaw_finite n L
  obtain ⟨C, hC⟩ := continuous_bound n L f hf
  exact (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall hC)

theorem integral_coordinateShift (n : ℕ) (L : Length) (g : Configuration n L → ℂ)
    (p : Direction n) (t : ℝ) :
    (∫ Z, g (coordinateShift n L Z p t) ∂torusLaw n L) = ∫ Z, g Z ∂torusLaw n L := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  haveI := torusLaw_finite n L
  haveI := torusLaw_invariant n L
  simpa only [coordinateShift_eq_add] using
    integral_add_right_eq_self g (Pi.single p.1 (Pi.single p.2 (t : AddCircle L.val)))

theorem quotient_integral_transfer (n : ℕ) (L : Length) (f τ : Configuration n L → ℂ)
    (hf : Continuous f)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (p : Direction n) (t : ℝ) :
    (∫ Z, (t⁻¹ • (f (coordinateShift n L Z p t) - f Z)) * τ Z ∂torusLaw n L) =
      ∫ Z, (t⁻¹ • (τ (coordinateShift n L Z p (-t)) - τ Z)) * f Z ∂torusLaw n L := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  obtain ⟨C, hC⟩ := continuous_bound n L f hf
  obtain ⟨D, hD⟩ := test_bound n L τ hτ
  have hτi := test_integrable n L τ hτ
  have hfi := continuous_integrable n L f hf
  have hshift : Continuous (fun Z => f (coordinateShift n L Z p t)) :=
    hf.comp ((coordinateShift_continuous n L p).comp
      (continuous_id.prodMk continuous_const))
  have hsi : Integrable (fun Z => f (coordinateShift n L Z p t) * τ Z) (torusLaw n L) :=
    hτi.bdd_mul hshift.aestronglyMeasurable (.of_forall fun Z => hC _)
  have h0i : Integrable (fun Z => f Z * τ Z) (torusLaw n L) :=
    hτi.bdd_mul hf.aestronglyMeasurable (.of_forall hC)
  have hti : Integrable (fun Z => f Z * τ (coordinateShift n L Z p (-t))) (torusLaw n L) :=
    hfi.mul_bdd ((test_measurable n L τ hτ).comp
      (coordinateShift_preserving n L p (-t)).measurable).aestronglyMeasurable
        (.of_forall fun Z => hD _)
  have he : (∫ Z, f (coordinateShift n L Z p t) * τ Z ∂torusLaw n L) =
      ∫ Z, f Z * τ (coordinateShift n L Z p (-t)) ∂torusLaw n L := by
    rw [← integral_coordinateShift n L (fun Z => f (coordinateShift n L Z p t) * τ Z) p (-t)]
    simp only [coordinateShift_add, neg_add_cancel, coordinateShift_zero]
  have he' : (∫ Z, (f (coordinateShift n L Z p t) - f Z) * τ Z ∂torusLaw n L) =
      ∫ Z, (τ (coordinateShift n L Z p (-t)) - τ Z) * f Z ∂torusLaw n L := by
    simp_rw [sub_mul]
    rw [integral_sub hsi h0i]
    simp_rw [mul_comm (τ _) (f _)]
    rw [integral_sub hti h0i, he]
  simp_rw [smul_mul_assoc, integral_smul]
  exact congrArg (fun z : ℂ => t⁻¹ • z) he'

theorem CoordinateIntegrationByPartsStatement_holds :
    SFLean.Full.Normal.CoordinateIntegrationByPartsStatement := by
  intro n L f K hf τ hτ p
  have hfi := continuous_integrable n L f hf.continuous
  obtain ⟨D, hD⟩ := test_derivative_bound n L τ hτ p
  have hleft : Integrable (fun Z => f Z * torusDerivative n L τ p Z) (torusLaw n L) :=
    hfi.mul_bdd (test_derivative_measurable n L τ hτ p).aestronglyMeasurable (.of_forall hD)
  refine ⟨hleft, sliceDerivative_mul_integrable n L f τ K hf (test_integrable n L τ hτ) p, ?_⟩
  have hforward := slice_quotient_limit n L f τ K hf (test_integrable n L τ hτ) p
  have hreverse := test_reverse_quotient_limit n L τ f hτ hfi p
  simp_rw [quotient_integral_transfer n L f τ hf.continuous hτ p] at hforward
  have he := tendsto_nhds_unique hforward hreverse
  have he' : (∫ Z, sliceDerivative n L f p Z * τ Z ∂torusLaw n L) =
      -(∫ Z, f Z * torusDerivative n L τ p Z ∂torusLaw n L) := by
    simpa only [neg_mul, mul_neg, integral_neg, mul_comm] using he
  simpa only [neg_neg] using (congrArg Neg.neg he').symm

end SFLean.Full.W.NIX030
