module

public import SFLean.W.NIX038.CoordinateCalculus

@[expose] public section

/-! Construct weak-gradient witnesses and apply them to the normalized orbital. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.NIX038
open SFLean.Full.Operators SFLean.Full.Normal

/-- Real Lipschitz functions have L² distributional gradients for the named torus law. -/
theorem real_lipschitz_hasWeakGradient {n : ℕ} {L : Length} {K : ℝ≥0}
    {f : Configuration n L → ℝ} (hf : LipschitzWith K f) :
    ∃ g, HasWeakGradient n L (fun Z => (f Z : ℂ)) g := by
  letI : BorelSpace (Configuration n L) := Pi.borelSpace
  letI := torusLaw_finite n L
  have hg (p : Direction n) := realLineDerivative_memLp hf p
  refine ⟨fun p => (hg p).toLp (fun Z => (realLineDerivative f p Z : ℂ)), ?_⟩
  refine ⟨(Complex.continuous_ofReal.comp hf.continuous).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  intro τ hτ p
  have ht : Continuous τ := OAI.HardSphere.continuous_of_continuous_lift hτ.continuous
  have hd : Continuous (torusDerivative n L τ p) :=
    OAI.HardSphere.continuous_coordDerivative hτ p
  have hiA : Integrable (fun Z => (f Z : ℂ) * torusDerivative n L τ p Z) (torusLaw n L) :=
    ((Complex.continuous_ofReal.comp hf.continuous).mul hd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiB : Integrable (fun Z => (realLineDerivative f p Z : ℂ) * τ Z) (torusLaw n L) :=
    (hg p).integrable_mul (ht.memLp_of_hasCompactSupport
      (p := 2) (HasCompactSupport.of_compactSpace _))
  have he : (∫ Z, (f Z : ℂ) * torusDerivative n L τ p Z ∂torusLaw n L) =
      -(∫ Z, (realLineDerivative f p Z : ℂ) * τ Z ∂torusLaw n L) := by
    apply Complex.ext
    · have h := real_torus_integration_by_parts hf hτ p Complex.reCLM
      rw [Complex.neg_re]
      change Complex.reCLM (∫ Z, (f Z : ℂ) * torusDerivative n L τ p Z ∂torusLaw n L) =
        -Complex.reCLM (∫ Z, (realLineDerivative f p Z : ℂ) * τ Z ∂torusLaw n L)
      rw [← Complex.reCLM.integral_comp_comm hiA, ← Complex.reCLM.integral_comp_comm hiB]
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.reCLM_apply] using h
    · have h := real_torus_integration_by_parts hf hτ p Complex.imCLM
      rw [Complex.neg_im]
      change Complex.imCLM (∫ Z, (f Z : ℂ) * torusDerivative n L τ p Z ∂torusLaw n L) =
        -Complex.imCLM (∫ Z, (realLineDerivative f p Z : ℂ) * τ Z ∂torusLaw n L)
      rw [← Complex.imCLM.integral_comp_comm hiA, ← Complex.imCLM.integral_comp_comm hiB]
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.imCLM_apply] using h
  have hae :
      (fun Z => (hg p).toLp (fun W => (realLineDerivative f p W : ℂ)) Z * τ Z) =ᵐ[torusLaw n L]
      (fun Z => (realLineDerivative f p Z : ℂ) * τ Z) := by
    filter_upwards [MemLp.coeFn_toLp (hg p)] with Z hZ
    rw [hZ]
  exact ⟨hiA, hiB.congr hae.symm,
    he.trans (congrArg Neg.neg (integral_congr_ae hae).symm)⟩

theorem selected_weakGradient {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    (h : ∃ g, HasWeakGradient n L f g) : HasWeakGradient n L f (weakGradient n L f) := by
  exact Classical.epsilon_spec h

theorem real_lipschitz_selected_weakGradient {n : ℕ} {L : Length} {K : ℝ≥0}
    {f : Configuration n L → ℝ} (hf : LipschitzWith K f) :
    HasWeakGradient n L (fun Z => (f Z : ℂ))
      (weakGradient n L (fun Z => (f Z : ℂ))) :=
  selected_weakGradient (real_lipschitz_hasWeakGradient hf)

theorem NormalizationChainStatement_holds : SFLean.Full.Normal.NormalizationChainStatement := by
  intro hmass hraw _hfiber _hunique n L a ha he
  obtain ⟨K, hK⟩ := (hraw n L a ha).2
  obtain ⟨C, hC⟩ := orbitalFunction_lipschitz hmass ha he hK
  refine ⟨?_, C, hC⟩
  have hreal : LipschitzWith C (fun Z : Configuration (n + 1) L =>
      orbital n L a (tailConfiguration Z) (Z 0)) := by
    apply LipschitzWith.of_dist_le_mul
    intro Z W
    simpa only [orbitalFunction, Complex.isometry_ofReal.dist_eq] using hC.dist_le_mul Z W
  exact real_lipschitz_selected_weakGradient hreal

end SFLean.Full.W.NIX038
