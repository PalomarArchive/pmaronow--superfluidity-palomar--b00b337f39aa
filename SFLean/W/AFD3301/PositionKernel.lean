module

public import SFLean.W.AFD3301.Kernel

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD3301
open SFLean.Full.Thermal.Energy

variable {g : Geometry} {j : ℕ} {f : Config j → ℝ} {C : ℝ}

theorem sqrt_test_memLp (hf : Measurable f) (hb : ∀ X, 0 ≤ f X ∧ f X ≤ C) :
    MemLp (fun X => (Real.sqrt (f X) : ℂ)) ∞ (configLaw g j) := by
  apply memLp_top_of_bound
    (Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hf)).aestronglyMeasurable
    (Real.sqrt C)
  apply ae_of_all
  intro X
  simpa only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] using
    Real.sqrt_le_sqrt (hb X).2

def testMultiplier (hf : Measurable f) (hb : ∀ X, 0 ≤ f X ∧ f X ≤ C) :
    Scalar g j →L[ℂ] Scalar g j :=
  OAI.L2Multiplier.clm _ (sqrt_test_memLp hf hb)

theorem testMultiplier_norm_sq (hf : Measurable f) (hb : ∀ X, 0 ≤ f X ∧ f X ≤ C)
    (u : Scalar g j) :
    ‖testMultiplier (g := g) hf hb u‖ ^ 2 =
      ∫ X, f X * ‖u X‖ ^ 2 ∂configLaw g j := by
  unfold testMultiplier
  rw [OAI.IndicatorStrong.norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [OAI.L2Multiplier.coe_clm _ (sqrt_test_memLp (g := g) hf hb) u] with X hX
  rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hb X).1]

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SigmaFinite ν]

omit [SigmaFinite ν] in
theorem field_test_integrable {ψ : Config j × Ω → ℂ}
    (h₂ : MemLp ψ 2 ((configLaw g j).prod ν))
    (hf : Measurable f) (hb : ∀ X, 0 ≤ f X ∧ f X ≤ C) :
    Integrable (fun z => f z.1 * ‖ψ z‖ ^ 2) ((configLaw g j).prod ν) := by
  apply (h₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).bdd_mul
    (hf.comp measurable_fst).aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    simpa only [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg (hb z.1).1] using (hb z.1).2)

theorem field_test_integral {ψ : Config j × Ω → ℂ}
    (hψ : StronglyMeasurable ψ) (h₂ : MemLp ψ 2 ((configLaw g j).prod ν))
    (hf : Measurable f) (hb : ∀ X, 0 ≤ f X ∧ f X ≤ C) :
    (∫ z, ‖testMultiplier (g := g) hf hb
        (THW008.sliceL2 (configLaw g j) ψ z)‖ ^ 2 ∂ν) =
      ∫ z, f z.1 * ‖ψ z‖ ^ 2 ∂(configLaw g j).prod ν := by
  have := THX002.configLaw_sigmaFinite g j
  rw [integral_prod_symm _ (field_test_integrable h₂ hf hb)]
  apply integral_congr_ae
  filter_upwards [THW008.sliceL2_memLp_ae (configLaw g j) ν hψ h₂] with z hz
  rw [testMultiplier_norm_sq hf hb]
  apply integral_congr_ae
  filter_upwards [THW008.sliceL2_coe (configLaw g j) hz] with X hX
  rw [hX]

theorem field_weighted_integral_eq {Δ : Type*} [MeasurableSpace Δ]
    {η : Measure Δ} [SigmaFinite η]
    {ψ : Config j × Ω → ℂ} {φ : Config j × Δ → ℂ}
    (hψ : StronglyMeasurable ψ) (hφ : StronglyMeasurable φ)
    (hψ₂ : MemLp ψ 2 ((configLaw g j).prod ν))
    (hφ₂ : MemLp φ 2 ((configLaw g j).prod η))
    (he : fieldKernel (ν := ν) ψ =ᵐ[(configLaw g j).prod (configLaw g j)]
      fieldKernel (ν := η) φ)
    (hf : Measurable f) (hb : ∀ X, 0 ≤ f X ∧ f X ≤ C) :
    (∫ z, f z.1 * ‖ψ z‖ ^ 2 ∂(configLaw g j).prod ν) =
      ∫ z, f z.1 * ‖φ z‖ ^ 2 ∂(configLaw g j).prod η := by
  rw [← field_test_integral hψ hψ₂ hf hb, ← field_test_integral hφ hφ₂ hf hb]
  exact field_compressed_mass_eq hψ hφ hψ₂ hφ₂ he (testMultiplier hf hb)

end SFLean.Full.W.AFD3301
