module

public import SFLean.W.AFD3301.Trace
public import SFLean.W.THW008.L2Slice

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD3301
open SFLean.Full.Thermal.Energy

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SigmaFinite ν]
  {g : Geometry} {j : ℕ}

def testedKernel (ψ : Config j × Ω → ℂ) (u : Scalar g j)
    (z : (Config j × Config j) × Ω) : ℂ :=
  (star (u z.1.1) * ψ (z.1.1, z.2)) * star (star (u z.1.2) * ψ (z.1.2, z.2))

theorem testedKernel_measurable {ψ : Config j × Ω → ℂ}
    (hψ : StronglyMeasurable ψ) (u : Scalar g j) :
    StronglyMeasurable (testedKernel ψ u) := by
  unfold testedKernel
  exact (((Lp.stronglyMeasurable u).comp_measurable
    (measurable_fst.comp measurable_fst)).star.mul
      (hψ.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
    ((((Lp.stronglyMeasurable u).comp_measurable
      (measurable_snd.comp measurable_fst)).star.mul
        (hψ.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).star)

omit [MeasurableSpace Ω] in
theorem testedKernel_section_integrable {ψ : Config j × Ω → ℂ} (u : Scalar g j)
    {z : Ω} (hz : MemLp (fun X => ψ (X,z)) 2 (configLaw g j)) :
    Integrable (fun XY => testedKernel ψ u (XY,z))
      ((configLaw g j).prod (configLaw g j)) := by
  have := THX002.configLaw_sigmaFinite g j
  have ha : Integrable (fun X => star (u X) * ψ (X,z)) (configLaw g j) :=
    memLp_one_iff_integrable.mp ((Lp.memLp u).star.mul hz)
  have hb : Integrable (fun X => star (star (u X) * ψ (X,z))) (configLaw g j) :=
    ha.norm.mono' ha.aestronglyMeasurable.star (ae_of_all _ (fun X => by simp))
  exact ha.mul_prod hb

theorem testedKernel_section_norm {ψ : Config j × Ω → ℂ} (u : Scalar g j)
    {z : Ω} (hz : MemLp (fun X => ψ (X,z)) 2 (configLaw g j)) :
    (∫ XY, ‖testedKernel ψ u (XY,z)‖ ∂(configLaw g j).prod (configLaw g j)) ≤
      ‖u‖ ^ 2 * ‖THW008.sliceL2 (configLaw g j) ψ z‖ ^ 2 := by
  have := THX002.configLaw_sigmaFinite g j
  have hs : (∫ X, ‖u X‖ * ‖ψ (X,z)‖ ∂configLaw g j) ≤
      ‖u‖ * ‖THW008.sliceL2 (configLaw g j) ψ z‖ := by
    convert scalar_inner_norm_integral_le_mul u (THW008.sliceL2 (configLaw g j) ψ z) using 1
    apply integral_congr_ae
    filter_upwards [THW008.sliceL2_coe (configLaw g j) hz] with X hX
    rw [hX]
  simp only [testedKernel, norm_mul, norm_star]
  rw [integral_prod_mul (fun X : Config j => ‖u X‖ * ‖ψ (X,z)‖)
    (fun X : Config j => ‖u X‖ * ‖ψ (X,z)‖)]
  have hn : 0 ≤ ∫ X, ‖u X‖ * ‖ψ (X,z)‖ ∂configLaw g j :=
    integral_nonneg (fun X => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  nlinarith [sq_nonneg (‖u‖ * ‖THW008.sliceL2 (configLaw g j) ψ z‖ -
    (∫ X, ‖u X‖ * ‖ψ (X,z)‖ ∂configLaw g j))]

theorem testedKernel_integrable {ψ : Config j × Ω → ℂ}
    (hψ : StronglyMeasurable ψ) (h₂ : MemLp ψ 2 ((configLaw g j).prod ν))
    (u : Scalar g j) :
    Integrable (testedKernel ψ u) (((configLaw g j).prod (configLaw g j)).prod ν) := by
  have := THX002.configLaw_sigmaFinite g j
  have hm := testedKernel_measurable hψ u
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [THW008.sliceL2_memLp_ae (configLaw g j) ν hψ h₂] with z hz
    exact testedKernel_section_integrable u hz
  · apply ((THW008.sliceL2_integrable_norm_sq (configLaw g j) ν hψ h₂).const_mul
      (‖u‖ ^ 2)).mono' hm.norm.prod_swap.integral_prod_right.aestronglyMeasurable
    filter_upwards [THW008.sliceL2_memLp_ae (configLaw g j) ν hψ h₂] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun XY => norm_nonneg _))]
    exact testedKernel_section_norm u hz

theorem testedKernel_section_integral {ψ : Config j × Ω → ℂ} (u : Scalar g j)
    {z : Ω} (hz : MemLp (fun X => ψ (X,z)) 2 (configLaw g j)) :
    (∫ XY, testedKernel ψ u (XY,z) ∂(configLaw g j).prod (configLaw g j)) =
      ((‖inner ℂ u (THW008.sliceL2 (configLaw g j) ψ z)‖ ^ 2 : ℝ) : ℂ) := by
  have := THX002.configLaw_sigmaFinite g j
  have he : (∫ X, star (u X) * ψ (X,z) ∂configLaw g j) =
      inner ℂ u (THW008.sliceL2 (configLaw g j) ψ z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [THW008.sliceL2_coe (configLaw g j) hz] with X hX
    simp only [RCLike.inner_apply, starRingEnd_apply, hX]
    ring
  unfold testedKernel
  rw [integral_prod_mul (fun X : Config j => star (u X) * ψ (X,z))
    (fun X : Config j => star (star (u X) * ψ (X,z)))]
  have hc : (∫ X, star (star (u X) * ψ (X,z)) ∂configLaw g j) =
      star (∫ X, star (u X) * ψ (X,z) ∂configLaw g j) := by
    simpa only [starRingEnd_apply] using
      (integral_conj (f := fun X => star (u X) * ψ (X,z)) (μ := configLaw g j))
  rw [hc, he]
  simpa only [Complex.normSq_eq_norm_sq, starRingEnd_apply] using
    (Complex.mul_conj (inner ℂ u (THW008.sliceL2 (configLaw g j) ψ z)))

def fieldKernel (ψ : Config j × Ω → ℂ) (XY : Config j × Config j) : ℂ :=
  ∫ z, ψ (XY.1,z) * star (ψ (XY.2,z)) ∂ν

theorem field_quadratic {ψ : Config j × Ω → ℂ}
    (hψ : StronglyMeasurable ψ) (h₂ : MemLp ψ 2 ((configLaw g j).prod ν))
    (u : Scalar g j) :
    ((∫ z, ‖inner ℂ u (THW008.sliceL2 (configLaw g j) ψ z)‖ ^ 2 ∂ν : ℝ) : ℂ) =
      ∫ XY, star (u XY.1) * fieldKernel (ν := ν) ψ XY * u XY.2
        ∂(configLaw g j).prod (configLaw g j) := by
  have := THX002.configLaw_sigmaFinite g j
  have hi := testedKernel_integrable hψ h₂ u
  calc
    _ = ∫ z, ((‖inner ℂ u (THW008.sliceL2 (configLaw g j) ψ z)‖ ^ 2 : ℝ) : ℂ) ∂ν :=
      integral_complex_ofReal.symm
    _ = ∫ z, ∫ XY, testedKernel ψ u (XY,z)
        ∂(configLaw g j).prod (configLaw g j) ∂ν := by
      apply integral_congr_ae
      filter_upwards [THW008.sliceL2_memLp_ae (configLaw g j) ν hψ h₂] with z hz
      exact (testedKernel_section_integral u hz).symm
    _ = ∫ XY, ∫ z, testedKernel ψ u (XY,z) ∂ν
        ∂(configLaw g j).prod (configLaw g j) := by
      rw [← integral_prod_symm _ hi, integral_prod _ hi]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with XY
      unfold fieldKernel testedKernel
      rw [← integral_const_mul, ← integral_mul_const]
      congr 1
      funext z
      simp only [star_mul, star_star]
      ring

theorem fieldKernel_measurable {ψ : Config j × Ω → ℂ}
    (hψ : StronglyMeasurable ψ) : Measurable (fieldKernel (ν := ν) ψ) := by
  have hm : StronglyMeasurable (fun z : (Config j × Config j) × Ω =>
      ψ (z.1.1,z.2) * star (ψ (z.1.2,z.2))) :=
    (hψ.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((hψ.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).star)
  exact hm.integral_prod_right'.measurable

theorem field_compressed_mass_eq {Δ : Type*} [MeasurableSpace Δ]
    {η : Measure Δ} [SigmaFinite η]
    {ψ : Config j × Ω → ℂ} {φ : Config j × Δ → ℂ}
    (hψ : StronglyMeasurable ψ) (hφ : StronglyMeasurable φ)
    (hψ₂ : MemLp ψ 2 ((configLaw g j).prod ν))
    (hφ₂ : MemLp φ 2 ((configLaw g j).prod η))
    (he : fieldKernel (ν := ν) ψ =ᵐ[(configLaw g j).prod (configLaw g j)]
      fieldKernel (ν := η) φ) (A : Scalar g j →L[ℂ] Scalar g j) :
    (∫ z, ‖A (THW008.sliceL2 (configLaw g j) ψ z)‖ ^ 2 ∂ν) =
      ∫ z, ‖A (THW008.sliceL2 (configLaw g j) φ z)‖ ^ 2 ∂η := by
  have := THX002.configLaw_sigmaFinite g j
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  apply compressed_mass_eq
    (THW008.sliceL2_stronglyMeasurable (configLaw g j) hψ).aestronglyMeasurable
    (THW008.sliceL2_stronglyMeasurable (configLaw g j) hφ).aestronglyMeasurable
    (THW008.sliceL2_integrable_norm_sq (configLaw g j) ν hψ hψ₂)
    (THW008.sliceL2_integrable_norm_sq (configLaw g j) η hφ hφ₂) ?_ A
  intro u
  apply Complex.ofReal_injective
  rw [field_quadratic hψ hψ₂, field_quadratic hφ hφ₂]
  apply integral_congr_ae
  exact he.mono (fun XY hXY => by dsimp only; rw [hXY])

end SFLean.Full.W.AFD3301
