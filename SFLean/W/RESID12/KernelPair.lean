module

public import SFLean.W.RESID12.Slices
public import SFLean.W.THX002.KernelPair

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID12

theorem l2_integral_norm_mul_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (u v : Lp ℂ 2 μ) : (∫ X, ‖u X‖ * ‖v X‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq
    Real.HolderConjugate.two_two
    (f := fun X => u X) (g := fun X => v X)
    (by simpa using Lp.memLp u) (by simpa using Lp.memLp v)
  have hu : (∫ X, ‖u X‖ ^ (2 : ℝ) ∂μ) = ‖u‖ ^ 2 := by
    simpa only [Real.rpow_two] using (THW008.l2_norm_sq_integral μ u).symm
  have hv : (∫ X, ‖v X‖ ^ (2 : ℝ) ∂μ) = ‖v‖ ^ 2 := by
    simpa only [Real.rpow_two] using (THW008.l2_norm_sq_integral μ v).symm
  rw [hu, hv] at h
  simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_norm] using h

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {μ : Measure A} {ν : Measure Ω} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite ν] in
theorem ensemble_square_integrable
    {U : Ω → Lp ℂ 2 μ} (hU : MemLp U 2 ν)
    {ψ : Ω × A → ℂ} (hψ : StronglyMeasurable ψ)
    (hcoe : ∀ᵐ z ∂ν, ∀ᵐ X ∂μ, U z X = ψ (z,X)) :
    Integrable (fun Z => ‖ψ Z‖ ^ 2) (ν.prod μ) := by
  apply (integrable_prod_iff (hψ.norm.pow 2).aestronglyMeasurable).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [hcoe] with z hz
    exact ((Lp.memLp (U z)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).congr
      (Filter.Eventually.mono hz (fun X hX => congrArg (fun c : ℂ => ‖c‖ ^ 2) hX))
  · have h₂ := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
    apply h₂.congr
    filter_upwards [hcoe] with z hz
    change ‖U z‖ ^ 2 = ∫ X, ‖‖ψ (z,X)‖ ^ 2‖ ∂μ
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [THW008.l2_norm_sq_integral μ (U z)]
    apply integral_congr_ae
    filter_upwards [hz] with X hX
    rw [hX]

theorem ensemble_kernel_integrable
    {U : Ω → Lp ℂ 2 μ} (hU : MemLp U 2 ν)
    {ψ : Ω × A → ℂ} (hψ : StronglyMeasurable ψ)
    (hcoe : ∀ᵐ z ∂ν, ∀ᵐ X ∂μ, U z X = ψ (z,X)) :
    ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ,
      Integrable (fun z => ψ (z,X) * star (ψ (z,Y))) ν := by
  have hi := (ensemble_square_integrable hU hψ hcoe).prod_left_ae
  filter_upwards [hi] with X hX
  filter_upwards [hi] with Y hY
  have hm (X : A) : AEStronglyMeasurable (fun z => ψ (z,X)) ν :=
    (hψ.comp_measurable measurable_prodMk_right).aestronglyMeasurable
  have hLX := (memLp_two_iff_integrable_sq_norm (hm X)).mpr hX
  have hLY := (memLp_two_iff_integrable_sq_norm (hm Y)).mpr hY
  exact hLX.integrable_mul hLY.star

theorem ensemble_kernel_pair
    {U : Ω → Lp ℂ 2 μ} (hU : MemLp U 2 ν)
    {ψ : Ω × A → ℂ} (hψ : StronglyMeasurable ψ)
    (hcoe : ∀ᵐ z ∂ν, ∀ᵐ X ∂μ, U z X = ψ (z,X))
    (f h : Lp ℂ 2 μ) :
    (∫ z, inner ℂ f (U z) * inner ℂ (U z) h ∂ν) =
      ∫ P : A × A, star (f P.1) * (∫ z, ψ (z,P.1) * star (ψ (z,P.2)) ∂ν) * h P.2
        ∂μ.prod μ := by
  let H : Ω × (A × A) → ℂ := fun Z =>
    star (f Z.2.1) * ψ (Z.1,Z.2.1) * star (ψ (Z.1,Z.2.2)) * h Z.2.2
  have hm : StronglyMeasurable H :=
    ((((Lp.stronglyMeasurable f).comp_measurable
      (measurable_fst.comp measurable_snd)).star.mul
      (hψ.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
      (hψ.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).star).mul
      ((Lp.stronglyMeasurable h).comp_measurable (measurable_snd.comp measurable_snd))
  have heq (z : Ω) (hz : ∀ᵐ X ∂μ, U z X = ψ (z,X)) :
      (fun P : A × A => H (z,P)) =ᵐ[μ.prod μ]
        (fun P => inner ℂ (f P.1) (U z P.1) * inner ℂ (U z P.2) (h P.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz,
      Measure.quasiMeasurePreserving_snd.ae hz] with P hX hY
    simp only [H, RCLike.inner_apply, starRingEnd_apply, hX, hY]
    ring
  have hi (z : Ω) (hz : ∀ᵐ X ∂μ, U z X = ψ (z,X)) :
      Integrable (fun P : A × A => H (z,P)) (μ.prod μ) :=
    ((L2.integrable_inner f (U z)).mul_prod (L2.integrable_inner (U z) h)).congr (heq z hz).symm
  have hnorm (z : Ω) (hz : ∀ᵐ X ∂μ, U z X = ψ (z,X)) :
      (∫ P : A × A, ‖H (z,P)‖ ∂μ.prod μ) ≤ ‖f‖ * ‖h‖ * ‖U z‖ ^ 2 := by
    have hnf : (∫ X, ‖inner ℂ (f X) (U z X)‖ ∂μ) ≤ ‖f‖ * ‖U z‖ := by
      simpa only [RCLike.inner_apply, starRingEnd_apply, norm_mul, norm_star, mul_comm] using
        l2_integral_norm_mul_le f (U z)
    have hnh : (∫ X, ‖inner ℂ (U z X) (h X)‖ ∂μ) ≤ ‖U z‖ * ‖h‖ := by
      simpa only [RCLike.inner_apply, starRingEnd_apply, norm_mul, norm_star, mul_comm] using
        l2_integral_norm_mul_le (U z) h
    calc
      _ = ∫ P : A × A, ‖inner ℂ (f P.1) (U z P.1)‖ *
          ‖inner ℂ (U z P.2) (h P.2)‖ ∂μ.prod μ := by
        apply integral_congr_ae
        filter_upwards [heq z hz] with P hP
        rw [hP, norm_mul]
      _ = (∫ X, ‖inner ℂ (f X) (U z X)‖ ∂μ) *
          (∫ X, ‖inner ℂ (U z X) (h X)‖ ∂μ) := by
        exact integral_prod_mul
          (fun X => ‖inner ℂ (f X) (U z X)‖) (fun X => ‖inner ℂ (U z X) (h X)‖)
      _ ≤ (‖f‖ * ‖U z‖) * (‖U z‖ * ‖h‖) :=
        mul_le_mul hnf hnh (integral_nonneg (fun X => norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hfull : Integrable H (ν.prod (μ.prod μ)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hcoe.mono hi, ?_⟩
    have h₂ := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
    apply (h₂.const_mul (‖f‖ * ‖h‖)).mono'
      hm.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hcoe] with z hz
    rw [Real.norm_of_nonneg (integral_nonneg (fun P => norm_nonneg _))]
    exact hnorm z hz
  calc
    _ = ∫ z, ∫ P : A × A, H (z,P) ∂μ.prod μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hcoe] with z hz
      rw [integral_congr_ae (heq z hz)]
      exact (integral_prod_mul
        (fun X => inner ℂ (f X) (U z X)) (fun X => inner ℂ (U z X) (h X))).symm
    _ = ∫ P : A × A, ∫ z, H (z,P) ∂ν ∂μ.prod μ := integral_integral_swap hfull
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with P
      simp only [H, integral_mul_const]
      congr 1
      simp_rw [mul_assoc]
      exact integral_const_mul _ _

end SFLean.Full.W.RESID12
