module

public import SFLean.W.THX006.Covariance
public import SFLean.W.THX002.KernelPair
public import SFLean.W.THW008.JetSlices
public import SFLean.W.THW007.Multiplier
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID10

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {ν : Measure A} {μ : Measure Ω} [SFinite ν] [SFinite μ]

omit [SFinite ν] in
theorem integral_norm_pair_le (u v : Lp ℂ 2 ν) :
    (∫ x, ‖u x‖ * ‖v x‖ ∂ν) ≤ ‖u‖ * ‖v‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (show MemLp u (ENNReal.ofReal (2 : ℝ)) ν by simpa using Lp.memLp u)
    (show MemLp v (ENNReal.ofReal (2 : ℝ)) ν by simpa using Lp.memLp v)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow,
    ← SFLean.Full.W.THW008.l2_norm_sq_integral,
    Real.sqrt_sq_eq_abs, abs_norm] using h

theorem pair_product_integrable (u w f : Lp ℂ 2 ν) :
    Integrable (fun xy : A × A =>
      star (u xy.1) * f xy.1 * star (f xy.2) * w xy.2) (ν.prod ν) := by
  convert (SFLean.Full.W.THW007.scalar_pair_integrable u f).mul_prod
    (SFLean.Full.W.THW007.scalar_pair_integrable f w) using 1
  ext xy
  ring

theorem pair_product_norm_integral_le (u w f : Lp ℂ 2 ν) :
    (∫ xy : A × A, ‖star (u xy.1) * f xy.1 * star (f xy.2) * w xy.2‖
      ∂ν.prod ν) ≤ (‖u‖ * ‖w‖) * ‖f‖ ^ 2 := by
  have he : (fun xy : A × A =>
      ‖star (u xy.1) * f xy.1 * star (f xy.2) * w xy.2‖) =
      fun xy => (‖u xy.1‖ * ‖f xy.1‖) * (‖w xy.2‖ * ‖f xy.2‖) := by
    ext xy
    simp only [norm_mul, norm_star]
    ring
  rw [he, integral_prod_mul (fun x : A => ‖u x‖ * ‖f x‖)
    (fun y : A => ‖w y‖ * ‖f y‖)]
  have h := mul_le_mul (integral_norm_pair_le u f) (integral_norm_pair_le w f)
    (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  convert h using 1
  ring

omit [SFinite μ] in
theorem representative_pair_ae {v : Ω → Lp ℂ 2 ν} {F : Ω → A → ℂ}
    (hrep : ∀ᵐ z ∂μ, v z =ᵐ[ν] F z) (u w : Lp ℂ 2 ν) :
    ∀ᵐ z ∂μ, (fun xy : A × A =>
      star (u xy.1) * F z xy.1 * star (F z xy.2) * w xy.2) =ᵐ[ν.prod ν]
      fun xy => star (u xy.1) * v z xy.1 * star (v z xy.2) * w xy.2 := by
  filter_upwards [hrep] with z hz
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz,
    Measure.quasiMeasurePreserving_snd.ae hz] with xy hx hy
  rw [hx, hy]

omit [SFinite ν] in
theorem representative_pair_measurable (F : Ω → A → ℂ)
    (hF : StronglyMeasurable (Function.uncurry F)) (u w : Lp ℂ 2 ν) :
    StronglyMeasurable (fun zxy : Ω × (A × A) =>
      star (u zxy.2.1) * F zxy.1 zxy.2.1 *
        star (F zxy.1 zxy.2.2) * w zxy.2.2) := by
  apply StronglyMeasurable.mul
  · apply StronglyMeasurable.mul
    · exact ((Lp.stronglyMeasurable u).comp_measurable
        (measurable_fst.comp measurable_snd)).star.mul
        (hF.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    · exact (hF.comp_measurable
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).star
  · exact (Lp.stronglyMeasurable w).comp_measurable
      (measurable_snd.comp measurable_snd)

omit [SFinite μ] in
theorem representative_pair_integrable {v : Ω → Lp ℂ 2 ν} {F : Ω → A → ℂ}
    (hv : MemLp v 2 μ) (hF : StronglyMeasurable (Function.uncurry F))
    (hrep : ∀ᵐ z ∂μ, v z =ᵐ[ν] F z) (u w : Lp ℂ 2 ν) :
    Integrable (fun zxy : Ω × (A × A) =>
      star (u zxy.2.1) * F zxy.1 zxy.2.1 *
        star (F zxy.1 zxy.2.2) * w zxy.2.2) (μ.prod (ν.prod ν)) := by
  have hm := representative_pair_measurable F hF u w
  have he := representative_pair_ae hrep u w
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [he] with z hz
    exact (pair_product_integrable u w (v z)).congr hz.symm
  · have hi := ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul
      (‖u‖ * ‖w‖)
    apply hi.mono' hm.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [he] with z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ = ∫ xy : A × A,
          ‖star (u xy.1) * v z xy.1 * star (v z xy.2) * w xy.2‖ ∂ν.prod ν :=
        integral_congr_ae (hz.mono fun xy hxy => congrArg norm hxy)
      _ ≤ _ := pair_product_norm_integral_le u w (v z)

theorem covariance_pair_representative {v : Ω → Lp ℂ 2 ν} {F : Ω → A → ℂ}
    (hv : MemLp v 2 μ) (hF : StronglyMeasurable (Function.uncurry F))
    (hrep : ∀ᵐ z ∂μ, v z =ᵐ[ν] F z) (u w : Lp ℂ 2 ν) :
    inner ℂ u (SFLean.Full.W.THX006.covariance μ v w) =
      ∫ xy : A × A, star (u xy.1) *
        (∫ z, F z xy.1 * star (F z xy.2) ∂μ) * w xy.2 ∂ν.prod ν := by
  have hi := representative_pair_integrable hv hF hrep u w
  have he := representative_pair_ae hrep u w
  rw [SFLean.Full.W.THX006.covariance_pair hv.aestronglyMeasurable
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)]
  calc
    _ = ∫ z, ∫ xy : A × A,
        star (u xy.1) * F z xy.1 * star (F z xy.2) * w xy.2 ∂ν.prod ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [integral_congr_ae hz]
      rw [SFLean.Full.W.THW007.scalar_inner_integral,
        SFLean.Full.W.THW007.scalar_inner_integral]
      symm
      convert integral_prod_mul (μ := ν) (ν := ν) (fun x : A => star (u x) * v z x)
        (fun y : A => star (v z y) * w y) using 1
      congr 1
      ext xy
      ring
    _ = ∫ xy : A × A, ∫ z,
        star (u xy.1) * F z xy.1 * star (F z xy.2) * w xy.2 ∂μ ∂ν.prod ν :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with xy
      calc
        _ = ∫ z, (star (u xy.1) * (F z xy.1 * star (F z xy.2))) * w xy.2 ∂μ := by
          congr 1
          ext z
          ring
        _ = _ := by rw [integral_mul_const, integral_const_mul]

end SFLean.Full.W.RESID10
