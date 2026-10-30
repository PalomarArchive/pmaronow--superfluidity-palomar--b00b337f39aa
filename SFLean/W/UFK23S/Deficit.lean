module

public import OAI.Analysis.HardSphere.Geometry.NormSqIntegral

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace SFLean.Full.W.UFK23S

theorem scalar_weighted_deficit (a b : ℂ) (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    ‖a-b‖^2 ≤ 2*(‖a‖^2 + ‖b‖^2) -
      4*((w : ℂ)*(star a*b)).re := by
  have hs := norm_sub_sq (𝕜 := ℂ) a b
  have ha := norm_add_sq (𝕜 := ℂ) a b
  change ‖a-b‖^2 = ‖a‖^2 - 2*(inner ℂ a b).re + ‖b‖^2 at hs
  change ‖a+b‖^2 = ‖a‖^2 + 2*(inner ℂ a b).re + ‖b‖^2 at ha
  have hi : (inner ℂ a b).re = (star a*b).re := by
    simp [RCLike.inner_apply, mul_comm]
  rw [hi] at hs ha
  have h₁ := mul_nonneg hw.1 (sq_nonneg ‖a-b‖)
  have h₂ := mul_nonneg (sub_nonneg.mpr hw.2) (sq_nonneg ‖a+b‖)
  rw [hs] at h₁
  rw [ha] at h₂
  have hwre : ((w : ℂ)*(star a*b)).re = w*(star a*b).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hwre, hs]
  nlinarith

theorem weighted_pairing_deficit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u v : Lp ℂ 2 μ) (w : Ω → ℝ) (hw : Measurable w)
    (hbound : ∀ x, w x ∈ Icc (0 : ℝ) 1) :
    ‖u-v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) -
      4*(∫ x, (w x : ℂ)*(star (u x)*v x) ∂μ).re := by
  let k (x : Ω) : ℂ := (w x : ℂ)*(star (u x)*v x)
  have hcross : Integrable (fun x => star (u x)*v x) μ := by
    simpa only [RCLike.inner_apply, starRingEnd_apply, mul_comm] using
      L2.integrable_inner (𝕜 := ℂ) u v
  have hk : Integrable k μ := hcross.bdd_mul
    (Complex.measurable_ofReal.comp hw).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      simpa only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hbound x).1] using (hbound x).2)
  have hu : Integrable (fun x => ‖u x‖^2) μ :=
    (Lp.memLp u).integrable_norm_pow (by norm_num)
  have hv : Integrable (fun x => ‖v x‖^2) μ :=
    (Lp.memLp v).integrable_norm_pow (by norm_num)
  have hd : Integrable (fun x => ‖u x-v x‖^2) μ := by
    apply ((Lp.memLp (u-v)).integrable_norm_pow (by norm_num)).congr
    filter_upwards [Lp.coeFn_sub u v] with x hx
    rw [hx]
    rfl
  have hn : ‖u-v‖^2 = ∫ x, ‖u x-v x‖^2 ∂μ := by
    rw [OAI.IndicatorStrong.norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with x hx
    rw [hx]
    rfl
  have hle := integral_mono_ae hd
    (((hu.add hv).const_mul 2).sub (hk.re.const_mul 4))
    (Eventually.of_forall fun x => scalar_weighted_deficit (u x) (v x) (w x) (hbound x))
  simp only [Pi.sub_apply, Pi.add_apply] at hle
  rw [integral_sub
      (f := fun x => 2*(‖u x‖^2+‖v x‖^2))
      (g := fun x => 4*RCLike.re (k x))
      ((hu.add hv).const_mul 2) (hk.re.const_mul 4),
    integral_const_mul, integral_const_mul, integral_add hu hv,
    integral_re hk, ← OAI.IndicatorStrong.norm_sq_integral u,
    ← OAI.IndicatorStrong.norm_sq_integral v] at hle
  rw [hn]
  exact hle

end SFLean.Full.W.UFK23S
