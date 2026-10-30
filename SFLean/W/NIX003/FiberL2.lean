module

public import SFLean.W.NIX003.Orbital

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX003

section General
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

theorem toLp_norm_sq {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re]
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq]
  · exact L2.integrable_inner _ _

theorem toLp_inner {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, star (f x) * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply]
  exact mul_comm _ _

theorem fiber_cauchy {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hb : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ 1) :
    ‖∫ x, star (f x) * g x ∂μ‖ ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h := pow_le_pow_left₀ (norm_nonneg (inner ℂ (hf.toLp f) (hg.toLp g)))
    (norm_inner_le_norm (hf.toLp f) (hg.toLp g)) 2
  rw [toLp_inner, mul_pow, toLp_norm_sq, toLp_norm_sq] at h
  exact h.trans (mul_le_of_le_one_left (integral_nonneg (fun _ => sq_nonneg _)) hb)

theorem memLp_fiber_ae [SFinite μ] [SFinite ν] {F : α × β → ℂ}
    (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => F (x, y)) 2 ν := by
  have hi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  filter_upwards [hi.prod_right_ae, hF.aestronglyMeasurable.prodMk_left] with x hx hm
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hx

theorem fiberIntegral_memLp [SFinite μ] [SFinite ν] {w U : α × β → ℂ}
    (hw : Measurable w)
    (hw2 : ∀ x, MemLp (fun y => w (x, y)) 2 ν)
    (hwb : ∀ x, (∫ y, ‖w (x, y)‖ ^ 2 ∂ν) ≤ 1)
    (hU : MemLp U 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, star (w (x, y)) * U (x, y) ∂ν) 2 μ := by
  have hm := (hw.aestronglyMeasurable.star.mul hU.aestronglyMeasurable
    ).integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hi := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  apply hi.integral_prod_left.mono' (hm.norm.pow 2)
  filter_upwards [memLp_fiber_ae hU] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact fiber_cauchy (hw2 x) hx (hwb x)

theorem synthesis_memLp [SFinite μ] [SFinite ν] {w : α × β → ℂ} {f : α → ℂ}
    (hw : Measurable w)
    (hw2 : ∀ x, MemLp (fun y => w (x, y)) 2 ν)
    (hwb : ∀ x, (∫ y, ‖w (x, y)‖ ^ 2 ∂ν) ≤ 1)
    (hf : MemLp f 2 μ) :
    MemLp (fun z => f z.1 * w z) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z : α × β => f z.1 * w z) (μ.prod ν) :=
    hf.aestronglyMeasurable.comp_fst.mul hw.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (integrable_prod_iff (hm.norm.pow 2)).mpr
  constructor
  · exact ae_of_all _ fun x =>
      (memLp_two_iff_integrable_sq_norm ((hw2 x).const_mul (f x)).aestronglyMeasurable
        ).mp ((hw2 x).const_mul (f x))
  · have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    apply hi.mono' ((hm.norm.pow 2).norm.integral_prod_right')
    filter_upwards with x
    change ‖∫ y, ‖‖f x * w (x, y)‖ ^ 2‖ ∂ν‖ ≤ ‖f x‖ ^ 2
    have he : (∫ y, ‖‖f x * w (x, y)‖ ^ 2‖ ∂ν) =
        ‖f x‖ ^ 2 * ∫ y, ‖w (x, y)‖ ^ 2 ∂ν := by
      simp only [Real.norm_eq_abs, abs_sq, norm_mul, mul_pow, integral_const_mul]
    rw [he, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _)))]
    exact mul_le_of_le_one_right (sq_nonneg _) (hwb x)

theorem fiber_pairing [SFinite μ] [SFinite ν] {w U : α × β → ℂ} {f : α → ℂ}
    (hw : Measurable w)
    (hw2 : ∀ x, MemLp (fun y => w (x, y)) 2 ν)
    (hwb : ∀ x, (∫ y, ‖w (x, y)‖ ^ 2 ∂ν) ≤ 1)
    (hf : MemLp f 2 μ) (hU : MemLp U 2 (μ.prod ν)) :
    (∫ z, star (f z.1 * w z) * U z ∂μ.prod ν) =
      ∫ x, star (f x) * (∫ y, star (w (x, y)) * U (x, y) ∂ν) ∂μ := by
  have hi : Integrable (fun z : α × β => star (f z.1 * w z) * U z) (μ.prod ν) :=
    (synthesis_memLp hw hw2 hwb hf).star.integrable_mul hU
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [star_mul]
  ring

end General

end SFLean.Full.W.NIX003
