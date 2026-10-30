module

public import SFLean.W.CC01.OldLabel.Pairing

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel

section General
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
variable (k : X → X → ℂ)
  (hk : Measurable (fun z : X × X => k z.1 z.2))
  (C : ℝ) (hC : ∀ x y, ‖k x y‖ ≤ C)

include hk C hC

theorem boundedKernel_slice_integrable (f : Lp ℂ 2 μ) (x : X) :
    Integrable (fun y => k x y * f y) μ := by
  have hi := ((Lp.memLp f).integrable (by norm_num)).norm.const_mul C
  apply hi.mono'
    (((hk.comp (measurable_const.prodMk measurable_id)).mul
      (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
  exact Eventually.of_forall fun y => by
    change ‖k x y * f y‖ ≤ C * ‖f y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _)

theorem boundedKernel_action_memLp (f : Lp ℂ 2 μ) :
    MemLp (fun x => ∫ y, k x y * f y ∂μ) 2 μ := by
  have hm : StronglyMeasurable (fun z : X × X => k z.1 z.2 * f z.2) :=
    (hk.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
  apply MemLp.of_bound hm.integral_prod_right'.aestronglyMeasurable
    (C * ∫ y, ‖f y‖ ∂μ)
  refine Eventually.of_forall fun x => ?_
  calc
    _ ≤ ∫ y, ‖k x y * f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖f y‖ ∂μ := integral_mono
      (boundedKernel_slice_integrable μ k hk C hC f x).norm
      (((Lp.memLp f).integrable (by norm_num)).norm.const_mul C)
      (fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _))
    _ = _ := integral_const_mul _ _

def boundedKernelAction (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (boundedKernel_action_memLp μ k hk C hC f).toLp _

theorem boundedKernelAction_ae (f : Lp ℂ 2 μ) :
    boundedKernelAction μ k hk C hC f =ᵐ[μ] fun x => ∫ y, k x y * f y ∂μ :=
  (boundedKernel_action_memLp μ k hk C hC f).coeFn_toLp

theorem boundedKernel_pair_integrable (f g : Lp ℂ 2 μ) :
    Integrable (fun z : X × X => star (g z.1) * k z.1 z.2 * f z.2) (μ.prod μ) := by
  have hi : Integrable (fun z : X × X => C * (‖g z.1‖ * ‖f z.2‖)) (μ.prod μ) :=
    (((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp f).integrable (by norm_num)).norm).const_mul C
  apply hi.mono'
    (((((Lp.stronglyMeasurable g).star.measurable.comp measurable_fst).mul hk).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).aestronglyMeasurable)
  refine Eventually.of_forall fun z => ?_
  change ‖star (g z.1) * k z.1 z.2 * f z.2‖ ≤ C * (‖g z.1‖ * ‖f z.2‖)
  rw [norm_mul, norm_mul, norm_star]
  calc
    _ ≤ ‖g z.1‖ * C * ‖f z.2‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hC z.1 z.2) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

theorem boundedKernelAction_pairing (f g : Lp ℂ 2 μ) :
    inner ℂ g (boundedKernelAction μ k hk C hC f) =
      ∫ z : X × X, star (g z.1) * k z.1 z.2 * f z.2 ∂(μ.prod μ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, star (g x) * (∫ y, k x y * f y ∂μ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [boundedKernelAction_ae μ k hk C hC f] with x hx
      simp only [hx, RCLike.inner_apply', starRingEnd_apply]
    _ = ∫ x, ∫ y, star (g x) * k x y * f y ∂μ ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change star (g x) * (∫ y, k x y * f y ∂μ) =
          ∫ y, star (g x) * k x y * f y ∂μ
        rw [← integral_const_mul]
        congr 1
        funext y
        ring
    _ = _ := (integral_prod _ (boundedKernel_pair_integrable μ k hk C hC f g)).symm

theorem row_coefficient_of_pairing (r : X → Lp ℂ 2 μ)
    (hr : ∀ x, r x =ᵐ[μ] k x) (hreal : ∀ x y, star (k x y) = k x y)
    (f : Lp ℂ 2 μ) (w : ℂ)
    (hp : ∀ g : Lp ℂ 2 μ, inner ℂ g (w • f) =
      ∫ z : X × X, star (g z.1) * k z.1 z.2 * f z.2 ∂(μ.prod μ)) :
    ∀ᵐ x ∂μ, inner ℂ (r x) f = w * f x := by
  have he : boundedKernelAction μ k hk C hC f = w • f := by
    apply ext_inner_left ℂ
    intro g
    rw [boundedKernelAction_pairing]
    exact (hp g).symm
  have hi (x : X) : inner ℂ (r x) f = ∫ y, k x y * f y ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr x] with y hy
    simp only [hy, RCLike.inner_apply', starRingEnd_apply, hreal]
  have ha := boundedKernelAction_ae μ k hk C hC f
  rw [he] at ha
  filter_upwards [ha, Lp.coeFn_smul w f] with x hx hs
  exact (hi x).trans (by simpa only [Pi.smul_apply, smul_eq_mul] using hx.symm.trans hs)

end General

end SFLean.Full.W.CC01.OldLabel
