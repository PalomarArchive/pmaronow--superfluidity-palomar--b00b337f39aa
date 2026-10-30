module

public import SFLean.W.RESID02.KernelL2
public import SFLean.W.THW008.L2Slice

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.RESID02

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] in
theorem memLp_tensor {f : X → ℂ} {h : Y → ℂ}
    (hf : Measurable f) (hh : Measurable h) (hf2 : MemLp f 2 μ) (hh2 : MemLp h 2 ν) :
    MemLp (fun Q : X × Y => f Q.1 * h Q.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((hf.comp measurable_fst).mul (hh.comp measurable_snd)).aestronglyMeasurable).mpr
  have hi := (hf2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).mul_prod
    (hh2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
  simpa only [Pi.mul_apply, Function.comp_apply, norm_mul, mul_pow] using hi

variable [MeasureTheory.IsSeparable μ]

def kernelRow (K : X × X → ℂ) (x : X) : Lp ℂ 2 μ :=
  THW008.sliceL2 μ (fun Q : X × X => star (K (Q.2, Q.1))) x

theorem kernelRow_memLp {K : X × X → ℂ} (hK : Measurable K) (hK2 : MemLp K 2 (μ.prod μ)) :
    MemLp (kernelRow (μ := μ) K) 2 μ := by
  have hm : StronglyMeasurable (fun Q : X × X => star (K (Q.2, Q.1))) :=
    (continuous_star.measurable.comp (hK.comp measurable_swap)).stronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm (THW008.sliceL2_stronglyMeasurable μ hm).aestronglyMeasurable).mpr
  exact THW008.sliceL2_integrable_norm_sq μ μ hm
    (hK2.comp_measurePreserving Measure.measurePreserving_swap).star

omit [MeasureTheory.IsSeparable μ] in
theorem kernelRow_inner {K : X × X → ℂ} (hK : Measurable K) (hK2 : MemLp K 2 (μ.prod μ))
    (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, inner ℂ (kernelRow (μ := μ) K x) u = ∫ y, K (x, y) * u y ∂μ := by
  have hm : StronglyMeasurable (fun Q : X × X => star (K (Q.2, Q.1))) :=
    (continuous_star.measurable.comp (hK.comp measurable_swap)).stronglyMeasurable
  have h2 := (hK2.comp_measurePreserving Measure.measurePreserving_swap).star
  filter_upwards [THW008.sliceL2_memLp_ae μ μ hm h2] with x hx
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [THW008.sliceL2_coe μ (f := fun Q : X × X => star (K (Q.2, Q.1))) (y := x) hx] with y hy
  change inner ℂ (THW008.sliceL2 μ (fun Q : X × X => star (K (Q.2, Q.1))) x y) (u y) = _
  rw [hy]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]

theorem kernel_action {K : X × X → ℂ} (hK : Measurable K) (hK2 : MemLp K 2 (μ.prod μ))
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hp : ∀ u v : Lp ℂ 2 μ,
      Integrable (fun Q : X × X => star (u Q.1) * K Q * v Q.2) (μ.prod μ) ∧
      inner ℂ u (B v) = ∫ Q : X × X, star (u Q.1) * K Q * v Q.2 ∂μ.prod μ)
    (u : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, B u x = ∫ y, K (x, y) * u y ∂μ := by
  let f : X → ℂ := fun x => inner ℂ (kernelRow (μ := μ) K x) u
  have hf : MemLp f 2 μ := (kernelRow_memLp hK hK2).inner_const u
  have he : hf.toLp f = B u := by
    apply ext_inner_left ℂ
    intro v
    rw [L2.inner_def, (hp v u).2, integral_prod _ (hp v u).1]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, kernelRow_inner hK hK2 u] with x hfx hx
    rw [hfx]
    change inner ℂ (v x) (inner ℂ (kernelRow K x) u) = _
    rw [hx, RCLike.inner_apply, starRingEnd_apply]
    rw [mul_comm, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by ring)
  filter_upwards [hf.coeFn_toLp, kernelRow_inner hK hK2 u] with x hfx hx
  rw [he] at hfx
  exact hfx.trans hx

end SFLean.Full.W.RESID02
