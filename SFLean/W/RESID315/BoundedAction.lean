module

public import SFLean.W.CRM14.Carrier

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID315

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (s : Set X) (hs : MeasurableSet s) (hfin : μ s ≠ ⊤)
  (k : X → X → ℂ) (hk : Measurable (Function.uncurry k))
  (C : ℝ) (hC : ∀ x y, ‖k x y‖ ≤ C)
  (hleft : ∀ x y, x ∉ s → k x y = 0)
  (hright : ∀ x y, y ∉ s → k x y = 0)

include hs hfin hk hC hright

omit [SigmaFinite μ] in
theorem supported_kernel_slice_integrable (f : Lp ℂ 2 μ) (x : X) :
    Integrable (fun y => k x y * f y) μ := by
  have hf : IntegrableOn (fun y => ‖f y‖) s μ :=
    (integrableOn_Lp_of_measure_ne_top f (by norm_num) hfin).norm
  have hi := ((integrable_indicator_iff hs).mpr hf).const_mul C
  apply hi.mono'
    ((hk.of_uncurry_left.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
  refine Eventually.of_forall fun y => ?_
  change ‖k x y * f y‖ ≤ C * s.indicator (fun z => ‖f z‖) y
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _)
  · rw [indicator_of_notMem hy, hright x y hy, zero_mul, norm_zero, mul_zero]

include hleft

/-- Finite support replaces finiteness of the ambient measure. -/
theorem supported_kernel_action_memLp (f : Lp ℂ 2 μ) :
    MemLp (fun x => ∫ y, k x y * f y ∂μ) 2 μ := by
  have hf : IntegrableOn (fun y => ‖f y‖) s μ :=
    (integrableOn_Lp_of_measure_ne_top f (by norm_num) hfin).norm
  let B : ℝ := C * ∫ y, s.indicator (fun z => ‖f z‖) y ∂μ
  have hm : StronglyMeasurable (fun z : X × X => k z.1 z.2 * f z.2) :=
    (hk.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
  apply (memLp_indicator_const 2 hs B (Or.inr hfin)).mono'
    hm.integral_prod_right'.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    calc
      _ ≤ ∫ y, ‖k x y * f y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, C * s.indicator (fun z => ‖f z‖) y ∂μ := by
        apply integral_mono
          (supported_kernel_slice_integrable μ s hs hfin k hk C hC hright f x).norm
          (((integrable_indicator_iff hs).mpr hf).const_mul C)
        intro y
        change ‖k x y * f y‖ ≤ C * s.indicator (fun z => ‖f z‖) y
        by_cases hy : y ∈ s
        · rw [indicator_of_mem hy, norm_mul]
          exact mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _)
        · rw [indicator_of_notMem hy, hright x y hy, zero_mul, norm_zero, mul_zero]
      _ = B := integral_const_mul _ _
  · simp only [indicator_of_notMem hx, hleft x _ hx, zero_mul, integral_zero, norm_zero]
    exact le_rfl

theorem supported_kernel_action_pairing (f g : Lp ℂ 2 μ)
    (hi : Integrable (fun z : X × X => star (g z.1) * k z.1 z.2 * f z.2) (μ.prod μ)) :
    inner ℂ g ((supported_kernel_action_memLp μ s hs hfin k hk C hC hleft hright f).toLp _) =
      ∫ z, star (g z.1) * k z.1 z.2 * f z.2 ∂(μ.prod μ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, star (g x) * (∫ y, k x y * f y ∂μ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [(supported_kernel_action_memLp μ s hs hfin k hk C hC hleft hright f).coeFn_toLp]
        with x hx
      simp only [hx, RCLike.inner_apply', starRingEnd_apply]
    _ = ∫ x, ∫ y, star (g x) * k x y * f y ∂μ ∂μ := by
      simp_rw [← integral_const_mul, mul_assoc]
    _ = _ := (integral_prod _ hi).symm

end SFLean.Full.W.RESID315
