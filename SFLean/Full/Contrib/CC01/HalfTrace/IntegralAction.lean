module

public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.CC01.HalfTrace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

theorem bounded_kernel_section_integrable (k : α × α → ℂ) (hk : Measurable k)
    (C : ℝ) (hb : ∀ z, ‖k z‖ ≤ C) (f : Lp ℂ 2 μ) (x : α) :
    Integrable (fun y => k (x, y) * f y) μ := by
  apply (((Lp.memLp f).integrable (by norm_num)).norm.const_mul C).mono'
    (((hk.comp (measurable_const.prodMk measurable_id)).mul
      ((Lp.stronglyMeasurable f).measurable)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => by
    change ‖k (x, y) * f y‖ ≤ C * ‖f y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb (x, y)) (norm_nonneg _)

theorem bounded_kernel_action_memLp (k : α × α → ℂ) (hk : Measurable k)
    (C : ℝ) (hb : ∀ z, ‖k z‖ ≤ C) (f : Lp ℂ 2 μ) :
    MemLp (fun x => ∫ y, k (x, y) * f y ∂μ) 2 μ := by
  have hm : StronglyMeasurable (fun z : α × α => k z * f z.2) :=
    (hk.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
  apply MemLp.of_bound hm.integral_prod_right'.aestronglyMeasurable
    (C * ∫ y, ‖f y‖ ∂μ)
  apply Filter.Eventually.of_forall
  intro x
  calc
    _ ≤ ∫ y, ‖k (x, y) * f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖f y‖ ∂μ := integral_mono
      (bounded_kernel_section_integrable k hk C hb f x).norm
      (((Lp.memLp f).integrable (by norm_num)).norm.const_mul C)
      (fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb (x, y)) (norm_nonneg _))
    _ = _ := integral_const_mul _ _

theorem bounded_kernel_action_pairing (k : α × α → ℂ) (hk : Measurable k)
    (C : ℝ) (hb : ∀ z, ‖k z‖ ≤ C) (f g : Lp ℂ 2 μ)
    (hi : Integrable (fun z : α × α => star (g z.1) * k z * f z.2) (μ.prod μ)) :
    inner ℂ g ((bounded_kernel_action_memLp k hk C hb f).toLp _) =
      ∫ z, star (g z.1) * k z * f z.2 ∂μ.prod μ := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, star (g x) * (∫ y, k (x, y) * f y ∂μ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [(bounded_kernel_action_memLp k hk C hb f).coeFn_toLp] with x hx
      simp only [hx, RCLike.inner_apply, starRingEnd_apply]
      ring
    _ = ∫ x, ∫ y, star (g x) * k (x, y) * f y ∂μ ∂μ := by
      simp_rw [← integral_const_mul, mul_assoc]
    _ = _ := (integral_prod _ hi).symm

end SFLean.Full.Contrib.CC01.HalfTrace
