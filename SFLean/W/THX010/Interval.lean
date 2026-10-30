module

public import SFLean.W.THW002.Poincare

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.THX010

open SFLean.Full.W.THW002

theorem interval_endpoint_bound (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a < b) :
    (∫ x in Icc a b, (f x - f a) ^ 2 ∂lineLaw) ≤
      (b - a) ^ 2 / 2 * ∫ x in Icc a b, (deriv f x) ^ 2 ∂lineLaw := by
  let D := ∫ x in Icc a b, (deriv f x) ^ 2 ∂lineLaw
  have hd := hf.continuous_deriv (by simp)
  have hpt (x : ℝ) (hx : x ∈ Icc a b) : (f x - f a) ^ 2 ≤ (x - a) * D := by
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · simp
    have h := real_interval_derivative_control f hf hax x a ⟨hax.le, le_rfl⟩
      ⟨le_rfl, hax.le⟩
    have hm : (∫ t in Icc a x, (deriv f t) ^ 2 ∂lineLaw) ≤ D := by
      apply setIntegral_mono_set (hd.pow 2).continuousOn.integrableOn_Icc
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      exact Filter.Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans hx.2⟩
    exact h.trans (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hax.le))
  have h := setIntegral_mono_on (μ := lineLaw)
    ((hf.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_Icc
    (((continuous_id.sub continuous_const).mul continuous_const).continuousOn.integrableOn_Icc)
    measurableSet_Icc hpt
  have hi : (∫ x in Icc a b, (x - a) ∂lineLaw) = (b - a) ^ 2 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    have hs := intervalIntegral.integral_sub (μ := lineLaw)
      (continuous_id.intervalIntegrable a b)
      ((continuous_const : Continuous (fun _ : ℝ => a)).intervalIntegrable a b)
    simp only [id_eq] at hs
    rw [hs, integral_id, intervalIntegral.integral_const]
    ring
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq] at h
  rw [integral_mul_const, hi] at h
  exact h

theorem unit_interval_poincare (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    (∫ x in Icc (-1 : ℝ) 1,
      (f x - (∫ y in Icc (-1 : ℝ) 1, f y ∂lineLaw) / 2) ^ 2 ∂lineLaw) ≤
      (1 / 2 : ℝ) * ∫ x in Icc (-1 : ℝ) 1, (deriv f x) ^ 2 ∂lineLaw := by
  have hr := interval_endpoint_bound f hf (by norm_num : (0 : ℝ) < 1)
  have hl := interval_endpoint_bound (fun x => f (-x)) (hf.comp contDiff_neg)
    (by norm_num : (0 : ℝ) < 1)
  have hder (x : ℝ) : deriv (fun t => f (-t)) x = -deriv f (-x) := by
    exact ((hf.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).deriv.trans
      (by ring)
  simp only [hder, neg_sq, neg_zero, sub_zero, one_pow] at hl hr
  have hneg (g : ℝ → ℝ) :
      (∫ x in Icc (0 : ℝ) 1, g (-x) ∂lineLaw) =
        ∫ x in Icc (-1 : ℝ) 0, g x ∂lineLaw := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_neg, neg_zero,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      ← integral_Icc_eq_integral_Ioc]
  rw [hneg (fun x => (f x - f 0) ^ 2), hneg (fun x => (deriv f x) ^ 2)] at hl
  have hsplit (g : ℝ → ℝ) (hg : Continuous g) :
      (∫ x in Icc (-1 : ℝ) 1, g x ∂lineLaw) =
        (∫ x in Icc (-1 : ℝ) 0, g x ∂lineLaw) +
          ∫ x in Icc (0 : ℝ) 1, g x ∂lineLaw := by
    simp only [integral_Icc_eq_integral_Ioc]
    simp only [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-1) 0) (hg.intervalIntegrable 0 1)).symm
  have hanchor : (∫ x in Icc (-1 : ℝ) 1, (f x - f 0) ^ 2 ∂lineLaw) ≤
      (1 / 2 : ℝ) * ∫ x in Icc (-1 : ℝ) 1, (deriv f x) ^ 2 ∂lineLaw := by
    rw [hsplit (fun x => (f x - f 0) ^ 2) (by fun_prop),
      hsplit (fun x => (deriv f x) ^ 2) ((hf.continuous_deriv (by simp)).pow 2), mul_add]
    exact add_le_add hl hr
  have hm : (lineLaw.restrict (Icc (-1 : ℝ) 1)).real univ = 2 := by norm_num
  have hdecomp := real_mean_square_decomposition (lineLaw.restrict (Icc (-1 : ℝ) 1))
    (by rw [hm]; norm_num) f hf.continuous.continuousOn.integrableOn_Icc
    (hf.continuous.pow 2).continuousOn.integrableOn_Icc (f 0)
  rw [hm] at hdecomp
  nlinarith [sq_nonneg ((∫ y in Icc (-1 : ℝ) 1, f y ∂lineLaw) / 2 - f 0)]

end SFLean.Full.W.THX010
