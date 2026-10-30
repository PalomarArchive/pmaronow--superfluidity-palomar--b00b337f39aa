module

public import SFLean.W.FKW1.GaussianMoment

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.FKW1

/-- The variance proof of weighted Jensen, with every required integral integrable. -/
theorem weighted_integral_norm_sq_le {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (w : A → ℝ) (hw : ∀ x, 0 ≤ w x) (hwi : Integrable w μ)
    (hw1 : (∫ x, w x ∂μ) = 1) (f : A → ℂ)
    (hfi : Integrable (fun x => w x • f x) μ)
    (hf2 : Integrable (fun x => w x * ‖f x‖ ^ 2) μ) :
    ‖∫ x, w x • f x ∂μ‖ ^ 2 ≤ ∫ x, w x * ‖f x‖ ^ 2 ∂μ := by
  let c : ℂ := ∫ x, w x • f x ∂μ
  let L : ℂ →L[ℝ] ℝ := innerSL ℝ c
  have hl : Integrable (fun x => L (w x • f x)) μ := L.integrable_comp hfi
  have he (x : A) : w x * ‖f x - c‖ ^ 2 =
      w x * ‖f x‖ ^ 2 + w x * ‖c‖ ^ 2 - 2 * L (w x • f x) := by
    rw [norm_sub_sq_real]
    simp only [L, innerSL_apply_apply, inner_smul_right, real_inner_comm (f x) c]
    ring
  have hnon : 0 ≤ ∫ x, w x * ‖f x - c‖ ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (hw x) (sq_nonneg _)
  have heq : (∫ x, w x * ‖f x - c‖ ^ 2 ∂μ) =
      (∫ x, w x * ‖f x‖ ^ 2 ∂μ) - ‖c‖ ^ 2 := by
    simp_rw [he]
    rw [integral_sub (f := fun x => w x * ‖f x‖ ^ 2 + w x * ‖c‖ ^ 2)
      (g := fun x => 2 * L (w x • f x))
      (hf2.add (hwi.mul_const (‖c‖ ^ 2))) (hl.const_mul 2),
      integral_add (f := fun x => w x * ‖f x‖ ^ 2) (g := fun x => w x * ‖c‖ ^ 2)
        hf2 (hwi.mul_const (‖c‖ ^ 2)), integral_mul_const,
      integral_const_mul, L.integral_comp_comm hfi, hw1, one_mul]
    change (∫ x, w x * ‖f x‖ ^ 2 ∂μ) + ‖c‖ ^ 2 - 2 * inner ℝ c c = _
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [heq] at hnon
  exact sub_nonneg.mp hnon

end SFLean.Full.W.FKW1
