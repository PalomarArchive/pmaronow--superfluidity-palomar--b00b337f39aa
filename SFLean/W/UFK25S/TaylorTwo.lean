module

public import SFLean.W.UFK25S.SmoothPairing
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK25S

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def hessianDiagonal (ι : Type) [Fintype ι] [DecidableEq ι] (f : Euclidean ι → ℂ) (X Z : Euclidean ι) : ℂ :=
  fderiv ℝ (fderiv ℝ f) X Z Z

theorem derivative_twice_eq_hessian {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (p : ι) (X : Euclidean ι) :
    euclideanDerivative ι (euclideanDerivative ι f p) p X =
      hessianDiagonal ι f X (EuclideanSpace.basisFun (ι) ℝ p) := by
  let e := EuclideanSpace.basisFun (ι) ℝ p
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have h := (hd.differentiable (by simp) X).hasFDerivAt.clm_apply (hasFDerivAt_const e X)
  have he := congrArg (fun A : Euclidean ι →L[ℝ] ℂ => A e) h.fderiv
  change (fderiv ℝ (fun Y : Euclidean ι => fderiv ℝ f Y e) X) e =
    (fderiv ℝ (fderiv ℝ f) X) e e
  simpa using he

theorem line_deriv {f : Euclidean ι → ℂ} (hf : ContDiff ℝ ∞ f)
    (X Z : Euclidean ι) (r : ℝ) :
    deriv (fun s : ℝ => f (X + s • Z)) r = fderiv ℝ f (X + r • Z) Z := by
  simpa only [Function.comp_def, id_eq, one_smul] using
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id r).smul_const Z |>.const_add X)).deriv

theorem line_second_deriv {f : Euclidean ι → ℂ} (hf : ContDiff ℝ ∞ f)
    (X Z : Euclidean ι) (r : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => f (X + s • Z)) r =
      hessianDiagonal ι f (X + r • Z) Z := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have he : deriv (fun s : ℝ => f (X + s • Z)) =
      fun s => fderiv ℝ f (X + s • Z) Z := funext (line_deriv hf X Z)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he]
  have h := (((hd.differentiable (by simp) (X + r • Z)).hasFDerivAt.clm_apply
    (hasFDerivAt_const Z (X + r • Z))).comp_hasDerivAt r
    ((hasDerivAt_id r).smul_const Z |>.const_add X)).deriv
  simpa [hessianDiagonal, Function.comp_def] using h

theorem line_taylor_two {f : Euclidean ι → ℂ} (hf : ContDiff ℝ ∞ f)
    (X Z : Euclidean ι) (r : ℝ) :
    taylorWithinEval (fun s : ℝ => f (X + s • Z)) 2 univ 0 r =
      f X + r • fderiv ℝ f X Z + (r ^ 2 / 2) • hessianDiagonal ι f X Z := by
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_one,
    line_deriv hf X Z, line_second_deriv hf X Z, sub_zero, zero_smul, zero_add,
    pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, one_smul, add_zero,
    div_eq_inv_mul]

theorem line_second_quotient {f : Euclidean ι → ℂ} (hf : ContDiff ℝ ∞ f)
    (X Z : Euclidean ι) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hrpos : ∀ n, 0 < r n) :
    Tendsto (fun n => ((r n) ^ 2)⁻¹ •
      (f (X + r n • Z) - f X - r n • fderiv ℝ f X Z)) atTop
      (𝓝 ((1 / 2 : ℝ) • hessianDiagonal ι f X Z)) := by
  have hs : ContDiff ℝ 2 (fun s : ℝ => f (X + s • Z)) :=
    (hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).of_le (by simp)
  have h := taylor_tendsto (f := fun s : ℝ => f (X + s • Z)) (n := 2) convex_univ
    (mem_univ (0 : ℝ)) hs.contDiffOn
  have hr' : Tendsto r atTop (𝓝[univ] 0) := by simpa only [nhdsWithin_univ] using hr
  have hl := (h.comp hr').add (tendsto_const_nhds (x :=
    (1 / 2 : ℝ) • hessianDiagonal ι f X Z))
  have he (n : ℕ) :
      ((r n)^2)⁻¹ • (f (X + r n • Z) -
        taylorWithinEval (fun s : ℝ => f (X + s • Z)) 2 univ 0 (r n)) +
          (1 / 2 : ℝ) • hessianDiagonal ι f X Z =
      ((r n)^2)⁻¹ • (f (X + r n • Z) - f X - r n • fderiv ℝ f X Z) := by
      have hc : ((r n)^2)⁻¹ * ((r n)^2 / 2) = (1 / 2 : ℝ) := by
        field_simp [(hrpos n).ne']
      rw [line_taylor_two hf X Z]
      rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub, smul_sub, smul_sub, smul_sub]
      simp only [smul_smul, hc]
      module
  simpa only [Function.comp_def, sub_zero, zero_add, he] using hl

theorem compact_first_remainder_bound {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X h : Euclidean ι,
      ‖f (X + h) - f X - fderiv ℝ f X h‖ ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := hc.exists_bound_iteratedFDeriv hf 2
  have hdf := hf.fderiv_right (m := ∞) (by simp)
  have hdd (X : Euclidean ι) : ‖fderiv ℝ (fderiv ℝ f) X‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb 2 le_rfl X
  have hLip (X Y : Euclidean ι) : ‖fderiv ℝ f Y - fderiv ℝ f X‖ ≤ C * ‖Y - X‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun X _ => hdf.differentiable (by simp) X) (fun X _ => hdd X)
      (mem_univ X) (mem_univ Y)
  refine ⟨C, hC, ?_⟩
  intro X h
  let R : Euclidean ι → ℂ := fun Y => f Y - f X - fderiv ℝ f X (Y - X)
  have hR (Y : Euclidean ι) : HasFDerivAt R (fderiv ℝ f Y - fderiv ℝ f X) Y := by
    convert
      (((hf.differentiable (by simp) Y).hasFDerivAt.sub_const (f X)).sub
        ((fderiv ℝ f X).hasFDerivAt.comp Y ((hasFDerivAt_id Y).sub_const X)))
      using 1 <;> simp only [R, Function.comp_def, id_eq,
        ContinuousLinearMap.comp_id]
    funext Z
    rfl
  have H := (convex_segment X (X + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun Y _ => (hR Y).hasFDerivWithinAt)
    (fun Y hY => (hLip X Y).trans (mul_le_mul_of_nonneg_left
      (norm_sub_le_of_mem_segment hY) hC))
    (left_mem_segment ℝ X (X + h)) (right_mem_segment ℝ X (X + h))
  simpa only [R, add_sub_cancel_left, sub_self, map_zero, sub_zero, mul_pow,
    sq, mul_assoc] using H

end SFLean.Full.W.UFK25S
