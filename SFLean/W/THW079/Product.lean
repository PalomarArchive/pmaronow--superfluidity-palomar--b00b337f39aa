module

public import SFLean.Full.Thermal.Spatial.QuantumLeaves
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW079

section Product

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

omit [SFinite μ] in
theorem memLp_tensor (f : Lp ℂ 2 μ) (h : Lp ℂ 2 ν) :
    MemLp (fun z : α × β => f z.1 * h z.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable h).comp_snd)).2
  simpa only [Pi.mul_apply, norm_mul, mul_pow] using
    (Lp.memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0) |>.mul_prod
      ((Lp.memLp h).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))

def tensorScalar (f : Lp ℂ 2 μ) (h : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (memLp_tensor f h).toLp (fun z => f z.1 * h z.2)

omit [SFinite μ] in
theorem coe_tensorScalar (f : Lp ℂ 2 μ) (h : Lp ℂ 2 ν) :
    tensorScalar f h =ᵐ[μ.prod ν] fun z => f z.1 * h z.2 :=
  (memLp_tensor f h).coeFn_toLp

omit [SFinite μ] in
theorem integral_sq_norm (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  calc
    _ = ∫ x, inner ℝ (f x) (f x) ∂μ := by
      simp only [real_inner_self_eq_norm_sq]
    _ = inner ℝ f f := (L2.inner_def f f).symm
    _ = _ := real_inner_self_eq_norm_sq f

theorem norm_tensorScalar (f : Lp ℂ 2 μ) (h : Lp ℂ 2 ν) :
    ‖tensorScalar f h‖ = ‖f‖ * ‖h‖ := by
  have hs : ‖tensorScalar f h‖ ^ 2 = (‖f‖ * ‖h‖) ^ 2 := by
    rw [← integral_sq_norm]
    calc
      _ = ∫ z : α × β, ‖f z.1‖ ^ 2 * ‖h z.2‖ ^ 2 ∂μ.prod ν := by
        apply integral_congr_ae
        filter_upwards [coe_tensorScalar f h] with z hz
        rw [hz, norm_mul, mul_pow]
      _ = (∫ x, ‖f x‖ ^ 2 ∂μ) * ∫ y, ‖h y‖ ^ 2 ∂ν :=
        integral_prod_mul (fun x => ‖f x‖ ^ 2) (fun y => ‖h y‖ ^ 2)
      _ = _ := by rw [integral_sq_norm, integral_sq_norm, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg f) (norm_nonneg h))).1 hs

def tensorRight (h : Lp ℂ 2 ν) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun f => tensorScalar f h
      map_add' := by
        intro f g
        have hadd : ∀ᵐ x ∂μ, (f + g) x = f x + g x := Lp.coeFn_add f g
        have hlift : ∀ᵐ z : α × β ∂μ.prod ν, (f + g) z.1 = f z.1 + g z.1 :=
          quasiMeasurePreserving_fst.tendsto_ae.eventually hadd
        apply Lp.ext
        filter_upwards [coe_tensorScalar (f + g) h, coe_tensorScalar f h,
          coe_tensorScalar g h, Lp.coeFn_add (tensorScalar f h) (tensorScalar g h),
          hlift] with z ha hb hc hd he
        simp only [Pi.add_apply] at hd he
        rw [ha, hd, hb, hc, he, add_mul]
      map_smul' := by
        intro c f
        have hsmul : ∀ᵐ x ∂μ, (c • f) x = c * f x := Lp.coeFn_smul c f
        have hlift : ∀ᵐ z : α × β ∂μ.prod ν, (c • f) z.1 = c * f z.1 :=
          quasiMeasurePreserving_fst.tendsto_ae.eventually hsmul
        change tensorScalar (c • f) h = c • tensorScalar f h
        apply Lp.ext
        filter_upwards [coe_tensorScalar (c • f) h, coe_tensorScalar f h,
          Lp.coeFn_smul c (tensorScalar f h),
          hlift] with z ha hb hc hd
        simp only [Pi.smul_apply, smul_eq_mul] at hc hd
        rw [ha, hc, hb, hd, mul_assoc] }
    ‖h‖ (fun f => by
      change ‖tensorScalar f h‖ ≤ ‖h‖ * ‖f‖
      rw [norm_tensorScalar, mul_comm])

end Product

end SFLean.Full.W.THW079
