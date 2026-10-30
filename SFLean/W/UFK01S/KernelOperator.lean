module

public import SFLean.W.RESID327.KernelUniqueness

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK01S

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- The integral action of a square-integrable kernel, as a linear map. -/
def kernelLinearMap (k : X → X → ℂ)
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (RESID327.kernelAction_memLp hk f).toLp (RESID327.kernelAction k f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(RESID327.kernelAction_memLp hk (f + g)).coeFn_toLp,
      (RESID327.kernelAction_memLp hk f).coeFn_toLp,
      (RESID327.kernelAction_memLp hk g).coeFn_toLp,
      Lp.coeFn_add
        ((RESID327.kernelAction_memLp hk f).toLp (RESID327.kernelAction k f))
        ((RESID327.kernelAction_memLp hk g).toLp (RESID327.kernelAction k g)),
      SDX025.kernel_slices_memLp hk] with x hfg hf hg hadd hx
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    change (∫ y, k x y * (f + g) y ∂μ) =
      (∫ y, k x y * f y ∂μ) + ∫ y, k x y * g y ∂μ
    calc
      _ = ∫ y, k x y * f y + k x y * g y ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with y hy
        simp only [hy, Pi.add_apply, mul_add]
      _ = _ := integral_add (memLp_one_iff_integrable.mp (hx.mul (Lp.memLp f)))
        (memLp_one_iff_integrable.mp (hx.mul (Lp.memLp g)))
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(RESID327.kernelAction_memLp hk (c • f)).coeFn_toLp,
      (RESID327.kernelAction_memLp hk f).coeFn_toLp,
      Lp.coeFn_smul c
        ((RESID327.kernelAction_memLp hk f).toLp (RESID327.kernelAction k f))]
      with x hcf hf hsmul
    rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf]
    change (∫ y, k x y * (c • f) y ∂μ) = c * ∫ y, k x y * f y ∂μ
    calc
      _ = ∫ y, c * (k x y * f y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with y hy
        simp only [hy, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := integral_const_mul c _

/-- Cauchy--Schwarz on each row gives a uniform bound for the integral action. -/
theorem kernelLinearMap_bound (k : X → X → ℂ)
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) :
    ∃ C : ℝ, ∀ f : Lp ℂ 2 μ, ‖kernelLinearMap k hk f‖ ≤ C * ‖f‖ := by
  let hr := SDX025.kernelSection_norm_memLp (k := fun x y => star (k x y)) hk.star
  let r : Lp ℝ 2 μ := hr.toLp (fun x => ‖SDX025.kernelSection μ
    (fun x y => star (k x y)) x‖)
  refine ⟨‖r‖, fun f => ?_⟩
  have hb : ‖kernelLinearMap k hk f‖ ≤ ‖‖f‖ • r‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(RESID327.kernelAction_memLp hk f).coeFn_toLp,
      SDX025.kernel_slices_memLp hk, hr.coeFn_toLp, Lp.coeFn_smul ‖f‖ r]
      with x hx hrow hrx hsmul
    change ‖((RESID327.kernelAction_memLp hk f).toLp
      (RESID327.kernelAction k f)) x‖ ≤ _
    rw [hx, hsmul, Pi.smul_apply, hrx, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg f), Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    rw [RESID327.kernelAction, ← SDX025.kernel_row_inner hrow f]
    simpa only [mul_comm, starRingEnd_apply] using norm_inner_le_norm
      (SDX025.kernelSection μ (fun x y => star (k x y)) x) f
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg f), mul_comm]
    using hb

/-- A square-integrable kernel defines a bounded operator on the ambient L2 space. -/
def kernelOperator (k : X → X → ℂ)
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (kernelLinearMap k hk).mkContinuousOfExistsBound (kernelLinearMap_bound k hk)

theorem kernelOperator_pairing (k : X → X → ℂ)
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) (f g : Lp ℂ 2 μ) :
    inner ℂ g (kernelOperator k hk f) =
      ∫ z : X × X, star (g z.1) * k z.1 z.2 * f z.2 ∂μ.prod μ :=
  RESID327.kernelAction_pairing hk f g

end SFLean.Full.W.UFK01S
