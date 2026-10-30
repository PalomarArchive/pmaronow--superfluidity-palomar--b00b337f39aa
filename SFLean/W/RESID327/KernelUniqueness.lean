module

public import SFLean.W.SDX025.KernelPairing
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section
open Classical MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID327

section Kernels

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

def kernelAction (k : X → X → ℂ) (f : Lp ℂ 2 μ) (x : X) : ℂ :=
  ∫ y, k x y * f y ∂μ

theorem kernelAction_memLp {k : X → X → ℂ}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) (f : Lp ℂ 2 μ) :
    MemLp (kernelAction k f) 2 μ := by
  have hm : AEStronglyMeasurable (kernelAction k f) μ :=
    (hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  apply ((SDX025.kernelSection_norm_memLp
    (k := fun x y => star (k x y)) hk.star).mul_const ‖f‖).mono' hm
  filter_upwards [SDX025.kernel_slices_memLp hk] with x hx
  rw [kernelAction, ← SDX025.kernel_row_inner hx f]
  exact norm_inner_le_norm _ _

theorem kernelAction_pairing {k : X → X → ℂ}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) (f g : Lp ℂ 2 μ) :
    inner ℂ g ((kernelAction_memLp hk f).toLp (kernelAction k f)) =
      ∫ z : X × X, star (g z.1) * k z.1 z.2 * f z.2 ∂μ.prod μ := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, star (g x) * kernelAction k f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [(kernelAction_memLp hk f).coeFn_toLp] with x hx
      simp only [hx, RCLike.inner_apply, starRingEnd_apply, mul_comm]
    _ = ∫ x, ∫ y, star (g x) * k x y * f y ∂μ ∂μ := by
      simp only [kernelAction, ← integral_const_mul, mul_assoc]
    _ = _ := (integral_prod _ (SDX025.kernel_triple_integrable hk f g)).symm

theorem kernel_zero_of_pairings [SeparableSpace (Lp ℂ 2 μ)]
    {k : X → X → ℂ} (hk : MemLp (Function.uncurry k) 2 (μ.prod μ))
    (hzero : ∀ f g : Lp ℂ 2 μ,
      (∫ z : X × X, star (g z.1) * k z.1 z.2 * f z.2 ∂μ.prod μ) = 0) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, k x y = 0 := by
  have hact (f : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, kernelAction k f x = 0 := by
    have hz : (kernelAction_memLp hk f).toLp (kernelAction k f) = 0 := by
      apply ext_inner_left ℂ
      intro g
      rw [kernelAction_pairing hk f g, hzero, inner_zero_right]
    exact (kernelAction_memLp hk f).coeFn_toLp.symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hz)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Lp ℂ 2 μ)
  filter_upwards [SDX025.kernel_slices_memLp hk,
    ae_all_iff.mpr (fun n => hact (d n))] with x hx hxzero
  have hinner : ∀ f : Lp ℂ 2 μ,
      inner ℂ (SDX025.kernelSection μ (fun x y => star (k x y)) x) f = 0 := by
    have hc : Continuous (fun f : Lp ℂ 2 μ =>
        inner ℂ (SDX025.kernelSection μ (fun x y => star (k x y)) x) f) := by fun_prop
    have he := hd.equalizer hc (continuous_const (y := (0 : ℂ))) (by
      funext n
      have hr := SDX025.kernel_row_inner hx (d n)
      simp only [starRingEnd_apply] at hr
      exact hr.trans (hxzero n))
    exact fun f => congrFun he f
  have hz : SDX025.kernelSection μ (fun x y => star (k x y)) x = 0 := by
    apply ext_inner_right ℂ
    intro f
    rw [hinner, inner_zero_left]
  filter_upwards [SDX025.kernelSection_coe (k := fun x y => star (k x y)) hx.star,
    Lp.eq_zero_iff_ae_eq_zero.mp hz] with y hy hyzero
  have hs : star (k x y) = 0 := hy.symm.trans hyzero
  simpa using congrArg star hs

theorem kernel_eq_of_pairings [SeparableSpace (Lp ℂ 2 μ)]
    {k l : X → X → ℂ}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ))
    (hl : MemLp (Function.uncurry l) 2 (μ.prod μ))
    (heq : ∀ f g : Lp ℂ 2 μ,
      (∫ z : X × X, star (g z.1) * k z.1 z.2 * f z.2 ∂μ.prod μ) =
      ∫ z : X × X, star (g z.1) * l z.1 z.2 * f z.2 ∂μ.prod μ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, k x y = l x y := by
  have hz := kernel_zero_of_pairings (k := fun x y => k x y - l x y)
    (hk.sub hl) (fun f g => by
      simp_rw [mul_sub, sub_mul]
      have hki := SDX025.kernel_triple_integrable hk f g
      have hli := SDX025.kernel_triple_integrable hl f g
      simp only [starRingEnd_apply] at hki hli
      rw [integral_sub hki hli, heq, sub_self])
  filter_upwards [hz] with x hx
  filter_upwards [hx] with y hy
  exact sub_eq_zero.mp hy

end Kernels

end SFLean.Full.W.RESID327
