module

public import SFLean.Full.Thermal.Sandwich.Kernels
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID319
open SFLean.Full.Thermal.Sandwich

theorem kernel_pair_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (k : X → X → ℝ)
    (hk : MemLp (fun xy : X × X => (k xy.1 xy.2 : ℂ)) 2 (μ.prod μ))
    (f g : Lp ℂ 2 μ) :
    Integrable (fun xy : X × X => star (g xy.1) * (k xy.1 xy.2 : ℂ) * f xy.2)
      (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun xy : X × X => star (g xy.1) * f xy.2)
      (μ.prod μ) :=
    (Lp.aestronglyMeasurable g).comp_fst.star.mul (Lp.aestronglyMeasurable f).comp_snd
  have ht : MemLp (fun xy : X × X => star (g xy.1) * f xy.2) 2 (μ.prod μ) := by
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    simpa only [norm_mul, norm_star, mul_pow] using
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)).mul_prod
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
  convert ht.integrable_mul hk using 1
  ext xy
  simp only [Pi.mul_apply]
  ring

theorem represented_pairing {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (k : X → X → ℝ) (hk : RealKernelRepresents μ T k) (f g : Lp ℂ 2 μ) :
    (∫ xy : X × X, star (g xy.1) * (k xy.1 xy.2 : ℂ) * f xy.2 ∂μ.prod μ) =
      inner ℂ g (T f) := by
  have hi := kernel_pair_integrable μ k hk.1 f g
  rw [integral_prod _ hi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.2 f] with x hx
  rw [RCLike.inner_apply, hx.2, ← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by change _ = (_ * _) * star (g x); ring)

end SFLean.Full.W.RESID319
