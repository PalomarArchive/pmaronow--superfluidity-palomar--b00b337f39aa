module

public import SFLean.W.HFKA06.KernelIntegrability
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK06S

open SFLean.Full.Contrib.BHYP

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem l2_integral_norm_bound (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (μ.real univ) * ‖f‖ := by
  have hsq : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner f f)]
    congr 1
    funext x
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (f x)
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (by simpa using (memLp_const (1 : ℂ) (μ := μ) (p := 2)))
    (by simpa using Lp.memLp f)
  simpa only [norm_one, one_mul, Real.one_rpow, integral_const, smul_eq_mul,
    one_pow, mul_one, Real.rpow_two, hsq, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)] using h

variable (k : X → X → ℂ) (hk : Measurable (fun z : X × X => k z.1 z.2))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x y, ‖k x y‖ ≤ C)

include hk hb in
theorem bounded_kernelPair_integrable (f g : Lp ℂ 2 μ) :
    Integrable (kernelPair μ k f g) (μ.prod μ) := by
  have hi : Integrable (fun z : X × X => C * (‖g z.1‖ * ‖f z.2‖)) (μ.prod μ) :=
    (((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp f).integrable (by norm_num)).norm).const_mul C
  refine hi.mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul hk).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd) |>.aestronglyMeasurable
  · rw [kernelPair, norm_mul, norm_mul, norm_star]
    calc
      _ ≤ ‖g z.1‖ * C * ‖f z.2‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb z.1 z.2) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

include hC hb in
theorem bounded_kernelPair_bound (f g : Lp ℂ 2 μ) :
    ‖∫ z, kernelPair μ k f g z ∂μ.prod μ‖ ≤
      (C * Real.sqrt (μ.real univ) ^ 2) * ‖g‖ * ‖f‖ := by
  have hi : Integrable (fun z : X × X => C * (‖g z.1‖ * ‖f z.2‖)) (μ.prod μ) :=
    (((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp f).integrable (by norm_num)).norm).const_mul C
  calc
    _ ≤ ∫ z : X × X, C * (‖g z.1‖ * ‖f z.2‖) ∂μ.prod μ := by
      apply norm_integral_le_of_norm_le hi
      exact Eventually.of_forall fun z => by
        rw [kernelPair, norm_mul, norm_mul, norm_star]
        calc
          _ ≤ ‖g z.1‖ * C * ‖f z.2‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hb z.1 z.2) (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
    _ = C * ((∫ x, ‖g x‖ ∂μ) * (∫ x, ‖f x‖ ∂μ)) := by
      rw [integral_const_mul,
        integral_prod_mul (fun x : X => ‖g x‖) (fun x : X => ‖f x‖)]
    _ ≤ C * ((Real.sqrt (μ.real univ) * ‖g‖) *
        (Real.sqrt (μ.real univ) * ‖f‖)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul (l2_integral_norm_bound μ g) (l2_integral_norm_bound μ f)
        (integral_nonneg fun _ => norm_nonneg _) (by positivity)
    _ = _ := by ring

def boundedKernelForm : Lp ℂ 2 μ →L⋆[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ :=
  (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun g f : Lp ℂ 2 μ => ∫ z, kernelPair μ k f g z ∂μ.prod μ)
    (fun g h f => by
      rw [← integral_add (bounded_kernelPair_integrable μ k hk C hb f g)
        (bounded_kernelPair_integrable μ k hk C hb f h)]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add g h)]
        with z hz
      change (g + h) z.1 = g z.1 + h z.1 at hz
      simp only [kernelPair, hz, star_add, add_mul])
    (fun c g f => by
      change (∫ z, kernelPair μ k f (c • g) z ∂μ.prod μ) =
        star c * ∫ z, kernelPair μ k f g z ∂μ.prod μ
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul c g)]
        with z hz
      change (c • g) z.1 = c * g z.1 at hz
      simp only [kernelPair, hz, star_mul]
      ring)
    (fun g f h => by
      rw [← integral_add (bounded_kernelPair_integrable μ k hk C hb f g)
        (bounded_kernelPair_integrable μ k hk C hb h g)]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add f h)]
        with z hz
      change (f + h) z.2 = f z.2 + h z.2 at hz
      simp only [kernelPair, hz, mul_add])
    (fun c g f => by
      change (∫ z, kernelPair μ k (c • f) g z ∂μ.prod μ) =
        c * ∫ z, kernelPair μ k f g z ∂μ.prod μ
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul c f)]
        with z hz
      change (c • f) z.2 = c * f z.2 at hz
      simp only [kernelPair, hz]
      ring)).mkContinuous₂ (C * Real.sqrt (μ.real univ) ^ 2)
        (fun g f => bounded_kernelPair_bound μ k C hC hb f g)

include hk hC hb in
theorem bounded_kernel_operator (S : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace S] :
    ∃ T : S →L[ℂ] S, ∀ f g : S,
      inner ℂ g (T f) = ∫ z, kernelPair μ k f g z ∂μ.prod μ := by
  let A := InnerProductSpace.continuousLinearMapOfBilin (boundedKernelForm μ k hk C hC hb)
  let J := S.subtypeL
  refine ⟨J.adjoint.comp (A.adjoint.comp J), ?_⟩
  intro f g
  change inner ℂ g (J.adjoint (A.adjoint (J f))) = _
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

end SFLean.Full.W.UFK06S
