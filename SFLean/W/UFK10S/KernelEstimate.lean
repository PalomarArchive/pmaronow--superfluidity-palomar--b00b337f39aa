module

public import SFLean.W.UFK10S.FreePeriodic

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK10S

open Operators Contrib.BHYP

theorem lp_integrable_norm_sq {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : Lp ℂ 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

theorem lp_integral_norm_sq {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : Lp ℂ 2 μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  calc
    _ = ∫ x, (inner ℂ (f x) (f x)).re ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [inner_self_eq_norm_sq_to_K]
        change ‖f x‖^2 = ((‖f x‖ : ℂ)^2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
    _ = (∫ x, inner ℂ (f x) (f x) ∂μ).re :=
      integral_re (L2.integrable_inner (𝕜 := ℂ) f f)
    _ = (inner ℂ f f).re := congrArg Complex.re (L2.inner_def f f).symm
    _ = ‖f‖ ^ 2 := by
      simp only [inner_self_eq_norm_sq_to_K]
      change ((‖f‖ : ℂ)^2).re = ‖f‖^2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

theorem freePeriodic_left_sq_integrable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (f : PeriodicL2 ι L) :
    Integrable (fun z : Periodic ι L × Periodic ι L =>
      freePeriodicKernel ι L κ t z.1 z.2 * ‖f z.1‖^2)
        ((periodicLaw ι L).prod (periodicLaw ι L)) := by
  let := HFKA06.periodicLaw_finite ι L
  obtain ⟨C, _, hC⟩ := freePeriodicKernel_bound ι L κ hκ t
  have hi := ((lp_integrable_norm_sq (periodicLaw ι L) f).comp_fst (periodicLaw ι L)).const_mul C
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (measurable_freePeriodicKernel ι L κ t).aestronglyMeasurable.mul
      (((Lp.aestronglyMeasurable f).norm.pow 2).comp_fst)
  · rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (freePeriodicKernel_nonneg ι L κ t z.1 z.2) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hC z.1 z.2) (sq_nonneg _)

theorem freePeriodic_right_sq_integrable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (f : PeriodicL2 ι L) :
    Integrable (fun z : Periodic ι L × Periodic ι L =>
      freePeriodicKernel ι L κ t z.1 z.2 * ‖f z.2‖^2)
        ((periodicLaw ι L).prod (periodicLaw ι L)) := by
  let := HFKA06.periodicLaw_finite ι L
  have hi := (freePeriodic_left_sq_integrable ι L κ hκ t f).swap
  apply hi.congr
  exact Filter.Eventually.of_forall fun z => by
    change freePeriodicKernel ι L κ t z.2 z.1 * ‖f z.2‖^2 = _
    rw [freePeriodicKernel_symm]

theorem freePeriodic_left_sq_integral (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (f : PeriodicL2 ι L) :
    (∫ z : Periodic ι L × Periodic ι L,
      freePeriodicKernel ι L κ t z.1 z.2 * ‖f z.1‖^2
        ∂((periodicLaw ι L).prod (periodicLaw ι L))) = ‖f‖^2 := by
  let := HFKA06.periodicLaw_finite ι L
  rw [integral_prod _ (freePeriodic_left_sq_integrable ι L κ hκ t f)]
  simp_rw [integral_mul_const, freePeriodicKernel_integral ι L κ hκ t, one_mul]
  exact lp_integral_norm_sq (periodicLaw ι L) f

theorem freePeriodic_right_sq_integral (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (f : PeriodicL2 ι L) :
    (∫ z : Periodic ι L × Periodic ι L,
      freePeriodicKernel ι L κ t z.1 z.2 * ‖f z.2‖^2
        ∂((periodicLaw ι L).prod (periodicLaw ι L))) = ‖f‖^2 := by
  let := HFKA06.periodicLaw_finite ι L
  rw [integral_prod_symm _ (freePeriodic_right_sq_integrable ι L κ hκ t f)]
  simp_rw [freePeriodicKernel_symm ι L κ t, integral_mul_const,
    freePeriodicKernel_integral ι L κ hκ t, one_mul]
  exact lp_integral_norm_sq (periodicLaw ι L) f

theorem periodicPair_young (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Defs.Paths.Duration)
    (f g : PeriodicL2 ι L) :
    ‖∫ z, kernelPair (periodicLaw ι L)
      (periodicKernel ι L κ G (fun _ => 0) t) f g z
        ∂((periodicLaw ι L).prod (periodicLaw ι L))‖ ≤ (‖g‖^2 + ‖f‖^2) / 2 := by
  let := HFKA06.periodicLaw_finite ι L
  have hl := freePeriodic_left_sq_integrable ι L κ hκ t g
  have hr := freePeriodic_right_sq_integrable ι L κ hκ t f
  have hm := (hl.add hr).div_const 2
  have hp := HFKA06.kernelPair_zero_integrable ι L κ hκ G hG t f g
  calc
    _ ≤ ∫ z, ‖kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ G (fun _ => 0) t) f g z‖
          ∂((periodicLaw ι L).prod (periodicLaw ι L)) := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Periodic ι L × Periodic ι L,
        (freePeriodicKernel ι L κ t z.1 z.2 * ‖g z.1‖^2 +
          freePeriodicKernel ι L κ t z.1 z.2 * ‖f z.2‖^2) / 2
            ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
      apply integral_mono_ae hp.norm hm
      apply Filter.Eventually.of_forall
      intro z
      dsimp only [kernelPair, Pi.add_apply]
      rw [norm_mul, norm_mul, norm_star]
      have hk := periodicKernel_zero_le_free ι L κ hκ G hG t z.1 z.2
      have hn := freePeriodicKernel_nonneg ι L κ t z.1 z.2
      calc
        _ ≤ ‖g z.1‖ * freePeriodicKernel ι L κ t z.1 z.2 * ‖f z.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk (norm_nonneg _)) (norm_nonneg _)
        _ ≤ _ := by
          nlinarith [mul_nonneg hn (sq_nonneg (‖g z.1‖ - ‖f z.2‖))]
    _ = (‖g‖^2 + ‖f‖^2) / 2 := by
      rw [integral_div, integral_add hl hr, freePeriodic_left_sq_integral ι L κ hκ t g,
        freePeriodic_right_sq_integral ι L κ hκ t f]

end SFLean.Full.W.UFK10S
