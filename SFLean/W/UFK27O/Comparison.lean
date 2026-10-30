module

public import SFLean.W.UFK27O.FreeKernel

@[expose] public section

/-! The free heat deficit is at most twice the killed heat deficit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK27O

open Operators Contrib.BHYP UFK10S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Length}

/-- Young's bound for a kernel dominated by the free kernel. -/
theorem dominated_pair_bound (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (k : Periodic ι L → Periodic ι L → ℂ)
    (hk : ∀ x y, ‖k x y‖ ≤ freePeriodicKernel ι L κ t x y)
    (f g : PeriodicL2 ι L)
    (hi : Integrable (kernelPair (periodicLaw ι L) k f g)
      ((periodicLaw ι L).prod (periodicLaw ι L))) :
    ‖∫ z, kernelPair (periodicLaw ι L) k f g z
        ∂((periodicLaw ι L).prod (periodicLaw ι L))‖ ≤ (‖g‖ ^ 2 + ‖f‖ ^ 2) / 2 := by
  letI := HFKA06.periodicLaw_finite ι L
  have hl := freePeriodic_left_sq_integrable ι L κ hκ t g
  have hr := freePeriodic_right_sq_integrable ι L κ hκ t f
  have hm := (hl.add hr).div_const 2
  calc
    _ ≤ ∫ z, ‖kernelPair (periodicLaw ι L) k f g z‖
          ∂((periodicLaw ι L).prod (periodicLaw ι L)) := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Periodic ι L × Periodic ι L,
        (freePeriodicKernel ι L κ t z.1 z.2 * ‖g z.1‖ ^ 2 +
          freePeriodicKernel ι L κ t z.1 z.2 * ‖f z.2‖ ^ 2) / 2
            ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
      apply integral_mono_ae hi.norm hm
      apply Filter.Eventually.of_forall
      intro z
      dsimp only [kernelPair, Pi.add_apply]
      rw [norm_mul, norm_mul, norm_star]
      have hz := hk z.1 z.2
      have hn := freePeriodicKernel_nonneg ι L κ t z.1 z.2
      calc
        _ ≤ ‖g z.1‖ * freePeriodicKernel ι L κ t z.1 z.2 * ‖f z.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz (norm_nonneg _)) (norm_nonneg _)
        _ ≤ _ := by
          nlinarith [mul_nonneg hn (sq_nonneg (‖g z.1‖ - ‖f z.2‖))]
    _ = (‖g‖ ^ 2 + ‖f‖ ^ 2) / 2 := by
      rw [integral_div, integral_add hl hr, freePeriodic_left_sq_integral ι L κ hκ t g,
        freePeriodic_right_sq_integral ι L κ hκ t f]

theorem free_le_twice_killed (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (Periodic ι L)) (hH : IsOpen H) (t : Defs.Paths.Duration) (w : PeriodicL2 ι L) :
    ‖w‖ ^ 2 - (inner ℂ w (freeVec ι L κ hκ t w)).re ≤
      2 * (‖w‖ ^ 2 - (∫ z, kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ H (fun _ => 0) t) w w z
          ∂((periodicLaw ι L).prod (periodicLaw ι L))).re) := by
  letI := HFKA06.periodicLaw_finite ι L
  let kH := periodicKernel ι L κ H (fun _ => 0) t
  let kF := freeKernelC ι L κ t
  let k : Periodic ι L → Periodic ι L → ℂ := fun x y => 2 * kH x y - kF x y
  have hiH := HFKA06.kernelPair_zero_integrable ι L κ hκ H hH t w w
  have hiF := freePair_integrable ι L κ hκ t w w
  have hpt : kernelPair (periodicLaw ι L) k w w =
      fun z => 2 * kernelPair (periodicLaw ι L) kH w w z -
        kernelPair (periodicLaw ι L) kF w w z := by
    funext z
    simp only [kernelPair, k]
    ring
  have hi : Integrable (kernelPair (periodicLaw ι L) k w w)
      ((periodicLaw ι L).prod (periodicLaw ι L)) := by
    rw [hpt]
    exact (hiH.const_mul 2).sub hiF
  have hk : ∀ x y, ‖k x y‖ ≤ freePeriodicKernel ι L κ t x y := by
    intro x y
    have h1 := periodicKernel_zero_le_free ι L κ hκ H hH t x y
    have he := HFKA06.periodicKernel_zero_eq ι L κ hκ H hH t x y
    set r := (periodicMass ι L κ H (fun _ => 0) t x y).toReal
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hkH : kH x y = (r : ℂ) := he
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] at h1
    simp only [k, hkH, kF, freeKernelC]
    rw [show (2 : ℂ) * (r : ℂ) - (freePeriodicKernel ι L κ t x y : ℂ) =
      ((2 * r - freePeriodicKernel ι L κ t x y : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hb := dominated_pair_bound κ hκ t k hk w w hi
  have hint : (∫ z, kernelPair (periodicLaw ι L) k w w z
      ∂((periodicLaw ι L).prod (periodicLaw ι L))) =
      2 * (∫ z, kernelPair (periodicLaw ι L) kH w w z
        ∂((periodicLaw ι L).prod (periodicLaw ι L))) -
      ∫ z, kernelPair (periodicLaw ι L) kF w w z
        ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
    rw [hpt, integral_sub (hiH.const_mul 2) hiF, integral_const_mul]
  rw [inner_freeVec]
  have hre := (Complex.re_le_norm _).trans hb
  rw [hint] at hre
  simp only [Complex.sub_re, Complex.mul_re] at hre
  norm_num at hre
  change ‖w‖ ^ 2 - (∫ z, kernelPair (periodicLaw ι L) kF w w z
      ∂((periodicLaw ι L).prod (periodicLaw ι L))).re ≤
    2 * (‖w‖ ^ 2 - (∫ z, kernelPair (periodicLaw ι L) kH w w z
      ∂((periodicLaw ι L).prod (periodicLaw ι L))).re)
  linarith

end SFLean.Full.W.UFK27O
