module

public import SFLean.W.OPW017.Support
public import SFLean.W.OPW017.Pointwise
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW017

open SFLean.Full.Operators

theorem integral_norm_sq {N : ℕ} (f : ContainerL2 N) :
    (∫ X, ‖f X‖ ^ 2 ∂ambientLaw N) = ‖f‖ ^ 2 := by
  calc
    (∫ X, ‖f X‖ ^ 2 ∂ambientLaw N) =
        ∫ X, (inner ℂ (f X) (f X)).re ∂ambientLaw N := by
      congr 1
      funext X
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (f X)).symm
    _ = (inner ℂ f f).re := integral_re (L2.integrable_inner (𝕜 := ℂ) f f)
    _ = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f

theorem angular_pair_norm_le {N : ℕ} {U : Set R3} {a : ℝ}
    (n center : R3) (R : ℝ) (hR : 0 ≤ R) (hn : ‖n‖ = 1)
    (hU : ∀ x ∈ U, ‖x - center‖ ≤ R) {u : ContainerJet N}
    (hu : u ∈ containerFormDomain N U a) (ε : ℝ) (hε : 0 < ε) :
    ‖angularPair n center u u‖ ≤
      ε * kinetic u + (N : ℝ) * R ^ 2 / (4 * ε) * ‖scalar u‖ ^ 2 := by
  have hg (p : Direction N) :
      Integrable (fun X => ‖gradient u p X‖ ^ 2) (ambientLaw N) :=
    (Lp.memLp (gradient u p)).integrable_norm_pow (by norm_num)
  have hf : Integrable (fun X => ‖scalar u X‖ ^ 2) (ambientLaw N) :=
    (Lp.memLp (scalar u)).integrable_norm_pow (by norm_num)
  have hmajor : Integrable (fun X =>
      ε * (∑ p : Direction N, ‖gradient u p X‖ ^ 2) +
        (N : ℝ) * R ^ 2 / (4 * ε) * ‖scalar u X‖ ^ 2) (ambientLaw N) :=
    ((integrable_finsetSum _ fun p _ => hg p).const_mul ε).add
      (hf.const_mul _)
  have hbound : ∀ᵐ X ∂ambientLaw N, ‖angularIntegrand n center u u X‖ ≤
      ε * (∑ p : Direction N, ‖gradient u p X‖ ^ 2) +
        (N : ℝ) * R ^ 2 / (4 * ε) * ‖scalar u X‖ ^ 2 :=
    (scalar_support hu).mono fun X hz =>
      angularIntegrand_norm_le n center R hR hn hU u ε hε X hz
  unfold angularPair
  split_ifs with hi
  · calc
      ‖∫ X, angularIntegrand n center u u X ∂ambientLaw N‖ ≤
          ∫ X, (ε * (∑ p : Direction N, ‖gradient u p X‖ ^ 2) +
            (N : ℝ) * R ^ 2 / (4 * ε) * ‖scalar u X‖ ^ 2) ∂ambientLaw N :=
        norm_integral_le_of_norm_le hmajor hbound
      _ = _ := by
        rw [integral_add ((integrable_finsetSum _ fun p _ => hg p).const_mul ε)
          (hf.const_mul _), integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun p _ => hg p]
        simp only [integral_norm_sq, kinetic]
  · simp only [norm_zero]
    exact add_nonneg
      (mul_nonneg hε.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg R))
        (by positivity)) (sq_nonneg _))

theorem ContainerAngularBoundStatement_holds :
    SFLean.Full.Operators.ContainerAngularBoundStatement := by
  intro N U a n center R hR hn hU u hu ε hε
  exact (Complex.abs_re_le_norm _).trans
    (angular_pair_norm_le n center R hR hn hU hu ε hε)

end SFLean.Full.W.OPW017
