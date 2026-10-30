module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2OP001

theorem hilbertBasis_square_sum {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis I ℂ H) (v : H) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (e i) v‖ ^ 2)) =
      ENNReal.ofReal (‖v‖ ^ 2) := by
  have h : HasSum (fun i => ‖inner ℂ (e i) v‖ ^ 2) (‖v‖ ^ 2) := by
    simpa [HilbertBasis.repr_apply_apply] using
      lp.hasSum_norm (p := 2) (by norm_num) (e.repr v)
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]

theorem l2_norm_square_integral {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (f : Lp ℂ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
    (Lp.aestronglyMeasurable f)
  simpa [ENNReal.ofReal_pow, ofReal_norm, Lp.enorm_def] using h.symm

theorem kernel_square_integral_eq_sum {A B I : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [Countable I]
    {μ : Measure A} {ν : Measure B} (S : Submodule ℂ (Lp ℂ 2 ν))
    (e : HilbertBasis I ℂ S) (r : A → S) (K : A → B → ℂ)
    (hrow : ∀ᵐ x ∂μ, (r x : Lp ℂ 2 ν) =ᵐ[ν] K x)
    (hc : ∀ i, AEMeasurable
      (fun x => ENNReal.ofReal (‖inner ℂ (e i) (r x)‖ ^ 2)) μ) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖K x y‖ ^ 2) ∂ν ∂μ) =
      ∑' i, ∫⁻ x, ENNReal.ofReal (‖inner ℂ (e i) (r x)‖ ^ 2) ∂μ := by
  calc
    _ = ∫⁻ x, ENNReal.ofReal (‖r x‖ ^ 2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hrow] with x hx
      calc
        _ = ∫⁻ y, ENNReal.ofReal (‖(r x : Lp ℂ 2 ν) y‖ ^ 2) ∂ν :=
          lintegral_congr_ae (hx.mono fun y hy =>
            congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) hy.symm)
        _ = _ := by simpa only [Submodule.norm_coe] using
          l2_norm_square_integral (r x : Lp ℂ 2 ν)
    _ = ∫⁻ x, ∑' i, ENNReal.ofReal (‖inner ℂ (e i) (r x)‖ ^ 2) ∂μ :=
      lintegral_congr fun x => (hilbertBasis_square_sum e (r x)).symm
    _ = _ := lintegral_tsum hc

theorem kernel_square_integral_eq_weights {A I : Type*}
    [MeasurableSpace A] [Countable I] {μ : Measure A}
    (S : Submodule ℂ (Lp ℂ 2 μ)) (e : HilbertBasis I ℂ S)
    (r : A → S) (K : A → A → ℂ) (w : I → ℝ)
    (hrow : ∀ᵐ x ∂μ, (r x : Lp ℂ 2 μ) =ᵐ[μ] K x)
    (hcoeff : ∀ i, ∀ᵐ x ∂μ,
      ‖inner ℂ (e i) (r x)‖ ^ 2 = w i ^ 2 * ‖(e i : Lp ℂ 2 μ) x‖ ^ 2) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖K x y‖ ^ 2) ∂μ ∂μ) =
      ∑' i, ENNReal.ofReal (w i ^ 2) := by
  have heq (i : I) :
      (fun x => ENNReal.ofReal (‖inner ℂ (e i) (r x)‖ ^ 2)) =ᵐ[μ]
        (fun x => ENNReal.ofReal (w i ^ 2) *
          ENNReal.ofReal (‖(e i : Lp ℂ 2 μ) x‖ ^ 2)) := by
    filter_upwards [hcoeff i] with x hx
    rw [hx, ENNReal.ofReal_mul (sq_nonneg _)]
  have hm (i : I) : AEMeasurable
      (fun x => ENNReal.ofReal (‖inner ℂ (e i) (r x)‖ ^ 2)) μ :=
    (aemeasurable_const.mul
      ((Lp.aestronglyMeasurable (e i : Lp ℂ 2 μ)).norm.aemeasurable.pow_const 2).ennreal_ofReal).congr
        (heq i).symm
  rw [kernel_square_integral_eq_sum S e r K hrow hm]
  apply tsum_congr
  intro i
  rw [lintegral_congr_ae (heq i), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [l2_norm_square_integral]
  have hn : ‖(e i : Lp ℂ 2 μ)‖ = 1 := by
    simpa only [Submodule.norm_coe] using e.orthonormal.norm_eq_one i
  simp [hn]

end SFLean.Full.W.F2OP001
