module

public import SFLean.Full.Contrib.DEDUP04.RawEnergy
public import SFLean.W.THW036.Fiber
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.DEDUP04

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f d : α → ℝ}

theorem integrable_product_of_squares
    (hf : AEStronglyMeasurable f μ) (hd : AEStronglyMeasurable d μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hd2 : Integrable (fun x => d x ^ 2) μ) :
    Integrable (fun x => f x * d x) μ :=
  ((memLp_two_iff_integrable_sq hf).2 hf2).integrable_mul
    ((memLp_two_iff_integrable_sq hd).2 hd2)

theorem projection_square_integrable
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hd2 : Integrable (fun x => d x ^ 2) μ)
    (hfd : Integrable (fun x => f x * d x) μ) (t : ℝ) :
    Integrable (fun x => (d x - t * f x) ^ 2) μ := by
  have h := (hd2.sub (hfd.const_mul (2*t))).add (hf2.const_mul (t^2))
  change Integrable (fun x => d x^2 - (2*t)*(f x*d x) + t^2*f x^2) μ at h
  convert h using 1
  funext x
  ring

theorem projection_square_integral
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hd2 : Integrable (fun x => d x ^ 2) μ)
    (hfd : Integrable (fun x => f x * d x) μ) (t : ℝ) :
    (∫ x, (d x - t * f x) ^ 2 ∂μ) =
      (∫ x, d x ^ 2 ∂μ) - 2*t*(∫ x, f x * d x ∂μ) +
        t^2*(∫ x, f x ^ 2 ∂μ) := by
  have he : (fun x => (d x - t * f x)^2) =
      fun x => d x^2 - (2*t)*(f x*d x) + t^2*f x^2 := by
    funext x
    ring
  rw [he]
  have hsub : Integrable (fun x => d x^2 - (2*t)*(f x*d x)) μ :=
    hd2.sub (hfd.const_mul _)
  rw [integral_add hsub (hf2.const_mul (t^2)),
    integral_sub hd2 (hfd.const_mul (2*t)), integral_const_mul, integral_const_mul]

theorem normalized_projection_integrable
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hd2 : Integrable (fun x => d x ^ 2) μ)
    (hfd : Integrable (fun x => f x * d x) μ) (t s : ℝ) (_hs : 0 < s) :
    Integrable (fun x => ((d x - t * f x) / s) ^ 2) μ := by
  simpa only [div_pow] using (projection_square_integrable hf2 hd2 hfd t).div_const (s^2)

theorem normalized_projection_contraction
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hd2 : Integrable (fun x => d x ^ 2) μ)
    (hfd : Integrable (fun x => f x * d x) μ)
    {m : ℝ} (hm : 0 < m) (hfm : (∫ x, f x ^ 2 ∂μ) = m) :
    (∫ x, ((d x - ((∫ z, f z*d z ∂μ)/m)*f x) / Real.sqrt m)^2 ∂μ) ≤
      (∫ x, d x^2 ∂μ) / m := by
  simp_rw [div_pow]
  rw [integral_div, Real.sq_sqrt hm.le,
    projection_square_integral hf2 hd2 hfd, hfm]
  apply div_le_div_of_nonneg_right _ hm.le
  have hnonneg : 0 ≤ (∫ x, f x*d x ∂μ)^2 / m := div_nonneg (sq_nonneg _) hm.le
  calc
    _ = (∫ x, d x^2 ∂μ) - (∫ x, f x*d x ∂μ)^2/m := by
      field_simp; ring
    _ ≤ _ := sub_le_self _ hnonneg

end SFLean.Full.W.DEDUP04
