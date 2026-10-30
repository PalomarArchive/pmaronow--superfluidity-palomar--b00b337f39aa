module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.THW007

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def multiplier (q : α → ℂ) (hq : MemLp q ∞ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 (hq.toLp q)

theorem multiplier_ae (q : α → ℂ) (hq : MemLp q ∞ μ) (v : Lp ℂ 2 μ) :
    multiplier q hq v =ᵐ[μ] fun x => q x * v x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hq.toLp q) v,
    hq.coeFn_toLp] with x hx hq'
  simpa only [multiplier, ContinuousLinearMap.holderL_apply_apply, hq',
    ContinuousLinearMap.mul_apply'] using hx

theorem multiplier_inner (q : α → ℂ) (hq : MemLp q ∞ μ) (u v : Lp ℂ 2 μ) :
    inner ℂ u (multiplier q hq v) = ∫ x, q x * star (u x) * v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae q hq v] with x hx
  rw [hx, RCLike.inner_apply]
  change q x * v x * star (u x) = q x * star (u x) * v x
  ring

theorem multiplier_pair_integrable (q : α → ℂ) (hq : MemLp q ∞ μ)
    (u v : Lp ℂ 2 μ) : Integrable (fun x => q x * star (u x) * v x) μ := by
  refine (L2.integrable_inner u (multiplier q hq v)).congr ?_
  filter_upwards [multiplier_ae q hq v] with x hx
  rw [hx, RCLike.inner_apply]
  change q x * v x * star (u x) = q x * star (u x) * v x
  ring

theorem real_multiplier_symmetric (q : α → ℝ)
    (hq : MemLp (fun x => (q x : ℂ)) ∞ μ) :
    (multiplier (fun x => (q x : ℂ)) hq).IsSymmetric := by
  intro u v
  change inner ℂ (multiplier (fun x => (q x : ℂ)) hq u) v =
    inner ℂ u (multiplier (fun x => (q x : ℂ)) hq v)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae (fun x => (q x : ℂ)) hq u,
    multiplier_ae (fun x => (q x : ℂ)) hq v] with x hu hv
  rw [hu, hv]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem real_multiplier_nonneg (q : α → ℝ)
    (hq : MemLp (fun x => (q x : ℂ)) ∞ μ) (hn : ∀ x, 0 ≤ q x) (u : Lp ℂ 2 μ) :
    0 ≤ (inner ℂ u (multiplier (fun x => (q x : ℂ)) hq u)).re := by
  rw [multiplier_inner]
  change 0 ≤ RCLike.re (∫ x, (q x : ℂ) * star (u x) * u x ∂μ)
  rw [← integral_re (multiplier_pair_integrable _ hq u u)]
  apply integral_nonneg
  intro x
  change 0 ≤ ((q x : ℂ) * star (u x) * u x).re
  have he : (q x : ℂ) * star (u x) * u x = (q x * ‖u x‖ ^ 2 : ℝ) := by
    simp only [Complex.star_def, mul_assoc, Complex.conj_mul', Complex.ofReal_mul,
      Complex.ofReal_pow]
  rw [he, Complex.ofReal_re]
  exact mul_nonneg (hn x) (sq_nonneg _)

theorem scalar_pair_integrable (u v : Lp ℂ 2 μ) :
    Integrable (fun x => star (u x) * v x) μ := by
  refine (L2.integrable_inner u v).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply, Complex.star_def]
  ring

theorem scalar_inner_integral (u v : Lp ℂ 2 μ) :
    inner ℂ u v = ∫ x, star (u x) * v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [RCLike.inner_apply, Complex.star_def]
    ring

theorem multiplier_const_sub_inner (q : α → ℂ) (hq : MemLp q ∞ μ) (C : ℂ)
    (hr : MemLp (fun x => C - q x) ∞ μ) (u v : Lp ℂ 2 μ) :
    inner ℂ u (multiplier (fun x => C - q x) hr v) =
      C * inner ℂ u v - ∫ x, q x * star (u x) * v x ∂μ := by
  rw [multiplier_inner]
  calc
    _ = ∫ x, C * (star (u x) * v x) - q x * star (u x) * v x ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring
    _ = (∫ x, C * (star (u x) * v x) ∂μ) -
        ∫ x, q x * star (u x) * v x ∂μ :=
      integral_sub ((scalar_pair_integrable u v).const_mul C)
        (multiplier_pair_integrable q hq u v)
    _ = _ := by rw [integral_const_mul, ← scalar_inner_integral]

end SFLean.Full.W.THW007
