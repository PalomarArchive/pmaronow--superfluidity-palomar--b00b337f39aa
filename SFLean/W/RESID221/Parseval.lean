module

public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID221

/-- Rowwise Parseval needs row regularity only almost everywhere. -/
theorem kernelTrace_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ]
    (S : Submodule ℂ (Lp ℂ 2 μ)) (e : HilbertBasis ℕ ℂ S)
    (k : X → X → ℂ) (w : ℕ → ℂ)
    (hr : ∀ᵐ x ∂μ, ∃ hx : MemLp (k x) 2 μ, hx.toLp (k x) ∈ S)
    (hc : ∀ j, ∀ᵐ x ∂μ, ∀ hx : MemLp (k x) 2 μ,
      inner ℂ (hx.toLp (k x)) (e j : Lp ℂ 2 μ) =
        w j * (e j : Lp ℂ 2 μ) x) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖k x y‖ ^ 2) ∂μ ∂μ) =
      ∑' j, ENNReal.ofReal (‖w j‖ ^ 2) := by
  have hrow : ∀ᵐ x ∂μ,
      (∫⁻ y, ENNReal.ofReal (‖k x y‖ ^ 2) ∂μ) =
        ∑' j, ENNReal.ofReal (‖w j * (e j : Lp ℂ 2 μ) x‖ ^ 2) := by
    filter_upwards [hr, ae_all_iff.mpr hc] with x hx hcoeff
    obtain ⟨hx, hS⟩ := hx
    rw [Contrib.CC01.HalfTrace.integral_sq_norm _ hx]
    calc
      _ = ∑' j, ENNReal.ofReal
          (‖inner ℂ (hx.toLp (k x)) (e j : Lp ℂ 2 μ)‖ ^ 2) :=
        Contrib.CC01.HalfTrace.basis_parseval e (⟨hx.toLp (k x), hS⟩ : S)
      _ = _ := tsum_congr fun j => by rw [hcoeff j hx]
  rw [lintegral_congr_ae hrow, lintegral_tsum]
  · apply tsum_congr
    intro j
    simp_rw [norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg ‖w j‖)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Contrib.CC01.HalfTrace.integral_sq_norm _ (Lp.memLp _), Lp.toLp_coeFn]
    have hn : ‖(e j : Lp ℂ 2 μ)‖ = 1 := e.orthonormal.norm_eq_one j
    simp only [hn, one_pow, ENNReal.ofReal_one, mul_one]
  · intro j
    exact (((Lp.aestronglyMeasurable (e j : Lp ℂ 2 μ)).const_mul (w j)).norm.pow 2).aemeasurable.ennreal_ofReal

/-- Rows in the zero carrier have zero integrated square. -/
theorem kernelSquare_zero_of_carrier_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Submodule ℂ (Lp ℂ 2 μ))
    (hS : ∀ f ∈ S, f = 0) (k : X → X → ℂ)
    (hr : ∀ᵐ x ∂μ, ∃ hx : MemLp (k x) 2 μ, hx.toLp (k x) ∈ S) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖k x y‖ ^ 2) ∂μ ∂μ) = 0 := by
  have hz : ∀ᵐ x ∂μ, (∫⁻ y, ENNReal.ofReal (‖k x y‖ ^ 2) ∂μ) = 0 := by
    filter_upwards [hr] with x hx
    obtain ⟨hx, hm⟩ := hx
    rw [Contrib.CC01.HalfTrace.integral_sq_norm _ hx, hS _ hm]
    simp
  rw [lintegral_congr_ae hz, lintegral_zero]

end SFLean.Full.W.RESID221
