module

public import SFLean.Full.Contrib.RESID202.Modes
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID321
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID202

theorem ennreal_bessel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ℕ → H) (hv : Orthonormal ℂ v) (r : H) :
    (∑' k, ENNReal.ofReal (‖inner ℂ r (v k)‖ ^ 2)) ≤ ENNReal.ofReal (‖r‖ ^ 2) := by
  have hs := hv.inner_products_summable r
  have hb := hv.tsum_inner_products_le r
  simp_rw [norm_inner_symm r] at ⊢
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hs]
  exact ENNReal.ofReal_le_ofReal hb

theorem heatWeight_eq_half_exp_sq (s : SFLean.Full.Defs.Paths.Duration) (a : ℝ) :
    heatWeight s.val⁻¹ (a : EReal) =
      ENNReal.ofReal (‖(Real.exp (-(s.val / 2) * a) : ℂ)‖ ^ 2) := by
  have hs : s.val ≠ 0 := ne_of_gt s.property
  simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte,
    EReal.toReal_coe, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp
  <;> ring

theorem modeDensity_le_row_integral (g : Geometry) (e : ℕ → ℝ) (u : ℕ → Jet g 1)
    (hu : Orthonormal ℂ (fun k => (u k).1))
    (s : SFLean.Full.Defs.Paths.Duration) (X : Config 1)
    (r : Config 1 → ℂ) (hr : MemLp r 2 (configLaw g 1))
    (hc : ∀ k, inner ℂ (hr.toLp r) (u k).1 =
      (Real.exp (-(s.val / 2) * e k) : ℂ) * (u k).1 X) :
    modeDensity g e u s X ≤
      ∫⁻ Y, ENNReal.ofReal (‖r Y‖ ^ 2) ∂configLaw g 1 := by
  rw [SFLean.Full.Contrib.CC01.HalfTrace.integral_sq_norm r hr]
  refine le_trans ?_ (ennreal_bessel (fun k => (u k).1) hu (hr.toLp r))
  apply ENNReal.tsum_le_tsum
  intro k
  rw [hc k, heatWeight_eq_half_exp_sq, norm_mul, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]

end SFLean.Full.W.RESID321
