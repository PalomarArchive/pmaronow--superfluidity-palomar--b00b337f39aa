module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Port of L4 probe P4, manuscript edaf382. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace SFLean.Normal.Scalar

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}

/-- From the `lintegral` form of the MGF bound to Mathlib's `HasSubgaussianMGF`. -/
theorem hasSubgaussianMGF_of_lintegral (hX : Measurable X) (c : ℝ≥0)
    (h : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (c * t ^ 2 / 2))) :
    HasSubgaussianMGF X c μ where
  integrable_exp_mul t := by
    refine ⟨(hX.const_mul t).exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => (Real.exp_pos _).le))]
    exact lt_of_le_of_lt (h t) ENNReal.ofReal_lt_top
  mgf_le t := by
    rw [mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω => (Real.exp_pos _).le))
      (hX.const_mul t).exp.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (h t)

/-- Two-sided tail: `P(|X| ≥ r) ≤ 2 e^{-r²/(2c)}` (Cor. 3.11, first bound). -/
theorem tail_abs (h : HasSubgaussianMGF X c μ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ |X ω|} ≤ 2 * Real.exp (-r ^ 2 / (2 * c)) := by
  have h1 := h.measure_ge_le hr
  have h2 := h.neg.measure_ge_le hr
  have hsub : {ω | r ≤ |X ω|} ⊆ {ω | r ≤ X ω} ∪ {ω | r ≤ (-X) ω} := by
    intro ω hω
    simp only [mem_setOf_eq, mem_union, Pi.neg_apply] at hω ⊢
    rcases le_abs'.mp hω with h' | h'
    · right; linarith
    · left; exact h'
  calc μ.real {ω | r ≤ |X ω|} ≤ μ.real ({ω | r ≤ X ω} ∪ {ω | r ≤ (-X) ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | r ≤ X ω} + μ.real {ω | r ≤ (-X) ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-r ^ 2 / (2 * c)) := by linarith

/-- Gamma integral in the form needed: `∫_0^∞ 2 e^{-t²/(2c)} t^{p-1} dt = (2c)^{p/2} Γ(p/2)`. -/
theorem gamma_integral (c p : ℝ) (hc : 0 < c) (hp : 0 < p) :
    ∫ t in Ioi (0 : ℝ), 2 * Real.exp (-t ^ 2 / (2 * c)) * t ^ (p - 1) ∂realLebesgue =
      (2 * c) ^ (p / 2) * Real.Gamma (p / 2) := by
  have hb : 0 < 1 / (2 * c) := by positivity
  have key := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p - 1) (b := 1 / (2 * c))
    (by norm_num) (by linarith) hb
  change (∫ x in Ioi (0 : ℝ),
    x ^ (p - 1) * Real.exp (-(1 / (2 * c)) * x ^ (2 : ℝ)) ∂realLebesgue) = _ at key
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), 2 * Real.exp (-t ^ 2 / (2 * c)) * t ^ (p - 1) =
      2 * (t ^ (p - 1) * Real.exp (-(1 / (2 * c)) * t ^ (2 : ℝ))) := by
    intro t _
    have : -t ^ 2 / (2 * c) = -(1 / (2 * c)) * t ^ 2 := by ring
    rw [Real.rpow_two, this]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, key]
  have h1 : (1 / (2 * c)) ^ (-(p - 1 + 1) / 2) = (2 * c) ^ (p / 2) := by
    rw [show -(p - 1 + 1) / 2 = -(p / 2) by ring, Real.rpow_neg (by positivity),
      Real.div_rpow (by norm_num) (by positivity), Real.one_rpow]
    field_simp
  rw [h1, show (p - 1 + 1) / 2 = p / 2 by ring]
  ring

/-- Moment bound (Cor. 3.11): `E|X|^p ≤ p (2c)^{p/2} Γ(p/2)` for `p > 0`. -/
theorem moment_le (hX : Measurable X) (h : HasSubgaussianMGF X c μ) (hc : 0 < (c : ℝ))
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ ≤
      ENNReal.ofReal (p * (2 * c) ^ (p / 2) * Real.Gamma (p / 2)) := by
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (ae_of_all _ (fun ω => abs_nonneg (X ω)))
    (continuous_abs.measurable.comp hX).aemeasurable hp]
  have htail : ∀ t ∈ Ioi (0 : ℝ), μ {a | t ≤ |X a|} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * c)) * t ^ (p - 1)) := by
    intro t ht
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (tail_abs h (le_of_lt ht))
  have hint : IntegrableOn (fun t => 2 * Real.exp (-t ^ 2 / (2 * c)) * t ^ (p - 1)) (Ioi 0) realLebesgue := by
    have hb : 0 < 1 / (2 * (c : ℝ)) := by positivity
    have h2 : IntegrableOn (fun x : ℝ => 2 * (x ^ (p - 1) * Real.exp (-(1 / (2 * c)) * x ^ (2 : ℝ))))
        (Ioi 0) realLebesgue :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := p - 1) (p := 2) (b := 1 / (2 * c))
        (by linarith) (by norm_num) hb).const_mul 2
    refine h2.congr_fun (fun t _ => ?_) measurableSet_Ioi
    have : -t ^ 2 / (2 * (c : ℝ)) = -(1 / (2 * c)) * t ^ 2 := by ring
    simp only [Real.rpow_two]
    rw [this]
    ring
  calc ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {a | t ≤ |X a|} * ENNReal.ofReal (t ^ (p - 1)) ∂realLebesgue
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi 0, ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * c)) *
          t ^ (p - 1)) ∂realLebesgue := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi htail)
    _ = ENNReal.ofReal p * ENNReal.ofReal (∫ t in Ioi (0 : ℝ),
          2 * Real.exp (-t ^ 2 / (2 * c)) * t ^ (p - 1) ∂realLebesgue) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt ht) _)
    _ = ENNReal.ofReal (p * (2 * c) ^ (p / 2) * Real.Gamma (p / 2)) := by
        rw [gamma_integral c p hc hp, ← ENNReal.ofReal_mul hp.le, mul_assoc]

/-- `cosh y ≥ 1 + y²/2`. -/
theorem one_add_sq_half_le_cosh (y : ℝ) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  have h := Real.hasSum_cosh y
  have hle := sum_le_hasSum (Finset.range 2) (fun n _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity)) h
  simpa [Finset.sum_range_succ] using hle

/-- Second moment (eq. (3.24) for unit vectors): `E X² ≤ c`. -/
theorem second_moment_le (h : HasSubgaussianMGF X c μ) : ∫ ω, X ω ^ 2 ∂μ ≤ c := by
  have hX2 : Integrable (fun ω => X ω ^ 2) μ := (h.memLp 2).integrable_sq
  -- for r > 0: (r²/2) E X² ≤ E[cosh(rX) - 1] ≤ e^{c r²/2} - 1 ≤ (c r²/2) e^{c r²/2}
  have hbound : ∀ r : ℝ, 0 < r → ∫ ω, X ω ^ 2 ∂μ ≤ c * Real.exp (c * r ^ 2 / 2) := by
    intro r hr
    have hp := h.integrable_exp_mul r
    have hm := h.integrable_exp_mul (-r)
    have hmp := h.mgf_le r
    have hmm := h.mgf_le (-r)
    simp only [mgf] at hmp hmm
    have hcosh : ∀ ω, 1 + (r * X ω) ^ 2 / 2 ≤
        (Real.exp (r * X ω) + Real.exp (-r * X ω)) / 2 := by
      intro ω
      have := one_add_sq_half_le_cosh (r * X ω)
      rw [Real.cosh_eq] at this
      simpa [neg_mul] using this
    have hX2' : Integrable (fun ω => (r * X ω) ^ 2 / 2) μ :=
      ((hX2.const_mul (r ^ 2)).div_const 2).congr (ae_of_all _ (fun ω => by ring))
    have hint : ∫ ω, (r * X ω) ^ 2 / 2 ∂μ ≤
        ∫ ω, ((Real.exp (r * X ω) + Real.exp (-r * X ω)) / 2 - 1) ∂μ :=
      integral_mono hX2' (((hp.add hm).div_const 2).sub (integrable_const 1))
        (fun ω => by have := hcosh ω; simp only; linarith)
    have hL : ∫ ω, (r * X ω) ^ 2 / 2 ∂μ = r ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ := by
      rw [← integral_const_mul]; congr 1; funext ω; ring
    have hR : ∫ ω, ((Real.exp (r * X ω) + Real.exp (-r * X ω)) / 2 - 1) ∂μ =
        ((∫ ω, Real.exp (r * X ω) ∂μ) + ∫ ω, Real.exp (-r * X ω) ∂μ) / 2 - 1 := by
      have e1 : ∫ ω, ((Real.exp (r * X ω) + Real.exp (-r * X ω)) / 2 - 1) ∂μ =
          ∫ ω, (Real.exp (r * X ω) + Real.exp (-r * X ω)) / 2 ∂μ - ∫ ω, (1 : ℝ) ∂μ :=
        integral_sub ((hp.add hm).div_const 2) (integrable_const 1)
      have e2 : ∫ ω, (Real.exp (r * X ω) + Real.exp (-r * X ω)) / 2 ∂μ =
          (∫ ω, (Real.exp (r * X ω) + Real.exp (-r * X ω)) ∂μ) / 2 := integral_div _ _
      have e3 : ∫ ω, (Real.exp (r * X ω) + Real.exp (-r * X ω)) ∂μ =
          ∫ ω, Real.exp (r * X ω) ∂μ + ∫ ω, Real.exp (-r * X ω) ∂μ := integral_add hp hm
      rw [e1, e2, e3]
      simp
    rw [hL, hR] at hint
    have hsq' : (-r) ^ 2 = r ^ 2 := by ring
    rw [hsq'] at hmm
    have hexp : Real.exp (c * r ^ 2 / 2) ≤ 1 + c * r ^ 2 / 2 * Real.exp (c * r ^ 2 / 2) := by
      have h1 := Real.add_one_le_exp (-(c * r ^ 2 / 2))
      have h2 : Real.exp (-(c * r ^ 2 / 2)) * Real.exp (c * r ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]; simp
      have h3 := Real.exp_pos (c * r ^ 2 / 2)
      nlinarith
    have hr2 : 0 < r ^ 2 := by positivity
    have : r ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ ≤ r ^ 2 / 2 * (c * Real.exp (c * r ^ 2 / 2)) := by
      nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  -- let r → 0
  have hlim : Filter.Tendsto (fun r : ℝ => (c : ℝ) * Real.exp (c * r ^ 2 / 2))
      (nhdsWithin 0 (Ioi 0)) (nhds (c * Real.exp (c * 0 ^ 2 / 2))) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((continuous_const.mul ((continuous_const.mul (continuous_pow 2)).div_const 2).rexp)).tendsto 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.exp_zero, mul_one] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall (fun r hr => hbound r hr))

end SFLean.Normal.Scalar

namespace SFLean.Normal
/-- P4 discharges the scalar analysis node used by N1b and N3b. -/
theorem node_n1a : NodeN1aStatement := by
  intro Ω _ μ _ X
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hX h
    exact Scalar.hasSubgaussianMGF_of_lintegral hX c h
  · intro c h
    exact ⟨(h.memLp 2).integrable_sq, Scalar.second_moment_le h⟩
  · intro c h r hr
    exact Scalar.tail_abs h hr
  · intro c hX h hc p hp
    exact Scalar.moment_le hX h hc hp
end SFLean.Normal
