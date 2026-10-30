module

public import SFLean.Full.Magnetic.FormNodes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX039

open SFLean.Full.Magnetic
open SFLean.Full.Defs

theorem cross_sq_le (v w : Paths.R3) :
    ‖Paths.cross3 v w‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  have h := cross_dot_cross (WithLp.ofLp v) (WithLp.ofLp w)
    (WithLp.ofLp v) (WithLp.ofLp w)
  simp only [dotProduct_comm] at h
  simp only [Paths.cross3, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, ← pow_two] at h
  nlinarith [sq_nonneg (∑ i, v.ofLp i * w.ofLp i)]

theorem scalar_supported (p : Problem) (hp : Valid p) (u : Jet p)
    (hu : u ∈ formDomain p) :
    ∀ᵐ X ∂Operators.torusLaw p.N p.M, X ∉ p.domain → Operators.scalar u X = 0 := by
  let μ := Operators.torusLaw p.N p.M
  have hμ : μ.restrict p.domainᶜ ≤ (1 : ℝ≥0∞) • μ := by
    simpa using (Measure.restrict_le_self (μ := μ) (s := p.domainᶜ))
  let R : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 (μ.restrict p.domainᶜ) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hμ
  have hR (v : Lp ℂ 2 μ) :
      R v = 0 ↔ ∀ᵐ X ∂μ, X ∉ p.domain → v X = 0 := by
    have hc := Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) hμ v
    rw [Lp.ext_iff]
    constructor
    · intro h
      apply (ae_restrict_iff' hp.2.1.measurableSet.compl).mp
      filter_upwards [hc, h, Lp.coeFn_zero ℂ 2 (μ.restrict p.domainᶜ)] with X hX hY hZ
      exact hX.symm.trans (hY.trans hZ)
    · intro h
      have hh := (ae_restrict_iff' hp.2.1.measurableSet.compl).mpr h
      filter_upwards [hc, hh, Lp.coeFn_zero ℂ 2 (μ.restrict p.domainᶜ)] with X hX hY hZ
      exact hX.trans (hY.trans hZ.symm)
  apply (hR _).mp
  apply closure_minimal ?_
    (isClosed_eq (R.continuous.comp (PiLp.continuous_apply 2 _ none)) continuous_const) hu
  intro v hv
  obtain ⟨f, _, _, hs, hf, hg, rfl⟩ := hv
  apply (hR _).mpr
  filter_upwards [hf.coeFn_toLp] with X hX hn
  change hf.toLp f X = 0
  rw [hX]
  exact image_eq_zero_of_notMem_tsupport (fun h => hn (hs h))

theorem integral_sq_norm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) : (∫ X, ‖f X‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  calc
    _ = ∫ X, (inner ℂ (f X) (f X)).re ∂μ := by
      simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = (inner ℂ f f).re := integral_re (L2.integrable_inner (𝕜 := ℂ) f f)
    _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) f

theorem coefficient_sq_sum_le (p : Problem) (hp : Valid p) (X : State p)
    (hX : X ∈ p.domain) :
    ∑ d : Paths.Direction p.N, coefficient p X d ^ 2 ≤
      (p.N : ℝ) * ‖p.field‖ ^ 2 * p.radius ^ 2 / 4 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin p.N,
        (1/4 : ℝ) * ‖Paths.cross3 p.field
          (Paths.representative p.N p.M X i - p.center)‖ ^ 2 := by
      congr 1
      ext i
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      dsimp [coefficient]
      ring
    _ ≤ ∑ _i : Fin p.N, (1/4 : ℝ) * (‖p.field‖ ^ 2 * p.radius ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (cross_sq_le _ _).trans (mul_le_mul_of_nonneg_left
        (sq_le_sq₀ (norm_nonneg _) hp.2.2.2.2.2.2.1.le |>.2
          (hp.2.2.2.2.2.2.2 X hX i)) (sq_nonneg _))
    _ = _ := by simp; ring

theorem complex_lower (z w : ℂ) :
    (1/2 : ℝ) * ‖z‖ ^ 2 - ‖w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
  have h := norm_add_le (z - w) w
  rw [sub_add_cancel] at h
  have hsq : ‖z‖ ^ 2 ≤ (‖z-w‖ + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z) h 2
  nlinarith [sq_nonneg (‖z-w‖ - ‖w‖)]

theorem integral_norm_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : Lp ℂ 2 μ) :
    (∫ X, ‖f X‖ * ‖g X‖ ∂μ) ≤ ‖f‖ * ‖g‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff])
    (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
  simpa only [Real.rpow_two, integral_sq_norm, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)] using h

theorem star_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  simp [Complex.mul_re, Complex.normSq_apply,
    ← Complex.normSq_eq_norm_sq]

theorem magneticIntegrand_diag (p : Problem) (u : Jet p) (X : State p) :
    (magneticIntegrand p u u X).re =
      (∑ d : Paths.Direction p.N,
        ‖-Complex.I * Operators.gradient u d X -
          (coefficient p X d : ℂ) * Operators.scalar u X‖ ^ 2) +
      p.potential X * ‖Operators.scalar u X‖ ^ 2 := by
  simp only [magneticIntegrand, Complex.add_re, Complex.re_sum, star_self_re]
  congr 1
  rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, star_self_re]

theorem magneticIntegrand_lower (p : Problem) (hp : Valid p) (u : Jet p)
    (X : State p) (hX : X ∉ p.domain → Operators.scalar u X = 0) :
    (1/2 : ℝ) * (∑ d : Paths.Direction p.N, ‖Operators.gradient u d X‖ ^ 2) -
      shift p * ‖Operators.scalar u X‖ ^ 2 ≤ (magneticIntegrand p u u X).re := by
  classical
  rw [magneticIntegrand_diag]
  have hcoef : (∑ d : Paths.Direction p.N, coefficient p X d ^ 2) *
      ‖Operators.scalar u X‖ ^ 2 ≤
      ((p.N : ℝ) * ‖p.field‖ ^ 2 * p.radius ^ 2 / 4) *
        ‖Operators.scalar u X‖ ^ 2 := by
    by_cases hx : X ∈ p.domain
    · exact mul_le_mul_of_nonneg_right (coefficient_sq_sum_le p hp X hx) (sq_nonneg _)
    · simp [hX hx]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun d _ =>
    complex_lower (-Complex.I * Operators.gradient u d X)
      ((coefficient p X d : ℂ) * Operators.scalar u X))
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have hpot := mul_le_mul_of_nonneg_right (neg_le_of_abs_le (hp.2.2.2.2.2.1 X))
    (sq_nonneg ‖Operators.scalar u X‖)
  dsimp [shift]
  nlinarith

theorem shiftedPair_lower (hint : N14IntegrabilityStatement)
    (p : Problem) (hp : Valid p) (u : Jet p) (hu : u ∈ formDomain p) :
    (1/2 : ℝ) * Operators.kinetic u + ‖Operators.scalar u‖ ^ 2 ≤
      (shiftedPair p u u).re := by
  have hsq (f : Hilbert p) :
      Integrable (fun X => ‖f X‖ ^ 2) (Operators.torusLaw p.N p.M) :=
    (Lp.memLp f).integrable_norm_pow (by norm_num)
  have hi := integral_mono_ae
    (((integrable_finsetSum _ (fun d _ => hsq (Operators.gradient u d))).const_mul
      (1/2 : ℝ)).sub ((hsq (Operators.scalar u)).const_mul (shift p)))
    (hint p hp u hu u hu).re
    ((scalar_supported p hp u hu).mono (fun X hX => magneticIntegrand_lower p hp u X hX))
  simp only [Pi.sub_apply] at hi
  rw [integral_sub, integral_const_mul, integral_finsetSum, integral_const_mul] at hi
  · simp only [integral_sq_norm] at hi
    have hr := integral_re (hint p hp u hu u hu)
    change _ = (magneticPair p u u).re at hr
    rw [hr] at hi
    simp only [shiftedPair, Complex.add_re, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    dsimp [Operators.kinetic] at *
    nlinarith
  · exact fun d _ => hsq (Operators.gradient u d)
  · exact (integrable_finsetSum _ (fun d _ => hsq (Operators.gradient u d))).const_mul _
  · exact (hsq (Operators.scalar u)).const_mul _

end SFLean.Full.W.MGX039
