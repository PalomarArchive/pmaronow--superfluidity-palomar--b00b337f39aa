module

public import SFLean.W.THW048.PoincareReduction
public import SFLean.W.THW002.ScalarBounds

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THX010

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW048

theorem sparse_l2_factor_two {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] (E : Set A) (hE : MeasurableSet E)
    (hhalf : μ univ / 2 ≤ μ E) (f : Lp ℂ 2 μ) (z : ℂ)
    (hzero : ∀ᵐ x ∂μ.restrict E, f x = 0)
    (horth : inner ℂ (f - Lp.const 2 μ z) (Lp.const 2 μ z) = 0) :
    ‖f‖ ^ 2 ≤ 2 * ‖f - Lp.const 2 μ z‖ ^ 2 := by
  let w := Lp.const 2 μ z
  let wC := indicatorConstLp 2 hE.compl (measure_ne_top μ Eᶜ) z
  have hmass : 2 * μ.real Eᶜ ≤ μ.real univ := by
    have hh := ENNReal.toReal_mono (measure_ne_top μ E) hhalf
    have hc := measureReal_add_measureReal_compl hE (μ := μ)
    norm_num [ENNReal.toReal_div, measureReal_def] at hh
    change μ.real univ / 2 ≤ μ.real E at hh
    linarith
  have hconst : ‖w‖ ^ 2 = μ.real univ * ‖z‖ ^ 2 := by
    rw [Lp.norm_const' 2 μ z (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm]
  have hC : ‖wC‖ ^ 2 = μ.real Eᶜ * ‖z‖ ^ 2 := by
    rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm]
  have hinner : inner ℂ f wC = inner ℂ f w := by
    rw [L2.inner_def, L2.inner_def]
    have hz := (ae_restrict_iff' hE).mp hzero
    apply integral_congr_ae
    filter_upwards [hz, indicatorConstLp_coeFn (p := 2) (hs := hE.compl)
      (hμs := measure_ne_top μ Eᶜ) (c := z), Lp.coeFn_const 2 μ z] with x hx hxc hxw
    change inner ℂ (f x) (wC x) = inner ℂ (f x) (w x)
    rw [hxc, hxw]
    by_cases he : x ∈ E
    · simp [he, hx he]
    · simp [he]
  have hi : inner ℂ f wC = inner ℂ w w := by
    rw [hinner]
    exact sub_eq_zero.mp (by simpa only [inner_sub_left] using horth)
  have hcs := norm_inner_le_norm (𝕜 := ℂ) f wC
  rw [hi, ← inner_self_re_eq_norm, inner_self_eq_norm_sq] at hcs
  have hnorm : ‖w‖ ^ 2 ≤ ‖f‖ * ‖wC‖ := by
    exact hcs
  have hsmall : 2 * ‖wC‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hC, hconst]
    nlinarith [mul_le_mul_of_nonneg_right hmass (sq_nonneg ‖z‖)]
  have hsq := (sq_le_sq₀ (sq_nonneg ‖w‖)
    (mul_nonneg (norm_nonneg f) (norm_nonneg wC))).mpr hnorm
  have hmean : 2 * ‖w‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    by_cases hw : ‖w‖ ^ 2 = 0
    · rw [hw, mul_zero]
      exact sq_nonneg _
    · have hp : 0 < ‖w‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw)
      have hs := mul_le_mul_of_nonneg_left hsmall (sq_nonneg ‖f‖)
      nlinarith [hsq]
  have hsplit : ‖f‖ ^ 2 = ‖f - w‖ ^ 2 + ‖w‖ ^ 2 := by
    simpa only [sub_add_cancel, pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f - w) w horth
  change ‖f‖ ^ 2 ≤ 2 * ‖f - w‖ ^ 2
  linarith

theorem sparse_projection_factor_two {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] (E : Set A) (hE : MeasurableSet E)
    (hhalf : μ univ / 2 ≤ μ E) (f : Lp ℂ 2 μ)
    (hzero : ∀ᵐ x ∂μ.restrict E, f x = 0) :
    ‖f‖ ^ 2 ≤ 2 * ‖f - constantProjection μ f‖ ^ 2 := by
  obtain ⟨z, hz, ho⟩ := constantProjection_exists μ f
  rw [hz]
  exact sparse_l2_factor_two μ E hE hhalf f z hzero ho

end SFLean.Full.W.THX010
