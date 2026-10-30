module

public import SFLean.Full.Contrib.ACAL45.Residuals
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID216
open SFLean.Full.Thermal.Energy

theorem integral_sq_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (hf.toLp f) (hf.toLp f))]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [hx, inner_self_eq_norm_sq]

theorem tensor_square_integrable {g : Geometry} {j : ℕ}
    (u v : Scalar g j) (w : ℝ) :
    Integrable (fun Z : Config j × Config j =>
      ‖(w : ℂ) * u Z.1 * star (v Z.2)‖ ^ 2)
      ((configLaw g j).prod (configLaw g j)) := by
  have := THX002.configLaw_sigmaFinite g j
  convert ((THX002.scalar_norm_sq_integrable u).mul_prod
    (THX002.scalar_norm_sq_integrable v)).const_mul (|w| ^ 2) using 1
  ext Z
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  ring

theorem tensor_square_integral {g : Geometry} {j : ℕ}
    (u v : Scalar g j) (w : ℝ) :
    (∫ Z : Config j × Config j, ‖(w : ℂ) * u Z.1 * star (v Z.2)‖ ^ 2
      ∂(configLaw g j).prod (configLaw g j)) = |w| ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have := THX002.configLaw_sigmaFinite g j
  simp_rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_assoc]
  rw [integral_const_mul, integral_prod_mul
    (fun X : Config j => ‖u X‖ ^ 2) (fun Y : Config j => ‖v Y‖ ^ 2),
    THW025.scalar_norm_sq_integral,
    THW025.scalar_norm_sq_integral]

/-- Summing the weighted product functions in L² gives a norm bound of one. -/
theorem stateKernel_square_bound {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) :
    MemLp (fun Z : Config j × Config j => stateKernel σ Z.1 Z.2) 2
        ((configLaw g j).prod (configLaw g j)) ∧
      (∫ Z : Config j × Config j, ‖stateKernel σ Z.1 Z.2‖ ^ 2
        ∂(configLaw g j).prod (configLaw g j)) ≤ 1 := by
  let μ := (configLaw g j).prod (configLaw g j)
  let f (k : ℕ) (Z : Config j × Config j) :=
    (σ.weight k : ℂ) * (σ.vector k).1 Z.1 * star ((σ.vector k).1 Z.2)
  have hf (k : ℕ) : MemLp (f k) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm ?_).mpr
      (tensor_square_integrable _ _ _)
    exact (((measurable_const.mul
      ((Lp.stronglyMeasurable (σ.vector k).1).measurable.comp measurable_fst)).mul
      (continuous_star.measurable.comp
        ((Lp.stronglyMeasurable (σ.vector k).1).measurable.comp measurable_snd)))).aestronglyMeasurable
  let F (k : ℕ) : Lp ℂ 2 μ := (hf k).toLp (f k)
  have hn (k : ℕ) : ‖F k‖ = σ.weight k := by
    have hs : ‖F k‖ ^ 2 = σ.weight k ^ 2 := by
      rw [← integral_sq_toLp (hf k), tensor_square_integral,
        abs_of_nonneg (hσ.1 k)]
      by_cases hk : 0 < σ.weight k
      · simp [hσ.2.2.1 k hk]
      · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
        simp [hz]
    nlinarith [norm_nonneg (F k), hσ.1 k]
  have hsum : Summable (fun k => ‖F k‖) := by
    simpa only [hn] using hσ.2.1.summable
  have he : ⇑(∑' k, F k) =ᵐ[μ]
      (fun Z => stateKernel σ Z.1 Z.2) := by
    have hcoe : ∀ᵐ Z ∂μ, ∀ k, F k Z = f k Z :=
      ae_all_iff.mpr (fun k => (hf k).coeFn_toLp)
    have hfinite : ∑' k, ‖F k‖ₑ ≠ ⊤ :=
      tsum_enorm_ne_top_iff_summable_norm.mpr hsum
    filter_upwards [Lp.coeFn_tsum hfinite, hcoe] with Z hZ hZ'
    rw [hZ]
    exact tsum_congr (fun k => hZ' k)
  have hmem := (Lp.memLp (∑' k, F k)).ae_eq he
  refine ⟨hmem, ?_⟩
  have hnorm : ‖∑' k, F k‖ ≤ 1 := by
    calc
      _ ≤ ∑' k, ‖F k‖ := norm_tsum_le_tsum_norm hsum
      _ = 1 := by simpa only [hn] using hσ.2.1.tsum_eq
  have hi : (∫ Z, ‖stateKernel σ Z.1 Z.2‖ ^ 2 ∂μ) = ‖∑' k, F k‖ ^ 2 := by
    have hh := integral_sq_toLp (Lp.memLp (∑' k, F k))
    rw [Lp.toLp_coeFn] at hh
    rw [← hh]
    apply integral_congr_ae
    exact he.mono (fun Z hZ => by dsimp only; rw [hZ])
  rw [hi]
  nlinarith [norm_nonneg (∑' k, F k)]

end SFLean.Full.W.RESID216
