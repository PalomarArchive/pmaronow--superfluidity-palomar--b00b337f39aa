module

public import SFLean.W.RESID15.Frames

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID15

variable {A I : Type*} [MeasurableSpace A] {μ : Measure A}

theorem integral_norm_mul_le (u v : Lp ℂ 2 μ) :
    (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  let a : Lp ℝ 2 μ := (Lp.memLp u).norm.toLp (fun x => ‖u x‖)
  let b : Lp ℝ 2 μ := (Lp.memLp v).norm.toLp (fun x => ‖v x‖)
  have ha : ‖a‖ = ‖u‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.norm_def]
  have hb : ‖b‖ = ‖v‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable v), Lp.norm_def]
  have he : inner ℝ a b = ∫ x, ‖u x‖ * ‖v x‖ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (Lp.memLp v).norm.coeFn_toLp]
      with x hx hy
    simp only [a, b] at hx hy ⊢
    rw [hx, hy, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  simpa only [he, ha, hb] using real_inner_le_norm a b

def gramPairTerm (v : I → Lp ℂ 2 μ) (u z : Lp ℂ 2 μ)
    (i : I) (X : A × A) : ℂ :=
  inner ℂ (u X.1) (v i X.1) * inner ℂ (v i X.2) (z X.2)

theorem gramPairTerm_integrable [SigmaFinite μ]
    (v : I → Lp ℂ 2 μ) (u z : Lp ℂ 2 μ) (i : I) :
    Integrable (gramPairTerm v u z i) (μ.prod μ) :=
  (L2.integrable_inner u (v i)).mul_prod (L2.integrable_inner (v i) z)

theorem gramPairTerm_bound [SigmaFinite μ]
    (v : I → Lp ℂ 2 μ) (u z : Lp ℂ 2 μ) (i : I) :
    (∫ X, ‖gramPairTerm v u z i X‖ ∂μ.prod μ) ≤ ‖u‖ * ‖z‖ * ‖v i‖ ^ 2 := by
  simp only [gramPairTerm, norm_mul, RCLike.inner_apply, starRingEnd_apply, norm_star]
  rw [integral_prod_mul (fun x : A => ‖v i x‖ * ‖u x‖)
    (fun x : A => ‖z x‖ * ‖v i x‖)]
  calc
    _ ≤ (‖v i‖ * ‖u‖) * (‖z‖ * ‖v i‖) :=
      mul_le_mul (integral_norm_mul_le (v i) u) (integral_norm_mul_le z (v i))
        (integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem gramPairTerm_norm_summable [SigmaFinite μ]
    (v : I → Lp ℂ 2 μ) (hv : Summable (fun i => ‖v i‖ ^ 2)) (u z : Lp ℂ 2 μ) :
    Summable (fun i => ∫ X, ‖gramPairTerm v u z i X‖ ∂μ.prod μ) :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (gramPairTerm_bound v u z) (hv.mul_left _)

theorem gramPairTerm_integral [SigmaFinite μ]
    (v : I → Lp ℂ 2 μ) (u z : Lp ℂ 2 μ) (i : I) :
    (∫ X, gramPairTerm v u z i X ∂μ.prod μ) =
      inner ℂ u (v i) * inner ℂ (v i) z := by
  simp only [gramPairTerm]
  rw [integral_prod_mul (fun x : A => inner ℂ (u x) (v i x))
    (fun x : A => inner ℂ (v i x) (z x)), ← L2.inner_def, ← L2.inner_def]

theorem gramPairTerm_tsum (v : I → Lp ℂ 2 μ) (u z : Lp ℂ 2 μ) (X : A × A) :
    (∑' i, gramPairTerm v u z i X) =
      star (u X.1) * (∑' i, v i X.1 * star (v i X.2)) * z X.2 := by
  rw [← tsum_mul_left, ← tsum_mul_right]
  apply tsum_congr
  intro i
  simp only [gramPairTerm, RCLike.inner_apply, starRingEnd_apply]
  ring

theorem gramPair_integral [SigmaFinite μ] [Countable I]
    (v : I → Lp ℂ 2 μ) (hv : Summable (fun i => ‖v i‖ ^ 2)) (u z : Lp ℂ 2 μ) :
    (∑' i, inner ℂ u (v i) * inner ℂ (v i) z) =
      ∫ X : A × A, star (u X.1) * (∑' i, v i X.1 * star (v i X.2)) * z X.2
        ∂μ.prod μ := by
  have h := (hasSum_integral_of_summable_integral_norm
    (gramPairTerm_integrable v u z) (gramPairTerm_norm_summable v hv u z)).tsum_eq
  simpa only [gramPairTerm_integral, gramPairTerm_tsum] using h

open SFLean.Full.Thermal.Energy

theorem statePair_eq_gramPair [Countable I] {g : Geometry} {j : ℕ}
    (v : I → Scalar g j) (hv : Summable (fun i => ‖v i‖ ^ 2))
    {ρ : State g j} (hρ : spectralStateValid ρ)
    (he : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel ρ X Y = ∑' i, v i X * star (v i Y)) (u z : Scalar g j) :
    statePair ρ u z = ∑' i, inner ℂ u (v i) * inner ℂ (v i) z := by
  have := THX002.configLaw_sigmaFinite g j
  have hm : Measurable (fun Z : Config j × Config j => ∑' i, v i Z.1 * star (v i Z.2)) := by
    apply Measurable.tsum
    intro i
    exact ((Lp.stronglyMeasurable (v i)).measurable.comp measurable_fst).mul
      (continuous_star.measurable.comp ((Lp.stronglyMeasurable (v i)).measurable.comp
        measurable_snd))
  have hp := (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (THX002.stateKernel_measurable ρ) hm)).mpr he
  rw [THX002.statePair_kernel_integral hρ, gramPair_integral v hv u z]
  apply integral_congr_ae
  filter_upwards [hp] with Z hZ
  rw [hZ]

end SFLean.Full.W.RESID15
