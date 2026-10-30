module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

/-!
# Chi-square API for probability laws

Source: `04-variance.tex:7–11,78–84`, Section 5.1 and Lemma 5.3.
The supplied-density formula is the explicit N0b dependency.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SFLean.Variance

variable {X : Type} [MeasurableSpace X]

/-- A density of a probability law has integral one. -/
lemma chi_square_density_mass (ν μ : Measure X) [IsProbabilityMeasure ν]
    (L : X → ℝ≥0∞) (hν : ν = μ.withDensity L) : ∫⁻ x, L x ∂μ = 1 := by
  have h := measure_univ (μ := ν)
  rw [hν, withDensity_apply L MeasurableSet.univ, Measure.restrict_univ] at h
  exact h

/-- The second-moment identity, including infinite second moments. -/
lemma chi_square_second_moment (hD : NodeDensityFormulaStatement)
    (ν μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (L : X → ℝ≥0∞) (hL : Measurable L) (hν : ν = μ.withDensity L) :
    1 + chiSq ν μ = ∫⁻ x, L x ^ 2 ∂μ := by
  have hmass := chi_square_density_mass ν μ L hν
  have hfinite : ∀ᵐ x ∂μ, L x < ∞ := ae_lt_top hL (by rw [hmass]; simp)
  have hpoint :
      (fun x => ENNReal.ofReal (((L x).toReal - 1) ^ 2) + 2 * L x) =ᵐ[μ]
        (fun x => L x ^ 2 + 1) := by
    filter_upwards [hfinite] with x hx
    have hid : ((L x).toReal - 1) ^ 2 + 2 * (L x).toReal = (L x).toReal ^ 2 + 1 := by
      ring
    have hconv := congrArg ENNReal.ofReal hid
    rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (by norm_num)
      ENNReal.toReal_nonneg), ENNReal.ofReal_add (sq_nonneg _) zero_le_one,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne] at hconv
    norm_num at hconv ⊢
    exact hconv
  have hint := lintegral_congr_ae hpoint
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (hL.pow_const 2),
    lintegral_const_mul 2 hL, hmass] at hint
  simp only [mul_one, lintegral_const, measure_univ, mul_one] at hint
  rw [← hD ν μ L hL hν] at hint
  apply (ENNReal.add_left_inj (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).1
  calc
    (1 + chiSq ν μ) + 1 = chiSq ν μ + 2 := by
      rw [add_comm 1 (chiSq ν μ), add_assoc]
      norm_num
    _ = (∫⁻ x, L x ^ 2 ∂μ) + 1 := hint

/-- Finite divergence is equivalent to square integrability of the density. -/
lemma chi_square_finite_iff (hD : NodeDensityFormulaStatement)
    (ν μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (L : X → ℝ≥0∞) (hL : Measurable L) (hν : ν = μ.withDensity L) :
    chiSq ν μ < ∞ ↔ MemLp (fun x => (L x).toReal) 2 μ := by
  have hmeas : Measurable (fun x => (L x).toReal - 1) := hL.ennreal_toReal.sub_const 1
  have hsq : AEStronglyMeasurable (fun x => ((L x).toReal - 1) ^ 2) μ :=
    (hmeas.pow_const 2).aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[μ] (fun x => ((L x).toReal - 1) ^ 2) :=
    Filter.Eventually.of_forall (fun x => sq_nonneg _)
  have hc : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  rw [hD ν μ L hL hν, lt_top_iff_ne_top,
    MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hsq hnonneg,
    ← memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  constructor
  · intro h
    convert h.add hc using 1
    ext x
    simp
  · intro h
    exact h.sub hc

/-- N0c: all frozen chi-square API assertions, from N0b. -/
theorem node_chi_square_api : NodeChiSquareApiStatement := by
  intro hD
  refine ⟨?_, ?_, ?_⟩
  · intro X _ μ _
    rw [hD μ μ (fun _ => 1) measurable_const (by simp)]
    simp
  · intro X _ ν μ h
    simp only [chiSq, h, ite_false]
  · intro X _ ν μ _ _ L hL hν
    have hmass := chi_square_density_mass ν μ L hν
    have hfinite : ∀ᵐ x ∂μ, L x < ∞ := ae_lt_top hL (by rw [hmass]; simp)
    have hiff := chi_square_finite_iff hD ν μ L hL hν
    refine ⟨hfinite, hiff, chi_square_second_moment hD ν μ L hL hν, ?_⟩
    intro h
    have hc : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
    have hint : Integrable (fun x => ((L x).toReal - 1) ^ 2) μ :=
      ((hiff.mp h).sub hc).integrable_sq
    refine ⟨hint, ?_⟩
    rw [hD ν μ L hL hν]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => sq_nonneg _)) hint.aestronglyMeasurable).symm

end SFLean.Variance
