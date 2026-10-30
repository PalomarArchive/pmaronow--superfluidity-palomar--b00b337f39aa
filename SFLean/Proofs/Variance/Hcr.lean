module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-!
# Hammersley–Chapman–Robbins inequality

Source: `04-variance.tex:35–39`, Lemma 5.2(2), `eq:var-hcr`.
The three analytic dependencies are the explicit arguments of the frozen N4 contract.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

/-- N4: finite divergence, the HCR bound, and zero gain at zero divergence. -/
theorem node_hcr : NodeHcrStatement := by
  intro hChi hCS hGain X _ μ _ Q _ O hAC hO hL
  have hGainId := hGain μ Q O hAC hO hL
  have hDensity : Q ∘ₘ μ = μ.withDensity ((Q ∘ₘ μ).rnDeriv μ) :=
    (Measure.withDensity_rnDeriv_eq (Q ∘ₘ μ) μ hAC).symm
  have hApi := hChi.2.2 (Q ∘ₘ μ) μ ((Q ∘ₘ μ).rnDeriv μ)
    (Measure.measurable_rnDeriv (Q ∘ₘ μ) μ) hDensity
  have hFinite : chiSq (Q ∘ₘ μ) μ < ∞ := hApi.2.1.mpr hL
  have hReal := (hApi.2.2.2 hFinite).2
  have hCenteredO : MemLp (fun x => O x - ∫ y, O y ∂μ) 2 μ :=
    hO.sub (memLp_const _)
  have hCenteredL :
      MemLp (fun x => ((Q ∘ₘ μ).rnDeriv μ x).toReal - 1) 2 μ :=
    hL.sub (memLp_const 1)
  have hCSBound := (hCS μ _ _ hCenteredO hCenteredL).2.2.2
  have hVariance : variance O μ = ∫ x, (O x - ∫ y, O y ∂μ) ^ 2 ∂μ :=
    variance_eq_integral hO.aestronglyMeasurable.aemeasurable
  have hBound : (meanGain μ Q O) ^ 2 ≤
      variance O μ * (chiSq (Q ∘ₘ μ) μ).toReal := by
    rw [hGainId.2.2.2, hVariance, hReal]
    exact hCSBound
  refine ⟨hGainId, hFinite, hBound, ?_⟩
  intro hZero
  have hSquare : (meanGain μ Q O) ^ 2 = 0 :=
    le_antisymm (by simpa [hZero] using hBound) (sq_nonneg _)
  exact sq_eq_zero_iff.mp hSquare

end SFLean.Variance
