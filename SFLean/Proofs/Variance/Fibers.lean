module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# Lemma 5.4: divergence along preserved fibres

Source: Aronow–Lopatto, `04-variance.tex:94–114`, `eq:var-fibers`.
The density formula and the conull fibre-density result are explicit dependencies.
The standard-Borel wrapper retains the literal mass-one fibre condition.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

/-- Integrating the common fibre density gives the global divergence. -/
lemma fiber_divergence_of_density (hDensity : NodeDensityFormulaStatement)
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (Φ : X → Y)
    (κ : Kernel Y X) [IsMarkovKernel κ] (hDis : κ ∘ₘ μ.map Φ = μ)
    (Q : Kernel X X) (L : X → ℝ≥0∞) (hL : Measurable L)
    (hGlobal : Q ∘ₘ μ = μ.withDensity L)
    (hFiber : FiberDensityHolds μ Φ κ Q L) :
    FiberDivergenceHolds μ Φ κ Q := by
  have hMeas : Measurable (fun x => ENNReal.ofReal (((L x).toReal - 1) ^ 2)) :=
    (hL.ennreal_toReal.sub measurable_const).pow_const 2 |>.ennreal_ofReal
  unfold FiberDivergenceHolds
  calc
    chiSq (Q ∘ₘ μ) μ =
        ∫⁻ x, ENNReal.ofReal (((L x).toReal - 1) ^ 2) ∂μ :=
      hDensity (Q ∘ₘ μ) μ L hL hGlobal
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (((L x).toReal - 1) ^ 2)
        ∂(κ y) ∂(μ.map Φ) := by
      conv_lhs => rw [← hDis]
      exact Measure.lintegral_bind κ.aemeasurable hMeas.aemeasurable
    _ = ∫⁻ y, chiSq (Q ∘ₘ κ y) (κ y) ∂(μ.map Φ) := by
      apply lintegral_congr_ae
      filter_upwards [hFiber] with y hy
      exact (hDensity (Q ∘ₘ κ y) (κ y) L hL hy.1).symm

/-- The generalized fibre lemma implies its literal standard-Borel form. -/
lemma fibers_standard_borel_of_core (hCore : LemVarFibersCoreStatement) :
    LemVarFibersStatement := by
  intro X Y _ _ _ _ μ _ Φ hΦ κ _ hFiber hDis Q _ hQ L hL hGlobal
  have hConcentration : ∀ᵐ y ∂(μ.map Φ), ∀ᵐ x ∂(κ y), Φ x = y := by
    filter_upwards [hFiber] with y hy
    apply (ae_iff_measure_eq (hΦ (measurableSet_singleton y)).nullMeasurableSet).2
    simpa only [Set.preimage, measure_univ] using hy
  exact hCore μ Φ hΦ κ ⟨hConcentration, hDis⟩ Q hQ L hL hGlobal

/-- N8: Lemma 5.4, including divergence disintegration and the printed wrapper. -/
theorem node_fibers : NodeFibersStatement := by
  intro hDensity hConull
  have hCore : LemVarFibersCoreStatement := by
    intro X Y _ _ _ μ _ Φ hΦ κ _ hDis Q _ hQ L hL hGlobal
    have hFiber := hConull μ Φ hΦ κ hDis Q hQ L hL hGlobal
    exact ⟨hFiber,
      fiber_divergence_of_density hDensity μ Φ κ hDis.2 Q L hL hGlobal hFiber⟩
  exact ⟨hCore, fibers_standard_borel_of_core hCore⟩

end SFLean.Variance
