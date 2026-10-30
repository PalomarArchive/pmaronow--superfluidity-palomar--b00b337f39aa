module

public import SFLean.W.ACAL40.Measures
public import SFLean.W.ACAL40.SymmetricAverage

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace SFLean.Full.W.ACAL40
open Thermal.Energy Thermal.Spatial
open SFLean.Full.W.THW039 (permuteConfig measurePreserving_permuteConfig)

def smoothApproximation {j : ℕ} (G : Config j → ℝ) (n : ℕ) : Config j → ℝ :=
  symmetricAverage (mollified (configurationLaw j) (configurationBump j n) G)

theorem smoothApproximation_smooth {j : ℕ} {G : Config j → ℝ}
    (hG : Continuous G) (n : ℕ) : ContDiff ℝ ∞ (smoothApproximation G n) := by
  let := configurationLaw_haar j
  exact symmetricAverage_smooth (mollified_smooth _ _ hG)

theorem smoothApproximation_lipschitz {j : ℕ} {G : Config j → ℝ} {K : ℝ≥0}
    (hG : LipschitzWith K G) (n : ℕ) : LipschitzWith K (smoothApproximation G n) := by
  let := configurationLaw_haar j
  exact symmetricAverage_lipschitz (mollified_lipschitz _ _ hG)

theorem smoothApproximation_bound {j : ℕ} {G : Config j → ℝ}
    (hG : Continuous G) {M : ℝ} (hM : ∀ X, |G X| ≤ M) (n : ℕ) (X : Config j) :
    |smoothApproximation G n X| ≤ M := by
  let := configurationLaw_haar j
  exact symmetricAverage_bound (mollified_bound _ _ hG hM) X

theorem smoothApproximation_valid {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (n : ℕ) : multiplierValid g j (smoothApproximation G n) := by
  obtain ⟨K, hK⟩ := hG.2.2.1
  obtain ⟨M, hM⟩ := hG.2.2.2
  exact ⟨symmetricAverage_periodic (mollified_periodic hG.1 _),
    symmetricAverage_symmetric _, ⟨K, smoothApproximation_lipschitz hK n⟩,
    M, smoothApproximation_bound hK.continuous hM n⟩

theorem smoothApproximation_tendsto {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (X : Config j) :
    Tendsto (fun n => smoothApproximation G n X) atTop (𝓝 (G X)) := by
  let := configurationLaw_haar j
  obtain ⟨K, hK⟩ := hG.2.2.1
  have hh : Tendsto (fun n => smoothApproximation G n X) atTop
      (𝓝 (symmetricAverage G X)) := by
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro π _
    exact ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := configurationLaw j) (φ := configurationBump j) mollifierRadius_tendsto
      hK.continuous (permuteConfig π X)
  rwa [symmetricAverage_eq hG.2.1] at hh

theorem smoothApproximation_derivative_tendsto {g : Geometry} {j : ℕ}
    {G : Config j → ℝ} (hG : multiplierValid g j G) (v : Config j) :
    ∀ᵐ X ∂configLaw g j,
      Tendsto (fun n => fderiv ℝ (smoothApproximation G n) X v)
        atTop (𝓝 (fderiv ℝ G X v)) := by
  let := configurationLaw_haar j
  obtain ⟨K, hK⟩ := hG.2.2.1
  have hl := mollified_fderiv_tendsto (configurationLaw j) hK
    (φ := configurationBump j) mollifierRadius_tendsto (fun n => by
      dsimp only [configurationBump]
      linarith)
  have hdiff : ∀ᵐ X ∂configurationLaw j, DifferentiableAt ℝ G X := hK.ae_differentiableAt
  have hp : ∀ᵐ X ∂configLaw g j, ∀ π : Equiv.Perm (Fin j),
      DifferentiableAt ℝ G (permuteConfig π X) ∧
      Tendsto (fun n => fderiv ℝ
        (mollified (configurationLaw j) (configurationBump j n) G) (permuteConfig π X))
        atTop (𝓝 (fderiv ℝ G (permuteConfig π X))) := by
    apply (configLaw_absolutelyContinuous g j).ae_le
    apply ae_all_iff.mpr
    intro π
    exact (measurePreserving_permuteConfig (.container univ) π).quasiMeasurePreserving.ae
      (hdiff.and hl)
  filter_upwards [hp] with X hX
  have hder (n : ℕ) : fderiv ℝ (smoothApproximation G n) X v =
      (Fintype.card (Equiv.Perm (Fin j)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin j),
          fderiv ℝ (mollified (configurationLaw j) (configurationBump j n) G)
            (permuteConfig π X) (permuteConfig π v) :=
    symmetricAverage_derivative (fun π =>
      (mollified_smooth _ _ hK.continuous).differentiable (by simp) _) v
  have hderG := symmetricAverage_derivative (fun π => (hX π).1) v
  rw [symmetricAverage_eq hG.2.1] at hderG
  simp_rw [hder, hderG]
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro π _
  exact ((ContinuousLinearMap.apply ℝ ℝ (permuteConfig π v)).continuous.tendsto _).comp
    (hX π).2

end SFLean.Full.W.ACAL40
