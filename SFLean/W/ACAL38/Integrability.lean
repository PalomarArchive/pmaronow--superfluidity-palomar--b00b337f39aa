module

public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.THW023.StateLaw
public import SFLean.W.THW051.TorusOrbital

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL38

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem multiplier_integrable {g : Geometry} {j : ℕ} {r : ℝ}
    {O : Set Point} {σ : State g j} (hσ : stateValid r O σ)
    {G : Config j → ℝ} (hG : multiplierValid g j G) :
    Integrable G (positionLaw σ) ∧ Integrable (gradientSq G) (positionLaw σ) := by
  obtain ⟨L, hL⟩ := hG.2.2.1
  have hstate := (THW023.StateLawStatement_holds g r j O σ hσ).2
  refine ⟨(hstate G hL.continuous.measurable hG.2.2.2).1, ?_⟩
  apply (hstate (gradientSq G) (THW076.gradientSq_measurable G) ?_).1
  refine ⟨(Fintype.card (Direction j) : ℝ) * (L : ℝ)^2, ?_⟩
  intro X
  rw [abs_of_nonneg (THW076.gradientSq_nonneg G X)]
  exact THW076.gradientSq_le hL X

theorem finiteEntropy_of_finiteKinetic
    (hke : SFLean.Full.Contrib.ACAL.KineticEntropyStatement)
    {g : Geometry} (hg : geometryValid g) {r : ℝ} {j : ℕ}
    {σ : State g j} (hσ : stateValid r univ σ) (hk : finiteKinetic σ) :
    finiteEntropy σ := by
  obtain ⟨C, _, hC⟩ := hke 1 zero_lt_one
  have hmeasure := (THW051.geometry_measure_of_valid g hg).1
  have hfinite : pointLaw g (physicalRegion g ∩ univ) ≠ ⊤ := by
    simpa only [inter_univ] using hmeasure
  exact (hC zero_lt_one g hg r j univ σ isOpen_univ hfinite hσ hk 1 zero_lt_one).1

theorem finiteKinetic_of_finset_bound {g : Geometry} {j : ℕ} {σ : State g j}
    (hw : ∀ k, 0 ≤ σ.weight k) {C : ℝ}
    (hC : ∀ s : Finset ℕ, ∑ k ∈ s, σ.weight k * kinetic (σ.vector k) ≤ C) :
    finiteKinetic σ := by
  exact summable_of_sum_le
    (fun k => mul_nonneg (hw k) (kinetic_nonneg _)) hC

end SFLean.Full.W.ACAL38
