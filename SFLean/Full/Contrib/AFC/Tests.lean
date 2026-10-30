module

public import SFLean.Full.Contrib.AFC.Mesh

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AFC
open SFLean.Full.Thermal.Slab

def marginRegular (s : Spatial) (q : Parameters) (z : SinglePath) : Prop :=
  (∀ j, meshOscillation q j z ≤ density q^(1/12 : ℝ)/2) ∧
  ((meshCount q : ℝ)⁻¹ * ∑ j, meshCubic q j z ≤ s.Creg/16) ∧
  diameterOn 0 ((density q)⁻¹/delta q) z ≤ closeScale s q/16 ∧
  diameterOn (1-(density q)⁻¹/delta q) 1 z ≤ closeScale s q/16

def marginBad (s : Spatial) (q : Parameters) (j : Fin 3) (z : SinglePath) : Prop :=
  ![¬(∀ i, meshOscillation q i z ≤ density q^(1/12 : ℝ)/2),
    ¬((meshCount q : ℝ)⁻¹ * ∑ i, meshCubic q i z ≤ s.Creg/16),
    ¬(diameterOn 0 ((density q)⁻¹/delta q) z ≤ closeScale s q/16 ∧
      diameterOn (1-(density q)⁻¹/delta q) 1 z ≤ closeScale s q/16)] j

def MarginTestTailStatement (s : Spatial) (j : Fin 3) : Prop :=
  ∀ t a : ℝ, 0 < t → 0 < a → ∃ C D0 : ℝ, 0 < C ∧ 2 < D0 ∧
    ∀ q : Parameters, q.t = t → alphaWindow s q → D0 ≤ density q →
    scaleRanges s q → ∀ y,
      motion (delta q) y {z | marginBad s q j z} ≤
        ENNReal.ofReal (C*density q^(-a))

def MarginMaximumStatement : Prop :=
  IntervalDiameterLawStatement → GaussianMaximumStatement →
    ∀ s : Spatial, spatialRanges s → MarginTestTailStatement s 0

def MarginMeanStatement : Prop :=
  ∀ s : Spatial, spatialRanges s → regularityBudget s → MeshMeanBoundStatement s →
    MeshCenteredUniformStatement s → MarginTestTailStatement s 1

def MarginWindowsStatement : Prop :=
  IntervalDiameterLawStatement → GaussianMaximumStatement →
    ∀ s : Spatial, spatialRanges s → MarginTestTailStatement s 2

/-- The global Brownian diameter used to bound the pinning slopes. -/
def DiameterPaymentStatement : Prop :=
  GaussianMaximumStatement → ∀ t a : ℝ, 0 < t → 0 < a →
    ∃ C D0 : ℝ, 0 < C ∧ 2 < D0 ∧ ∀ q : Parameters,
      q.t = t → D0 ≤ density q →
      motion (delta q) 0 {z | density q^(1/12 : ℝ) < pathDiameter z} ≤
        ENNReal.ofReal (C*density q^(-a))

end SFLean.Full.Contrib.AFC
