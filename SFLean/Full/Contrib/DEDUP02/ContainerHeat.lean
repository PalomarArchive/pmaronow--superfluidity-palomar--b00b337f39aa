module

public import SFLean.Full.Contrib.AFD.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.DEDUP02
open SFLean.Full.Thermal.Energy

/-- The labelled free Dirichlet heat sum. A negative exclusion radius removes
every pair constraint, while retaining the compact smooth container core. -/
def freeContainerHeat (U : Set Point) (j : ℕ) (T : ℝ) : ℝ≥0∞ :=
  ∑' k, heatWeight T
    (minmaxOn (formDomain (.container U) (-1) j univ false) kinetic k)

/-- The one-particle open-domain volume estimate at positive temperature. -/
def ContainerOneParticleHeatStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ U : Set Point, geometryValid (.container U) →
    ∀ T : ℝ, 0 < T → freeContainerHeat U 1 T ≤
      ENNReal.ofReal (C * (euclideanLaw U).toReal * Real.rpow T (3/2 : ℝ))

/-- Free labelled particles have the product heat bound. No field, exclusion,
permutation projection, or spectral witness occurs in this node. -/
def ContainerTensorHeatStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) → ∀ j : ℕ, 0 < j →
    ∀ T : ℝ, 0 < T →
      freeContainerHeat U j T ≤ (freeContainerHeat U 1 T)^j

end SFLean.Full.Contrib.DEDUP02
