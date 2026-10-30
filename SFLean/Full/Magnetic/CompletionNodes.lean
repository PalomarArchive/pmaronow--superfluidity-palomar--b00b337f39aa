module

public import SFLean.Full.Magnetic.ContainerVocabulary

@[expose] public section

/-! N20: angular bounds and the magnetic completion, with literal form domains. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def N20AngularIntegrabilityStatement : Prop :=
  ∀ g, ValidGas g → ∀ center field, ∀ v ∈ gasDomain g, ∀ u ∈ gasDomain g,
    Integrable (Operators.angularIntegrand field center v u) (Operators.ambientLaw g.N) ∧
    Integrable (containerMagneticIntegrand center field v u) (Operators.ambientLaw g.N)

def N20AngularBoundStatement : Prop :=
  N20AngularIntegrabilityStatement → ∀ g, ValidGas g → ∀ center field (R : ℝ),
    0 < R → container g ⊆ Metric.closedBall center R → ∀ u ∈ gasDomain g,
      ‖Operators.angularPair field center u u‖ ≤
        ‖field‖ * Real.sqrt (g.N : ℝ) * R * Real.sqrt (Operators.kinetic u) * ‖Operators.scalar u‖

def N20CompletionStatement : Prop :=
  N20AngularIntegrabilityStatement → ∀ g, ValidGas g → ∀ center field, ∀ u ∈ gasDomain g,
    Integrable (fun X => centrifugalPotential center field X * ‖Operators.scalar u X‖^2)
      (Operators.ambientLaw g.N) ∧
    containerMagneticEnergy center field u +
      Operators.multiplicationMoment (Operators.ambientLaw g.N)
        (centrifugalPotential center field) (Operators.scalar u) = rotatingVectorEnergy center field u

def N20TensorDensityStatement : Prop :=
  ∀ (N : ℕ) (center field : R3) (X : Operators.Ambient N),
    Paths.rayleigh (inertiaDensity center X) field =
      (1/2 : ℝ) * ∑ k : Fin N, ‖Paths.cross3 field (Operators.position X k - center)‖^2

def N20ScalarPartitionStatement : Prop :=
  N20AngularIntegrabilityStatement → ∀ g, ValidGas g → ∀ center n (r : ℝ),
    rotatingPartition g center (r • n) =
      Operators.containerPartition g.N (container g) g.exclusion g.temperature n center r

def N20ClassicalContractionStatement : Prop :=
  ∀ g, ValidGas g → ∀ center n,
    Paths.rayleigh (classicalTensor g center) n =
      Operators.classicalInertia g.N (container g) g.exclusion g.temperature n center

def N20CurvatureContractionStatement : Prop :=
  N20ScalarPartitionStatement → N20AngularIntegrabilityStatement →
  ∀ g, ValidGas g → ∀ center,
    ContDiff ℝ 2 (rotatingEnergy g center) → ∀ n,
    Paths.rayleigh (inertiaTensor g center) n =
      Operators.inertia g.N (container g) g.exclusion g.temperature n center

end SFLean.Full.Magnetic
