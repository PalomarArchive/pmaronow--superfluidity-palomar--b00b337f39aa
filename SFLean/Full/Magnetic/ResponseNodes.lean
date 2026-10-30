module

public import SFLean.Full.Magnetic.ContainerNodes
public import SFLean.Full.Magnetic.KernelInputs

@[expose] public section

/-! N21--N22: path trace identities and differentiation under the fixed Bose law. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def N21ZeroPartitionStatement : Prop :=
  ContainerTraceStatement → ∀ g, ValidGas g → ∀ center,
    PositivePartition (rotatingPartition g center 0) ∧
    rotatingPartition g center 0 = Paths.containerPartition g.N g.L g.exclusion g.shape (beta g) ∧
    magneticPartition g center 0 = rotatingPartition g center 0

def N21WeightedLoopStatement : Prop :=
  N1BorelStatement → N20TensorDensityStatement → ContainerTraceStatement →
  N21ZeroPartitionStatement → ∀ g, ValidGas g → ∀ center field (mode : Bool),
    let f := if mode then rotationIntegrand g center field else magneticIntegrandPath g center field
    Integrable f (gasLaw g) ∧ containerDiagonal g center field mode =
      ((rotatingPartition g center 0).toReal : ℂ) * ∫ s, f s ∂gasLaw g

def PathFormulaAt (g : Gas) (center : R3) : Prop :=
  PositivePartition (rotatingPartition g center 0) ∧ ∀ field,
    PositivePartition (rotatingPartition g center field) ∧
    PositivePartition (magneticPartition g center field) ∧
    Integrable (rotationIntegrand g center field) (gasLaw g) ∧
    Integrable (magneticIntegrandPath g center field) (gasLaw g) ∧
    (((rotatingPartition g center field).toReal / (rotatingPartition g center 0).toReal : ℝ) : ℂ) =
      (∫ s, rotationIntegrand g center field s ∂gasLaw g) ∧
    (((magneticPartition g center field).toReal / (rotatingPartition g center 0).toReal : ℝ) : ℂ) =
      (∫ s, magneticIntegrandPath g center field s ∂gasLaw g)

def N21PathFormulaStatement : Prop := ∀ g, ValidGas g → ∀ center, PathFormulaAt g center

def N21BoseProbabilityStatement : Prop :=
  ∀ g, PositivePartition (Paths.containerPartition g.N g.L g.exclusion g.shape (beta g)) →
    IsProbabilityMeasure (gasLaw g)

def N6ContainerMomentStatement : Prop :=
  N1BorelStatement → N6BridgeMomentStatement → N21ZeroPartitionStatement → ContainerTraceStatement →
  ∀ g, ValidGas g → ∀ center,
    IsProbabilityMeasure (gasLaw g) ∧ Measurable (Paths.area g.N center) ∧
    MemLp (Paths.area g.N center) 2 (gasLaw g)

def N1ClosedWorldlineStatement : Prop :=
  N1AlgebraStatement → N5BridgeAdditivityStatement → ∀ g, ValidGas g → ∀ center,
    ∀ᵐ s ∂gasLaw g, ∀ center' : R3, Paths.area g.N center s = Paths.area g.N center' s

def N22BoundedInertiaStatement : Prop :=
  ∀ g, ValidGas g → ∀ center, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᵐ s ∂gasLaw g, TensorNonnegative (integratedInertia g center s) ∧
      ∀ i j, |integratedInertia g center s i j| ≤ C

def N18MultiplicationTraceStatement : Prop :=
  ∀ g, ValidGas g → ∀ b : Operators.Ambient g.N → ℝ,
    Measurable b → (∃ C : ℝ, ∀ X, |b X| ≤ C) →
    (∀ (σ : Equiv.Perm (Fin g.N)) X, b (Operators.ambientPermute σ X) = b X) →
    IntegrableOn (fun X => b (startAmbient X) *
      (containerSymKernel g 0 0 false (beta g) X X).re)
      (Paths.containerAllowed g.N g.L g.exclusion g.shape) (Paths.configurationLebesgue g.N) ∧
    (∫ X in Paths.containerAllowed g.N g.L g.exclusion g.shape,
      b (startAmbient X) * (containerSymKernel g 0 0 false (beta g) X X).re
        ∂Paths.configurationLebesgue g.N) =
      (rotatingPartition g 0 0).toReal * Operators.gibbsExpectation
        (Operators.ambientLaw g.N) (gasDomain g) Operators.kinetic Operators.kineticPair g.temperature b

def N22EqualTimeMarginalStatement : Prop :=
  N18MultiplicationTraceStatement → ContainerTraceStatement → N21ZeroPartitionStatement →
  N17BridgeSplittingStatement →
  ∀ g, ValidGas g → ∀ center (t : Paths.Time) i j,
    Integrable (fun s => inertiaDensity center (startAmbient (s.2 t)) i j) (gasLaw g) ∧
    (∫ s, inertiaDensity center (startAmbient (s.2 t)) i j ∂gasLaw g) = classicalTensor g center i j

def N22IntegratedMarginalStatement : Prop :=
  N22EqualTimeMarginalStatement → N18MultiplicationTraceStatement → ContainerTraceStatement →
  N21ZeroPartitionStatement → N17BridgeSplittingStatement →
  N22BoundedInertiaStatement → ∀ g, ValidGas g → ∀ center,
    (∀ i j, Integrable (fun s => integratedInertia g center s i j) (gasLaw g)) ∧
    (fun i j => ∫ s, integratedInertia g center s i j ∂gasLaw g) =
      (beta g).val • classicalTensor g center

def N22C2IntegralStatement : Prop :=
  N6ContainerMomentStatement → N1BorelStatement → N6BridgeMomentStatement →
  N21ZeroPartitionStatement → ContainerTraceStatement → N22BoundedInertiaStatement →
  ∀ g, ValidGas g → ∀ center,
    ContDiff ℝ 2 (fun field => ∫ s, rotationIntegrand g center field s ∂gasLaw g) ∧
    ContDiff ℝ 2 (fun field => ∫ s, magneticIntegrandPath g center field s ∂gasLaw g)

def N22C2FreeEnergyStatement : Prop :=
  N21PathFormulaStatement → N22C2IntegralStatement → N6ContainerMomentStatement →
  N1BorelStatement → N6BridgeMomentStatement → N21ZeroPartitionStatement → ContainerTraceStatement →
  N22BoundedInertiaStatement → ∀ g, ValidGas g → ∀ center,
    ContDiff ℝ 2 (rotatingEnergy g center) ∧ ContDiff ℝ 2 (magneticEnergy g center)

def N22CenteringStatement : Prop :=
  N21PathFormulaStatement → N6ContainerMomentStatement → N1BorelStatement → N6BridgeMomentStatement →
  N21ZeroPartitionStatement → ContainerTraceStatement → N22BoundedInertiaStatement →
  ∀ g, ValidGas g → ∀ center,
    Integrable (Paths.area g.N center) (gasLaw g) ∧ (∫ s, Paths.area g.N center s ∂gasLaw g) = 0

def logRatio (g : Gas) (center : R3) (mode : Bool) (field : R3) : ℝ :=
  Real.log ((if mode then rotatingPartition g center field else magneticPartition g center field).toReal /
    (rotatingPartition g center 0).toReal)

def logHessian (g : Gas) (center : R3) (mode : Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ (fun w => fderiv ℝ (logRatio g center mode) w) 0
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)

def N22LogHessianStatement : Prop :=
  N21PathFormulaStatement → N22CenteringStatement → N6ContainerMomentStatement →
  N1BorelStatement → N6BridgeMomentStatement → N21ZeroPartitionStatement → ContainerTraceStatement →
  N22BoundedInertiaStatement → ∀ g, ValidGas g → ∀ center,
    logHessian g center true = -areaCovariance g center +
      (show Matrix (Fin 3) (Fin 3) ℝ from
        fun i j => ∫ s, integratedInertia g center s i j ∂gasLaw g) ∧
    logHessian g center false = -areaCovariance g center

def N22EnergyHessianStatement : Prop :=
  N21PathFormulaStatement → ∀ g, ValidGas g → ∀ center,
    ContDiff ℝ 2 (rotatingEnergy g center) → ContDiff ℝ 2 (magneticEnergy g center) →
    inertiaTensor g center = g.temperature.val • logHessian g center true ∧
    magneticHessian g center = -g.temperature.val • logHessian g center false

def N22CovarianceStatement : Prop :=
  N6ContainerMomentStatement → N1BorelStatement → N6BridgeMomentStatement →
  N21ZeroPartitionStatement → ContainerTraceStatement → ∀ g, ValidGas g → ∀ center,
    TensorNonnegative (areaCovariance g center) ∧
    ∀ n, Paths.rayleigh (areaCovariance g center) n = areaVariance g center n

def N22OriginCovarianceStatement : Prop :=
  N1ClosedWorldlineStatement → N1AlgebraStatement → N5BridgeAdditivityStatement →
  ∀ g, ValidGas g → ∀ center center', areaCovariance g center = areaCovariance g center'

def N22TraceDominationStatement : Prop :=
  N21PathFormulaStatement → ∀ g, ValidGas g → ∀ center field,
    magneticPartition g center field ≤ rotatingPartition g center 0 ∧
    magneticEnergy g center 0 ≤ magneticEnergy g center field

end SFLean.Full.Magnetic
